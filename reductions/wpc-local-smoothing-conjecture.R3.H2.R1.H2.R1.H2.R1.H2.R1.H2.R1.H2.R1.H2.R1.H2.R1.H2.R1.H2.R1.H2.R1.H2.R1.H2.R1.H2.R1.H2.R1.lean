import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Schauder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdSchauderFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdSchauderSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∀ x y : S,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        (Fintype.card I : ℝ)^3 * (M+N) * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
  classical
  dsimp only
  let T (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hT (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [T, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hTn (p) (hp : p ≠ (k,k)) : ‖T p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A T R hA hT hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hTn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  intro x y
  have ht (i) (hi : i ≠ k) :
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
        M * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hB i hi x, ← hB i hi y]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (B i) x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right (hBn i hi) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hn : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
      N * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hH x, ← hH y, ← Real.norm_eq_abs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right hHn' (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hh := third_difference_le_of_tangential_and_normal hu k x y
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _)) ht hn
  convert hh using 1 ; ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Jet ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance thirdJetFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance thirdJetSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
theorem exists_third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
        (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖T‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  classical
  dsimp only
  let P (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hP (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (P p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [P, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hPn (p) (hp : p ≠ (k,k)) : ‖P p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A P R hA hP hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hPn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  let C := (Fintype.card I : ℝ)^3 * (M+N)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C := by
    apply third_norm_le_of_tangential_and_normal hu k x hM hN
    · intro i hi
      rw [← hB i hi x]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hBn i hi)
    · rw [← hH x, ← Real.norm_eq_abs]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans hHn'
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm, C, N] using
      third_holder_of_tangent_and_equation hα hu k a A R B hA hB hM hμ hBn hpos heq x y
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) := by
    have hd₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
      hd₁.fderiv_right (by norm_num)
    exact (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let T : S →ᵇ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ]
      EuclideanSpace ℝ I →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα T hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα T hC hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb) le_rfl)
theorem exists_uniform_third_holder
    {α : ℝ} (hα : 0 ≤ α)
    {μ N : ℝ} (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I))
      (u : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 3 u → ∀ k : I,
      ∀ (a : EuclideanSpace ℝ I → Matrix I I ℝ)
        (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖B i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(M+Q) := by
  classical
  let d : ℝ := Fintype.card I
  let P := 2*(μ⁻¹+(μ*μ)⁻¹*N)
  let C := 1+d^3*(1+P*(1+2*d^2*N))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨T, hT, hTn⟩ := exists_third_holder_of_tangent_and_equation
    hα hu k a A R B hA hB hM hμ hBn hpos heq
  refine ⟨T, hT, hTn.trans ?_⟩
  have hs : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*‖A p‖*M) ≤
      d^2*(2*N*M) := by
    calc
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*N*M := by
        apply Finset.sum_le_sum
        intro p hp
        gcongr
        exact hAn p
      _ ≤ ∑ _p : I × I, 2*N*M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = d^2*(2*N*M) := by simp [d, pow_two]
  have hp : 2*(μ⁻¹+(μ*μ)⁻¹*‖A (k,k)‖) ≤ P := by
    dsimp only [P]
    gcongr
    exact hAn (k,k)
  calc
    _ ≤ d^3*(M+P*(Q+d^2*(2*N*M))) := by
      change d^3 * _ ≤ _
      gcongr
    _ ≤ C*(M+Q) := by
      dsimp only [C]
      nlinarith [mul_nonneg (pow_nonneg hd 3) hQ,
        mul_nonneg (pow_nonneg hd 3) (mul_nonneg hP hM),
        mul_nonneg (pow_nonneg hd 3)
          (mul_nonneg hP (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d^2) hN) hQ))]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.LocalRecovery ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
local instance thirdRecoveryFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoveryFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoverySecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdRecoverySecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem matrix_entry_holder_norm_le {X : Type*} [MetricSpace X] {m : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM i j) A‖ ≤ ‖A‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg A)
  · intro x
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j‖ ≤ ‖A‖
    exact ((norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) i)).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x)
  · intro x y
    change ‖(OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i j‖ ≤ _
    exact ((norm_le_pi_norm ((OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i)).trans
        (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A x y)
theorem exists_local_third_holder {m : ℕ} {α μ N : ℝ}
    (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m)))
      (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u → ∀ k : Fin m,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ R : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ J Q, 0 ≤ J → 0 ≤ Q → ‖R‖ ≤ Q →
      (∀ i, i ≠ k → ∀ x : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ J) →
      (∀ i, i ≠ k → ∀ x y : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x-
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
            J*dist x y^α) →
      (∀ x : S, μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ]
            EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(J+Q) := by
  classical
  obtain ⟨C, hC, hthird⟩ := exists_uniform_third_holder (I := Fin m) hα hμ hN
  refine ⟨C, hC, ?_⟩
  intro S u hu k A hAn R J Q hJ hQ hRn hbn hbh hdiag he
  let E := EuclideanSpace ℝ (Fin m)
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  let B (i : Fin m) : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α := by
    by_cases hi : i = k
    · exact 0
    · have hw : ContDiff ℝ 2 (w i) :=
        OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
      have hd : ContDiff ℝ 1 (fderiv ℝ (w i)) := hw.fderiv_right (by norm_num)
      have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (w i)) x) :=
        (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
      let v : S →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
        BoundedContinuousFunction.ofNormedAddCommGroup _ hc J (hbn i hi)
      have hh : ∀ x y : S, ‖v x-v y‖ ≤ J*dist x y^α := hbh i hi
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  have hB (i) (hi : i ≠ k) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (w i)) x := by simp only [B, dif_neg hi]; rfl
  have hBn (i) (hi : i ≠ k) : ‖B i‖ ≤ J := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hJ
    · intro x
      rw [hB i hi]
      exact hbn i hi x
    · intro x y
      rw [hB i hi, hB i hi]
      exact hbh i hi x y
  let Ar := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe A
  let Ac (p : Fin m × Fin m) := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM p.1 p.2) Ar
  have hAc (p) : ‖Ac p‖ ≤ N := (matrix_entry_holder_norm_le hα Ar p.1 p.2).trans
    ((OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα (Subtype.val : S → E) isometry_subtype_coe A).trans hAn)
  let Rr := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe R
  have hRr : ‖Rr‖ ≤ Q := (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα
    (Subtype.val : S → E) isometry_subtype_coe R).trans hRn
  exact hthird S u hu k (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) Ac Rr B (fun _ _ => rfl) hAc hB
    J Q hJ hQ hBn hRr hdiag he
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.NestedCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance nestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance nestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwzero : ∀ x, x k = 0 → η x * u x = 0 := by
    intro x hx
    by_cases hn : η x = 0
    · simp only [hn, zero_mul]
    · simp only [hz x hx hn, mul_zero]
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hx hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hx hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right hwzero F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.DriftCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance driftCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance driftCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
theorem halfspace_nested_cutoff_schauder_with_drift (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α, ‖b‖ ≤ Nb →
      ∀ η : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N Nb ε hN hNb hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR N (ε / 2) hN (by positivity)
  let δ := ε / (2 * D₀ * (2 * Nb + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨K, hK, hinterp⟩ := halfspace_lower_jet_holder_extensions k hα hα1.le hδ
  let D := D₀ * (2 * Nb * K + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDge : D₀ ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hNb hK.le]
  have hscaled : D₀ * (2 * Nb) * δ ≤ ε / 2 := by
    calc
      _ ≤ D₀ * (2 * Nb + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨U, V, _, hV, _, hVnorm⟩ := hinterp (fun z => η z * u z)
    ((hη.mul hu).of_le (by norm_num)) hηc.mul_right H M hH hM hwbound hh
  let F' := F + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b
  have hF' : ‖F'‖ ≤ ‖F‖ + 2 * Nb * (δ * H + K * M) := by
    calc
      _ ≤ ‖F‖ + ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 2 * ‖V‖ * ‖b‖ :=
        add_le_add (le_refl ‖F‖) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα.le V b)
      _ ≤ ‖F‖ + 2 * (δ * H + K * M) * Nb := by gcongr
      _ = _ := by ring
  have hF'eq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    intro x hx hn
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)
    rw [hV x hx, (nested_cutoff_germ (u := u) hηone hn).fderiv_eq (𝕜 := ℝ)]
    exact heq x hx hn
  have hout := hestimate B hsmall hBN η hη hηc hηone hηbound u hu hz
    F' H M hH hM hbound hh hF'eq
  have hbudget : ε / 2 * H + D₀ * (‖F'‖ + M) ≤ ε * H + D * (‖F‖ + M) := by
    calc
      _ ≤ ε / 2 * H + D₀ * (‖F‖ + 2 * Nb * (δ * H + K * M) + M) := by gcongr
      _ = (ε / 2 + D₀ * (2 * Nb) * δ) * H + D₀ * ‖F‖ + D * M := by
        dsimp only [D]
        ring
      _ ≤ ε * H + D * ‖F‖ + D * M := by gcongr; linarith
      _ = _ := by ring
  intro x hx y hy
  exact (hout x hx y hy).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.RadialDriftSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
private theorem boundary_nested_radial_cutoff_data {m : ℕ} :
    let E := EuclideanSpace ℝ (Fin m)
    let χ : E → ℝ := radialCutoff (1/8)
    let η : E → ℝ := radialCutoff (1/2)
    ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 1 ∧
    ContDiff ℝ 3 η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall 0 1 ∧
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) := by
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
  exact ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩
theorem halfspace_radial_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ P > 0, ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
      ‖b‖ ≤ Nb →
      ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 u →
      (∀ x, ‖x‖ ≤ 1 → x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  obtain ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩ := boundary_nested_radial_cutoff_data (m := m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder_with_drift hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨P, hP, ?_⟩
  intro N Nb ε hN hNb hε
  obtain ⟨D, hD, hestimate⟩ := hlocal χ hχ hχc hχR N Nb ε hN hNb hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn u hu hz F H M hH hM hbound hh heq
  have hout := hestimate B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using hsmall)
    hBN b hbn η hη hηc hηone
    (fun x _ => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    u hu (by
      intro x hx hn
      exact hz x (by simpa only [mem_closedBall, dist_zero_right] using hηR (subset_closure hn)) hx)
    F H M hH hM (by
      intro x hx hxk
      exact hbound x (by simpa only [mem_closedBall, dist_zero_right] using hηR hx) hxk)
    hh (by
      intro x hx hn
      exact heq x (by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)) hx)
  intro x hx hxk y hy hyk
  have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
  have hxy := hout x hxk y hyk
  rw [hessian_radialCutoff_mul_eq u (by norm_num) x hxnorm,
    hessian_radialCutoff_mul_eq u (by norm_num) y hynorm] at hxy
  exact hxy
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.BoundaryDriftSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem uniform_boundary_local_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_radial_schauder_with_drift hm k hα hα1
  let ρ' := min 1 (ρ / (Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let Nb' := r^2 * J * Q * Nb
  have hNb' : 0 ≤ Nb' := by dsimp only [Nb']; positivity
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (‖I‖ + 1) Nb' ε' (by positivity) hNb' hε'
  let D := (K + 1) * D₀ * (Q + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, ⟨d.c, d.c_pos, d.normal⟩, d.norm_L, d.norm_inv, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hcoord (x : E) : (x₀ + d.L (r • x)) k = (r*d.c)*x k :=
    scaled_boundary_affine_coordinate k d.L x₀ hx₀ d.normal x
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  let b' := affineDriftHolder hα.le b x₀ T (r^2)
  have hbn' : ‖b'‖ ≤ Nb' :=
    norm_scaled_affine_drift_le hα.le (Real.sqrt_nonneg Λ) hJ hNb
      b hbn x₀ T hTnorm hTinv
  have hb := hestimate d.B d.small_B
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) b' hbn'
    v hv (by
      intro x hxR hx
      exact hz _ (hnear x hxR) (by rw [hcoord, hx, mul_zero]))
    F' H M hH hM (by
      intro x hxR hxk
      exact hbound _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hxk)) hh (by
      intro x hxR hx
      have hbval := affineDriftHolder_derivative hα.le b u (hu.differentiable (by norm_num)) x₀ T (r^2) x
      have hbval' : fderiv ℝ v x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b' x) =
          r^2 * fderiv ℝ u (x₀ + d.L (r • x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + d.L (r • x))) := by
        simpa only [v, b', hT] using hbval
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval, hbval',
        heq _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hx)]
      ring)
  have hsmall : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    simpa only [v, hT] using hb
  have hback := halfspace_hessian_holder_of_affine k u (hu.of_le (by norm_num)) T x₀ hx₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv (mul_pos hr d.c_pos) (by
      intro x
      rw [hT, d.normal]
      change d.c * (r * x k) = (r * d.c) * x k
      ring) hsmall
  intro x hx hxk y hy hyk
  apply (hback x hx hxk y hy hyk).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  exact schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.DriftJet ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem uniform_boundary_local_jet_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_local_schauder_with_drift hm k hα hα1 hell hΛ hN hNb hρ
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let δ' := min δ ((1/4)/(J+1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos (by norm_num) (by positivity))
  refine ⟨r, hr, hrone, hrnear, δ', hδ', ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε hε
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_halfspace_local_lower_jets k hα hα1.le hJ hε
  let D := D₀ + D₁ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D]; linarith
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, hLestimate⟩ :=
    hestimate A hAn x₀ hx₀ hA hlower hupper
  refine ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  have hhess := hLestimate b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv L hr.ne'
  have hT (x : E) : T x = L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le L hr hLi
  have hTnormal (x : E) : T x k = (r*c)*x k := by
    rw [hT, hnormal]
    change c*(r*x k) = (r*c)*x k
    ring
  have hcoord (x : E) : (x₀ + T x) k = (r*c)*x k := by
    simp only [PiLp.add_apply, hx₀, zero_add, hTnormal]
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + T x ∈ ball x₀ ρ := by
    rw [hT]
    exact scaled_boundary_affine_mem_ball L x₀ hr (Real.sqrt_nonneg Λ) hL hrnear x hx
  have houterbound : ∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z hzk
    by_cases hzR : ‖z‖ ≤ 1
    · have hvb := hbound _ (hnear z hzR) (by
        rw [hcoord]
        exact mul_nonneg (mul_nonneg hr.le hc.le) hzk)
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 :=
        radialCutoff_zero (by norm_num) (by linarith [not_le.mp hzR])
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTi (r*c) (mul_pos hr hc) hTnormal x₀ hx₀
    u (hu.of_le (by norm_num)) H M hH hM houterbound (by simpa only [hT] using hh)
  constructor
  · intro x hx hxk
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) :=
      (ball_subset_ball (min_le_right _ _)) hx
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx' hxk
    have hmore : D₁*M ≤ D*(‖F‖+M) :=
      (mul_le_mul_of_nonneg_right hD₁D hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  · intro x hx hxk y hy hyk
    have hx' : x ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hx
    have hy' : y ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hy
    apply (hhess x hx' hxk y hy' hyk).trans
    gcongr
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.LocalSchauder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
local instance thirdLocalFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalSecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance thirdLocalSecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
theorem uniform_boundary_third_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N μ ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ρ/(Real.sqrt Λ+1) ∧ ∃ δ > 0,
      ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ v : EuclideanSpace ℝ (Fin m), ell*‖v‖^2 ≤
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v)) →
      (∀ v : EuclideanSpace ℝ (Fin m),
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball x₀ ρ, 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c*z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 4 u →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, x k = 0 →
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
        ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
        ∀ H M Q, 0 ≤ H → 0 ≤ M → 0 ≤ Q → (∀ i, ‖F i‖ ≤ Q) →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
          |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ M) →
        (∀ i, ∀ x ∈ ball x₀ ρ, 0 < x k →
          OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
        (∀ i, i ≠ k → ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) y‖ ≤
                H*‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*H+D*(Q+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ (ε*H+D*(Q+M))*‖x-y‖^α := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨C, hC, hthird⟩ := exists_local_third_holder (m := m) hα.le hμ hN
  obtain ⟨r, hr, hrone, hrnear, δ₀, hδ₀, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell hΛ hN
      (Nb := 0) le_rfl hρ
  let δ := min δ₀ ρ
  have hδ : 0 < δ := lt_min hδ₀ hρ
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/C) (div_pos hε hC)
  refine ⟨C*(D₀+1), mul_pos hC (by linarith), ?_⟩
  intro A hAn x₀ hx₀ hA hlo hhi hdiag
  obtain ⟨L, hLn, hL, hLi, hlocal⟩ := hlocal A hAn x₀ hx₀ hA hlo hhi
  refine ⟨L, hLn, hL, hLi, ?_⟩
  intro u hu hz F H M Q hH hM hQ hFn hb he hcut
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  have hw (i) : ContDiff ℝ 3 (w i) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _
  have heclosed (i) : ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x :=
    equation_on_nonnegative_coordinate_patch k isOpen_ball
      (continuous_nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous
        ((hw i).of_le (by norm_num))) (OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i)).continuous (he i)
  let J := ε/C*H+D₀*(Q+M)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have htangent (i) (hi : i ≠ k) :
      (∀ x ∈ ball x₀ δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (w i)) x‖ ≤ J) ∧
      ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (w i)) x-fderiv ℝ (fderiv ℝ (w i)) y‖ ≤ J*‖x-y‖^α := by
    obtain ⟨hj, hh⟩ := hlocal 0 (by simp) (w i) (hw i) (hz i hi)
      (F i) H M hH hM (hb i hi) (by
        intro x hx hxk
        change OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x + fderiv ℝ (w i) x 0
        simpa only [map_zero, add_zero] using heclosed i x hx hxk) (hcut i hi)
    have hmore : ε/C*H+D₀*(‖F i‖+M) ≤ J := by
      dsimp only [J]
      gcongr
      exact hFn i
    constructor
    · intro x hx hxk
      exact (hj x ((ball_subset_ball (min_le_left _ _)) hx) hxk).2.2.trans hmore
    · intro x hx hxk y hy hyk
      exact (hh x ((ball_subset_ball (min_le_left _ _)) hx) hxk
        y ((ball_subset_ball (min_le_left _ _)) hy) hyk).trans
        (mul_le_mul_of_nonneg_right hmore (Real.rpow_nonneg (norm_nonneg _) _))
  let S : Set E := ball x₀ δ ∩ {x | 0 ≤ x k}
  have hSc (x : S) : (x : E) ∈ ball x₀ ρ :=
    (ball_subset_ball (min_le_right _ _)) x.property.1
  obtain ⟨T, hT, hTn⟩ := hthird S u (hu.of_le (by norm_num)) k A hAn (F k)
    J Q hJ hQ (hFn k)
    (fun i hi x => (htangent i hi).1 x x.property.1 x.property.2)
    (by
      intro i hi x y
      change _ ≤ J*dist (x : E) (y : E)^α
      rw [dist_eq_norm]
      exact (htangent i hi).2 x x.property.1 x.property.2 y y.property.1 y.property.2)
    (fun x => hdiag x (hSc x) x.property.2)
    (fun x => heclosed k x (hSc x) x.property.2)
  have hbudget : C*(J+Q) ≤ ε*H+(C*(D₀+1))*(Q+M) := by
    have hCe : C*(ε/C) = ε := by field_simp
    dsimp only [J]
    nlinarith [mul_nonneg hC.le hM]
  have hTbound : ‖T‖ ≤ ε*H+(C*(D₀+1))*(Q+M) := hTn.trans hbudget
  constructor
  · intro x hx hxk
    let xs : S := ⟨x, hx, hxk⟩
    rw [← hT xs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T xs).trans hTbound
  · intro x hx hxk y hy hyk
    let xs : S := ⟨x, hx, hxk⟩
    let ys : S := ⟨y, hy, hyk⟩
    rw [← hT xs, ← hT ys]
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T xs ys
    have hd : dist xs ys = ‖x-y‖ := by
      change dist x y = ‖x-y‖
      exact dist_eq_norm x y
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hTbound (Real.rpow_nonneg (norm_nonneg _) α))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.NormSchauder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
local instance thirdNormFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdNormThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_third_directional_cutoff (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α r M : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hrM : r*M < (1/2 : ℝ)/2) :
    ∃ CH > 0, ∀ L : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), ‖L.toContinuousLinearMap‖ ≤ M →
      (∃ c > 0, ∀ z : (EuclideanSpace ℝ (Fin m)), L z k = c*z k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 3 u → ∀ V, 0 ≤ V →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      ∀ i : Fin m, ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) x -
          fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) y‖ ≤
              (CH*(V+‖T‖))*‖x-y‖^α := by
  have himage : MapsTo (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) ({x | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact hinclude ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := OAI.Analysis.PDE.Dirichlet.exists_uniform_halfspace_equiv_chart_hessian_bound
    k (id : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) contDiff_id (by norm_num : (0 : ℝ) < 1/2) hr hM
      hrM himage (hΩK := hΩK) hα hα1
  refine ⟨CH, hCH, ?_⟩
  intro L hL hLplane u hu V hV T hT hDu hD₂u i
  obtain ⟨U, hUn, hU0, hU1, hU2⟩ := OAI.Analysis.PDE.Schauder.exists_directional_C2Holder hΩ hΩK hα hV
    u hu T hT hDu hD₂u (EuclideanSpace.single i 1) (by simp)
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
  have hh := (hcutoff L hL hLplane _ hw U hU0 hU1 hU2).2
  intro x hx y hy
  apply (show _ ≤ CH*‖U‖*‖x-y‖^α by simpa only [id_eq] using hh x hx y hy).trans
  gcongr
theorem boundary_third_norm_schauder (hm : 3 ≤ m) (k : Fin m)
    {Ω K : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α ell Λ N μ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α, ‖A‖ ≤ N →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0).PosDef →
      (∀ v : (EuclideanSpace ℝ (Fin m)), ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v)) →
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball 0 (1/8), 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∀ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 u →
      (∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 →
        OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α, ∀ B V, 0 ≤ B → 0 ≤ V →
      (∀ i, ‖F i‖ ≤ B) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      (∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+V)) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+V))*‖x-y‖^α := by
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_third_schauder hm k hα hα1 hell hΛ hN hμ (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r*Real.sqrt Λ < (1/2 : ℝ)/2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < Real.sqrt Λ+1)).mp hrnear
    nlinarith
  obtain ⟨CH, hCH, hcutoff⟩ := exists_third_directional_cutoff k hΩ hΩK hinclude
    hα.le hα1.le hr (Real.sqrt_nonneg Λ) hrK
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  refine ⟨D₀+ε+1, by positivity, ?_⟩
  intro A hAn hA hlo hhi hdiag u hu hz F B V hB hV hFn hDu hD₂u he T hT
  obtain ⟨L, hLplane, hL, hLi, hestimate⟩ :=
    hlocal A hAn 0 (by simp) hA hlo hhi hdiag
  have hsmallK (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) : x ∈ K :=
    hinclude ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hx), hxk⟩
  have hcut (i : Fin m) : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) x -
        fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) y‖ ≤
            (CH*(V+‖T‖))*‖x-y‖^α := by
    simpa only [zero_add] using
      hcutoff L hL hLplane u (hu.of_le (by norm_num)) V hV T hT hDu hD₂u i
  have hbound (i) (hi : i ≠ k) (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) :
      |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ V := by
    have hh := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
    have hh' : |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ ‖fderiv ℝ u x‖ := by
      simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative, Real.norm_eq_abs,
        PiLp.norm_single, abs_one, mul_one] using hh
    exact hh'.trans (hDu x (hsmallK x hx hxk))
  obtain ⟨hpoint, hholder⟩ := hestimate u hu hz F (CH*(V+‖T‖)) V B
    (by positivity) hV hB hFn hbound he (fun i _ => hcut i)
  have hbudget : ε/(CH+1)*(CH*(V+‖T‖))+D₀*(B+V) ≤ ε*‖T‖+(D₀+ε+1)*(B+V) := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hs : ε/(CH+1)*(CH*(V+‖T‖)) ≤ ε*(V+‖T‖) := by
      calc
        _ = (CH/(CH+1))*(ε*(V+‖T‖)) := by ring
        _ ≤ 1*(ε*(V+‖T‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := one_mul _
    nlinarith
  constructor
  · intro x hx hxk
    exact (hpoint x hx hxk).trans hbudget
  · intro x hx hxk y hy hyk
    exact (hholder x hx hxk y hy hyk).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) α))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.SchauderReturnAnalytic ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance returnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance returnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance returnSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance returnChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem chartCurvature_lipschitz_between_sets
    {w : E → ℝ} {P : E → E} {D S : Set E} {L M : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) (hPx : P x ∈ S) (hPy : P y ∈ S) :
    ‖OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y‖ ≤ (L^2+L)*M*‖x-y‖ := by
  have hPxPy : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have ha0 : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*‖P x-P y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      hw2 hS hPy hPx
  have ha : ‖fderiv ℝ w (P x)-fderiv ℝ w (P y)‖ ≤ M*L*‖x-y‖ :=
    ha0.trans ((mul_le_mul_of_nonneg_left hPxPy hM).trans_eq (by ring))
  have hD2P : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ P)) :=
    (hP.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hb : ‖fderiv ℝ (fderiv ℝ P) x-fderiv ℝ (fderiv ℝ P) y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hD2P.differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.third_fderiv_norm_le_iterated z).trans (hP3 z hz)) hD hy hx
  apply (OAI.Analysis.PDE.Elliptic.chartCurvature_difference (hP.of_le (by norm_num)) w x y).trans
  have h1 := mul_le_mul ha ((OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated x).trans (hP2 x hx))
    (norm_nonneg _) (show 0 ≤ M*L*‖x-y‖ by positivity)
  have h2 := mul_le_mul (hw1 (P y) hPy) hb (norm_nonneg _) hM
  nlinarith
theorem chart_hessian_holder_between_sets
    {w : E → ℝ} {P : E → E} {D S T : Set E} {L M d α : ℝ}
    (hw : ContDiff ℝ 2 w) (hP : ContDiff ℝ 3 P)
    (hD : Convex ℝ D) (hS : Convex ℝ S) (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ D, ∀ y ∈ D, ‖x-y‖ ≤ d*‖x-y‖^α)
    (hw1 : ∀ z ∈ S, ‖fderiv ℝ w z‖ ≤ M)
    (hw2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hwα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ M*‖x-y‖^α)
    (hP1 : ∀ z ∈ D, ‖fderiv ℝ P z‖ ≤ L)
    (hP2 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 2 P z‖ ≤ L)
    (hP3 : ∀ z ∈ D, ‖iteratedFDeriv ℝ 3 P z‖ ≤ L) :
    (∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x‖ ≤ (L^2+L)*M) ∧
    (∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) x-
        fderiv ℝ (fderiv ℝ (fun z ↦ w (P z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*d)*M*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ P x).adjoint
  let A := fderiv ℝ (gradient w)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (P x))
  have hwc : ContDiff ℝ 2 (fun z ↦ w (P z)) := hw.comp (hP.of_le (by norm_num))
  have hAn x (hx : x ∈ S) : ‖A x‖ ≤ M := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hw]
    exact hw2 x hx
  have hAh x (hx : x ∈ S) y (hy : y ∈ S) : ‖A x-A y‖ ≤ M*‖x-y‖^α := by
    dsimp [A]
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hw]
    exact hwα x hx y hy
  have hJn x (hx : x ∈ D) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hP1 x hx
  have hJh x (hx : x ∈ D) y (hy : y ∈ D) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ P x).adjoint-(fderiv ℝ P y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hP.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hP2 z hz)) hD hy hx
  have hPh x (hx : x ∈ D) y (hy : y ∈ D) : ‖P x-P y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hP.differentiable (by norm_num) z) hP1 hD hy hx
  have hBn x (hx : x ∈ T) : ‖B x‖ ≤ L^2*M := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x (hTD hx)])
      (hAn (P x) (hPS hx)) (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ T) y (hy : y ∈ T) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*d)*M*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*d*‖x-y‖^α :=
      (hJh x (hTD hx) y (hTD hy)).trans
        ((mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy)) hL).trans_eq (by ring))
    have hAxy : ‖A (P x)-A (P y)‖ ≤ M*L^α*‖x-y‖^α := by
      calc
        _ ≤ M*‖P x-P y‖^α := hAh (P x) (hPS hx) (P y) (hPS hy)
        _ ≤ M*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hPh x (hTD hx) y (hTD hy)) hα) hM
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (P x)-A (P y)‖ + ‖J x-J y‖*‖A (P y)‖*‖J x‖ +
          ‖J y‖*‖A (P y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(M*L^α*‖x-y‖^α) + (L*d*‖x-y‖^α)*M*L + L*M*(L*d*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x (hTD hx) | exact hJn y (hTD hy) |
          exact hAn (P y) (hPS hy)
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun z ↦ w (P z))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hw.contDiffAt (hP.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hwc,he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hP.of_le (by norm_num)).contDiffAt hM
      (hw1 (P x) (hPS hx)) (hP2 x (hTD hx))
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hwc,he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature w P x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature w P y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature w P x-OAI.Analysis.PDE.Elliptic.chartCurvature w P y) := by abel
    rw [hid]
    have hc := chartCurvature_lipschitz_between_sets hw hP hD hS hL hM hw1 hw2
      hP1 hP2 hP3 (hTD hx) (hTD hy) (hPS hx) (hPS hy)
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x (hTD hx) y (hTD hy))
      (show 0 ≤ (L^2+L)*M by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.SchauderReturnBounds ===
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance returnBoundsFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance returnBoundsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public structure SchauderJetBoundsOn (u : E → ℝ) (S : Set E) (α M : ℝ) : Prop where
  value : ∀ x ∈ S, |u x| ≤ M
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M
  second_holder : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ M*‖x-y‖^α
omit [FiniteDimensional ℝ E] in
theorem SchauderJetBoundsOn.congr_germ
    {f g : E → ℝ} {S : Set E} {α M : ℝ} (hf : SchauderJetBoundsOn f S α M)
    (hfg : ∀ x ∈ S, f =ᶠ[𝓝 x] g) : SchauderJetBoundsOn g S α M := by
  constructor
  · intro x hx
    rw [← (hfg x hx).eq_of_nhds]
    exact hf.value x hx
  · intro x hx
    rw [← (hfg x hx).fderiv_eq (𝕜 := ℝ)]
    exact hf.first x hx
  · intro x hx
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second x hx
  · intro x hx y hy
    rw [← ((hfg x hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),
      ← ((hfg y hy).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact hf.second_holder x hx y hy
theorem exists_schauder_composition_bound
    (P : E → E) (hP : ContDiff ℝ 3 P) {D S T : Set E}
    (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → ℝ, ContDiff ℝ 2 w → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn w S α M →
      SchauderJetBoundsOn (fun z ↦ w (P z)) T α (C*M) := by
  have hDP : ContDiff ℝ 2 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hDc.exists_bound_of_continuousOn hDP.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hDc.exists_bound_of_continuousOn
    (hP.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP1 x (hx : x ∈ D) : ‖fderiv ℝ P x‖ ≤ L := (hL₁ x hx).trans (by
    dsimp [L]; linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hP2 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 2 P x‖ ≤ L := (hL₂ x hx).trans (by
    dsimp [L]; linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hP3 x (hx : x ∈ D) : ‖iteratedFDeriv ℝ 3 P x‖ ≤ L := (hL₃ x hx).trans (by
    dsimp [L]; linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hDc.exists_bound_of_continuousOn continuous_id.continuousOn
  let d := 1+2*max R 0
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hscale x (hx : x ∈ D) y (hy : y ∈ D) : ‖x-y‖ ≤ d*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  let A := L^2+L
  let B := L^2*L^α+(3*L^2+L)*d
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := 1+L+A+B
  have hC : 0 < C := by dsimp [C]; positivity
  have hc0 : 1 ≤ C := by dsimp [C]; linarith
  have hc1 : L ≤ C := by dsimp [C]; linarith
  have hc2 : A ≤ C := by dsimp [C]; linarith
  have hcH : B ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro w hw M hM hb
  obtain ⟨hwn,hwh⟩ := chart_hessian_holder_between_sets hw hP hDv hSv hTD hPS
    hL hM hd hα hscale hb.first hb.second hb.second_holder hP1 hP2 hP3
  constructor
  · intro x hx
    apply (hb.value (P x) (hPS hx)).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc0 hM
  · intro x hx
    exact (chart_first_derivative_bound hw hP hM (hb.first (P x) (hPS hx))
      (hP1 x (hTD hx))).trans (mul_le_mul_of_nonneg_right hc1 hM)
  · intro x hx
    exact (hwn x hx).trans (mul_le_mul_of_nonneg_right hc2 hM)
  · intro x hx y hy
    exact (hwh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcH hM) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DirichletChartEllipticity ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.ChartData ===
section
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
theorem coordinate_half_patch_diameter (k : Fin m) :
    ∀ x ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2),
      ∀ y ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : (EuclideanSpace ℝ (Fin m))) (1/2), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
  have hy' : ‖y‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.1
  exact (norm_sub_le x y).trans (by linarith)
theorem chart_matrix_ellipticity (J D A : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (hinv : J.comp D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
    (hA : A.toLinearMap.IsSymmetric) {C ell Λ : ℝ}
    (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : (EuclideanSpace ℝ (Fin m)), ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (A v) ≤ Λ * ‖v‖^2) :
    (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell / C^2) * ‖v‖^2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v) ≤
          (Λ * C^2) * ‖v‖^2) := by
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric J A hA
  have hb := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_uniform_bounds J D A hinv hC hJ hD hell.le hΛ hlo hhi
  have hp : (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ hs
    intro v hv
    rw [real_inner_comm]
    exact (mul_pos (div_pos hell (sq_pos_of_pos hC))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hb v).1
  refine ⟨hp, ?_, ?_⟩
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).1
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).2
theorem SchauderJetBoundsOn.mono_bound {u : (EuclideanSpace ℝ (Fin m)) → ℝ} {S : Set (EuclideanSpace ℝ (Fin m))} {α M N : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hMN : M ≤ N) :
    SchauderJetBoundsOn u S α N := by
  refine ⟨fun x hx => (h.value x hx).trans hMN,
    fun x hx => (h.first x hx).trans hMN,
    fun x hx => (h.second x hx).trans hMN, ?_⟩
  intro x hx y hy
  exact (h.second_holder x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (Real.rpow_nonneg (norm_nonneg _) _))
theorem SchauderJetBoundsOn.mono_set {u : (EuclideanSpace ℝ (Fin m)) → ℝ} {S T : Set (EuclideanSpace ℝ (Fin m))} {α M : ℝ}
    (h : SchauderJetBoundsOn u S α M) (hTS : T ⊆ S) :
    SchauderJetBoundsOn u T α M :=
  ⟨fun x hx => h.value x (hTS hx), fun x hx => h.first x (hTS hx),
    fun x hx => h.second x (hTS hx),
    fun x hx y hy => h.second_holder x (hTS hx) y (hTS hy)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CalculusBoundaryIsometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem isometryConjugate_adjoint (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    (isometryConjugate e A).adjoint = isometryConjugate e A.adjoint := by
  ext v
  apply ext_inner_right ℝ
  intro w
  calc
    inner ℝ ((isometryConjugate e A).adjoint v) w = inner ℝ v (isometryConjugate e A w) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℝ (e v) (A (e w)) := by
      rw [← e.inner_map_map]
      simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℝ (A.adjoint (e v)) (e w) := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℝ (isometryConjugate e A.adjoint v) w := (inner_isometryConjugate e A.adjoint v w).symm
theorem isometryConjugate_pullback (e : E ≃ₗᵢ[ℝ] F) (J A : F →L[ℝ] F) :
    isometryConjugate e (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) =
      OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (isometryConjugate e J) (isometryConjugate e A) := by
  unfold OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator
  rw [isometryConjugate_adjoint]
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fderiv_isometry_conjugate_map (e : E ≃ₗᵢ[ℝ] F) (P : F → F)
    (hP : Differentiable ℝ P) (x : E) :
    fderiv ℝ (fun z => e.symm (P (e z))) x = isometryConjugate e (fderiv ℝ P (e x)) := by
  exact (e.symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    ((hP (e x)).hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt)).fderiv
theorem isometryConjugate_chart_coefficient (e : E ≃ₗᵢ[ℝ] F) (G P : F → F)
    (hP : Differentiable ℝ P) (A : F → F →L[ℝ] F) (x : E) :
    isometryConjugate e (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))) =
      OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator
        (fderiv ℝ (fun z => e.symm (P (e z))) (e.symm (G (e x))))
        (isometryConjugate e (A (G (e x)))) := by
  rw [fderiv_isometry_conjugate_map e P hP, e.apply_symm_apply, isometryConjugate_pullback]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ChartFields ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance sourceChartEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceChartEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceChartSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceChartSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_holder_on_of_bounds {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)
theorem exists_chart_holder_fields_on
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => pullbackEllipticOperator (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => inverseChartDrift A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.GlobalMatrix ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
theorem exists_global_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧ ∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e
            (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x))))) := by
  obtain ⟨C,hC,hfield⟩ := exists_chart_holder_fields_on G P hG hP hS hconv hGK hdiam hα hα1
  refine ⟨C,hC,?_⟩
  intro A a ha
  obtain ⟨b,_,hbn,_,hb,_⟩ := hfield A a ha
  let T := e ⁻¹' S
  let ι : T → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : T → Matrix (Fin m) (Fin m) ℝ := fun x =>
    OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (ι x)))
  have hf : Continuous f := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM.continuous.comp
    exact continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value b).continuous.comp hι).clm_comp continuous_const)
  have hn (x : T) : ‖f x‖ ≤ ‖b‖ := by
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le b _
  have hh (x y : T) : ‖f x-f y‖ ≤ ‖b‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _-OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _‖ ≤ _
    rw [← map_sub]
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι, Subtype.dist_eq, e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le b (ι x) (ι y)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨e.symm x,by simpa only [T,mem_preimage,e.apply_symm_apply] using hx⟩
  have hTc : IsComplete T := (hS.isClosed.preimage e.continuous).isComplete
  have hTconv : Convex ℝ T := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  obtain ⟨B,hB,hBn⟩ := exists_convex_holder_extension_of_bounds hTne hTc hTconv hα
    (norm_nonneg b) f hf hn hh
  refine ⟨B,hBn.trans hbn,?_⟩
  intro x hx
  exact (hB ⟨x,hx⟩).trans (congrArg (fun D => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D))
    (hb (ι ⟨x,hx⟩)))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.GlobalElliptic ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
theorem chart_conjugate_ellipticity (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {M ell Λ : ℝ}
    (hM : 0 < M) (hJ : ‖J‖ ≤ M) (hD : ‖D‖ ≤ M) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ Λ*‖v‖^2) :
    let B := OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator J A))
    B.PosDef ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v)) ∧
      (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) ≤ (Λ*M^2)*‖v‖^2) ∧
      (∀ k : Fin m, ell/M^2 ≤ B k k) := by
  dsimp only
  rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
  have hi : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J).comp (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_comp,hinv]
    ext v
    simp only [OAI.Analysis.PDE.Dirichlet.isometryConjugate_apply,ContinuousLinearMap.id_apply,e.symm_apply_apply]
  have hl (v : (EuclideanSpace ℝ (Fin m))) : ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hlo (e v)
  have hh (v : (EuclideanSpace ℝ (Fin m))) : inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) ≤ Λ*‖v‖^2 := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hhi (e v)
  obtain ⟨hp,hlo',hhi'⟩ := OAI.Analysis.PDE.Dirichlet.chart_matrix_ellipticity (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) hi (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
    hM (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hJ)
    (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hD) hell hΛ hl hh
  refine ⟨hp,hlo',hhi',?_⟩
  intro k
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
  have h := hlo' (EuclideanSpace.single k 1)
  rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs] at h
  change ell/M^2 ≤ inner ℝ
    (pullbackEllipticOperator (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
      (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)
  rw [real_inner_comm]
  simpa only [PiLp.norm_single,norm_one,one_pow,mul_one] using h
theorem exists_global_elliptic_chart_matrix
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {α ell Λ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ C M, 0 < C ∧ 0 < M ∧ ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧
        (∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))))) ∧
        ∀ x, e x ∈ S → (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v)) ∧
          (∀ v : (EuclideanSpace ℝ (Fin m)), inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v) ≤ (Λ*M^2)*‖v‖^2) ∧
          (∀ k : Fin m, ell/M^2 ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value B x k k) := by
  obtain ⟨C,hC,hfield⟩ := exists_global_chart_matrix e G P hG hP hne hS hconv hGK hdiam hα hα1
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn
    (((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn)
  let M := max 1 (max M₀ M₁)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hJ x (hx : x ∈ S) : ‖fderiv ℝ P (G x)‖ ≤ M :=
    (hM₁ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,M,hC,hM,?_⟩
  intro A a ha hs hl hh
  obtain ⟨B,hBn,hB⟩ := hfield A a ha
  refine ⟨B,hBn,hB,?_⟩
  intro x hx
  rw [hB x hx]
  have hi : (fderiv ℝ P (G (e x))).comp (fderiv ℝ G (e x)) = ContinuousLinearMap.id ℝ E :=
    clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
      (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _) (hinv (e x) hx))
  exact chart_conjugate_ellipticity e _ _ _ hi (hs _ (hGK hx)) hM (hJ _ hx) (hD _ hx)
    hell hΛ (hl _ (hGK hx)) (hh _ (hGK hx))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Source ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance sourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance sourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance sourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance sourceFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_chart_commutator_holder_interior (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ = a (G x))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv hG hGK hGΩ
    hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderFieldCommutator hα D H A J T₂, ?_, ?_⟩
  · intro x hx
    rw [value_holderFieldCommutator]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hA x hx, hJ, hT₂, fieldCommutator, hj.1, hj.2]
  · apply (holderFieldCommutator_norm_le hα D H A J T₂).trans
    gcongr
theorem exists_chart_commutator_holder (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a (G x))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) :=
  exists_chart_commutator_holder_interior U hΩ hS hconv hG hGK hGΩ hL hDG
    hα hα1 hdiam A J T₂ a T (fun x hx => hA ⟨x, subset_closure hx⟩) hJ hT₂
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.DriftSource ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance chartDriftSourceFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartDriftSourceEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance chartDriftSourceEndSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
public def holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J V)) (holderEvaluate J e) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K V) e)
omit [FiniteDimensional ℝ E] in
theorem value_holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderChartDirectionalDrift hα D H J K V e) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x e) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) e) := rfl
omit [FiniteDimensional ℝ E] in
theorem holderChartDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {e : E} (he : ‖e‖ ≤ 1) :
    ‖holderChartDirectionalDrift hα D H J K V e‖ ≤
      8 * ‖H‖ * ‖J‖^2 * ‖V‖ + 4 * ‖D‖ * ‖K‖ * ‖V‖ := by
  unfold holderChartDirectionalDrift
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * (2 * ‖H‖ * (2 * ‖J‖ * ‖V‖)) * ‖J‖ := by
        gcongr
        · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
            (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα J V) (by positivity))
        · exact holderEvaluate_norm_le J he
      _ = _ := by ring
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖V‖) := by
        gcongr
        exact (holderEvaluate_norm_le _ he).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα K V)
      _ = _ := by ring
omit [FiniteDimensional ℝ E] in
theorem chart_directional_drift_formula {u : E → ℝ} {G : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x) (e v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => u (G y)) z e) x v =
      fderiv ℝ (fderiv ℝ u) (G x) (fderiv ℝ G x v) (fderiv ℝ G x e) +
      fderiv ℝ u (G x) (fderiv ℝ (fderiv ℝ G) x v e) := by
  have hh : ContDiffAt ℝ 2 (fun y => u (G y)) x := hu.comp x hG
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  rw [hd.fderiv]
  simpa using
    second_fderiv_comp hu hG v e
omit [FiniteDimensional ℝ E] in
theorem exists_chart_directional_drift_holder_interior {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv (hG.of_le (by norm_num))
    hGK hGΩ hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderChartDirectionalDrift hα D H J K V e, ?_, ?_⟩
  · intro x hx
    have hu := (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ U).contDiffAt (hΩ.mem_nhds (hGΩ hx))
    rw [value_holderChartDirectionalDrift, chart_directional_drift_formula hu hG.contDiffAt]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hJ, hK, hV x hx, hj.1, hj.2]
  · apply (holderChartDirectionalDrift_norm_le hα D H J K V he).trans
    gcongr
omit [FiniteDimensional ℝ E] in
theorem exists_chart_directional_drift_holder {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ :=
  exists_chart_directional_drift_holder_interior U hΩ hS hconv hG hGK hGΩ hL hDG
    hα hα1 hdiam J K V v hJ hK (fun x hx => hV ⟨x, subset_closure hx⟩) he
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.VectorFieldLocal ===
section
noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
theorem fieldDerivative_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {T R : E → E} {x : E}
    (hu : u =ᶠ[𝓝 x] v) (hT : T =ᶠ[𝓝 x] R) :
    fieldDerivative u T =ᶠ[𝓝 x] fieldDerivative v R := by
  filter_upwards [hu.fderiv (𝕜 := ℝ), hT] with y hy hz
  simp only [fieldDerivative, hy, hz]
theorem log_equation_fieldDerivative_eq_at {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hu : ContDiffAt ℝ 3 u x) (hT : ContDiffAt ℝ 2 T x)
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x := by
  obtain ⟨v, hv, hvu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨R, hR, hRT⟩ := exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy => by simpa using (mem_singleton_iff.mp hy) ▸ hT)
  have hRT := hRT x (mem_singleton x)
  have hHv := OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hvu
  have hveq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hvu.eventuallyEq_nhds, heq] with y hy hz
    rwa [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy]
  have h := log_equation_fieldDerivative_eq hv hR hf hveq
  rw [ellipticTrace_congr_germ _ (fieldDerivative_congr_germ hvu hRT)] at h
  have hD := hvu.fderiv_eq (𝕜 := ℝ)
  have hDD := (hvu.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hDT := hRT.fderiv_eq (𝕜 := ℝ)
  have hDDT := (hRT.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simpa only [ellipticTrace, fieldCommutator, hHv, hD, hDD, hDT, hDDT, hRT.eq_of_nhds] using h
theorem chart_field_comp_germ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G P : E → E} {u : E → ℝ} {y : E} (e : E)
    (hG : Differentiable ℝ G) (hu : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    (fun z => fieldDerivative u (chartTangentField G P e) (G z)) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (fun q => u (G q)) z e) := by
  filter_upwards [hu, hinv] with z hz hi
  have hd : fderiv ℝ (fun q => u (G q)) z =
      (fderiv ℝ u (G z)).comp (fderiv ℝ G z) :=
    (hz.hasFDerivAt.comp z (hG z).hasFDerivAt).fderiv
  simp only [hd, fieldDerivative, chartTangentField, hi, id_eq, ContinuousLinearMap.comp_apply]
theorem log_equation_chart_tangent {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (e y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u (G y)) (hf : DifferentiableAt ℝ f (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id)
    (heq : (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G y)] f) :
    let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
    let w := fun z => fderiv ℝ (fun q => u (G q)) z e
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) w y =
      fderiv ℝ f (G y) (fderiv ℝ G y e) / f (G y) +
      fieldCommutator A u (chartTangentField G P e) (G y) +
      fderiv ℝ w y (inverseChartDrift A G P y) := by
  dsimp only
  let T := chartTangentField G P e
  let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
  have hT : ContDiff ℝ 2 T := contDiff_chartTangentField hG hP e
  have hW : ContDiffAt ℝ 2 (fieldDerivative u T) (G y) :=
    (hu.fderiv_right (by norm_num)).clm_apply hT.contDiffAt
  have hUn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z) := by
    have hn : ∀ᶠ z in 𝓝 (G y), ContDiffAt ℝ 3 u z := hu.eventually (by norm_num)
    filter_upwards [hG.continuous.continuousAt.tendsto.eventually hn] with z hz
    exact hz.differentiableAt (by norm_num)
  have hw := chart_field_comp_germ e (hG.differentiable (by norm_num)) hUn hinv
  have hchange := ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable (by norm_num) (G y)) (hG.of_le (by norm_num)).contDiffAt hW hinv
  rw [ellipticTrace_congr_germ _ hw, hw.fderiv_eq (𝕜 := ℝ)] at hchange
  rw [log_equation_fieldDerivative_eq_at hu hT.contDiffAt hf heq] at hchange
  have hTy : T (G y) = fderiv ℝ G y e := by
    simp only [T, chartTangentField, hinv.eq_of_nhds, id_eq]
  simpa only [hTy, T, A] using hchange
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TangentSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
theorem exists_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (C D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S)
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α) (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ = OAI.Analysis.PDE.Dirichlet.logRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G x)))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hu : ∀ x ∈ S, ContDiffAt ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
        (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) (G z))))
        (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁, hR₁, hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z))
      (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂, hR₂, hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) z)) G P) hB hD hV he
  refine ⟨Q + R₁ + R₂, ?_, ?_⟩
  · intro x hx
    have hh := log_equation_chart_tangent hG hP e x (hu x hx) (hf x hx) (hinv x hx) (heq x hx)
    dsimp only at hh
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + OAI.Analysis.Normed.Function.Holder.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hR₁ x hx, hR₂ x hx]
    exact hh
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TraceHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
local instance boundaryTraceHolderFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryTraceHolderEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance boundaryTraceHolderEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
public def holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H
    (holderEvaluate A (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)
theorem value_holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα A H) x =
      ∑ i, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x (stdOrthonormalBasis ℝ E i))
        (stdOrthonormalBasis ℝ E i) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderEllipticTrace hα A H) x = _
  simp [holderEllipticTrace, map_sum]
theorem holderEllipticTrace_norm_le (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    ‖holderEllipticTrace hα A H‖ ≤ (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  unfold holderEllipticTrace
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 2 * ‖H‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      exact (holderEvaluate_norm_le _ hi).trans ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hi) (by positivity)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem ellipticTrace_sub_at (A : E → E →L[ℝ] E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticTrace A (fun y => u y-v y) x = ellipticTrace A u x-ellipticTrace A v x := by
  obtain ⟨u', hu', heu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨v', hv', hev⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hv
  have hsub : (fun y => u' y-v' y) =ᶠ[nhds x] (fun y => u y-v y) := heu.sub hev
  have hs := ellipticTrace_sub A hu' hv' x
  rw [ellipticTrace_congr_germ A hsub, ellipticTrace_congr_germ A heu,
    ellipticTrace_congr_germ A hev] at hs
  exact hs
theorem exists_subtracted_holder_source {S : Set E} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (a : E → E →L[ℝ] E) (u v : E → ℝ)
    (hA : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x)
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ v) x)
    (hu : ∀ x : S, ContDiffAt ℝ 2 u x) (hv : ∀ x : S, ContDiffAt ℝ 2 v x)
    (heq : ∀ x : S, ellipticTrace a u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace a (fun y => u y-v y) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x) ∧
      ‖Q‖ ≤ ‖R‖ + (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  refine ⟨R-holderEllipticTrace hα A H, ?_, ?_⟩
  · intro x
    rw [ellipticTrace_sub_at a (hu x) (hv x), heq x, ellipticTrace_eq_hessian_sum a (hv x)]
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value R x - _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x - OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα A H) x
    rw [value_holderEllipticTrace]
    simp only [hA, hH]
  · exact (norm_sub_le _ _).trans (add_le_add le_rfl (holderEllipticTrace_norm_le hα A H))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ActualSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
theorem chart_remainder_source {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {α : ℝ} (hα : 0 ≤ α) (A : E → E →L[ℝ] E)
    (G : E → E) (f g : E → ℝ) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hG : ContDiff ℝ 3 G) (v : E)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (ha : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x)
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v)) x)
    (x : S) (heq : ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (R-holderEllipticTrace hα a H) x := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v =
      fun y => OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v y-OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v y := by
    funext y
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (fderiv_sub ((hf.comp hG).differentiable (by norm_num) y)
        ((hg.comp hG).differentiable (by norm_num) y))
  have hdf : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hf.comp hG) (by norm_num) v
  have hdg : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hg.comp hG) (by norm_num) v
  rw [he, ellipticTrace_sub_at _ hdf.contDiffAt hdg.contDiffAt, heq]
  change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x-OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα a H) x
  rw [ellipticTrace_eq_hessian_sum _ hdg.contDiffAt,value_holderEllipticTrace]
  simp only [ha,hH]
theorem actual_value_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (u : E → ℝ)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) {x : E} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) =ᶠ[𝓝 x] u := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hy), hU]
theorem exists_actual_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (C D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S)
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α) (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ =
      OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G x)))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁,hR₁,hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z))
    (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂,hR₂,hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P) hB hD hV he
  refine ⟨Q+R₁+R₂, ?_, ?_⟩
  · intro x hx
    have hw := actual_value_germ U hΩ u hU (hGΩ hx)
    have hc : (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) =ᶠ[𝓝 x] u ∘ G :=
      hG.continuous.continuousAt.tendsto.eventually hw
    have hd : (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e)
        =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e := by
      filter_upwards [hc.fderiv (𝕜 := ℝ)] with z hz
      exact congrArg (fun T => T e) hz
    have hr₁ := hR₁ x hx
    simp only [fieldCommutator, hw.fderiv_eq (𝕜 := ℝ), (hw.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hr₁
    have hr₂ := hR₂ x hx
    rw [hd.fderiv_eq (𝕜 := ℝ)] at hr₂
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + OAI.Analysis.Normed.Function.Holder.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hr₁, hr₂]
    exact log_equation_chart_tangent hG hP e x hu.contDiffAt (hf x hx) (hinv x hx) (heq x hx)
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.UniformSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
variable {n : ℕ}
local instance uniformSourceFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformSourceEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance uniformSourceEndSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
private theorem source_budget_le (d p l j t b d₂ h c R N Z : ℝ)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (_ : 0 ≤ b) (hd₂ : 0 ≤ d₂) (hh : 0 ≤ h) (_ : 0 ≤ c)
    (hR : 0 ≤ R) (_ : 0 ≤ N) (_ : 0 ≤ Z)
    {u a v bb q : ℝ} (_ : 0 ≤ u) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (_ : 0 ≤ bb) (huR : u ≤ R) (haN : a ≤ p*N) (hvN : v ≤ c*N)
    (hbbN : bb ≤ c*N) (hq : q ≤ 2*(p*Z)*b) :
    q+d*(8*(p*u)*a*j+4*(l*u)*a*t)+
      (8*(p*u)*b^2*v+4*(l*u)*d₂*v)+d*(2*h*bb) ≤
    2*(p*Z)*b+d*(8*(p*R)*(p*N)*j+4*(l*R)*(p*N)*t)+
      (8*(p*R)*b^2*(c*N)+4*(l*R)*d₂*(c*N))+d*(2*h*(c*N)) := by
  gcongr
theorem exists_uniform_log_chart_source
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hv : ‖v‖ ≤ 1)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α, ‖Q‖ ≤ C ∧
        ∀ x, ∀ hx : x ∈ S, ellipticTrace
          (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => u y-B₀ y) ∘ G) v) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x,subset_closure hx⟩ := by
  have hDG₃ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD₂G : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := hDG₃.fderiv_right (by norm_num)
  have hT : ContDiff ℝ 3 (chartTangentField G P v) :=
    (hDG₃.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
  have hDT : ContDiff ℝ 2 (fderiv ℝ (chartTangentField G P v)) := hT.fderiv_right (by norm_num)
  have hD₂T : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (chartTangentField G P v))) := hDT.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    ((hDT.of_le (by norm_num)).comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨T,hTval⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂T.comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨D,hD⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hDG₃.of_le (by norm_num)) hα hα1
  obtain ⟨D₂,hD₂⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂G.of_le (by norm_num)) hα hα1
  have hback : ContDiff ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hB₀.comp hG) (by norm_num) v
  have hHback : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v))) :=
    (hback.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H,hH⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _ hHback hα hα1
  obtain ⟨C₀,hC₀,hfields⟩ := exists_chart_holder_fields_on G P (hG.of_le (by norm_num))
    (hP.of_le (by norm_num)) hcompact hconv.closure hGK hdiam hα hα1
  let L := max 1 ‖D‖
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG x (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L := by
    rw [← hD ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _).trans (le_max_right _ _)
  let g : closure S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := by fun_prop
  have hLip (x y : closure S) : dist (g x) (g y) ≤ L*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using
      hconv.closure.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hG.differentiable (by norm_num) z) hDG y.property x.property
  let p := max 1 (L^α)
  let C := 2*(p*Z)*‖D‖ + (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) : ℝ)*
      (8*(p*R)*(p*N)*‖J‖+4*(max 1 L*R)*(p*N)*‖T‖) +
      (8*(p*R)*‖D‖^2*(C₀*N)+4*(max 1 L*R)*‖D₂‖*(C₀*N)) +
      (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) : ℝ)*(2*‖H‖*(C₀*N)) + 1
  have hp : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  obtain ⟨a,ha,han⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα A g hg hL hLip
  obtain ⟨w,hw,hwn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα W g hg hL hLip
  obtain ⟨b,V,hbn,hVn,hb,hV⟩ := hfields
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) A hA
  let q := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα w (holderEvaluate D v)
  have hq x (hx : x ∈ S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q ⟨x,subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x v) / f (G x) := by
    simp only [q, OAI.Analysis.Normed.Function.Holder.HolderMap.value_action, value_holderEvaluate, hw, hD, hW,
      smul_apply, smul_eq_mul]
    dsimp only [g]
    ring
  have hqn : ‖q‖ ≤ 2*(p*Z)*‖D‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    have hw' : ‖w‖ ≤ p*Z := hwn.trans (mul_le_mul_of_nonneg_left hWn hp)
    have hd' := holderEvaluate_norm_le D hv
    gcongr
  obtain ⟨q₀,hq₀,hq₀n⟩ := exists_actual_log_chart_tangent_source U hΩ hS hconv
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam v hv
    a J D T D₂ V q u f hu hU
    (fun x hx => (ha _).trans (hA _)) hJ hTval hD hD₂
    (fun x hx => hV _) hq hf hinv heq
  refine ⟨q₀-holderEllipticTrace hα b H, ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    apply (add_le_add hq₀n (holderEllipticTrace_norm_le hα b H)).trans
    have ha' : ‖a‖ ≤ p*N := han.trans (mul_le_mul_of_nonneg_left hAn hp)
    have hb' : ‖b‖ ≤ C₀*N := hbn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    have hv' : ‖V‖ ≤ C₀*N := hVn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    exact (source_budget_le (Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) p (max 1 L) ‖J‖ ‖T‖ ‖D‖ ‖D₂‖ ‖H‖ C₀ R N Z
      (Nat.cast_nonneg _) hp (le_trans zero_le_one (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hC₀.le hR hN hZ (norm_nonneg U) (norm_nonneg a) (norm_nonneg V) (norm_nonneg b)
      hUn ha' hv' hb' hqn).trans (le_add_of_nonneg_right (by norm_num))
  · intro x hx
    exact chart_remainder_source hα _ G u B₀ hu (hB₀.of_le (by norm_num))
      (hG.of_le (by norm_num)) v b H q₀ hb hH ⟨x,subset_closure hx⟩ (hq₀ x hx)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.CoordinateSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {n m : ℕ}
local instance coordinateSourceFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coordinateSourceEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance coordinateSourceEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
theorem exists_uniform_coordinate_log_chart_sources
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ℝ α,
        (∀ i, ‖Q i‖ ≤ C) ∧
        ∀ i x, ∀ hx : e x ∈ S, ellipticTrace
          (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e z)))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G (e z))))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative (((fun y => u y-B₀ y) ∘ G) ∘ e)
            (EuclideanSpace.single i 1)) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value (Q i) ⟨x,subset_closure hx⟩ := by
  have hall (i : Fin m) := exists_uniform_log_chart_source hΩK hΩ hS hconv hcompact hdiam
    G P hG hP hGK hGΩ hinv B₀ hB₀ (e (EuclideanSpace.single i 1))
    (by rw [e.norm_map, PiLp.norm_single]; norm_num) hα hα1 hR hN hZ
  choose c hc hs using hall
  let C := (∑ i, c i)+1
  have hci (i : Fin m) : c i ≤ C := by
    have hsum : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    exact hsum.trans (le_add_of_nonneg_right (by norm_num))
  have hcs : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => (hc i).le)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  have hq (i : Fin m) := hs i u f U hu hUn hU A W hAn hWn hA hW hf heq
  choose q hqn hqeq using hq
  let g : (e ⁻¹' closure S) → closure S := fun x => ⟨e x,x.property⟩
  have hg : Continuous g := by fun_prop
  have hgLip (x y : e ⁻¹' closure S) : dist (g x) (g y) ≤ (1:ℝ)*dist x y := by
    simpa only [g, Subtype.dist_eq, one_mul] using (e.isometry.dist_eq x y).le
  have hp (i : Fin m) := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα (q i) g hg (by norm_num : (0:ℝ) ≤ 1) hgLip
  choose Q hQ hQn using hp
  refine ⟨Q, ?_, ?_⟩
  · intro i
    exact (hQn i).trans (by simpa only [Real.one_rpow, max_self, one_mul] using (hqn i).trans (hci i))
  · intro i x hx
    have hψ : ContDiff ℝ 3 ((fun y => u y-B₀ y) ∘ G) :=
      (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
    rw [OAI.Analysis.PDE.Schauder.directional_isometry_comp e _ (hψ.differentiable (by norm_num)),
      OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))) _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (by norm_num) _) x,
      hqeq i (e x) hx, hQ]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.Solution ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {n m : ℕ}
local instance boundarySolutionFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundarySolutionEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance boundarySolutionEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
public structure BoundaryLogSolution (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ)
    (α R N Z ell Λ : ℝ) where
  u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
  A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α
  W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α
  smooth : ContDiff ℝ 4 u
  norm_U : ‖U‖ ≤ R
  norm_A : ‖A‖ ≤ N
  norm_W : ‖W‖ ≤ Z
  value_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x
  first_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x
  second_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x
  value_A : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)
  value_W : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x
  source_differentiable : ∀ x ∈ S, DifferentiableAt ℝ f (G x)
  equation : ∀ x ∈ S,
    (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f
  lower : ∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v)
  upper : ∀ x ∈ K, ∀ v, inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v) ≤ Λ*‖v‖^2
  trace : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2), x k = 0 → u (G (e x)) = B₀ (G (e x))
namespace BoundaryLogSolution
variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}
public def flatFunction (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  ((fun y => p.u y-B₀ y) ∘ G) ∘ e
theorem flatFunction_contDiff (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ)
    (hG : ContDiff ℝ 4 G) (hB₀ : ContDiff ℝ 4 B₀) :
    ContDiff ℝ 4 p.flatFunction :=
  ((p.smooth.sub hB₀).comp hG).comp e.contDiff
end BoundaryLogSolution
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdData ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {m n : ℕ}
public structure FlatThirdEquation (k : Fin m) (K : Set (EuclideanSpace ℝ (Fin m))) (α ell Λ N B V : ℝ) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) where
  coefficient : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  source : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  norm_coefficient : ‖coefficient‖ ≤ N
  norm_source : ∀ i, ‖source i‖ ≤ B
  positive : (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0).PosDef
  lower : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v)
  upper : ∀ v, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v) ≤ Λ*‖v‖^2
  diagonal : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ell ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient x k k
  trace : ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0
  first : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V
  equation : ∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
    OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (source i) x
theorem isometry_chart_nondivergence_eq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] Y)
    (J A : (EuclideanSpace ℝ (Fin m)) → Y →L[ℝ] Y) (b : (EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin m) ℝ)
    (u : (EuclideanSpace ℝ (Fin m)) → ℝ) (hu : ContDiff ℝ 2 u) (x : (EuclideanSpace ℝ (Fin m)))
    (hA : (A x).toLinearMap.IsSymmetric)
    (hb : b x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x)))) :
    OAI.Analysis.PDE.Schauder.nondivergenceOperator b u x = ellipticTrace
      (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u x := by
  have hs : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x))).toLinearMap.IsSymmetric := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
    exact OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric _ _ (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ hA)
  have he := OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator
    (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u hu x hs
  apply Eq.trans _ he.symm
  simp only [OAI.Analysis.PDE.Schauder.nondivergenceOperator,hb]
local instance thirdDataFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance thirdDataEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance thirdDataEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
theorem exists_uniform_flat_third_equation
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ell' Λ' N' B V, 0 < ell' ∧ 0 ≤ Λ' ∧ 0 ≤ N' ∧ 0 < B ∧ 0 < V ∧
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
        Nonempty (FlatThirdEquation k (e ⁻¹' closure S) α ell' Λ' N' B V p.flatFunction) := by
  have hz : e (0 : (EuclideanSpace ℝ (Fin m))) ∈ closure S := hinclude ⟨by simp,by simp⟩
  have hne : (closure S).Nonempty := ⟨e 0,hz⟩
  obtain ⟨C,M,hC,hM,hcoefficient⟩ := exists_global_elliptic_chart_matrix e G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hne hcompact hconv.closure hGK hdiam hinv
    hα.le hα1.le hell hΛ
  obtain ⟨B,hB,hsource⟩ := exists_uniform_coordinate_log_chart_sources e hΩK hΩ hS
    hconv hcompact hdiam G P hG hP hGK hGΩ (fun x hx => hinv x (subset_closure hx))
    B₀ hB₀ hα.le hα1.le hR hN hZ
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_lower_bound e G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK (hΩK := hΩK) hα.le hα1.le hR
  refine ⟨ell/M^2,Λ*M^2,C*N,B,V,by positivity,by positivity,by positivity,hB,hV,?_⟩
  intro p
  obtain ⟨a,han,ha,hap⟩ := hcoefficient
    (fun x => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u x)) p.A p.value_A
    (fun _ _ => OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) p.lower p.upper
  obtain ⟨Q,hQn,hQ⟩ := hsource p.u p.f p.U (p.smooth.of_le (by norm_num)) p.norm_U p.value_U
    p.A p.W p.norm_A p.norm_W p.value_A p.value_W p.source_differentiable p.equation
  have hflatne : (e ⁻¹' closure S).Nonempty := ⟨0,hz⟩
  have hcomplete : IsComplete (e ⁻¹' closure S) := (isClosed_closure.preimage e.continuous).isComplete
  have hflatconv : Convex ℝ (e ⁻¹' closure S) := hconv.closure.linear_preimage e.toLinearEquiv.toLinearMap
  have hext (i : Fin m) := exists_convex_holder_extension hflatne hcomplete hflatconv hα.le (Q i)
  choose F hF hFn using hext
  have hp := hap 0 hz
  have hv := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U p.value_U p.first_U p.second_U
  have hψ := p.flatFunction_contDiff hG hB₀
  refine ⟨{
    coefficient := a
    source := F
    norm_coefficient := han.trans (mul_le_mul_of_nonneg_left p.norm_A hC.le)
    norm_source := fun i => (hFn i).trans (hQn i)
    positive := hp.1
    lower := hp.2.1
    upper := hp.2.2.1
    diagonal := ?_
    trace := ?_
    first := ?_
    second := ?_
    equation := ?_ }⟩
  · intro x hx hxk
    exact (hap x (hinclude ⟨(closedBall_subset_closedBall (by norm_num))
      (ball_subset_closedBall hx),hxk⟩)).2.2.2 k
  · apply coordinate_tangent_zero_of_trace k p.flatFunction (hψ.of_le (by norm_num))
    intro x hx hxk
    exact sub_eq_zero.mpr (p.trace x hx hxk)
  · intro x hx
    exact (hv x hx).1
  · intro x hx
    exact (hv x hx).2
  · intro i x hx hxk
    have hxs := hinterior x hx hxk
    rw [isometry_chart_nondivergence_eq e
      (fun z => fderiv ℝ P (G (e z)))
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u (G (e z))))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (m := 2) (by norm_num) _)
      x (OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) (ha x (subset_closure hxs))]
    exact (hQ i x hxs).trans (hF i ⟨x,subset_closure hxs⟩).symm
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdEstimate ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {m n : ℕ}
local instance thirdEstimateFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance thirdEstimateThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem nonlinear_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x‖ ≤ ε*‖T‖+D) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) y‖ ≤
            (ε*‖T‖+D)*‖x-y‖^α := by
  obtain ⟨ell',Λ',N',B,V,hell',hΛ',hN',hB,hV,hdata⟩ :=
    exists_uniform_flat_third_equation e k hΩK hΩ hS hconv hcompact hdiam hinclude hinterior
      G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨δ,hδ,hestimate⟩ := boundary_third_norm_schauder hm k
    (isOpen_empty : IsOpen (∅ : Set (EuclideanSpace ℝ (Fin m)))) (empty_subset (e ⁻¹' closure S)) hinclude
    hα hα1 hell' hΛ' hN' hell'
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,he⟩ := hestimate ε hε
  refine ⟨D*(B+V),by positivity,?_⟩
  intro p T hT
  obtain ⟨d⟩ := hdata p
  exact he d.coefficient d.norm_coefficient d.positive d.lower d.upper d.diagonal
    p.flatFunction (p.flatFunction_contDiff hG hB₀) d.trace d.source B V hB.le hV.le
    d.norm_source d.first d.second d.equation T hT
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdReturn ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
local instance thirdReturnFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem third_halfball_estimate_isometry_return
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    {δ C α : ℝ}
    (hn : ∀ x ∈ ball 0 δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ C)
    (hh : ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ C*‖x-y‖^α) :
    (∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C) ∧
    ∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ∀ y ∈ ball 0 δ, 0 ≤ e.symm y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*‖x-y‖^α := by
  have hi (x : E) (hx : x ∈ ball 0 δ) : e.symm x ∈ ball 0 δ := by
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hx
  constructor
  · intro x hx hxk
    have h := hn (e.symm x) (hi x hx) hxk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_isometry_comp e u hu,e.apply_symm_apply] using h
  · intro x hx hxk y hy hyk
    have h := hh (e.symm x) (hi x hx) hxk (e.symm y) (hi y hy) hyk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_sub_isometry_comp e u hu,e.apply_symm_apply,← map_sub,e.symm.norm_map] using h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Absorption ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
local instance boundGenericFirstGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericFirstSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericSecondSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdGroup (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance boundGenericThirdSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
public def ThirdDerivativeBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (S : Set F) (α M : ℝ) : Prop :=
  (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M*‖x-y‖^α)
theorem ThirdDerivativeBound.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {S : Set F} {α M N : ℝ} (h : ThirdDerivativeBound u S α M)
    (hMN : M ≤ N) : ThirdDerivativeBound u S α N :=
  ⟨fun x hx => (h.1 x hx).trans hMN, fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (by positivity))⟩
theorem third_return_small_error {C A ε R V D T Y : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hY : Y ≤ A*(1+R+T)) :
    C*(1+V+(ε/(C*A)*Y+D)) ≤ ε*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by
  have hμ : 0 ≤ ε/(C*A) := by positivity
  calc
    _ ≤ C*(1+V+(ε/(C*A)*(A*(1+R+T))+D)) := by gcongr
    _ = (C*(ε/(C*A))*A)*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by ring
    _ = _ := by congr 2; field_simp
variable {m n : ℕ}
local instance physicalThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance physicalThirdFlatThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
theorem exists_uniform_subtracted_flat_holder
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K)
    (hS : IsOpen S) (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hGK : MapsTo G (closure S) K)
    (hGΩ : MapsTo G S Ω) (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A > 0, ∀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α,
        ‖Q‖ ≤ A*(1+‖U‖+‖T‖) ∧ ∀ x : e ⁻¹' closure S,
          OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ
            (((fun z => u z-B₀ z) ∘ G) ∘ e))) x := by
  obtain ⟨A,hA,hforward⟩ := exists_uniform_subtracted_chart_third_holder hΩK hS hconv
    hcompact hdiam hG hGK hGΩ B₀ hB₀ hα hα1
  refine ⟨A,hA,?_⟩
  intro u hu U hU₁ hU₂ T hT
  obtain ⟨Q,hQ,hQn⟩ := hforward U u (hu.of_le (by norm_num)) hU₁ hU₂ T hT
  obtain ⟨Qf,hQfn,hQf⟩ := OAI.Analysis.PDE.Schauder.exists_third_holder_isometry e hα
    ((fun z => u z-B₀ z) ∘ G) ((hu.sub hB₀).comp hG) Q hQ
  exact ⟨Qf,hQfn.trans hQn,hQf⟩
theorem small_halfball_subset_chart_closure (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    {δ : ℝ} (hδ : δ ≤ 1/2) :
    ball (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) δ ∩ {z | 0 ≤ e.symm z k} ⊆ closure S := by
  intro z hz
  have hb : e.symm z ∈ closedCoordinateHalfPatch k 0 (1/2) := by
    refine ⟨?_, hz.2⟩
    have hn : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans hδ
  simpa only [mem_preimage, e.apply_symm_apply] using hinclude hb
theorem restrict_third_lower_jets {S K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hSK : S ⊆ K)
    {u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {α M : ℝ} (h : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u K α M) :
    OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M :=
  ⟨fun x hx => h.value x (hSK hx), fun x hx => h.first x (hSK hx),
    fun x hx => h.second x (hSK hx),
    fun x hx y hy => h.value_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.first_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.second_sub x (hSK hx) y (hSK hy)⟩
theorem exists_flat_to_physical_third_return (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hra : r a = 0)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ₀ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ₀ : 0 < δ₀) :
    ∃ ρ > 0, ∃ C > 0, ∀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ, ContDiff ℝ 3 u →
      ∀ V M : ℝ, 0 ≤ V → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z)) (closure S) α V →
      ThirdDerivativeBound (((fun z => u z-B₀ z) ∘ G) ∘ e)
        (ball 0 δ₀ ∩ {z | 0 ≤ z k}) α M →
      ThirdDerivativeBound u (closedBall a ρ ∩ {x | r x ≤ 0}) α (C*(1+V+M)) := by
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsub := small_halfball_subset_chart_closure e k hinclude (min_le_right δ₀ (1/2))
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_physical_third_return hc hr hP hG hG0
    hinv0 hlevel hra B₀ hB₀ hα hα1 hδ
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro u hu V M hV hM hlo hflat
  let v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ := fun z => u (G z)-B₀ (G z)
  have hv : ContDiff ℝ 3 v := (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  obtain ⟨hn,hh⟩ := third_halfball_estimate_isometry_return e k v hv
    (fun x hx hk => hflat.1 x ⟨hx,hk⟩)
    (fun x hx hk y hy hj => hflat.2 x ⟨hx,hk⟩ y ⟨hy,hj⟩)
  obtain ⟨hpn,hph⟩ := hreturn u hu V M hV hM (restrict_third_lower_jets hsub hlo)
    (fun z hz => hn z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2)
    (fun z hz w hw => hh z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2
      w (ball_subset_ball (min_le_left δ₀ (1/2)) hw.1) hw.2)
  exact ⟨fun x hx => hpn x hx.1 hx.2, fun x hx y hy => hph x hx.1 hx.2 y hy.1 hy.2⟩
theorem nonlinear_physical_boundary_third_estimate
    (hm : 3 ≤ m) (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hr : Continuous r) (a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hra : r a = 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) (1/8), 0 < x k → e x ∈ S)
    (G P : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))] id)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ρ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x) →
      (∀ x ∈ closedBall a ρ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) y‖ ≤
          (ε*‖T‖+D)*‖x-y‖^α) := by
  obtain ⟨V, hV, hlower⟩ := exists_chart_remainder_jet_bound G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK hα.le hα1.le hR
  obtain ⟨A, hA, hforward⟩ := exists_uniform_subtracted_flat_holder e hΩK hS hconv
    hcompact hdiam G hG hGK hGΩ B₀ hB₀ hα.le hα1.le
  obtain ⟨δ₀, hδ₀, hflat⟩ := nonlinear_boundary_third_estimate hm e k hΩK
    (isOpen_lt hr continuous_const) hS hconv hcompact hdiam hinclude hinterior
    G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_flat_to_physical_third_return e k r hr a hra
    hinclude G P hG hP hG0 hinv0 hc hlevel B₀ hB₀ hα.le hα1.le hδ₀
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let μ := ε/(C*A)
  have hμ : 0 < μ := by positivity
  obtain ⟨D₀, hD₀, hestimate⟩ := hflat μ hμ
  let D := C*(1+V+μ*A*(1+R)+D₀)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro p T hT
  obtain ⟨Qf, hQn, hQf⟩ := hforward p.u p.smooth p.U
    p.first_U p.second_U T hT
  obtain ⟨hn, hh⟩ := hestimate p Qf hQf
  let M := μ*‖Qf‖+D₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlo := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U
    p.value_U p.first_U p.second_U
  have hp := hreturn p.u (p.smooth.of_le (by norm_num)) V M hV.le hM hlo
    ⟨fun x hx => hn x hx.1 hx.2, fun x hx y hy => hh x hx.1 hx.2 y hy.1 hy.2⟩
  have hQbound : ‖Qf‖ ≤ A*(1+R+‖T‖) := hQn.trans (by gcongr; exact p.norm_U)
  have hbound : C*(1+V+M) ≤ ε*‖T‖+D := third_return_small_error hC hA hε hQbound
  have hfinal := hp.mono hbound
  exact ⟨fun x hx hrx => hfinal.1 x ⟨hx,hrx⟩,
    fun x hx hrx y hy hry => hfinal.2 x ⟨hx,hrx⟩ y ⟨hy,hry⟩⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.LogCoefficient ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
local instance actualLogEndGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
local instance actualLogEndSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := inferInstance
theorem exists_actual_log_coefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ N ≥ 0, ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, μ ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        ‖A‖ ≤ N ∧ ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := by
  obtain ⟨N,hN,hfield⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealCoefficient_bound (hΩK := hΩK) hα hR hμ
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂ hdet
  have hH (x : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
    rw [hU₂]
    rfl
  obtain ⟨A,hA,hAn⟩ := hfield U hUn (fun x => by rw [hH]; exact hdet x x.property)
  exact ⟨A,hAn,fun x => (hA x).trans (congrArg OAI.Analysis.PDE.Dirichlet.logRealOperator (hH x))⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathBounds ===
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem InteriorThirdPathData.closed_coefficient_bounds
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁)
    (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x ≤ 0) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    d.lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ d.upper*‖v‖^2 := by
  let f := fun x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) => inner ℝ v
    (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v)
  have hcA : Continuous (fun x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) => OAI.Analysis.PDE.Dirichlet.detRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
  have hcf : Continuous f := continuous_const.inner (hcA.clm_apply continuous_const)
  have hi : interior {x | r x ≤ 0} ⊆ {x | d.lower*‖v‖^2 ≤ f x ∧ f x ≤ d.upper*‖v‖^2} := by
    intro y hy
    exact d.coefficient_bounds s y (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hy) v
  exact closure_minimal hi ((isClosed_le continuous_const hcf).inter (isClosed_le hcf continuous_const))
    (OAI.Analysis.PDE.Dirichlet.sublevel_subset_closure_interior hr hreg hx)
theorem path_equation_on_closed_sublevel
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) =
      OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x := by
  exact OAI.Analysis.PDE.Dirichlet.equality_on_regular_sublevel_of_interior hr hreg
    (OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
    (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => s.equation x (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hx))
theorem log_bounds_of_determinant_bounds
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {a b c C : ℝ} (ha : 0 < a) (_ : 0 < b) (hc : 0 ≤ c) (_ : 0 ≤ C)
    (hdet : a ≤ OAI.LinearAlgebra.Moore.mooreDet n A ∧ OAI.LinearAlgebra.Moore.mooreDet n A ≤ b)
    (hcoeff : ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), c*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ∧
      inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ C*‖v‖^2) (v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    (c/b)*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ≤ (C/a)*‖v‖^2 := by
  have hd : 0 < OAI.LinearAlgebra.Moore.mooreDet n A := ha.trans_le hdet.1
  rw [OAI.Analysis.PDE.Dirichlet.logRealOperator_eq_smul_detRealOperator,smul_apply,real_inner_smul_right]
  constructor
  · calc
      (c/b)*‖v‖^2 = b⁻¹*(c*‖v‖^2) := by ring
      _ ≤ (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) :=
        mul_le_mul (inv_anti₀ hd hdet.2) (hcoeff v).1 (by positivity) (by positivity)
  · calc
      (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ a⁻¹*(C*‖v‖^2) :=
        mul_le_mul (inv_anti₀ ha hdet.1) (hcoeff v).2
          (le_trans (by positivity) (hcoeff v).1) (by positivity)
      _ = (C/a)*‖v‖^2 := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.DensityLogGradient ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
local instance logDensityDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance logDensityDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem densityPath_uniform_log_gradient_holder
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hgp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (hfpos : ∀ x, r x ≤ 0 → 0 < f x) (hgpos : ∀ x, r x ≤ 0 → 0 < g x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0:ℝ) 1,
      ∃ W : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α, ‖W‖ ≤ C ∧
        ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x =
          (OAI.Analysis.PDE.Dirichlet.densityPath f g t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
  obtain ⟨p₀,hp₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨p₁,hp₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded g
    (hg.of_le (by norm_num)) hgp hα hα1
  obtain ⟨q₀,hq₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ f)
    (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨q₁,hq₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ g)
    (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  obtain ⟨μ,_,_,hμ,_,_,hbound⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e b hK hr hrp
    hbounded hne hf hg hfp hgp hfpos hgpos
  let L : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := 2*‖L‖*(μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖))*(‖q₀‖+‖q₁‖)+1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht
  let p := (1-t) • p₀+t • p₁
  let q := (1-t) • q₀+t • q₁
  have hp (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = OAI.Analysis.PDE.Dirichlet.densityPath f g t x := by
    change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₀ x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₁ x = _
    rw [hp₀,hp₁]; rfl
  have hq (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q x = fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
    change (1-t) • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₀ x+t • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₁ x = _
    rw [hq₀,hq₁,fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  have hpn : ‖p‖ ≤ ‖p₀‖+‖p₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  have hqn : ‖q‖ ≤ ‖q₀‖+‖q₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  obtain ⟨pi,hpi,hpin⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα p hμ (fun x => by
    rw [hp]; exact (hbound t ht x x.property).1)
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L pi q, ?_, ?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα L pi q).trans
    have hin : ‖pi‖ ≤ μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖) := hpin.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpn (by positivity)))
    dsimp only [C]
    apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    gcongr
  · intro x
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear,hpi,hp,hq]
    rfl
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathData ===
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance boundaryPathFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance boundaryPathEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
public structure BoundaryThirdPathData
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) where
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  gradientBound : ℝ
  gradientBound_pos : 0 < gradientBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  coefficients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) d.exponent
  gradients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent
  coefficient_norm : ∀ s, ‖coefficients s‖ ≤ coefficientBound
  gradient_norm : ∀ s, ‖gradients s‖ ≤ gradientBound
  coefficient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficients s) x =
    OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
  gradient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (gradients s) x =
    (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t) x
  ellipticity : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)), r x ≤ 0 → ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
theorem nonempty_boundaryThirdPathData
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    Nonempty (BoundaryThirdPathData d) := by
  obtain ⟨a,b,_,ha,hb,_,hden⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e lat hK hr.continuous
    hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨N,hN,hcoefficient⟩ := OAI.Analysis.PDE.Elliptic.exists_actual_log_coefficient_bound (hΩK := hΩK)
    d.exponent_pos.le d.normBound_pos.le ha
  have hd (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x ≤ 0) :
      a ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ∧
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ≤ b := by
    rw [path_equation_on_closed_sublevel hr hreg hB₀ hF₀ hF₁ s x hx]
    exact ⟨(hden s.t s.parameter x hx).1,(hden s.t s.parameter x hx).2.1⟩
  have haField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    hcoefficient (fun y => B₀ y+s.u y) (d.jets s) (d.jet_norm s) (d.jet_second s)
      (fun x hx => (hd s x hx).1)
  choose A hAn hA using haField
  obtain ⟨Z,hZ,hgradient⟩ := densityPath_uniform_log_gradient_holder e lat hK hr.continuous
    hrper hbounded hne F₀ F₁ hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁ d.exponent_pos.le d.exponent_lt_one.le
  have hwField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) := hgradient s.t s.parameter
  choose W hWn hW using hwField
  refine ⟨{
    coefficientBound := N
    coefficientBound_nonneg := hN
    gradientBound := Z
    gradientBound_pos := hZ
    lower := d.lower/b
    lower_pos := div_pos d.lower_pos hb
    upper := d.upper/a
    upper_nonneg := div_nonneg d.upper_nonneg ha.le
    coefficients := A
    gradients := W
    coefficient_norm := hAn
    gradient_norm := hWn
    coefficient_value := hA
    gradient_value := hW
    ellipticity := ?_ }⟩
  intro s x hx v
  exact log_bounds_of_determinant_bounds _ ha hb d.lower_pos.le d.upper_nonneg
    (hd s x hx) (d.closed_coefficient_bounds hr hreg hB₀ s x hx) v
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathSolution ===
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathSolutionFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathSolutionSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def BoundaryThirdPathData.toBoundaryLogSolution
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hGΩ : MapsTo G S {x | r x < 0})
    (hboundary : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1/2),
      x k = 0 → r (G (e₀ x)) = 0)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.PDE.Elliptic.BoundaryLogSolution e₀ k hΩK S G B₀ d.exponent d.normBound
      b.coefficientBound b.gradientBound b.lower b.upper where
  u := fun y => B₀ y+s.u y
  f := OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t
  U := d.jets s
  A := b.coefficients s
  W := b.gradients s
  smooth := hB₀.add s.smooth
  norm_U := d.jet_norm s
  norm_A := b.coefficient_norm s
  norm_W := b.gradient_norm s
  value_U := d.jet_value s
  first_U := d.jet_first s
  second_U := d.jet_second s
  value_A := b.coefficient_value s
  value_W := b.gradient_value s
  source_differentiable := fun x _ => (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num) (G x)
  equation := by
    intro x hx
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds (hGΩ hx)] with y hy
    exact s.equation y hy
  lower := fun x hx v => (b.ellipticity s x hx v).1
  upper := fun x hx v => (b.ellipticity s x hx v).2
  trace := by
    intro x hx hxk
    rw [s.zero _ (hboundary x hx hxk),add_zero]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.PathThird ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance boundaryPathThirdFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
private theorem physical_positive_chart_properties (e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin (n*4))
    {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {a : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) {x | r x < 0} ∧
    (∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin (n*4)))) (1/2), x k = 0 → r (G (e₀ x)) = 0) := by
  have hclosed (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) : z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz, ?_, ?_, ?_⟩
  · intro z hz
    have h := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have h := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro x hx hxk
    have hxnorm : ‖x‖ < (1/2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
    have hb : e₀ x ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e₀.norm_map] using
        hxnorm.le.trans (by norm_num : (1/2 : ℝ) ≤ 2)
    simpa only [hra, sub_zero, e₀.symm_apply_apply, hxk, mul_zero] using hlevel (e₀ x) hb
theorem BoundaryThirdPathData.boundary_estimate
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hn : 3 ≤ n*4) (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) : BoundaryThirdPathEstimate d := by
  intro a hra
  let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm
  let k : Fin (n*4) := ⟨0, by omega⟩
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e₀ k hr a (hreg a hra)
  let S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k
  have hSC : IsCompact (closure S) := OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ,hboundary⟩ := physical_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨ρ,hρ,hestimate⟩ := OAI.Analysis.PDE.Elliptic.nonlinear_physical_boundary_third_estimate hn e₀ k r hr.continuous a hra
    hΩK (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e₀ k)
    hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.halfPatch_subset_isometry_closure e₀ k)
    (fun x hx hxk => OAI.Analysis.PDE.Elliptic.positive_halfBall_mem_isometry_patch e₀ k hx hxk)
    G Q (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hQ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1 hGK hGΩ
    (fun z hz => (hchart z (hball hz)).1) hc (fun z hz => (hchart z hz).2)
    B₀ hB₀ d.exponent_pos d.exponent_lt_one d.normBound_pos.le b.coefficientBound_nonneg
    b.gradientBound_pos.le b.lower_pos b.upper_nonneg
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hbound⟩ := hestimate ε hε
  refine ⟨D,hD,?_⟩
  intro s T hT
  let p := b.toBoundaryLogSolution hr.continuous hB₀ hF₀ hF₁ e₀ k S G hGΩ hboundary s
  have hpu : p.u = fun y => B₀ y+s.u y := rfl
  obtain ⟨hval,hholder⟩ := hbound p T hT
  exact ⟨hval, fun x hx hrx y hy hry => by
    simpa only [hpu, dist_eq_norm] using hholder x hx hrx y hy hry⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.UniformThirdRegularity ===
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance uniformThird1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem InteriorThirdPathData.boundary_third_estimate
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    BoundaryThirdPathEstimate d := by
  obtain ⟨b⟩ := nonempty_boundaryThirdPathData e lat hK d (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁
    hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact b.boundary_estimate hn hr hB₀ hF₀ hF₁ hreg
theorem InteriorThirdPathData.uniform_third_bounds
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ M > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
      (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^d.exponent) := by
  exact d.uniform_third_bounds_of_boundary e lat hK hn hr.continuous hB₀ hF₀ hF₁
    hrper hBper hbounded (d.boundary_third_estimate e lat hK hn hr hB₀ hF₀ hF₁
      hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁)
theorem uniform_third_bounds_densityPath_lattice
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+1) 4 → ℝ} (hr : ContDiff ℝ ∞ r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n+1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x-r₀ •
        (1 : Matrix (Fin (n+1)) (Fin (n+1)) (Quaternion ℝ)))).PosSemidef) :
    ∃ α M : ℝ, 0 < α ∧ α < 1 ∧ 0 < M ∧
      ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
        (∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ M) ∧
        (∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤ M*dist x y^α) := by
  have hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x ≤ 0
    exact (show r x < 0 from hx).le
  obtain ⟨d⟩ := nonempty_interiorThirdPathData (hΩK := hΩK)
    e lat hK (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁ hrper hBper hp₀ hp₁ hbounded hne hreg
    hr₀ hpos₀ hpos₁ hbase hdet hconvex
  obtain ⟨M,hM,hbound⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrper hBper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact ⟨d.exponent,M,d.exponent_pos,d.exponent_lt_one,hM,hbound⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseLimitExtension ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem BanachPathLimit.exists_C3_positive_representative
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hthree : ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 3 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) ∧
      (∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) := by
  obtain ⟨ψ,hψ,hψp,hψeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_extension_regular_sublevel_equiv
    (m := n*4) (by omega) (flattenFourSlots n).symm.toContinuousLinearEquiv e lat hK
    r hr hrp hbounded hreg (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) L.periodic hthree
  have heq (x : {x | r x ≤ 0}) : ψ x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
    simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using hψeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  have hjets := OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure L.value ψ
    (hψ.of_le (by norm_num)) heq
  have hfield (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots L.value ψ x (hjets.2 x).symm
  refine ⟨ψ,hψ,hψp,hfield,?_⟩
  intro x hx
  rw [← hfield ⟨x,hx⟩]
  exact (L.admissible ⟨x,hx⟩).2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeCauchy ===
section
open Set Module Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
theorem cauchySeq_bcf_of_lattice_cell {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F))
    (huper : ∀ n, LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)))
    (hu : UniformCauchySeqOn (fun n ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n)) atTop
      (latticeSublevelCell e lat K r)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  let y := latticeRepresentative e lat x
  have hy : y ∈ latticeSublevelCell e lat K r :=
    latticeRepresentative_mem_sublevelCell e lat hr hbounded x.property
  have hmrep := (huper m).representative x
  have hnrep := (huper n).representative x
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at hmrep hnrep
  have hsmall := hN m hm n hn y hy
  change dist (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u m) (latticeRepresentative e lat x))
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) (latticeRepresentative e lat x)) < ε / 2 at hsmall
  rw [hmrep, hnrep, dist_eq_norm] at hsmall
  exact hsmall.le
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeUniformLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
theorem latticePeriodic_bcf_of_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {S : Set E}
    (hS : LatticePeriodic e lat (fun x ↦ x ∈ S)) (u : S →ᵇ F) (f : E → F)
    (hf : LatticePeriodic e lat f) (hu : ∀ x : S, u x = f x) :
    LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ S ↔ x ∈ S := Iff.of_eq (hS x l)
  by_cases hx : x ∈ S
  · change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hy.mpr hx), OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ S := fun h ↦ hx (hy.mp h)
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension u x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension, zeroExtend, dif_neg hx, dif_neg hy']
theorem cauchySeq_bcf_of_lattice_uniform_limit {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → ({x | r x ≤ 0} →ᵇ F)) (f : ℕ → E → F)
    (hf : ∀ n, LatticePeriodic e lat (f n))
    (hu : ∀ n (x : {x | r x ≤ 0}), u n x = f n x)
    (v : latticeSublevelCell e lat K r → F)
    (hlim : TendstoUniformly (fun n (x : latticeSublevelCell e lat K r) ↦ f n x) v atTop) :
    CauchySeq u := by
  apply cauchySeq_bcf_of_lattice_cell e lat hr hbounded u
    (fun n ↦ latticePeriodic_bcf_of_eq (hr.comp (fun t ↦ t ≤ 0)) (u n) (f n) (hf n) (hu n))
  have hl : TendstoUniformly
      (fun n (x : latticeSublevelCell e lat K r) ↦ OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (u n) x) v atTop := by
    convert hlim using 1
    funext n x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property.2, hu]
  exact (uniform_limit_zeroExtend hl).uniformCauchySeqOn
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.BanachCompactness ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
theorem exists_closed_banach_subsequence {E P V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (huper : ∀ k, LatticePeriodic e lat (u k))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΦ : ∀ k, ‖Φ k‖ ≤ M)
    (hv : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k) x = u k x)
    (hG : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k) x = fderiv ℝ (u k) x)
    (hH : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ k) x =
      fderiv ℝ (fderiv ℝ (u k)) x) :
    ∃ (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (φ k))) atTop (𝓝 g) := by
  have hb₀ (k x) (hx : r x ≤ 0) : ‖u k x‖ ≤ M := by
    rw [← hv k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le (Φ k)).trans (hΦ k))
  have hb₁ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (u k) x‖ ≤ M := by
    rw [← hG k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le (Φ k)).trans (hΦ k))
  have hb₂ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := by
    rw [← hH k ⟨x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (Φ k)) ⟨x, hx⟩).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (Φ k)).trans (hΦ k))
  have hholder (k x) (hx : r x ≤ 0) (y) (hy : r y ≤ 0) :
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        M * (dist x y) ^ α := by
    rw [← hH k ⟨x, hx⟩, ← hH k ⟨y, hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder (Φ k) ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right (hΦ k) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨v, G, H, _, _, _, φ, hφ, hlv, hlG, hlH⟩ :=
    exists_jet_uniform_limit_on_regular_closed_domain hr hreg
      (isCompact_latticeSublevelCell e lat hK hr.continuous) inter_subset_right
      u hu hα hM hM hb₀ hb₁ hb₂ hholder
  have cv : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ u (φ k)) (fun k ↦ huper (φ k)) (fun k ↦ hv (φ k)) v hlv
  have cG : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (u (φ k))) (fun k ↦ (huper (φ k)).fderiv)
      (fun k ↦ hG (φ k)) G hlG
  have cH : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) (fun k ↦ (huper (φ k)).fderiv.fderiv)
      (fun k ↦ hH (φ k)) H hlH
  obtain ⟨g, hg⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_lowerHalf_limit
    (isOpen_lt hr.continuous continuous_const) hα.le (fun k ↦ Φ (φ k)) hM
    (fun k ↦ hΦ (φ k)) cv cG cH
  exact ⟨g, φ, hφ, hg⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.BanachSubsequence ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
theorem exists_densityPath_banach_subsequence {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    (Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ s, ‖Φ s‖ ≤ N ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
        fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s)))) :
    ∃ (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (s (φ k)))) atTop (𝓝 g) := by
  let u : ℕ → CoordinateSpace (n + 1) 4 → ℝ := fun k x ↦ B₀ x + (s k).u x
  let f : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α := fun k ↦ Φ (s k)
  have hu (k) : ContDiff ℝ 2 (u k) := (hB₀.add (s k).smooth).of_le (by norm_num)
  have hper (k) : LatticePeriodic e lat (u k) := hBper.add (s k).periodic
  have hn (k) : ‖f k‖ ≤ N := (hΦ (s k)).1
  have hv (k) (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.value (f k) x = u k x := (hΦ (s k)).2.1 x
  have hG (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (f k) x = fderiv ℝ (u k) x := (hΦ (s k)).2.2.1 x
  have hH (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (f k) x = fderiv ℝ (fderiv ℝ (u k)) x := (hΦ (s k)).2.2.2.1 x
  simpa only using! (exists_closed_banach_subsequence
    (E := CoordinateSpace (n + 1) 4) (P := P) (V := V) (ι := ι) (K := K) (r := r)
    (hΩK := hΩK) (α := α) (M := N) e lat hK hr hrper hbounded hreg hα hN u hu hper f hn hv hG hH)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.BanachCompactness ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
local instance pathFirstNormedGroup (n : ℕ) :
    NormedAddCommGroup (CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance
local instance pathFirstNormedSpace (n : ℕ) :
    NormedSpace ℝ (CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance
local instance pathSecondNormedGroup (n : ℕ) :
    NormedAddCommGroup (CoordinateSpace (n + 1) 4 →L[ℝ] CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) :=
  inferInstance
local instance pathSecondNormedSpace (n : ℕ) :
    NormedSpace ℝ (CoordinateSpace (n + 1) 4 →L[ℝ] CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) :=
  inferInstance
variable {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hslim : Tendsto (fun k ↦ (s k).t) atTop (𝓝 t))
    (Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ s, ‖Φ s‖ ≤ N ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
        fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s))))
include hK hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hpos₀ hpos₁ hα hN ht hslim hΦ
theorem nonempty_densityPath_banach_limit_of_bound :
    Nonempty (BanachPathLimit e lat r B₀ F₀ F₁ hΩK (α / 2) s t) := by
  have hsub := exists_densityPath_banach_subsequence
    (n := n) (P := P) (V := V) (ι := ι) (K := K) (r := r) (B₀ := B₀)
    (F₀ := F₀) (F₁ := F₁) (hΩK := hΩK) (α := α) (N := N)
    e lat hK hr hB₀ hrper hBper hbounded hreg hα hN s Φ hΦ
  obtain ⟨g, φ, hφ, hlim⟩ := hsub
  obtain ⟨hp, hbdy, heq, hpoint⟩ := densityPath_banach_limit_properties e lat hr hB₀ hF₀ hF₁
    hreg hpos₀ hpos₁ (fun k ↦ s (φ k)) ht (hslim.comp hφ.tendsto_atTop)
    (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (s (φ k)))) g hlim
    (fun k ↦ (hΦ (s (φ k))).2.1) (fun k ↦ (hΦ (s (φ k))).2.2.2.1)
    (fun k ↦ (hΦ (s (φ k))).2.2.2.2)
  exact ⟨⟨g, hp, hbdy, heq, φ, hφ, hpoint⟩⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseCompactness ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance inverseCompactFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseCompactFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseCompactSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance inverseCompactSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
theorem InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hslim : Tendsto (fun k => (s k).t) atTop (𝓝 t)) :
    ∃ L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t,
      Tendsto (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (L.subsequence k))))
        atTop (𝓝 L.value) := by
  have hp (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets s))) :=
    OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrper.comp (fun t => t ≤ 0)) (d.jets s)
      (fun x => B₀ x+s.u x) (hBper.add s.periodic) (d.jet_value s)
  have hΦ (s : SmoothPathSolution e lat r B₀ F₀ F₁) :=
    And.intro (d.jet_norm s) (And.intro (d.jet_value s)
      (And.intro (d.jet_first s) (And.intro (d.jet_second s) (hp s))))
  obtain ⟨g,φ,hφ,hlim⟩ := exists_densityPath_banach_subsequence e lat hK hr hB₀
    hrper hBper hbounded hreg d.exponent_pos d.normBound_pos.le s d.jets hΦ
  obtain ⟨hgp,hboundary,hadmissible,hpoint⟩ := densityPath_banach_limit_properties
    e lat hr hB₀ hF₀ hF₁ hreg hpos₀ hpos₁ (fun k => s (φ k)) ht
    (hslim.comp hφ.tendsto_atTop)
    (fun k => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets (s (φ k)))) g hlim
    (fun k => d.jet_value (s (φ k))) (fun k => d.jet_second (s (φ k)))
    (fun k => hp (s (φ k)))
  exact ⟨⟨g,hgp,hboundary,hadmissible,φ,hφ,hpoint⟩,hlim⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Closed ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance continuityClosedFirstGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance continuityClosedFirstSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance continuityClosedSecondGroup : NormedAddCommGroup ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
local instance continuityClosedSecondSpace : NormedSpace ℝ ((CoordinateSpace (n+1) 4) →L[ℝ] (CoordinateSpace (n+1) 4) →L[ℝ] ℝ) := inferInstance
public def HasC4PathLimits
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t),
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}
theorem InteriorThirdPathData.sequentially_closed_of_C4_limits
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hfour : HasC4PathLimits e lat d)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hlim : Tendsto (fun k => (s k).t) atTop (𝓝 t)) :
    SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  obtain ⟨L,_⟩ := OAI.Analysis.PDE.Dirichlet.InteriorThirdPathData.exists_banach_limit_with_norm_convergence
    (n := n) (hΩK := hΩK) e lat hK d (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hB₀ hF₀ hF₁
    hrper hBper hbounded hreg hpos₀ hpos₁ s ht hlim
  obtain ⟨S,hS,_⟩ := L.exists_smoothPathSolution_of_closed_contDiff
    (by omega) e lat hK hr hrper hbounded hreg hB₀ hBper ht (hfour L)
  exact ⟨S,hS⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Local ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance gradientLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem chart_first_jet_holder_bound
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S)) {G P : E → E}
    (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {a : E} {ρ α : ℝ} (hρ : ρ ≤ 1/2) (hα1 : α ≤ 1)
    (hPK : MapsTo P (closedBall a ρ ∩ K) (closure S))
    (hleft : ∀ x ∈ closedBall a ρ ∩ K, G (P x) = x) :
    ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨L₀,hL₀⟩ := hcompact.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L :=
    (hL₀ x hx).trans (le_max_right _ _)
  obtain ⟨M,hM,_,hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P hP (isCompact_closedBall a ρ)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  refine ⟨L*M, mul_pos hL hM, ?_⟩
  intro U x hx hxK y hy hyK
  have hxP := hPK ⟨hx,hxK⟩
  have hyP := hPK ⟨hy,hyK⟩
  have hh := U.chart_first_lipschitz hS hconv hG hGK hGΩ hL.le hDG hxP hyP
  have hfirst :
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        L*‖U‖*‖P x-P y‖ := by
    rw [boundedZeroExtension_apply _ hxK, boundedZeroExtension_apply _ hyK]
    simpa only [hleft x ⟨hx,hxK⟩, hleft y ⟨hy,hyK⟩] using hh
  have hp : ‖P x-P y‖ ≤ M*dist x y := by
    simpa only [Real.rpow_one] using hLip x hx y hy
  have hdist : dist x y ≤ 1 := by
    have hxy := dist_triangle x a y
    have hxa : dist x a ≤ ρ := hx
    have hay : dist a y ≤ ρ := by simpa only [mem_closedBall, dist_comm] using hy
    linarith
  have hrpow : dist x y ≤ dist x y^α := Real.self_le_rpow_of_le_one dist_nonneg hdist hα1
  calc
    _ ≤ L*‖U‖*(M*dist x y) := hfirst.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ L*‖U‖*(M*(dist x y^α)) := by gcongr
    _ = _ := by ring
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Boundary ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Elliptic
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
local instance gradientBoundaryFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance gradientBoundaryFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem boundary_first_jet_holder_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ I)) (k : Fin m) {r : (EuclideanSpace ℝ I) → ℝ}
    (hr : ContDiff ℝ ∞ r)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {a : (EuclideanSpace ℝ I)} (ha : r a = 0) (hreg : fderiv ℝ r a ≠ 0)
    {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨c,G,P,hc,hG,hP,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e k hr a hreg
  let S := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k
  have hclosed (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) :
      e.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    simpa only [S, OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch, mem_preimage] using hz
  have hball (z : (EuclideanSpace ℝ I)) (hz : z ∈ closure S) : z ∈ closedBall 0 2 := by
    have hn : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hn.trans (by norm_num)
  have hGK : MapsTo G (closure S) {x | r x ≤ 0} := by
    intro z hz
    have h := (hchart z (hball z hz)).2
    have hp : 0 ≤ e.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [ha, sub_zero] at h
    nlinarith
  have hGΩ : MapsTo G S {x | r x < 0} := by
    intro z hz
    have hp : 0 < e.symm z k := hz.2
    have h := (hchart z (hball z (subset_closure hz))).2
    change r (G z) < 0
    rw [ha, sub_zero] at h
    nlinarith
  obtain ⟨R,hR,V,_,_,hRV,hleft,hPV⟩ := OAI.Analysis.PDE.Elliptic.exists_level_chart_coverage hc
    (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1
    (fun z hz => (hchart z hz).2) ha (by norm_num : (0 : ℝ) < 1/4)
  let ρ := min R (1/2)
  have hρ : 0 < ρ := lt_min hR (by norm_num)
  have hsmall : closedBall a ρ ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  have hmaps : MapsTo P (closedBall a ρ ∩ {x | r x ≤ 0}) (closure S) := by
    intro x hx
    have hp := hPV ⟨hsmall hx.1,hx.2⟩
    change P x ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch]
    change e.symm (P x) ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2)
    refine ⟨?_,hp.2⟩
    have hn : ‖P x‖ < (1/4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hp.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans (by norm_num)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK
    (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e k) (OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e k)
    (OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e k)
    (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hGK hGΩ
    (min_le_right R (1/2)) hα1 hmaps
    (fun x hx => hleft x (hRV (hsmall hx.1)))
  exact ⟨ρ,hρ,C,hC,hbound⟩
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Periodicity ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance gradientPeriodFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance gradientPeriodFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
omit [Fintype ι] in
theorem latticePeriodic_firstDerivative (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => x ∈ K))
    (u : C2Holder (F := F) hΩK α)
    (hu : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value u))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.firstDerivative u)) := by
  apply latticePeriodic_boundary_field hΩK hKΩ hΩper hKper hu.fderiv
  intro x hx
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact (C2Holder.genuine_derivatives hΩ u hx).1.symm
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.LocalHolder ===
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
theorem exists_periodic_holder_field_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : Continuous g) (hgp : LatticePeriodic e b g)
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C ≥ 0,
      ∀ y ∈ closedBall x δ, r y ≤ 0 → ∀ z ∈ closedBall x δ, r z ≤ 0 →
        ‖g y-g z‖ ≤ C*dist y z^α) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = g x := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have hloc : ∀ x ∈ S, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (_ : Unit) y, y ∈ S → dist y x ≤ δ →
        ‖g y‖ ≤ C*1 ∧ ∀ z, z ∈ S → dist z x ≤ δ →
          ‖g y-g z‖ ≤ C*1*dist y z^α := by
    intro x hx
    obtain ⟨δ,hδ,C,hC,hloc⟩ := hlocal x hx.2
    refine ⟨δ,1+max M C,hδ,by have := le_max_right M C; linarith,?_⟩
    intro _ y hy hyx
    constructor
    · have hMy := hM y hy
      have hMC := le_max_left M C
      simpa only [mul_one] using (show ‖g y‖ ≤ 1+max M C by linarith)
    · intro z hz hzx
      have hh := hloc y hyx hy.2 z hzx hz.2
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
      have hMC := le_max_right M C
      simpa only [mul_one] using (show C ≤ 1+max M C by linarith)
  obtain ⟨C,hC,hn,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS
    (fun _ : Unit => g) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hα hloc
  have hnorm : ∀ x, r x ≤ 0 → ‖g x‖ ≤ C :=
    lattice_norm_le_of_thickened_cell e b hrp hbounded g hgp
      (fun x hx => by simpa only [mul_one] using hn () x hx)
  have hholder := lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g) (fun _ => hgp) hα.le hC.le hC.le
    (fun _ => hnorm) (fun _ x hx y hy => by
      simpa only [mul_one] using hh () x hx y hy)
  let g₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => g x) (hg.comp continuous_subtype_val) C (fun x => hnorm x x.property)
  have hg₀ : ∀ x y, ‖g₀ x-g₀ y‖ ≤ (C+2*C)*dist x y^α :=
    fun x y => hholder () x x.property y y.property
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le g₀ hg₀, fun _ => rfl⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Global ===
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem uniform_lattice_gradient_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ C > 0, ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ∀ x y : {x | r x ≤ 0},
        ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => boundedZeroExtension (C2Holder.firstDerivative U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U‖ := by
    change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x‖ ≤ ‖U‖
    rw [boundedZeroExtension_apply (C2Holder.firstDerivative U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((C2Holder.firstDerivative U.val).norm_coe_le_norm ⟨x,hx⟩).trans (C2Holder.norm_firstDerivative_le U.val)
  have hperiod (U : Z) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g U) := by
    apply C2Holder.latticePeriodic_firstDerivative (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property.2
  let S := cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS g
    (fun U : Z => ‖U‖) (fun U => norm_nonneg U) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U)) (norm_nonneg U)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x-
    boundedZeroExtension (C2Holder.firstDerivative U.val) y‖ ≤ (C*‖U‖+2*‖U‖)*dist (x : E) y^α at hb
  rw [boundedZeroExtension_apply _ x.property, boundedZeroExtension_apply _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb
omit [ProperSpace E] [Fintype ι] in
theorem exists_lattice_gradient_holder_clm_of_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b,
      ∀ x y : D,
      ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b →L[ℝ]
        HolderMap D (E →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b
  let T (U : Z) : HolderMap D (E →L[ℝ] ℝ) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.firstDerivative U.val) (hbound U)
  have hT (U : Z) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (T U) = C2Holder.firstDerivative U.val := rfl
  let L₀ : Z →ₗ[ℝ] HolderMap D (E →L[ℝ] ℝ) α := {
    toFun := T
    map_add' := by
      intro U W
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      rfl
    map_smul' := by
      intro c U
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      rfl }
  have hn (U : Z) : ‖L₀ U‖ ≤ max 1 C*‖U‖ := by
    have ht := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα (C2Holder.firstDerivative U.val)
      (mul_nonneg hC.le (norm_nonneg U)) (hbound U)
    refine ht.trans (max_le ?_ ?_)
    · exact (C2Holder.norm_firstDerivative_le U.val).trans
        (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
  exact ⟨L₀.mkContinuous (max 1 C) hn,hT⟩
theorem exists_lattice_gradient_holder_clm_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  obtain ⟨C,hC,hbound⟩ := C2Holder.uniform_lattice_gradient_holder_of_local e b hK hr
    hrp hbounded hΩK hKΩ hα hlocal
  exact C2Holder.exists_lattice_gradient_holder_clm_of_bound e b hΩK hα.le hC hbound
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Interior ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance gradientInteriorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientInteriorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem interior_first_jet_holder_bound
    {Ω K : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp hΩ a ha
  let ρ := min (r/4) (1/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r/4 := min_le_left _ _
  have hρ1 : ρ ≤ 1/4 := min_le_right _ _
  have hclosure : closure (ball a (2*ρ)) = closedBall a (2*ρ) :=
    closure_ball a (by positivity)
  have hsmall : closedBall a (2*ρ) ⊆ Ω := by
    intro x hx
    apply hrΩ
    have hx' : dist x a ≤ 2*ρ := hx
    change dist x a < r
    linarith
  have hGK : MapsTo (id : E → E) (closure (ball a (2*ρ))) K := by
    rw [hclosure]
    exact fun x hx => hΩK (hsmall hx)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK isOpen_ball (convex_ball a (2*ρ))
    (by rw [hclosure]; exact isCompact_closedBall _ _)
    (G := id) (P := id) contDiff_id contDiff_id hGK
    (fun x hx => hsmall (ball_subset_closedBall hx))
    (a := a) (ρ := ρ) (by linarith) hα1
    (by intro x hx; rw [hclosure]; exact closedBall_subset_closedBall (by linarith) hx.1)
    (by intro x hx; rfl)
  exact ⟨ρ,hρ,C,hC,hbound⟩
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.IndexedHolderApprox ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem exists_isometric_periodic_smooth_holder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop := by
  obtain ⟨g, hgn, hgp, hgf⟩ := OAI.Analysis.Normed.Function.Holder.exists_periodic_scalar_holder_extension e b hK hα hα1 f hf
  let g' : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value g (L.symm y)
  let e' : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V :=
    L.symm.toContinuousLinearEquiv.trans e
  have hgc : Continuous g' := (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous.comp L.symm.continuous
  have hgB (x) : |g' x| ≤ ‖f‖ := by
    have h : |g' x| ≤ ‖g‖ := by
      simpa only [g', Real.norm_eq_abs] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le g (L.symm x)
    exact h.trans hgn
  have hgH (x y) : |g' x - g' y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
    have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le g (L.symm x) (L.symm y)
    rw [Real.norm_eq_abs, L.symm.isometry.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hgn (Real.rpow_nonneg (norm_nonneg _) _))
  have hgp' : LatticePeriodic e' b g' := by
    intro x l
    simpa [e', g'] using hgp (L.symm x) l
  let G : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun j ↦ OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) g'
  let F : ℕ → E → ℝ := fun j x ↦ G j (L x)
  have hFp (j) : LatticePeriodic e b (F j) := by
    intro x l
    have h := smoothData_latticePeriodic e' b (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgp' (L x) l
    simpa [e', F, G] using h
  refine ⟨F, fun j ↦ (OAI.Analysis.PDE.Schauder.contDiff_smoothData _ _ hgc).comp L.contDiff, hFp,
    fun j x ↦ smoothData_uniform_bound _ _ hgB (L x), ?_, ?_⟩
  · intro j x y
    have h := OAI.Analysis.PDE.Schauder.smoothData_holder (OAI.Analysis.PDE.Schauder.standardMollifier m j) g' hgc hgH (L x) (L y)
    simpa only [F, G, ← dist_eq_norm, L.isometry.dist_eq] using h
  · have ht := smoothData_tendstoUniformly g' hgc (norm_nonneg f) hα hgH
    have hs := ht.comp (fun y : K ↦ L y)
    simpa only [F, G, g', Function.comp_def, L.symm_apply_apply, hgf] using hs
omit [Fintype ι] in
theorem exists_fourSlot_periodic_smooth_holder_approximation {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set (CoordinateSpace n 4)} [Nonempty K]
    (hK : LatticePeriodic e b (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f))) :
    ∃ F : ℕ → CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e b (F j)) ∧
      (∀ j x, |F j x| ≤ ‖f‖) ∧
      (∀ j x y, |F j x - F j y| ≤ ‖f‖ * dist x y ^ α) ∧
      TendstoUniformly (fun j (y : K) ↦ F j y) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) atTop :=
  exists_isometric_periodic_smooth_holder_approximation (flattenFourSlots n) e b hK hα hα1 f hf
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Lift ===
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientLiftFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance gradientLiftFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem physical_first_jet_local_holder
    (hn : 0 < n) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα1 : α ≤ 1) :
    ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α := by
    intro a ha
    rcases lt_or_eq_of_le ha with hneg | hzero
    · exact C2Holder.interior_first_jet_holder_bound hΩK (isOpen_lt hr.continuous continuous_const) hneg hα1
    · let e₀ : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm
      let k : Fin (n*4) := ⟨0,by omega⟩
      exact C2Holder.boundary_first_jet_holder_bound e₀ k hr hΩK hzero (hreg a hzero) hα1
theorem exists_lattice_gradient_holder_clm
    (hn : 0 < n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  exact C2Holder.exists_lattice_gradient_holder_clm_of_local e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (C2Holder.physical_first_jet_local_holder hn hr hreg hΩK hα1)
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Periodic ===
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientPeriodicFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance gradientPeriodicFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
theorem uniform_periodic_gradient_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U.val‖*dist x y^α) :
    ∃ C > 0, ∀ U : {U : C2Holder (F := ℝ) hΩK α //
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U))},
      ∀ x y : {x | r x ≤ 0},
        ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U.val‖*dist x y^α := by
  let Z := {U : C2Holder (F := ℝ) hΩK α //
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U))}
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => boundedZeroExtension (C2Holder.firstDerivative U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U.val‖ := by
    change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x‖ ≤ ‖U.val‖
    rw [boundedZeroExtension_apply (C2Holder.firstDerivative U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((C2Holder.firstDerivative U.val).norm_coe_le_norm ⟨x,hx⟩).trans (C2Holder.norm_firstDerivative_le U.val)
  have hperiod (U : Z) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g U) := by
    apply C2Holder.latticePeriodic_firstDerivative (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property
  let S := cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U.val‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U.val‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS g
    (fun U : Z => ‖U.val‖) (fun U => norm_nonneg U.val) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U.val)) (norm_nonneg U.val)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x-
    boundedZeroExtension (C2Holder.firstDerivative U.val) y‖ ≤ (C*‖U.val‖+2*‖U.val‖)*dist (x : E) y^α at hb
  rw [boundedZeroExtension_apply _ x.property, boundedZeroExtension_apply _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Field ===
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance gradientFieldFirstGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance gradientFieldFirstSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem exists_uniform_periodic_gradient_field
    (hn : 0 < n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U)) →
      ∃ W : HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value W = C2Holder.firstDerivative U ∧ ‖W‖ ≤ C*‖U‖ := by
  have hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  obtain ⟨C,hC,hbound⟩ := C2Holder.uniform_periodic_gradient_holder_of_local e b hK hr.continuous
    hrp hbounded hΩK hKΩ hα (C2Holder.physical_first_jet_local_holder hn hr hreg hΩK hα1)
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U hU
  have hholder := hbound ⟨U,hU⟩
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le (C2Holder.firstDerivative U) hholder
  refine ⟨W,rfl,?_⟩
  have hW := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le (C2Holder.firstDerivative U)
    (mul_nonneg hC.le (norm_nonneg U)) hholder
  refine hW.trans (max_le ?_ ?_)
  · exact (C2Holder.norm_firstDerivative_le U).trans
      (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.LowerJets ===
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance lowerJets1Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance lowerJets1Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance lowerJets2Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance lowerJets2Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance lowerJets3Group : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance lowerJets3Space : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem exists_holder_field_of_continuous_bounds {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : X → F) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap X F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x=f x) ∧ ‖U‖ ≤ M := by
  let v : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hb
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  refine ⟨U, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)
theorem _root_.OAI.Analysis.PDE.Schauder.InteriorThirdPathData.uniform_lower_jet_fields
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ R > 0, ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent)
        (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent)
        (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent),
        ‖U1‖ ≤ R ∧ ‖U2‖ ≤ R ∧ ‖U3‖ ≤ R ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U1 x = fderiv ℝ (fun y => B₀ y+s.u y) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) := by
  obtain ⟨C,hC,hgrad⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_uniform_periodic_gradient_field (by omega)
    e lat hK hr hrp hbounded hreg hΩK d.exponent_pos d.exponent_lt_one.le
  obtain ⟨M,hM,hthird⟩ := d.uniform_third_bounds e lat hK (by omega) hr hB₀ hF₀ hF₁
    hrp hBp hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  have hdN := d.normBound_pos
  let R := 1+C*d.normBound+d.normBound+M
  have hR : 0 < R := by dsimp [R]; positivity
  have h1R : C*d.normBound ≤ R := by
    dsimp [R]
    linarith only [hdN.le,hM.le]
  have h2R : d.normBound ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hM.le]
  have h3R : M ≤ R := by
    dsimp [R]
    linarith only [mul_nonneg hC.le hdN.le,hdN.le]
  refine ⟨R,hR,?_⟩
  intro s
  have hjp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (d.jets s))) :=
    OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrp.comp (fun t => t ≤ 0)) (d.jets s)
      (fun y => B₀ y+s.u y) (hBp.add s.periodic) (d.jet_value s)
  obtain ⟨U1,hU1,hU1n⟩ := hgrad (d.jets s) hjp
  let U2 := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (d.jets s)
  have hU2n : ‖U2‖ ≤ d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (d.jets s)).trans (d.jet_norm s)
  let f3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)))
  have hf3 : Continuous f3 := by
    exact ((((hB₀.add s.smooth).fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  obtain ⟨U3,eU3,hU3n⟩ := exists_holder_field_of_continuous_bounds d.exponent_pos.le hM.le
    (fun x : {x | r x ≤ 0} => f3 x) (hf3.comp continuous_subtype_val)
    (fun x => (hthird s).1 x x.property)
    (fun x y => (hthird s).2 x x.property y y.property)
  refine ⟨U1,U2,U3,?_,?_,?_,?_,?_,eU3⟩
  · exact (hU1n.trans (mul_le_mul_of_nonneg_left (d.jet_norm s) hC.le)).trans h1R
  · exact hU2n.trans h2R
  · exact hU3n.trans h3R
  · intro x
    rw [hU1]
    exact d.jet_first s x
  · exact d.jet_second s
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.FourthRegularity ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedFourthRegFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedFourthRegFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedFourthRegSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedFourthRegFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
theorem C2Holder.contDiffOn_four_closed_of_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv : ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0})
    (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (Q : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x)
    (hQ : ∀ x (hx : r x < 0), Q ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))))) x) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  apply contDiffOn_four_regular_sublevel_of_continuous_traces hr hreg
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension T) (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension Q)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hx)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hx)
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := x) hx.le, hT x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) (x := y) hy.le]
      exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ U hy).2.symm
    have hd := (((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply Q (x := x) hx.le, hQ x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension T =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := y) hy.le]
      exact hT y hy
    have hd := ((((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.DerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local instance fourthLimitFirstGroup : NormedAddCommGroup (E →L[ℝ] Y) := inferInstance
local instance fourthLimitFirstSpace : NormedSpace ℝ (E →L[ℝ] Y) := inferInstance
local instance fourthLimitSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
local instance fourthLimitFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) := inferInstance
theorem fourth_fderiv_of_locally_uniform_limit
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 4 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω)
    (hQ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) Q atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x = Q x := by
  have hthree := third_fderiv_of_locally_uniform_limit hΩ
    (fun k => (hu k).of_le (by norm_num)) hv hG hH hT
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt T (Q x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hQ
      (fun k x _ => (((((hu k).fderiv_right (m := 3) (by norm_num)).fderiv_right
        (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
          (by norm_num) x).hasFDerivAt)
      (fun x hx => hT.tendsto_at hx) hx
  intro x hx
  have he : fderiv ℝ (fderiv ℝ (fderiv ℝ v)) =ᶠ[𝓝 x] T :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => hthree y hy)
  exact he.fderiv_eq.trans (hd x hx).fderiv
theorem contDiffOn_four_of_locally_uniform_derivatives
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 4 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω)
    (hQ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) Q atTop Ω) :
    ContDiffOn ℝ 4 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ => ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hGthree : ContDiffOn ℝ 3 G Ω :=
    contDiffOn_three_of_locally_uniform_derivatives hΩ
      (fun k => (hu k).fderiv_right (by norm_num)) (fun x hx => hG.tendsto_at hx) hH hT hQ
  change ContDiffOn ℝ (3+1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGthree.congr (fun x hx => (hv' x hx).fderiv)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.JetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance fourthCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCompactFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_fourth_jet_locally_uniform_limit_on_closed_domain
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 4 (u k))
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (h₄ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x‖ ≤ M₄)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) y‖ ≤ C*dist x y^α) :
    ∃ (v : {x | r x ≤ 0} → ℝ)
      (G : {x | r x ≤ 0} → E →L[ℝ] ℝ)
      (H : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] ℝ)
      (T : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (Q : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ Continuous T ∧ Continuous Q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => u (φ k) x) v atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (u (φ k)) x) G atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x) T atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) =>
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))) x) Q atTop ∧
        (∀ x, ‖Q x‖ ≤ M₄) ∧ (∀ x y, ‖Q x-Q y‖ ≤ C*dist x y^α) := by
  let D := {x | r x ≤ 0}
  let : LocallyCompactSpace D := (isClosed_le hr.continuous continuous_const).locallyCompactSpace
  have hD₁ (k) : ContDiff ℝ 3 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hD₂ (k) : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u k))) := (hD₁ k).fderiv_right (by norm_num)
  have hD₃ (k) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) :=
    (hD₂ k).fderiv_right (by norm_num)
  have hD₄ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) :=
    (hD₃ k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k => (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (u k))
    (fun k => (hD₁ k).of_le (by norm_num)) hM₂ h₂
  have he₂ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (fderiv ℝ (u k)))
    (fun k => (hD₂ k).of_le (by norm_num)) hM₃ h₃
  have he₃ := equicontinuous_regular_sublevel hr hreg
    (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) hD₃ hM₄ h₄
  have he₄ : Equicontinuous (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x) hα
      (fun k (x : D) (y : D) => hholder k x x.property y y.property)
  obtain ⟨vG, HT, Q, hvG, hHT, hQ, φ, hφ, hvGlim, hHTlim, hQlim⟩ :=
    exists_three_locally_uniform_limits
      (fun k (x : D) => (u k x, fderiv ℝ (u k) x))
      (fun k (x : D) => (fderiv ℝ (fderiv ℝ (u k)) x, fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x))
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x)
      (fun k => ((hu k).continuous.comp continuous_subtype_val).prodMk
        ((hD₁ k).continuous.comp continuous_subtype_val))
      (fun k => ((hD₂ k).continuous.comp continuous_subtype_val).prodMk
        ((hD₃ k).continuous.comp continuous_subtype_val))
      (fun k => (hD₄ k).continuous.comp continuous_subtype_val)
      (fun k x => max_le_max (h₀ k x x.property) (h₁ k x x.property))
      (fun k x => max_le_max (h₂ k x x.property) (h₃ k x x.property))
      (fun k x => h₄ k x x.property)
      (equicontinuous_pair he₀ he₁) (equicontinuous_pair he₂ he₃) he₄
  have hQpoint (x : D) : Tendsto
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))) x) atTop (𝓝 (Q x)) := by
    have h := (locally_uniform_limit_zeroExtend hQlim).tendsto_at x.property
    simpa only [zeroExtend_apply Q x.property] using h
  refine ⟨fun x => (vG x).1, fun x => (vG x).2,
    fun x => (HT x).1, fun x => (HT x).2, Q,
    hvG.fst, hvG.snd, hHT.fst, hHT.snd, hQ, φ, hφ,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hHTlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hHTlim, hQlim, ?_, ?_⟩
  · intro x
    exact le_of_tendsto ((hQpoint x).norm)
      (Eventually.of_forall (fun k => h₄ (φ k) x x.property))
  · intro x y
    exact le_of_tendsto (((hQpoint x).sub (hQpoint y)).norm)
      (Eventually.of_forall (fun k => hholder (φ k) x x.property y y.property))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.FourthLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance closedFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedFourthFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_closed_fourth_derivative_of_uniform_bound
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 4 (u k))
    (v : E → ℝ)
    (hv : ∀ x, r x < 0 → Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (h₄ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x‖ ≤ M₄)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 4 v {x | r x < 0} ∧
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        ‖Q‖ ≤ max M₄ C ∧ ∀ x (hx : r x < 0),
          OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  obtain ⟨_, G, H, T, Q, _, _, _, _, hQ, φ, hφ, _, hGlim, hHlim, hTlim, hQlim, hQn, hQh⟩ :=
    exists_fourth_jet_locally_uniform_limit_on_closed_domain hr hreg u hu hα
      hM₁ hM₂ hM₃ hM₄ h₀ h₁ h₂ h₃ h₄ hholder
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x < 0 at hx
    change r x ≤ 0
    exact hx.le
  have hGΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u (φ k)))
      (zeroExtend G) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hGlim).mono hΩD
  have hHΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k))))
      (zeroExtend H) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hHlim).mono hΩD
  have hTΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))))
      (zeroExtend T) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hTlim).mono hΩD
  have hQΩ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))))
      (zeroExtend Q) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hQlim).mono hΩD
  have hvφ : ∀ x ∈ {x | r x < 0}, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx => (hv x hx).comp hφ.tendsto_atTop
  have hd := fourth_fderiv_of_locally_uniform_limit hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ hQΩ
  refine ⟨contDiffOn_four_of_locally_uniform_derivatives hΩ (fun k => hu (φ k))
    hvφ hGΩ hHΩ hTΩ hQΩ, ?_⟩
  let M := max M₄ C
  have hM : 0 ≤ M := hM₄.trans (le_max_left _ _)
  let Q₀ : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup Q hQ M₄ hQn
  have hh : ∀ x y, ‖Q₀ x-Q₀ y‖ ≤ M*dist x y^α := by
    intro x y
    exact (hQh x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le Q₀ hh
  have hWn : ‖W‖ ≤ M := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le Q₀ hM hh).trans
    apply max_le _ le_rfl
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hQ hM₄ hQn).trans
      (le_max_left _ _)
  refine ⟨W, hWn, ?_⟩
  intro x hx
  change Q ⟨x, hx.le⟩ = _
  exact (zeroExtend_apply Q hx.le).symm.trans (hd x hx).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.FourthLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
private abbrev fourthPathHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathFourthFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthFourthGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthFourthSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthHolderNorm {r : (CoordinateSpace n 4) → ℝ} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α) :=
  fourthPathHolderNorm _ _ α
theorem BanachPathLimit.exists_closed_fourth_derivative
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (h₄ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)))) x‖ ≤ M₄)
    (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x < 0} ∧
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ‖Q‖ ≤ max M₄ C ∧ ∀ x (hx : r x < 0),
        OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, hx.le⟩ =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value))))) x := by
  let : NeZero n := ⟨by omega⟩
  have hu (j : ℕ) : ContDiff ℝ 4 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    hB₀.add ((s (L.subsequence j)).smooth.of_le (by norm_num))
  have hv (x : (CoordinateSpace n 4)) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x, hx.le⟩
  exact exists_closed_fourth_derivative_of_uniform_bound hr hreg _ hu _ hv hα
    hM₁ hM₂ hM₃ hM₄ (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => h₃ (L.subsequence j))
    (fun j => h₄ (L.subsequence j)) (fun j => hholder (L.subsequence j))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.FourthRegularity ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathFourthRegFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegFourthGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathFourthRegFourthSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem BanachPathLimit.contDiffOn_four_closed
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C₃ C₄ M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (h₄ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)))) x‖ ≤ M₄)
    (hholder₃ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C₃*dist x y^α)
    (hholder₄ : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) y‖ ≤ C₄*dist x y^α) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0} := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨T, _, hT⟩ := L.exists_closed_third_derivative hn hr
    (hB₀.of_le (by norm_num)) hreg hα hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder₃
  obtain ⟨hv, Q, _, hQ⟩ := L.exists_closed_fourth_derivative hn hr hB₀ hreg
    hα hM₁ hM₂ hM₃ hM₄ h₀ h₁ h₂ h₃ h₄ hholder₄
  exact OAI.Analysis.PDE.Dirichlet.C2Holder.contDiffOn_four_closed_of_traces hr hreg L.value hv
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q) hT hQ
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Tensor ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
local instance fourthTensorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTensorFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
public def HasFourthHolderBound (S : Set E) (α : ℝ) (u : E → ℝ) (M : ℝ) : Prop :=
  ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
    ‖Q‖ ≤ M
theorem HasFourthHolderBound.mono {S : Set E} {α : ℝ} {u : E → ℝ} {M N : ℝ}
    (h : HasFourthHolderBound S α u M) (hMN : M ≤ N) : HasFourthHolderBound S α u N := by
  obtain ⟨Q,hQ,hQn⟩ := h
  exact ⟨Q,hQ,hQn.trans hMN⟩
theorem fourth_derivative_directional_third
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y v) =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) := by
    funext y
    exact OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u (hu.of_le (by norm_num)) y v
  have hd := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_clm_apply ((h₃.differentiable (by norm_num)) x) (differentiableAt_const v)] at hd
  have hc : fderiv ℝ (fun _ : E => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hc, ContinuousLinearMap.comp_zero, zero_add] at hd
  ext w a b
  have hs := ((h₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq v w
  have hvw := congrArg (fun L => L w a b) hd
  exact (congrArg (fun L => L a b) hs).trans hvw
theorem fourth_norm_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x (b i)‖ :=
      OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [fourth_derivative_directional_third u hu] using h i)
    _ = _ := by simp
theorem fourth_difference_le_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (x y : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) y‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y) (b i)‖ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum (fun i _ => by
      simpa only [sub_apply, fourth_derivative_directional_third u hu] using h i)
    _ = _ := by simp
theorem exists_fourth_holder_of_directional_thirds
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x)
    {M : ℝ} (hM : 0 ≤ M) (hTn : ∀ i, ‖T i‖ ≤ M) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*M := by
  have hn (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x‖ ≤
      (Fintype.card I : ℝ)*M := by
    apply fourth_norm_le_of_directional_thirds b u hu x M
    intro i
    rw [← hT i x]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hTn i)
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) y‖ ≤
          ((Fintype.card I : ℝ)*M)*dist x y^α := by
    have he := fourth_difference_le_of_directional_thirds b u hu x y (M*dist x y^α) (by
      intro i
      rw [← hT i x, ← hT i y]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (hTn i) (Real.rpow_nonneg dist_nonneg _)))
    simpa only [mul_assoc] using he
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) :=
    (h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let Q₀ : S →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc ((Fintype.card I : ℝ)*M) hn
  have hN : 0 ≤ (Fintype.card I : ℝ)*M := mul_nonneg (Nat.cast_nonneg _) hM
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα Q₀ hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα Q₀ hN hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc hN hn) le_rfl)
theorem exists_fourth_holder_of_tangential_thirds [DecidableEq I]
    (b : OrthonormalBasis I ℝ E) (k : I) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Tk : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x)
    (hTk : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Tk x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b k)))) x)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hTn : ∀ i, i ≠ k → ‖T i‖ ≤ M) (hTkn : ‖Tk‖ ≤ N) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
      ‖Q‖ ≤ (Fintype.card I : ℝ)*(M+N) := by
  let U (i : I) := if i = k then Tk else T i
  have hU (i : I) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)))) x := by
    by_cases hi : i = k
    · subst i
      simpa only [U, if_pos rfl] using hTk x
    · simpa only [U, if_neg hi] using hT i hi x
  have hUn (i : I) : ‖U i‖ ≤ M+N := by
    by_cases hi : i = k
    · simpa only [U, if_pos hi] using hTkn.trans (le_add_of_nonneg_left hM)
    · simpa only [U, if_neg hi] using (hTn i hi).trans (le_add_of_nonneg_right hN)
  exact exists_fourth_holder_of_directional_thirds b hα u hu U hU
    (add_nonneg hM hN) hUn
end OAI.Analysis.PDE.Elliptic
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m16 : Prop := ∀ (m : ℕ) (k : Fin m), ∀ x ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : EuclideanSpace ℝ (Fin m)) (1 / 2), ∀ y ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : EuclideanSpace ℝ (Fin m)) (1 / 2), ‖x - y‖ ≤ 1
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m16
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
