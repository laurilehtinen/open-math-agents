import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MaximumInfinity ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
theorem maximum_principle_at_infinity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x i, 0 ≤ a x i)
    (htrace : ∀ x, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x, 0 ≤ OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x)
    (hinfty : Tendsto f (cocompact E) (𝓝 0)) (x : E) : f x ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  obtain ⟨K, hK, htail⟩ := Filter.mem_cocompact.mp (hinfty.eventually (Iio_mem_nhds hε))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt (‖x‖ + 1) (0 : E)
  have hx : x ∈ closedBall 0 R := by
    simp only [mem_closedBall, dist_zero_right]
    linarith
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (isCompact_closedBall 0 R) hf
    (fun y _ i => ha y i) (fun y _ => htrace y) (fun y _ => hL y) ?_ x hx
  intro y _hy hyi
  have hnot : y ∉ K := fun hyK => hyi (ball_subset_interior_closedBall (hKR hyK))
  exact (htail hnot).le
theorem uniqueness_at_infinity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x i, 0 ≤ a x i)
    (htrace : ∀ x, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x, OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x = OAI.Analysis.PDE.Dirichlet.ellipticValue a v g x)
    (hf0 : Tendsto f (cocompact E) (𝓝 0))
    (hg0 : Tendsto g (cocompact E) (𝓝 0)) : f = g := by
  have hle (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
      (hL : ∀ x, OAI.Analysis.PDE.Dirichlet.ellipticValue a v f x = OAI.Analysis.PDE.Dirichlet.ellipticValue a v g x)
      (hf0 : Tendsto f (cocompact E) (𝓝 0))
      (hg0 : Tendsto g (cocompact E) (𝓝 0)) (x : E) : f x ≤ g x := by
    have h := maximum_principle_at_infinity a v (fun y => f y + (-1 : ℝ) • g y)
      (hf.add (hg.const_smul (-1 : ℝ))) ha htrace (fun y => ?_) ?_ x
    · simpa using h
    · rw [OAI.Analysis.PDE.Dirichlet.ellipticValue_add_smul a v hf hg, hL y]
      simp
    · simpa using hf0.add (hg0.const_smul (-1 : ℝ))
  funext x
  exact le_antisymm (hle f g hf hg hL hf0 hg0 x)
    (hle g f hg hf (fun x => (hL x).symm) hg0 hf0 x)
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
theorem matrix_directional_representation {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) :
    ∃ v : EuclideanSpace ℝ (Fin m) → Fin m → EuclideanSpace ℝ (Fin m),
      (∀ x, 0 < ∑ i, ‖v x i‖ ^ 2) ∧
      (∀ f x, OAI.Analysis.PDE.Dirichlet.ellipticValue (fun _ _ => 1) v f x = nondivergenceOperator A f x) := by
  choose L hL hn using fun x => exists_elliptic_normalization (A x) (hA x)
  refine ⟨fun x i => L x (EuclideanSpace.single i 1), ?_, ?_⟩
  · intro x
    apply Finset.sum_pos'
    · intro i _
      positivity
    · refine ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
      apply sq_pos_of_pos
      apply norm_pos_iff.mpr
      intro hz
      have he : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) = 0 :=
        (L x).injective (hz.trans (map_zero (L x)).symm)
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨0, hm⟩) he
      simp at hc
  · intro f x
    simp only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul]
    rw [bilinear_trace_pullback]
    change (∑ i : Fin m, ∑ j : Fin m, linearEllipticMatrix (L x).toContinuousLinearMap i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
    rw [hL x]
    rfl
theorem matrix_maximum_principle_at_infinity {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hL : ∀ x, 0 ≤ nondivergenceOperator A f x)
    (hf0 : Tendsto f (cocompact _) (𝓝 0)) (x : EuclideanSpace ℝ (Fin m)) : f x ≤ 0 := by
  obtain ⟨v, hv, he⟩ := matrix_directional_representation hm A hA
  apply maximum_principle_at_infinity (fun _ _ => 1) v f hf (by intros; norm_num) ?_ ?_ hf0 x
  · simpa only [one_mul] using hv
  · intro y
    rw [he]
    exact hL y
theorem matrix_uniqueness_at_infinity {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ x, (A x).PosDef) (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hL : ∀ x, nondivergenceOperator A f x = nondivergenceOperator A g x)
    (hf0 : Tendsto f (cocompact _) (𝓝 0)) (hg0 : Tendsto g (cocompact _) (𝓝 0)) : f = g := by
  obtain ⟨v, hv, he⟩ := matrix_directional_representation hm A hA
  apply uniqueness_at_infinity (fun _ _ => 1) v f g hf hg (by intros; norm_num) ?_ ?_ hf0 hg0
  · simpa only [one_mul] using hv
  · intro x
    rw [he, he]
    exact hL x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Neumann ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def oneSubInverse (K : E →L[ℝ] E) (hK : ‖K‖ < 1) : E →L[ℝ] E :=
  ↑((Units.oneSub K hK)⁻¹)
theorem oneSubInverse_equation (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f : E) :
    oneSubInverse K hK f - K (oneSubInverse K hK f) = f := by
  have h : ((Units.oneSub K hK : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
      ↑((Units.oneSub K hK)⁻¹) = 1 := (Units.oneSub K hK).val_inv
  have he := congrArg (fun T : E →L[ℝ] E => T f) h
  simpa only [Units.val_oneSub, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, oneSubInverse] using he
theorem oneSubInverse_bound (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f : E) :
    ‖oneSubInverse K hK f‖ ≤ ‖f‖ / (1 - ‖K‖) := by
  have he := oneSubInverse_equation K hK f
  have hy : oneSubInverse K hK f = f + K (oneSubInverse K hK f) := by
    exact sub_eq_iff_eq_add.mp he
  have hb : ‖oneSubInverse K hK f‖ ≤ ‖f‖ + ‖K‖ * ‖oneSubInverse K hK f‖ := by
    calc
      _ = ‖f + K (oneSubInverse K hK f)‖ := congrArg norm hy
      _ ≤ ‖f‖ + ‖K (oneSubInverse K hK f)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (K.le_opNorm _)
  apply (le_div_iff₀ (sub_pos.mpr hK)).mpr
  nlinarith
theorem oneSubInverse_unique (K : E →L[ℝ] E) (hK : ‖K‖ < 1) (f u : E)
    (hu : u - K u = f) : u = oneSubInverse K hK f := by
  have hv := oneSubInverse_equation K hK f
  have he : u - oneSubInverse K hK f = K (u - oneSubInverse K hK f) := by
    rw [map_sub]
    calc
      _ = (u - K u) - (oneSubInverse K hK f - K (oneSubInverse K hK f)) +
          (K u - K (oneSubInverse K hK f)) := by abel
      _ = _ := by rw [hu, hv]; abel
  have hb : ‖u - oneSubInverse K hK f‖ ≤ ‖K‖ * ‖u - oneSubInverse K hK f‖ := by
    calc
      _ = ‖K (u - oneSubInverse K hK f)‖ := congrArg norm he
      _ ≤ _ := K.le_opNorm _
  have hz : ‖u - oneSubInverse K hK f‖ = 0 := by
    nlinarith [norm_nonneg (u - oneSubInverse K hK f)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)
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
theorem smallCoefficientSolutionOperator_solves {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    let u := globalC2Value (smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f)
    laplacian u x - OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ u) x) = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  let K := coefficientFeedback hm hα hα1 a ha
  have hK : ‖K‖ < 1 := (norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall
  let g := oneSubInverse K hK f
  change laplacian (globalC2Value (poissonHolderOperator hm hα hα1 R g)) x -
    OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value (poissonHolderOperator hm hα hα1 R g))) x) = _
  rw [show laplacian (globalC2Value (poissonHolderOperator hm hα hα1 R g)) x =
    OAI.Analysis.PDE.Schauder.SupportedHolder.value g x from poissonHolderOperator_solves hm hα hα1 R g x]
  rw [← supportedCoefficientAction_apply hα.le a ha]
  have he := congrArg (fun v : SupportedHolder m α R => OAI.Analysis.PDE.Schauder.SupportedHolder.value v x)
    (oneSubInverse_equation K hK f)
  exact he
theorem smallCoefficientSolutionOperator_bound {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    ‖smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f‖ ≤
      ‖poissonHolderOperator hm hα hα1 R‖ *
        (‖f‖ / (1 - ‖coefficientFeedback hm hα hα1 a ha‖)) := by
  exact ((poissonHolderOperator hm hα hα1 R).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (oneSubInverse_bound _ _ f) (norm_nonneg _))
theorem smallCoefficientSolutionOperator_tendsto_zero {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (hsmall : 2 * ‖a‖ * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    Filter.Tendsto (globalC2Value (smallCoefficientSolutionOperator hm hα hα1 a ha hsmall f))
      (Filter.cocompact _) (nhds 0) := by
  let g := oneSubInverse (coefficientFeedback hm hα hα1 a ha)
    ((norm_coefficientFeedback_le hm hα hα1 a ha).trans_lt hsmall) f
  change Filter.Tendsto (globalC2Value (poissonHolderOperator hm hα hα1 R g)) _ _
  have he : globalC2Value (poissonHolderOperator hm hα hα1 R g) =
      poissonPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value g) := funext (poissonHolderOperator_value hm hα hα1 R g)
  rw [he]
  exact poissonPotential_tendsto_zero hm _ g.continuous g.hasCompactSupport
theorem exists_small_coefficient_solution {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ ε > 0, ∀ (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α),
      (∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) → ‖a‖ < ε →
      ∃ T : SupportedHolder m α R →L[ℝ] GlobalC2Holder m α,
        ∀ f x, laplacian (globalC2Value (T f)) x -
          OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value (T f))) x) = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  let P := poissonHolderOperator hm hα hα1 R
  have hP : 0 < 2 * (‖P‖ + 1) := by positivity
  refine ⟨(2 * (‖P‖ + 1))⁻¹, inv_pos.mpr hP, ?_⟩
  intro a ha hsmall
  have ht : ‖a‖ * (2 * (‖P‖ + 1)) < 1 := by
    have h := mul_lt_mul_of_pos_right hsmall hP
    simpa only [inv_mul_cancel₀ hP.ne'] using h
  have hs : 2 * ‖a‖ * ‖P‖ < 1 := by nlinarith [norm_nonneg a]
  exact ⟨smallCoefficientSolutionOperator hm hα hα1 a ha hs,
    smallCoefficientSolutionOperator_solves hm hα hα1 a ha hs⟩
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
theorem nondivergenceOperator_one_sub {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (fun y => 1 - A y) u x = laplacian u x - nondivergenceOperator A u x := by
  rw [laplacian_sub_nondivergenceOperator]
  rfl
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
theorem smallMatrixSolutionOperator_solves {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
      (globalC2Value (smallMatrixSolutionOperator hm hα hα1 B hB hsmall f)) x = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  rw [nondivergenceOperator_one_sub]
  exact smallCoefficientSolutionOperator_solves hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall) f x
theorem smallMatrixSolutionOperator_tendsto_zero {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (f : SupportedHolder m α R) :
    Tendsto (globalC2Value (smallMatrixSolutionOperator hm hα hα1 B hB hsmall f)) (cocompact _) (𝓝 0) :=
  smallCoefficientSolutionOperator_tendsto_zero hm hα hα1 (matrixCoefficientField B)
    (fun x hx => matrixCoefficientField_zero B x (hB x hx))
    (matrixCoefficient_small hm hα hα1 B hsmall) f
theorem compact_C2_small_coefficient_holder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hPD : ∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (f : SupportedHolder m α R)
    (heq : ∀ x, nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.PDE.Schauder.SupportedHolder.value f x) :
    ∃ U : GlobalC2Holder m α, globalC2Value U = u ∧
      ‖U‖ ≤ ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall‖ * ‖f‖ := by
  let T := smallMatrixSolutionOperator hm hα hα1 B hB hsmall
  refine ⟨T f, ?_, T.le_opNorm f⟩
  apply matrix_uniqueness_at_infinity (by omega) (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) hPD
    (globalC2Value (T f)) u (contDiff_globalC2Value _) hu
  · intro x
    exact (smallMatrixSolutionOperator_solves hm hα hα1 B hB hsmall f x).trans (heq x).symm
  · exact smallMatrixSolutionOperator_tendsto_zero hm hα hα1 B hB hsmall f
  · exact compactSupport_tendsto_zero u huc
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
public def compactC1Holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
@[simp] theorem compactC1Holder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (compactC1Holder f hf hfc hα hα1) x = f x := by
  rfl
public def cutoffCommutatorEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (v w x : E) : ℝ :=
  u x * fderiv ℝ (fderiv ℝ χ) x v w +
  fderiv ℝ χ x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ χ x w
theorem cutoff_hessian_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v w =
      χ x * fderiv ℝ (fderiv ℝ u) x v w + cutoffCommutatorEntry χ u v w x := by
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  simp only [cutoffCommutatorEntry]
  ring
theorem contDiff_cutoffCommutatorEntry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hu : ContDiff ℝ 2 u) (v w : E) :
    ContDiff ℝ 1 (cutoffCommutatorEntry χ u v w) := by
  have hDχ : ContDiff ℝ 2 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have hDDχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hDχ.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (((hu.of_le (by norm_num)).mul
    ((hDDχ.clm_apply contDiff_const).clm_apply contDiff_const)).add
    (((hDχ.of_le (by norm_num)).clm_apply contDiff_const).mul
      (hDu.clm_apply contDiff_const))).add
    ((hDu.clm_apply contDiff_const).mul
      ((hDχ.of_le (by norm_num)).clm_apply contDiff_const))
theorem hasCompactSupport_cutoffCommutatorEntry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχc : HasCompactSupport χ) (v w : E) :
    HasCompactSupport (cutoffCommutatorEntry χ u v w) := by
  have hDD : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x v w) := by
    apply ((hχc.fderiv (𝕜 := ℝ)).fderiv_apply ℝ v).mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx]
    rfl
  exact (hDD.mul_left.add ((hχc.fderiv_apply ℝ v).mul_right)).add
    ((hχc.fderiv_apply ℝ w).mul_left)
theorem nondivergence_cutoff {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => χ y * u y) x =
      χ x * nondivergenceOperator A u x +
        ∑ i, ∑ j, A x i j * cutoffCommutatorEntry χ u
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  unfold nondivergenceOperator
  simp_rw [cutoff_hessian_entry χ u hχ hu, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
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
theorem cutoff_holder_product {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) {α H K M : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχh : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ ^ α)
    (hgh : ∀ x y, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α)
    (hgm : ∀ x, χ x ≠ 0 → ‖g x‖ ≤ M) :
    (∀ x, ‖χ x • g x‖ ≤ M) ∧
    (∀ x y, ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α) := by
  have hone (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb (x y) (hx : χ x ≠ 0) :
      ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α := by
    have he : χ x • g x - χ y • g y =
        χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (H * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · exact mul_le_mul (hone y) (hgh x y) (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hχh x y) (hgm x hx) (norm_nonneg _)
            (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  constructor
  · intro x
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, norm_zero] using hM
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hone x) (hgm x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
  · intro x y
    by_cases hx : χ x = 0
    · by_cases hy : χ y = 0
      · simp only [hx, hy, zero_smul, sub_self, norm_zero]
        positivity
      · simpa only [norm_sub_rev] using hb y x hy
    · exact hb x y hx
public def dilatedDifference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (f : E → F) (x₀ : E) (r : ℝ) (x : E) : F :=
  f x₀ - f (x₀ + r • x)
theorem dilatedDifference_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x y : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x - dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y‖ ≤
      (‖f‖ * r ^ α) * ‖x - y‖ ^ α := by
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by
    rw [smul_sub]
    abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)] at h
  have he' : dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x -
      dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y =
      -(OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)) := by
    unfold dilatedDifference
    abel
  rw [he', norm_neg]
  exact h.trans_eq (by ring)
theorem dilatedDifference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x‖ ≤ (‖f‖ * r ^ α) * ‖x‖ ^ α := by
  simpa only [dilatedDifference, smul_zero, add_zero, sub_self, sub_zero] using
    dilatedDifference_holder hr f x₀ x 0
theorem exists_localized_difference_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ ≤ C * ‖f‖ * r ^ α ∧
        (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨K, hK, hχsup, hχholder⟩ := compact_C1_holder (radialCutoff (E := E) 1)
    ((contDiff_radialCutoff 1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := (1 + K) * (1 + (2 : ℝ) ^ α)
  have hp : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  have hC₂ : 1 + K * (2 : ℝ) ^ α ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro f x₀ r hr
  let H := ‖f‖ * r ^ α
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
  let g := dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r
  have hgm : ∀ x, radialCutoff 1 x ≠ 0 → ‖g x‖ ≤ H * (2 : ℝ) ^ α := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by
      by_contra hh
      exact hx (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
    exact (dilatedDifference_bound hr f x₀ x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx2 hα) hH)
  have hprod := cutoff_holder_product (radialCutoff (E := E) 1) g hH hK.le
    (mul_nonneg hH hp.le) (fun x => ⟨radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x⟩)
    (by simpa only [Real.norm_eq_abs] using hχholder)
    (dilatedDifference_holder hr f x₀) hgm
  have hsup : ∀ x, ‖radialCutoff 1 x • g x‖ ≤ C * H := by
    intro x
    exact (hprod.1 x).trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ hH])
  have hholder : ∀ x y, ‖radialCutoff 1 x • g x - radialCutoff 1 y • g y‖ ≤
      (C * H) * (dist x y) ^ α := by
    intro x y
    rw [dist_eq_norm]
    apply (hprod.2 x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hH]
  have hg : Continuous g := by
    exact continuous_const.sub (f.val.1.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id)))
  let b : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => radialCutoff 1 x • g x) ((contDiff_radialCutoff 1).continuous.smul hg) (C * H) hsup
  let B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hholder
  refine ⟨B, (fun x => rfl), ?_, ?_⟩
  · have hb : ‖b‖ ≤ C * H :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC.le hH) hsup
    calc
      ‖B‖ ≤ max ‖b‖ (C * H) := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (mul_nonneg hC.le hH) hholder
      _ ≤ C * H := max_le hb le_rfl
      _ = _ := by dsimp [H]; ring
  · intro x hx
    change radialCutoff 1 x • g x = 0
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [radialCutoff_zero zero_lt_one (by linarith), zero_smul]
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
theorem second_fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x₀ x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => u (x₀ + L y))) x v w =
      fderiv ℝ (fderiv ℝ u) (x₀ + L x) (L v) (L w) := by
  let φ := fun y => x₀ + L y
  have hφ (y) : HasFDerivAt φ L y := by
    simpa only [zero_add] using (L.hasFDerivAt (x := y)).const_add x₀
  have hφc : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ φ)) := (hu.comp hφc).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ φ) y w) = fun y => fderiv ℝ u (φ y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) (hφ y).differentiableAt, (hφ y).fderiv]
    rfl
  change fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w = _
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (φ y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ φ := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    (hφ x).differentiableAt, (hφ x).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (φ x) (L w) (L v) (hD.differentiable one_ne_zero _)]
theorem nondivergence_dilate {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    nondivergenceOperator (fun y => A (x₀ + r • y)) (fun y => u (x₀ + r • y)) x =
      r ^ 2 * nondivergenceOperator A u (x₀ + r • x) := by
  have hD (v w : EuclideanSpace ℝ (Fin m)) :=
    second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ x v w
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hD
  unfold nondivergenceOperator
  simp_rw [hD]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
public def holderAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
@[simp] theorem holderAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderAffinePullback hα f x₀ r) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) := rfl
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Weak.CalculusWeakDifference ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
public def differenceQuotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • v) - u x)
theorem differenceQuotient_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u w : E → F) (x : E) :
    differenceQuotient v h (fun y => u y + w y) x =
      differenceQuotient v h u x + differenceQuotient v h w x := by
  unfold differenceQuotient
  rw [add_sub_add_comm, smul_add]
theorem differenceQuotient_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (h : ℝ) (u w : E → ℝ) (x : E) :
    differenceQuotient v h (fun y => u y * w y) x =
      u (x + h • v) * differenceQuotient v h w x + differenceQuotient v h u x * w x := by
  simp only [differenceQuotient, smul_eq_mul]
  ring
theorem differenceQuotient_eq_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : E → F) (hu : ContDiff ℝ 1 u) (v x : E) {h : ℝ} (hh : h ≠ 0) :
    differenceQuotient v h u x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ u (x + t • (h • v)) v := by
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • (h • v)) (h • v) t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (h • v)).const_add x
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • (h • v)))
      (h • fderiv ℝ u (x + t • (h • v)) v) t := by
    simpa only [map_smul, Function.comp_def] using!
      (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hc : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((continuous_const.smul hc).intervalIntegrable 0 1)
  simp only [zero_smul, add_zero, one_smul, intervalIntegral.integral_smul] at hi
  unfold differenceQuotient
  rw [← hi, smul_smul, inv_mul_cancel₀ hh, one_smul]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Difference ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem differenceQuotient_neg_step (v : E) (h : ℝ) (u : E → ℝ) (x : E) :
    differenceQuotient v (-h) u x = differenceQuotient v h u (x - h • v) := by
  simp only [differenceQuotient, inv_neg, neg_smul, smul_eq_mul]
  rw [sub_add_cancel]
  simp only [sub_eq_add_neg]
  ring
theorem continuous_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F} (hu : Continuous u) :
    Continuous (differenceQuotient v h u) := by
  exact (hu.comp (continuous_id.add continuous_const) |>.sub hu).const_smul _
theorem contDiff_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : WithTop ℕ∞} (v : E) (h : ℝ) {u : E → F}
    (hu : ContDiff ℝ k u) : ContDiff ℝ k (differenceQuotient v h u) := by
  exact ((hu.comp (contDiff_id.add contDiff_const)).sub hu).const_smul _
theorem fderiv_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F}
    (hu : Differentiable ℝ u) (x w : E) :
    fderiv ℝ (differenceQuotient v h u) x w =
      differenceQuotient v h (fun y ↦ fderiv ℝ u y w) x := by
  have ht : HasFDerivAt (fun y : E ↦ y + h • v) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const _
  have hd := (((hu (x + h • v)).hasFDerivAt.comp x ht).sub
    (hu x).hasFDerivAt).const_smul (h⁻¹)
  change fderiv ℝ (h⁻¹ • ((u ∘ fun y ↦ y + h • v) - u)) x w = _
  rw [hd.fderiv]
  simp [differenceQuotient]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddRightInvariant]
omit [NormedSpace ℝ E] in
theorem integral_translate_pair (a : E) (u φ : E → ℝ) :
    (∫ x, u (x + a) * φ x ∂μ) = ∫ x, u x * φ (x - a) ∂μ := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun x ↦ u x * φ (x - a)) a (μ := μ))
theorem integral_differenceQuotient_mul (v : E) (h : ℝ) (u φ : E → ℝ)
    (hzero : Integrable (fun x ↦ u x * φ x) μ)
    (hshift : Integrable (fun x ↦ u (x + h • v) * φ x) μ) :
    (∫ x, differenceQuotient v h u x * φ x ∂μ) =
      -(∫ x, u x * differenceQuotient v (-h) φ x ∂μ) := by
  have hback : Integrable (fun x ↦ u x * φ (x - h • v)) μ := by
    have ht := (measurePreserving_add_right μ (-(h • v))).integrable_comp_of_integrable hshift
    change Integrable (fun x ↦ u (x + -(h • v) + h • v) * φ (x + -(h • v))) μ at ht
    simpa only [neg_add_cancel_right, sub_eq_add_neg] using ht
  calc
    (∫ x, differenceQuotient v h u x * φ x ∂μ) =
        h⁻¹ * ((∫ x, u (x + h • v) * φ x ∂μ) - ∫ x, u x * φ x ∂μ) := by
      simp only [differenceQuotient, smul_eq_mul, sub_mul, mul_assoc]
      rw [integral_const_mul, integral_sub hshift hzero]
    _ = h⁻¹ * ((∫ x, u x * φ (x - h • v) ∂μ) - ∫ x, u x * φ x ∂μ) := by
      rw [integral_translate_pair]
    _ = -(∫ x, u x * differenceQuotient v (-h) φ x ∂μ) := by
      have heq : (fun x ↦ u x * differenceQuotient v (-h) φ x) =
          fun x ↦ -(h⁻¹) * (u x * φ (x - h • v) - u x * φ x) := by
        funext x
        simp only [differenceQuotient, inv_neg, neg_smul, smul_eq_mul, sub_eq_add_neg]
        ring
      rw [heq, integral_const_mul, integral_sub hback hzero]
      ring
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Pairing ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem integral_differenceQuotient_inner (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (U Φ : X → V)
    (hzero : Integrable (fun x ↦ inner ℝ (U x) (Φ x)) μ)
    (hshift : Integrable (fun x ↦ inner ℝ (U (x + h • v)) (Φ x)) μ) :
    (∫ x, inner ℝ (differenceQuotient v h U x) (Φ x) ∂μ) =
      -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ) := by
  have hback : Integrable (fun x ↦ inner ℝ (U x) (Φ (x - h • v))) μ := by
    have ht := hshift.comp_add_right (-(h • v))
    simpa only [neg_add_cancel_right, sub_eq_add_neg] using ht
  have htrans : (∫ x, inner ℝ (U (x + h • v)) (Φ x) ∂μ) =
      ∫ x, inner ℝ (U x) (Φ (x - h • v)) ∂μ := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun x ↦ inner ℝ (U x) (Φ (x - h • v)))
        (h • v) (μ := μ))
  have heq : (fun x ↦ inner ℝ (U x) (differenceQuotient v (-h) Φ x)) =
      fun x ↦ -(h⁻¹) * (inner ℝ (U x) (Φ (x - h • v)) - inner ℝ (U x) (Φ x)) := by
    funext x
    simp only [differenceQuotient, inv_neg, neg_smul, real_inner_smul_right,
      sub_eq_add_neg, inner_neg_right, inner_add_right]
    ring
  simp only [differenceQuotient, real_inner_smul_left, inner_sub_left]
  rw [integral_const_mul, integral_sub hshift hzero, htrans]
  change _ = -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ)
  rw [heq, integral_const_mul, integral_sub hback hzero]
  ring
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem cellGradient_differenceQuotient (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (differenceQuotient v h u) x =
      differenceQuotient v h (OAI.Analysis.PDE.Variational.cellGradient u) x := by
  ext i
  exact fderiv_differenceQuotient v h hu x (Pi.single i 1)
theorem cellGradient_cutoff_square {η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ η y ^ 2 * u y) x =
      η x ^ 2 • OAI.Analysis.PDE.Variational.cellGradient u x + (2 * η x * u x) • OAI.Analysis.PDE.Variational.cellGradient η x := by
  ext i
  change fderiv ℝ ((fun y ↦ η y ^ 2) * u) x (Pi.single i 1) = _
  rw [(((hη x).hasFDerivAt.pow 2).mul (hu x).hasFDerivAt).fderiv]
  simp
  ring
theorem shifted_weak_equation (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : Differentiable ℝ w)
    (hzero : Integrable (fun x ↦ inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient w x)))
    (hshift : Integrable (fun x ↦ inner ℝ (H (x + h • v)) (OAI.Analysis.PDE.Variational.cellGradient w x)))
    (hweak : (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient (differenceQuotient v (-h) w) x)) =
      ∫ x, f x * differenceQuotient v (-h) w x) :
    (∫ x, inner ℝ (differenceQuotient v h H x) (OAI.Analysis.PDE.Variational.cellGradient w x)) =
      -(∫ x, f x * differenceQuotient v (-h) w x) := by
  rw [integral_differenceQuotient_inner volume v h H (OAI.Analysis.PDE.Variational.cellGradient w) hzero hshift]
  simp_rw [← cellGradient_differenceQuotient v (-h) hw]
  rw [hweak]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.TestSupport ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem hasCompactSupport_differenceQuotient {u : X → ℝ}
    (hu : HasCompactSupport u) (v : X) (h : ℝ) :
    HasCompactSupport (differenceQuotient v h u) := by
  have ht := hu.comp_isClosedEmbedding (Homeomorph.addRight (h • v)).isClosedEmbedding
  have hs := ht.sub hu
  exact hs.comp_left (by simp : h⁻¹ • (0 : ℝ) = 0)
theorem tsupport_differenceQuotient_subset (u : X → ℝ) (v : X) (h : ℝ) :
    tsupport (differenceQuotient v h u) ⊆
      (fun x ↦ x + h • v) ⁻¹' tsupport u ∪ tsupport u := by
  have hs := (tsupport_smul_subset_right (fun _ : X ↦ h⁻¹)
    (fun x ↦ u (x + h • v) - u x)).trans
      (tsupport_sub (fun x ↦ u (x + h • v)) u)
  have ht : tsupport (fun x ↦ u (x + h • v)) =
      (fun x ↦ x + h • v) ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u (Homeomorph.addRight (h • v))
  rwa [ht] at hs
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem hasCompactSupport_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (OAI.Analysis.PDE.Variational.cellGradient u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht
theorem integrable_inner_of_memLp {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure Y}
    {f g : Y → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ inner ℝ (f y) (g y)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
public def WeakDivergenceEquation (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) : Prop :=
  ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) = ∫ x, f x * φ x
theorem WeakDivergenceEquation.differenceQuotient {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w)
    (hΩ : tsupport w ⊆ Ω)
    (hΩshift : (fun x ↦ x + (-h) • v) ⁻¹' tsupport w ⊆ Ω) :
    (∫ x, inner ℝ (differenceQuotient v h H x) (OAI.Analysis.PDE.Variational.cellGradient w x)) =
      -(∫ x, f x * differenceQuotient v (-h) w x) := by
  have hgrad : MemLp (OAI.Analysis.PDE.Variational.cellGradient w) 2 volume :=
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hw.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hws)
  apply shifted_weak_equation v h H f w (hw.differentiable (by simp))
  · exact integrable_inner_of_memLp hH hgrad
  · exact integrable_inner_of_memLp
      (hH.comp_measurePreserving (measurePreserving_add_right volume (h • v))) hgrad
  · apply hweak _ (contDiff_differenceQuotient v (-h) hw)
      (hasCompactSupport_differenceQuotient hws v (-h))
    exact (tsupport_differenceQuotient_subset w v (-h)).trans (union_subset hΩshift hΩ)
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
theorem periodic_weak_solution_compact_test (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω ∩ cellInterior a b) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ x := by
  have hsΩ : tsupport φ ⊆ Ω := fun x hx ↦ (hs hx).1
  have hsc : tsupport φ ⊆ cellInterior a b := fun x hx ↦ (hs hx).2
  let ψ := periodizedTest J a b hL Ω hΩ φ hφ hc hsΩ
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [ae_cellInterior a b] with x hx
      rw [show cellGradient ψ x = cellGradient φ x from
        periodizedTest_gradient_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]
    _ = _ := hu ψ
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      change f x * ψ.val x = f x * φ x
      rw [show ψ.val x = φ x from periodizedTest_eq J a b hL Ω hΩ φ hφ hc hsΩ hsc hx]
public def coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : CellCoordinates m → CellVectors m :=
  cellZeroExtension a b (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val)
theorem memLp_coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) : MemLp (coefficientCellFlux a b Ω P A hA hM hAM u) 2 volume :=
  memLp_cellZeroExtension a b _
theorem coefficientCellFlux_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) :
    coefficientCellFlux a b Ω P A hA hM hAM u =ᵐ[volume]
      (fun x ↦ A x (cellZeroExtension a b u.val x)) := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val)
  filter_upwards [h] with x hx
  by_cases hxc : x∈Icc a b
  · simpa only [coefficientCellFlux, cellZeroExtension, indicator_of_mem hxc] using hx hxc
  · simp [coefficientCellFlux, cellZeroExtension, hxc]
theorem integral_coefficientCellFlux (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) (w : CellCoordinates m → CellVectors m) :
    (∫ x, inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      ∫ x in Icc a b, inner ℝ (A x (u.val x)) (w x) := by
  have hpoint : (fun x ↦ inner ℝ (coefficientCellFlux a b Ω P A hA hM hAM u x) (w x)) =
      (Icc a b).indicator
        (fun x ↦ inner ℝ (OAI.Analysis.PDE.Dirichlet.coefficientLpCLM A hA hM hAM u.val x) (w x)) := by
    funext x
    by_cases hx : x∈Icc a b <;> simp [coefficientCellFlux, cellZeroExtension, hx]
  rw [hpoint, integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [OAI.Analysis.PDE.Dirichlet.coefficientLpCLM_ae A hA hM hAM u.val] with x hx
  rw [hx]
theorem coefficientCellFlux_localEquation (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ ψ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient ψ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * ψ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω ∩ cellInterior a b)
      (coefficientCellFlux a b Ω (coordinatePeriodSet J (b-a)) A hA hM hAM u)
      (cellZeroExtension a b f) := by
  intro φ hφ hc hs
  rw [integral_coefficientCellFlux]
  calc
    _ = ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
      congr 1
      funext x
      exact real_inner_comm _ _
    _ = ∫ x in Icc a b, f x * φ x :=
      periodic_weak_solution_compact_test J a b hL Ω hΩ A f u hu φ hφ hc hs
    _ = _ := by
      simpa only [mul_comm] using (integral_mul_cellZeroExtension a b f φ).symm
theorem exists_periodic_local_weak_solution (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hab : a≤b) (hL : ∀ i∈J, a i<b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hlam : 0<lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)),
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω ∩ cellInterior a b)
        (coefficientCellFlux a b Ω (coordinatePeriodSet J (b-a)) A hA hM hAM u)
        (cellZeroExtension a b f) ∧
      lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  obtain ⟨u, hu, hb⟩ := exists_periodic_weak_solution a b hab Ω
    (coordinatePeriodSet J (b-a)) k hface A hA hM hAM hlam hell f
  exact ⟨u, coefficientCellFlux_localEquation J a b hL Ω hΩ A hA hM hAM f u hu, hb⟩
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ExtensionMap ===
section
open Set Filter _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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
theorem cellZeroExtensionL2_ae (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    cellZeroExtensionL2 a b f =ᵐ[volume] cellZeroExtension a b f :=
  (memLp_cellZeroExtension a b f).coeFn_toLp
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DifferenceBound ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak
theorem norm_unit_interval_integral_sq_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → F) (hf : Continuous f) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc : ConvexOn ℝ univ (fun y : F ↦ ‖y‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hf.intervalIntegrable 0 1).1
    ((hf.norm.pow 2).intervalIntegrable 0 1).1
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem norm_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotient v h u x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2 := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  apply norm_unit_interval_integral_sq_le
  exact ((hu.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
theorem norm_differenceQuotient_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h M : ℝ} (hh : h ≠ 0)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (h • v))‖ ≤ M) :
    ‖differenceQuotient v h u x‖ ≤ M * ‖v‖ := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ M * ‖v‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact ((fderiv ℝ u _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM t ht') (norm_nonneg v))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]
omit [SecondCountableTopology E] in
theorem lintegral_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let H : E → ℝ → ℝ := fun x t ↦ ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2
  have hH : Continuous (fun z : E × ℝ ↦ H z.1 z.2) := by
    exact (((hu.continuous_fderiv one_ne_zero).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply
      continuous_const).norm.pow 2
  have hpoint (x : E) : ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (H x t) ∂ν := by
    have hc : Continuous (H x) := hH.comp (continuous_const.prodMk continuous_id)
    have hi : Integrable (H x) ν := (hc.intervalIntegrable (μ := volume) 0 1).1
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
    rw [← he]
    apply ENNReal.ofReal_le_ofReal
    simpa only [H, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      norm_differenceQuotient_sq_le u hu v x hh
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (H x t) ∂ν ∂μ := lintegral_mono hpoint
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (H x t) ∂μ ∂ν :=
      lintegral_lintegral_swap hH.measurable.ennreal_ofReal.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
      have he (t : ℝ) : (∫⁻ x, ENNReal.ofReal (H x t) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
        exact lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2))
          (t • (h • v))
      simp only [he, lintegral_const]
      simp [ν]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.L2 ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [μ.IsAddRightInvariant]
public def translateL2 (a : X) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ x + a)
    (measurePreserving_add_right μ a)).toContinuousLinearMap
public def differenceQuotientL2 (v : X) (h : ℝ) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  h⁻¹ • (translateL2 μ (h • v) - ContinuousLinearMap.id ℝ (Lp V 2 μ))
omit [NormedSpace ℝ X] in
theorem coe_translateL2 (a : X) (u : Lp V 2 μ) :
    translateL2 μ a u =ᵐ[μ] fun x ↦ u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ a)
omit [NormedSpace ℝ X] in
theorem norm_translateL2 (a : X) (u : Lp V 2 μ) : ‖translateL2 μ a u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_add_right μ a)
theorem coe_differenceQuotientL2 (v : X) (h : ℝ) (u : Lp V 2 μ) :
    differenceQuotientL2 μ v h u =ᵐ[μ] differenceQuotient v h u := by
  change (h⁻¹ • (translateL2 μ (h • v) u - u) : Lp V 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul h⁻¹ (translateL2 μ (h • v) u - u),
    Lp.coeFn_sub (translateL2 μ (h • v) u) u, coe_translateL2 μ (h • v) u] with x hx hy hz
  simp only [Pi.smul_apply, Pi.sub_apply] at hx hy
  rw [hx, hy, hz]
  rfl
theorem norm_differenceQuotientL2_le (v : X) (h : ℝ) (u : Lp V 2 μ) :
    ‖differenceQuotientL2 μ v h u‖ ≤ (2 * |h⁻¹|) * ‖u‖ := by
  change ‖h⁻¹ • (translateL2 μ (h • v) u - u)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have ht := norm_sub_le (translateL2 μ (h • v) u) u
  rw [norm_translateL2] at ht
  nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg h⁻¹)]
theorem memLp_differenceQuotient (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) : MemLp (differenceQuotient v h u) 2 μ :=
  ((hu.comp_measurePreserving (measurePreserving_add_right μ (h • v))).sub hu).const_smul h⁻¹
theorem differenceQuotientL2_toLp (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) :
    differenceQuotientL2 μ v h (hu.toLp u) =
      (memLp_differenceQuotient μ v h hu).toLp (differenceQuotient v h u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    hu.coeFn_toLp
  filter_upwards [coe_differenceQuotientL2 μ v h (hu.toLp u), hu.coeFn_toLp, ht,
    (memLp_differenceQuotient μ v h hu).coeFn_toLp]
    with x hx hy hz hw
  rw [hx, hw]
  simp only [differenceQuotient, hy, hz]
variable [CompleteSpace V] [SFinite μ]
  [SecondCountableTopology X]
omit [SecondCountableTopology X] in
theorem norm_differenceQuotientL2_smooth_le {u : X → V}
    (hu : ContDiff ℝ 1 u) (hu2 : MemLp u 2 μ) (v : X) {h : ℝ} (hh : h ≠ 0)
    (hd2 : MemLp (fun x ↦ fderiv ℝ u x v) 2 μ) :
    ‖differenceQuotientL2 μ v h (hu2.toLp u)‖ ≤
      ‖hd2.toLp (fun x ↦ fderiv ℝ u x v)‖ := by
  let hq := memLp_differenceQuotient μ v h hu2
  have hqs : Integrable (fun x ↦ ‖differenceQuotient v h u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hds : Integrable (fun x ↦ ‖fderiv ℝ u x v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hd2.aestronglyMeasurable).mp hd2
  have he := lintegral_differenceQuotient_sq_le μ u hu v hh
  rw [← ofReal_integral_eq_lintegral_ofReal hqs (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hds (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)] at he
  have hi := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)).mp he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [differenceQuotientL2_toLp, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral,
    OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  exact hi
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
theorem smoothH1Pair_mem_H1Zero {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hΩ : tsupport u ⊆ Ω) : smoothH1Pair u hu hs ∈ H1Zero Ω :=
  subset_closure ⟨u, hu, hs, hΩ, rfl⟩
theorem smoothH1Pair_difference_bound (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (j : Fin (m + 1))
    {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h (smoothH1Pair u hu hs).1‖ ≤
      ‖(smoothH1Pair u hu hs).2‖ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdc : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu1 (Pi.single j 1)
  have hds : HasCompactSupport du := hs.fderiv_apply (𝕜 := ℝ) _
  have hd : MemLp du 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
    (OAI.Analysis.PDE.Variational.continuous_cellGradient hu1).memLp_of_hasCompactSupport (hasCompactSupport_cellGradient hs)
  refine (norm_differenceQuotientL2_smooth_le volume hu1
    (hu.continuous.memLp_of_hasCompactSupport hs) (Pi.single j 1) hh hd).trans ?_
  change ‖hd.toLp du‖ ≤ ‖hg.toLp (OAI.Analysis.PDE.Variational.cellGradient u)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2
theorem H1Zero.difference_bound {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h p.1‖ ≤ ‖p.2‖ := by
  have hc : IsClosed {q : H1Pair m |
      ‖differenceQuotientL2 volume (Pi.single j 1) h q.1‖ ≤ ‖q.2‖} :=
    isClosed_le (((differenceQuotientL2 volume (Pi.single j 1) h).continuous.comp
      continuous_fst).norm) continuous_snd.norm
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, _, rfl⟩
  exact smoothH1Pair_difference_bound u hu hs j hh
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Multiplier ===
section
noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type*} [MeasurableSpace X]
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
theorem fieldMultiplierCLM_ae (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u : Lp E 2 μ) :
    fieldMultiplierCLM A hA hM u =ᵐ[μ] fun x ↦ A x (u x) :=
  fieldMultiplier_ae A hA hM u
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
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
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
theorem cutoffL2_ae (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp V 2 μ) :
    cutoffL2 η hη hM u =ᵐ[μ] fun x ↦ η x • u x := by
  exact fieldMultiplierCLM_ae _ _ _ _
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
theorem vectorProductL2_ae (g : X → V) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hM u =ᵐ[μ] fun x ↦ u x • g x := by
  exact fieldMultiplierCLM_ae _ _ _ _
variable {m : ℕ}
public def cutoffH1Pair (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    H1Pair m →L[ℝ] H1Pair m :=
  ((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK).comp
        (ContinuousLinearMap.fst ℝ _ _))
theorem cutoffH1Pair_value_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).1 =ᵐ[volume] fun x ↦ η x * p.1 x :=
  cutoffL2_ae η hη.continuous hM p.1
theorem cutoffH1Pair_gradient_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).2 =ᵐ[volume]
      fun x ↦ η x • p.2 x + p.1 x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  change cutoffL2 η hη.continuous hM p.2 +
    vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1 =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (cutoffL2 η hη.continuous hM p.2)
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1),
    cutoffL2_ae η hη.continuous hM p.2,
    vectorProductL2_ae (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1] with x hx hy hz
  rw [hx]
  simp only [Pi.add_apply, hy, hz]
theorem cellGradient_mul {η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ η y * u y) x =
      η x • OAI.Analysis.PDE.Variational.cellGradient u x + u x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  ext i
  change fderiv ℝ (η * u) x (Pi.single i 1) = _
  rw [((hη x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
  simp
theorem cutoffH1Pair_smooth (η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (smoothH1Pair u hu hs) =
      smoothH1Pair (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_value_ae η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs,
      smoothH1Pair_value_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left] with x hx hy hz
    rw [hx, hy, hz]
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_gradient_ae η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs, smoothH1Pair_gradient_ae u hu hs,
      smoothH1Pair_gradient_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left]
      with x hx hy hz hw
    rw [hx, hy, hz, hw, cellGradient_mul (hη.differentiable (by simp)) (hu.differentiable (by simp))]
theorem H1Zero.cutoff {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hsupport : tsupport η ∩ Ω ⊆ Ω') :
    cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m |
      cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [cutoffH1Pair_smooth η u hη hu hs hM hK]
  apply smoothH1Pair_mem_H1Zero
  intro x hx
  exact hsupport ⟨tsupport_mul_subset_left hx, hΩ (tsupport_mul_subset_right hx)⟩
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
theorem periodicH1Pair_value_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).1 =ᵐ[volume] cellZeroExtension a b (periodicValue a b Ω P u) :=
  cellZeroExtensionL2_ae a b _
theorem periodicH1Pair_gradient_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω P) :
    (periodicH1Pair a b Ω P u).2 =ᵐ[volume] cellZeroExtension a b u.val :=
  cellZeroExtensionL2_ae a b _
theorem cellZeroExtension_cellToL2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    cellZeroExtensionL2 a b (cellToL2 a b f hf) =ᵐ[volume] (Icc a b).indicator f := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp (memLp_continuous_cell a b hf).coeFn_toLp
  filter_upwards [cellZeroExtensionL2_ae a b (cellToL2 a b f hf), h] with x hx hy
  rw [hx]
  by_cases hxc : x∈Icc a b
  · simpa only [cellZeroExtension, indicator_of_mem hxc, cellToL2] using hy hxc
  · simp [cellZeroExtension, hxc]
theorem periodicH1Pair_test_value_ae (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).1 =ᵐ[volume]
      (Icc a b).indicator u.val := by
  change cellZeroExtensionL2 a b (periodicValue a b Ω P (periodicTestEmbedding a b Ω P u)) =ᵐ[volume] _
  rw [periodicValue_test a b hab Ω P k hface]
  exact cellZeroExtension_cellToL2 a b u.val (periodicTest_contDiff u).continuous
theorem periodicH1Pair_test_gradient_ae (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) (u : PeriodicTests Ω P) :
    (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)).2 =ᵐ[volume]
      (Icc a b).indicator (cellGradient u.val) :=
  cellZeroExtension_cellToL2 a b _ (continuous_cellGradient (periodicTest_contDiff_one u))
theorem cellGradient_zero_off_tsupport {η : CellCoordinates m → ℝ} {x : CellCoordinates m}
    (hx : x∉tsupport η) : cellGradient η x = 0 := by
  ext i
  simp [cellGradient_apply, fderiv_of_notMem_tsupport ℝ hx]
theorem cutoff_periodicH1Pair_test (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (u : PeriodicTests Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)) =
      OAI.Analysis.PDE.Weak.smoothH1Pair (fun x ↦ η x * u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_value_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz
    rw [hx, hy, hz]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have he : η x=0 := by
        by_contra hne
        exact hxc (hcell (subset_tsupport _ hne))
      simp [hxc, he]
  · apply Lp.ext
    filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK
      (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P u)),
      periodicH1Pair_test_value_ae a b hab Ω P k hface u,
      periodicH1Pair_test_gradient_ae a b Ω P u,
      OAI.Analysis.PDE.Weak.smoothH1Pair_gradient_ae (fun x ↦ η x*u.val x) (hη.mul (periodicTest_contDiff u)) hc.mul_right]
      with x hx hy hz hw
    rw [hx, hy, hz, hw,
      OAI.Analysis.PDE.Weak.cellGradient_mul (hη.differentiable (by simp)) ((periodicTest_contDiff u).differentiable (by simp))]
    by_cases hxc : x∈Icc a b
    · simp [hxc]
    · have hout : x∉tsupport η := fun h ↦ hxc (hcell h)
      have he : η x=0 := by
        by_contra hne
        exact hout (subset_tsupport _ hne)
      simp [hxc, he, cellGradient_zero_off_tsupport hout]
theorem cutoff_periodicH1Pair_mem_H1Zero (a b : CellCoordinates m) (hab : a≤b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η ⊆ Icc a b)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    {Ω' : Set (CellCoordinates m)} (hΩ' : tsupport η ⊆ Ω') (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (periodicH1Pair a b Ω P u) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω' := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (periodicH1Pair a b Ω P v) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s := Set.range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t, rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t)) ∈ OAI.Analysis.PDE.Weak.H1Zero Ω'
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero
  exact fun x hx ↦ hΩ' (tsupport_mul_subset_left hx)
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
theorem weakEquation_congr_on {Ω Ω' : Set (CellCoordinates m)}
    {H H' : CellCoordinates m → CellVectors m} {f f' : CellCoordinates m → ℝ}
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f) (hsub : Ω'⊆Ω)
    (hH : ∀ᵐ x ∂volume, x∈Ω' → H' x=H x)
    (hf : ∀ᵐ x ∂volume, x∈Ω' → f' x=f x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω' H' f' := by
  intro φ hφ hc hs
  calc
    _ = ∫ x, inner ℝ (H x) (cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have ht : x∉tsupport φ := fun ht ↦ hxo (hs ht)
        rw [cellGradient_zero_off_tsupport ht]
        simp
    _ = ∫ x, f x * φ x := hweak φ hφ hc (hs.trans hsub)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      by_cases hxo : x∈Ω'
      · rw [hx hxo]
      · have hzero : φ x=0 := by
          by_contra hne
          exact hxo (hs (subset_tsupport _ hne))
        simp only [hzero, mul_zero]
theorem cellGradient_eq_zero_of_eq_one {Ω : Set (CellCoordinates m)} (hΩ : IsOpen Ω)
    {η : CellCoordinates m → ℝ} (hη : ∀ x∈Ω, η x=1)
    {x : CellCoordinates m} (hx : x∈Ω) : cellGradient η x=0 := by
  have heq : η =ᶠ[𝓝 x] (fun _ ↦ (1:ℝ)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hη y hy
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq, WithLp.ofLp_zero, Pi.zero_apply]
  exact congrArg (fun L : CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1))
    (hasFDerivAt_const (c := (1:ℝ)) x).fderiv
theorem cutoffH1Pair_eq_on (Ω : Set (CellCoordinates m)) (hΩ : IsOpen Ω)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (hone : ∀ x∈Ω, η x=1) (p : OAI.Analysis.PDE.Weak.H1Pair m) :
    ∀ᵐ x ∂volume, x∈Ω →
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).1 x=p.1 x ∧
      (OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).2 x=p.2 x := by
  filter_upwards [OAI.Analysis.PDE.Weak.cutoffH1Pair_value_ae η hη hM hK p,
    OAI.Analysis.PDE.Weak.cutoffH1Pair_gradient_ae η hη hM hK p] with x hv hg
  intro hx
  rw [hv, hg, hone x hx, cellGradient_eq_zero_of_eq_one hΩ hone hx]
  simp
theorem weakEquation_cutoff {Ω Ω' : Set (CellCoordinates m)} (hΩ' : IsOpen Ω')
    (hsub : Ω'⊆Ω) (p : OAI.Analysis.PDE.Weak.H1Pair m)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : CellCoordinates m → ℝ)
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (η : CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x|≤M) (hK : ∀ x, ‖cellGradient η x‖≤K)
    (hone : ∀ x∈Ω', η x=1) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω'
      (fun x ↦ A x ((OAI.Analysis.PDE.Weak.cutoffH1Pair η hη hM hK p).2 x)) f := by
  apply weakEquation_congr_on hweak hsub
  · filter_upwards [cutoffH1Pair_eq_on Ω' hΩ' η hη hM hK hone p] with x hx
    intro hxo
    rw [(hx hxo).2]
  · exact Filter.Eventually.of_forall fun _ _ ↦ rfl
theorem periodicH1Pair_equation {a b : CellCoordinates m} {Ω P : Set (CellCoordinates m)}
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (u : PeriodicH10 a b Ω P) (f : CellCoordinates m → ℝ)
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior a b)
      (coefficientCellFlux a b Ω P A hA hM hAM u) f) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior a b)
      (fun x ↦ A x ((periodicH1Pair a b Ω P u).2 x)) f := by
  apply weakEquation_congr_on hweak Subset.rfl
  · filter_upwards [periodicH1Pair_gradient_ae a b Ω P u,
      coefficientCellFlux_ae a b Ω P A hA hM hAM u] with x hx hy
    intro _
    rw [hx, hy]
  · exact Filter.Eventually.of_forall fun _ _ ↦ rfl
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
theorem smooth_test_decomposition {ι : Type*}
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hcover : tsupport φ ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, ∃ ψ : s→CellCoordinates m→ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i)⊆U i) ∧
      φ=fun x ↦ ∑ i, ψ i x := by
  classical
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i:s, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,CellCoordinates m)) (isClosed_tsupport φ) (fun i:s ↦ U i) (fun i ↦ hU i) hcover'
  let ψ : s→CellCoordinates m→ℝ := fun i x ↦ ρ i x*φ x
  refine ⟨s,ψ,?_,?_⟩
  · intro i
    have hi : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact ⟨hi.mul hφ,hc.mul_left,(tsupport_mul_subset_left).trans (hρ i)⟩
  · funext x
    change φ x=∑ i:s, ρ i x*φ x
    rw [← Finset.sum_mul]
    by_cases hx : φ x=0
    · simp only [hx,mul_zero]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hx)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum,one_mul]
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
theorem integrable_test_pairing {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} (hH : LocallyIntegrableOn H Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient φ x)) volume := by
  have hi := hH.integrableOn_compact_subset hs hc
  have hg := continuous_cellGradient (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hon : IntegrableOn (fun x ↦ inner ℝ (H x) (cellGradient φ x)) (tsupport φ) := by
    apply (hi.norm.mul_const C).mono'
      (hi.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  by_contra hnot
  exact hx (by simp [cellGradient_zero_off_tsupport hnot])
theorem integrable_test_load {Ω : Set (CellCoordinates m)}
    {f : CellCoordinates m→ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (φ : CellCoordinates m→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x ↦ f x*φ x) volume := by
  have hi := hf.integrableOn_compact_subset hs hc
  have hon := hi.mul_continuousOn hφ.continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  exact subset_tsupport φ ((mul_ne_zero_iff.mp hx).2)
theorem cellGradient_sum {ι : Type*} [Fintype ι]
    (ψ : ι→CellCoordinates m→ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i)) (x : CellCoordinates m) :
    cellGradient (fun y ↦ ∑ i, ψ i y) x = ∑ i, cellGradient (ψ i) x := by
  ext j
  simp only [cellGradient_apply, fderiv_fun_sum (fun i _ ↦ hψ i x)]
  simp
theorem weakEquation_of_open_cover {ι : Type*} {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (U : ι→Set (CellCoordinates m)) (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, U i⊆Ω) (hcover : Ω⊆⋃ i,U i)
    (hweak : ∀ i, OAI.Analysis.PDE.Weak.WeakDivergenceEquation (U i) H f) : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  classical
  intro φ hφ hc hs
  obtain ⟨s,ψ,hψ,heq⟩ := smooth_test_decomposition U hU φ hφ hc (hs.trans hcover)
  have hgrad (x : CellCoordinates m) : cellGradient φ x=∑ i, cellGradient (ψ i) x := by
    rw [heq]
    exact cellGradient_sum ψ (fun i ↦ (hψ i).1.differentiable (by simp)) x
  have hi (i : s) : Integrable (fun x ↦ inner ℝ (H x) (cellGradient (ψ i) x)) volume :=
    integrable_test_pairing hH _ (hψ i).1 (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  have hj (i : s) : Integrable (fun x ↦ f x*ψ i x) volume :=
    integrable_test_load hf _ (hψ i).1.continuous (hψ i).2.1 ((hψ i).2.2.trans (hsub i))
  calc
    _ = ∫ x, ∑ i:s, inner ℝ (H x) (cellGradient (ψ i) x) := by
      congr 1
      funext x
      rw [hgrad]
      exact inner_sum Finset.univ (fun i:s ↦ cellGradient (ψ i) x) (H x)
    _ = ∑ i:s, ∫ x, inner ℝ (H x) (cellGradient (ψ i) x) :=
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ hi i)
    _ = ∑ i:s, ∫ x, f x*ψ i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact hweak i _ (hψ i).1 (hψ i).2.1 (hψ i).2.2
    _ = ∫ x, ∑ i:s, f x*ψ i x := (MeasureTheory.integral_finsetSum _ (fun i _ ↦ hj i)).symm
    _ = _ := by
      congr 1
      funext x
      rw [← Finset.mul_sum,← congrFun heq x]
theorem weakEquation_of_local {Ω : Set (CellCoordinates m)}
    {H : CellCoordinates m→CellVectors m} {f : CellCoordinates m→ℝ}
    (hH : LocallyIntegrableOn H Ω volume) (hf : LocallyIntegrableOn f Ω volume)
    (hloc : ∀ x∈Ω, ∃ U, IsOpen U ∧ x∈U ∧ U⊆Ω ∧ OAI.Analysis.PDE.Weak.WeakDivergenceEquation U H f) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω H f := by
  choose U hU hmem hsub hweak using fun x:Ω ↦ hloc x x.property
  apply weakEquation_of_open_cover hH hf U hU hsub _ hweak
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CompletionIsometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {T H K : Type*} [AddCommGroup T] [Module ℝ T]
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
@[simp] theorem completionIsometry_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (t : T) :
    completionIsometry g h hnorm (testGradient g t)=testGradient h t :=
  completionMap_test g h (fun t ↦ (hnorm t).le) t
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
theorem periodicStrip_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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
theorem integral_transverseBox_indicator_strip {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (f : CellCoordinates m→H) :
    (∫ x in periodicStrip J a (b-a), (transverseBox J a b).indicator f x) =
      ∫ x in Icc a b, f x := by
  rw [integral_indicator (measurableSet_transverseBox J a b),
    Measure.restrict_restrict (measurableSet_transverseBox J a b),
    Measure.restrict_congr_set (transverseBox_inter_periodicStrip_ae J a b)]
theorem periodic_cell_integral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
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
@[simp] theorem periodicCellIsometry_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (u : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ u)=
      periodicTestEmbedding c d Ω _ u := by
  apply completionIsometry_test
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellEquation ===
section
open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem testGradientMap_ae (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (φ : PeriodicTests Ω P) :
    (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)] cellGradient φ :=
  (memLp_continuous_cell a b (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp
public def testCoefficientPairing (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ)).comp
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
theorem testCoefficientPairing_eq (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ : PeriodicTests Ω P) (u : PeriodicH10 a b Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ u =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  calc
    _ = OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM (testGradientMap a b Ω P φ) u.val := rfl
    _ = ∫ x in Icc a b, inner ℝ (testGradientMap a b Ω P φ x) (A x (u.val x)) :=
      OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [testGradientMap_ae a b Ω P φ] with x hx
      rw [hx]
theorem testCoefficientPairing_test (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0≤M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (φ ψ : PeriodicTests Ω P) :
    testCoefficientPairing a b Ω P A hA hM hAM φ (periodicTestEmbedding a b Ω P ψ) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (cellGradient ψ x)) := by
  rw [testCoefficientPairing_eq]
  apply integral_congr_ae
  filter_upwards [testGradientMap_ae a b Ω P ψ] with x hx
  change inner ℝ (cellGradient φ x) (A x (testGradientMap a b Ω P ψ x)) = _
  rw [hx]
theorem periodicCellIsometry_pairing
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x)) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let F := testCoefficientPairing c d Ω _ A hAc hN hAN φ
  let G := testCoefficientPairing a b Ω _ A hAa hM hAM φ
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (F.continuous.comp T.continuous) G.continuous (funext fun ψ ↦ by
      simp only [Function.comp_apply]
      change testCoefficientPairing c d Ω _ A hAc hN hAN φ
        (periodicCellIsometry J a b c d hL hlen ha hb Ω (periodicTestEmbedding a b Ω _ ψ)) =
        testCoefficientPairing a b Ω _ A hAa hM hAM φ (periodicTestEmbedding a b Ω _ ψ)
      rw [periodicCellIsometry_test, testCoefficientPairing_test, testCoefficientPairing_test]
      apply (periodic_cell_integral_eq J a b c d hL hlen ha hb _ _).symm
      intro z x
      rw [hAp, cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩),
        cellGradient_periodic (ψ.property.2.2 _ ⟨z,rfl⟩)])
  have hu := congrFun heq u
  change testCoefficientPairing c d Ω _ A hAc hN hAN φ (T u) =
    testCoefficientPairing a b Ω _ A hAa hM hAM φ u at hu
  simpa only [testCoefficientPairing_eq] using hu
theorem periodicCellIsometry_weak_test
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x)
    (φ : PeriodicTests Ω (coordinatePeriodSet J (b-a))) :
    (∫ x in Icc c d, inner ℝ (cellGradient φ x)
      (A x ((periodicCellIsometry J a b c d hL hlen ha hb Ω u).val x))) =
      ∫ x in Icc c d, f x*φ.val x := by
  rw [periodicCellIsometry_pairing J a b c d hL hlen ha hb Ω A hAa hAc hM hN hAM hAN hAp,
    hu φ]
  apply periodic_cell_integral_eq J a b c d hL hlen ha hb
  intro z x
  rw [hfp, φ.property.2.2 _ ⟨z,rfl⟩]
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
theorem coordinateWrap_eq_add_shift (J : Finset (Fin (m+1))) (a L x : CellCoordinates m) :
    coordinateWrap J a L x =
      x+coordinatePeriodShift J L (fun i ↦ -⌊(x i-a i)/L i⌋) := by
  ext i
  by_cases hi : i∈J
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi, sub_eq_add_neg]
  · change (if i∈J then _ else _) = x i+(if hi : i∈J then _ else _)
    simp [hi]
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
public def periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) : CellCoordinates m→H :=
  f ∘ coordinateWrap J a (b-a)
theorem stronglyMeasurable_periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    StronglyMeasurable (periodicRepresentative J a b f) :=
  (Lp.stronglyMeasurable f).comp_measurable (measurable_coordinateWrap J a (b-a))
theorem periodicRepresentative_periodic {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) (z : J→ℤ) (x : CellCoordinates m) :
    periodicRepresentative J a b f (x+coordinatePeriodShift J (b-a) z)=
      periodicRepresentative J a b f x := by
  simp only [periodicRepresentative,Function.comp_apply,
    coordinateWrap_periodic J a (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))]
public def periodicCellPullback {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i) :
    Lp H 2 (volume.restrict (Icc a b)) →L[ℝ] Lp H 2 (volume.restrict (Icc c d)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (coordinateWrap J a (b-a))
    (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)).toContinuousLinearMap
theorem periodicCellPullback_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    periodicCellPullback J a b c d hL hlen ha hb f =ᵐ[volume.restrict (Icc c d)]
      periodicRepresentative J a b f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)
theorem periodicCellPullback_continuous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : CellCoordinates m→H) (hf : Continuous f)
    (hp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x) :
    periodicCellPullback J a b c d hL hlen ha hb (cellToL2 a b f hf)=cellToL2 c d f hf := by
  apply Lp.ext
  have hmap := measurePreserving_coordinateWrap J a b c d hL hlen ha hb
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb (cellToL2 a b f hf),
    hmap.quasiMeasurePreserving.ae (memLp_continuous_cell a b hf).coeFn_toLp,
    (memLp_continuous_cell c d hf).coeFn_toLp] with x hx hy hz
  rw [hx]
  change cellToL2 c d f hf x=f x at hz
  rw [hz]
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f x
  change cellToL2 a b f hf (coordinateWrap J a (b-a) x)=f (coordinateWrap J a (b-a) x) at hy
  rw [hy,coordinateWrap_eq_add_shift,hp]
theorem periodicCellIsometry_gradient_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    (periodicCellIsometry J a b c d hL hlen ha hb Ω u).val =
      periodicCellPullback J a b c d hL hlen ha hb u.val := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := CellVectors m) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    (continuous_subtype_val.comp T.continuous) (B.continuous.comp continuous_subtype_val)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)).val = _
      rw [periodicCellIsometry_test]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb
        (cellGradient φ) (continuous_cellGradient (periodicTest_contDiff_one φ))
        (fun z x ↦ cellGradient_periodic (φ.property.2.2 _ ⟨z,rfl⟩) x)).symm)
  exact congrFun heq u
theorem periodicCellIsometry_value_pullback
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u) =
      periodicCellPullback J a b c d hL hlen ha hb (periodicValue a b Ω _ u) := by
  let T := periodicCellIsometry J a b c d hL hlen ha hb Ω
  let B := periodicCellPullback (H := ℝ) J a b c d hL hlen ha hb
  have heq := (denseRange_periodicTestEmbedding a b Ω (coordinatePeriodSet J (b-a))).equalizer
    ((periodicValue c d Ω _).continuous.comp T.continuous)
    (B.continuous.comp (periodicValue a b Ω _).continuous)
    (funext fun φ ↦ by
      simp only [Function.comp_apply]
      change periodicValue c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω
        (periodicTestEmbedding a b Ω _ φ)) = _
      rw [periodicCellIsometry_test,periodicValue_test c d hcd Ω _ k hface',
        periodicValue_test a b hab Ω _ k hface]
      exact (periodicCellPullback_continuous J a b c d hL hlen ha hb φ.val
        (periodicTest_contDiff φ).continuous (fun z x ↦ φ.property.2.2 _ ⟨z,rfl⟩ x)).symm)
  exact congrFun heq u
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ShiftedGeometry ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem coordinatePeriodShift_not_mem (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (z : J→ℤ) {i : Fin (m+1)} (hi : i∉J) : coordinatePeriodShift J L z i=0 := by
  change (if hi : i∈J then (z ⟨i,hi⟩:ℝ)*L i else 0)=0
  simp [hi]
theorem exists_translate_in_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m) (hx : x∈transverseBox J a b) :
    ∃ z : J→ℤ, x+coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  let z : J→ℤ := fun i ↦
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose
  have hz (i : J) : a i ≤ (z i:ℝ)*(b i-a i)+x i ∧
      (z i:ℝ)*(b i-a i)+x i<a i+(b i-a i) :=
    (unique_integer_shift (a i) (x i) (b i-a i) (sub_pos.mpr (hL i i.property))).choose_spec.1
  refine ⟨z, ?_, ?_⟩ <;> intro i <;> by_cases hi : i∈J
  · simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_comm] using (hz ⟨i,hi⟩).1
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).1
  · have h := (hz ⟨i,hi⟩).2.le
    simpa only [Pi.add_apply, coordinatePeriodShift_apply J (b-a) z ⟨i,hi⟩,
      Pi.sub_apply, add_sub_cancel, add_comm] using h
  · simpa only [Pi.add_apply, coordinatePeriodShift_not_mem J (b-a) z hi, add_zero] using (hx i hi).2
theorem coordinate_translate_mem_iff (J : Finset (Fin (m+1))) (L : CellCoordinates m)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J L z ∈ Ω → x∈Ω)
    (z : J→ℤ) (x : CellCoordinates m) :
    x+coordinatePeriodShift J L z ∈ Ω ↔ x∈Ω := by
  refine ⟨hΩ z x, ?_⟩
  intro hx
  apply hΩ (-z) (x+coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx
theorem face_condition_shifted_cell (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z ∈ Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω) :
    ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω := by
  intro y hy hyo
  let x : CellCoordinates m := k.insertNth (d k) y
  have hx : x∈transverseBox J a b := by
    intro i hi
    by_cases hik : i=k
    · subst i
      simp only [x, Fin.insertNth_apply_same, hb k hk]
      exact ⟨hab k,le_rfl⟩
    · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hik
      simpa only [x, Fin.insertNth_apply_succAbove, Function.comp_apply, ha _ hi, hb _ hi] using
        And.intro (hy.1 j) (hy.2 j)
  obtain ⟨z,hz⟩ := exists_translate_in_cell J a b hL x hx
  let w := x+coordinatePeriodShift J (b-a) z
  have hwk : w k=b k := by
    simp [w,x,coordinatePeriodShift_not_mem J (b-a) z hk,hb k hk]
  have hy' : (fun i ↦ w (k.succAbove i)) ∈ Icc (a∘k.succAbove) (b∘k.succAbove) :=
    ⟨fun i ↦ hz.1 _,fun i ↦ hz.2 _⟩
  have hw : w∈Ω := (coordinate_translate_mem_iff J (b-a) Ω hΩ z x).mpr hyo
  apply hface _ hy'
  convert hw using 1
  ext i
  by_cases hi : i=k
  · subst i
    simpa using hwk.symm
  · obtain ⟨j,rfl⟩ := i.exists_succAbove_eq hi
    simp
theorem exists_centered_periodic_cell (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hab : a≤b) (hL : ∀ i∈J, a i<b i) (x : CellCoordinates m)
    (hx : ∀ i, i∉J → a i<x i ∧ x i<b i) :
    ∃ c d : CellCoordinates m, c≤d ∧ d-c=b-a ∧
      (∀ i, i∉J → c i=a i) ∧ (∀ i, i∉J → d i=b i) ∧ x∈cellInterior c d := by
  let c : CellCoordinates m := fun i ↦ if i∈J then x i-(b i-a i)/2 else a i
  let d : CellCoordinates m := fun i ↦ if i∈J then x i+(b i-a i)/2 else b i
  refine ⟨c,d,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,if_pos hi]
      have := hL i hi
      linarith
    · simpa only [c,d,if_neg hi] using hab i
  · ext i
    by_cases hi : i∈J <;> simp [c,d,hi]
  · intro i hi; simp only [c,if_neg hi]
  · intro i hi; simp only [d,if_neg hi]
  · intro i
    by_cases hi : i∈J
    · simp only [c,d,if_pos hi]
      have := hL i hi
      constructor <;> linarith
    · simpa only [c,d,if_neg hi] using hx i hi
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
theorem periodicRepresentative_equation_on_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hAa : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAc : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖≤M)
    (hAN : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤N)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : CellCoordinates m→ℝ) (hf : MemLp f 2 (volume.restrict (Icc c d)))
    (hfp : ∀ z x, f (x+coordinatePeriodShift J (b-a) z)=f x)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
      (fun x ↦ A x (periodicRepresentative J a b u.val x)) f := by
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  have hv : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (v.val x))) =
        ∫ x in Icc c d, hf.toLp f x*φ.val x := by
    intro φ
    rw [periodicCellIsometry_weak_test J a b c d hL hlen ha hb Ω A hAa hAc hM hN
      hAM hAN hAp f hfp u hu]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hLc : ∀ i∈J, c i<d i := by
    intro i hi
    have heq := congrFun hlen i
    simp only [Pi.sub_apply] at heq
    linarith [hL i hi]
  have hΩc : ∀ z x, x+coordinatePeriodShift J (d-c) z∈Ω → x∈Ω := by
    simpa only [hlen] using hΩ
  have hloc : ∀ (w : PeriodicH10 c d Ω (coordinatePeriodSet J (b-a))),
      (∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
        (∫ x in Icc c d, inner ℝ (cellGradient φ x) (A x (w.val x))) =
          ∫ x in Icc c d, hf.toLp f x * φ.val x) →
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩cellInterior c d)
        (coefficientCellFlux c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN w)
        (cellZeroExtension c d (hf.toLp f)) := by
    rw [← hlen]
    exact coefficientCellFlux_localEquation J c d hLc Ω hΩc A hAc hN hAN (hf.toLp f)
  apply weakEquation_congr_on (hloc v hv) Subset.rfl
  · have hvg : v.val =ᵐ[volume.restrict (Icc c d)] periodicRepresentative J a b u.val := by
      dsimp only [v]
      rw [periodicCellIsometry_gradient_pullback]
      exact periodicCellPullback_ae J a b c d hL hlen ha hb u.val
    have hvg' := (ae_restrict_iff' measurableSet_Icc).mp hvg
    filter_upwards [hvg',coefficientCellFlux_ae c d Ω (coordinatePeriodSet J (b-a)) A hAc hN hAN v]
      with x hx hflux
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    rw [hflux]
    simp only [cellZeroExtension,indicator_of_mem hxc,hx hxc]
  · have hfc := (ae_restrict_iff' measurableSet_Icc).mp hf.coeFn_toLp
    filter_upwards [hfc] with x hx
    intro hxo
    have hxc := cellInterior_subset_Icc c d hxo.2
    simp only [cellZeroExtension,indicator_of_mem hxc]
    exact (hx hxc).symm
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
theorem memLp_periodicRepresentative_cell {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (periodicRepresentative J a b f) 2 (volume.restrict (Icc c d)) :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_coordinateWrap J a b c d hL hlen ha hb)
theorem locallyIntegrableOn_periodicRepresentative {H : Type*} [NormedAddCommGroup H]
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (f : Lp H 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (periodicRepresentative J a b f) (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f).integrable (by norm_num)
theorem memLp_periodicFlux_cell
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc c d)))
    {M : ℝ} (hAM : ∀ᵐ x ∂volume.restrict (Icc c d), ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    MemLp (fun x ↦ A x (periodicRepresentative J a b g x)) 2 (volume.restrict (Icc c d)) := by
  apply MemLp.ae_eq ?_ (OAI.Analysis.PDE.Dirichlet.coefficient_memLp A hA hAM
    (periodicCellPullback J a b c d hL hlen ha hb g))
  filter_upwards [periodicCellPullback_ae J a b c d hL hlen ha hb g] with x hx
  rw [hx]
theorem locallyIntegrableOn_periodicFlux
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (g : Lp (CellVectors m) 2 (volume.restrict (Icc a b))) :
    LocallyIntegrableOn (fun x ↦ A x (periodicRepresentative J a b g x))
      (transverseInterior J a b) volume := by
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  let : IsFiniteMeasure (volume.restrict (Icc c d)) :=
    ⟨by simpa using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Icc c d) < ⊤)⟩
  refine ⟨Icc c d, ?_, ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset ((isOpen_cellInterior c d).mem_nhds hxc)
      (cellInterior_subset_Icc c d))
  · exact (memLp_periodicFlux_cell J a b c d hL hlen ha hb A hA.restrict
      (ae_restrict_of_ae hAM) g).integrable (by norm_num)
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
theorem periodicRepresentative_equation_global
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M)
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (hu : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, f x*φ.val x) :
    OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
      (periodicRepresentative J a b f) := by
  have hload : ∀ φ : PeriodicTests Ω (coordinatePeriodSet J (b-a)),
      (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
        ∫ x in Icc a b, periodicRepresentative J a b f x*φ.val x := by
    intro φ
    rw [hu φ]
    apply integral_congr_ae
    filter_upwards [coordinateWrap_ae_eq_self J a b hL] with x hx
    simp only [periodicRepresentative,Function.comp_apply,hx,id_eq]
  apply weakEquation_of_local
    ((locallyIntegrableOn_periodicFlux J a b hab hL A hA hAM u.val).mono_set htrans)
    ((locallyIntegrableOn_periodicRepresentative J a b hab hL f).mono_set htrans)
  intro x hx
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  refine ⟨Ω∩cellInterior c d,hopen.inter (isOpen_cellInterior c d),⟨hx,hxc⟩,inter_subset_left,?_⟩
  exact periodicRepresentative_equation_on_cell J a b c d hL hlen ha hb Ω hΩ A
    hA.restrict hA.restrict hM hM (ae_restrict_of_ae hAM) (ae_restrict_of_ae hAM) hAp
    (periodicRepresentative J a b f)
    (memLp_periodicRepresentative_cell J a b c d hL hlen ha hb f)
    (periodicRepresentative_periodic J a b hL f) u hload
theorem exists_global_periodic_weak_solution
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A volume) {M lam : ℝ} (hM : 0≤M)
    (hAM : ∀ᵐ x ∂volume, ‖A x‖≤M) (hlam : 0<lam)
    (hell : ∀ᵐ x ∂volume, ∀ v : CellVectors m, lam*‖v‖^2 ≤ inner ℝ v (A x v))
    (hAp : ∀ z x, A (x+coordinatePeriodShift J (b-a) z)=A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)),
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω (fun x ↦ A x (periodicRepresentative J a b u.val x))
        (periodicRepresentative J a b f) ∧
      lam*‖u‖≤(2*(b k-a k))*‖f‖ := by
  obtain ⟨u,hu,hbound⟩ := exists_periodic_weak_solution a b hab Ω (coordinatePeriodSet J (b-a))
    k hface A hA.restrict hM (ae_restrict_of_ae hAM) hlam (ae_restrict_of_ae hell) f
  exact ⟨u,periodicRepresentative_equation_global J a b hab hL Ω hopen htrans hΩ A hA hM
    hAM hAp f u hu,hbound⟩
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_cutoff_with_open_plateau {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ (η : E → ℝ) (U : Set E), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ y, η y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ U, η y = 1) := by
  obtain ⟨d, hd, hdsub⟩ : ∃ d : ℝ, 0 < d ∧ Euclidean.closedBall x d ⊆ Ω :=
    Euclidean.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let c : ContDiffBump (toEuclidean x) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let η : E → ℝ := c ∘ toEuclidean
  let U := Euclidean.ball x (d / 2)
  have hs : support η ⊆ Euclidean.ball x d := by
    intro y hy
    have hc : toEuclidean y ∈ support c := by
      simpa only [η, mem_support, comp_apply, Ne] using hy
    rwa [c.support_eq] at hc
  have hts : tsupport η ⊆ Euclidean.closedBall x d := by
    rw [tsupport, ← Euclidean.closure_ball _ hd.ne']
    exact closure_mono hs
  have hc : HasCompactSupport η := by
    apply isCompact_of_isClosed_isBounded isClosed_closure
    exact Euclidean.isCompact_closedBall.isBounded.subset hts
  have hcd : ContDiff ℝ ∞ η := c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  have hone : ∀ y ∈ U, η y = 1 := by
    intro y hy
    apply c.one_of_mem_closedBall
    change dist (toEuclidean y) (toEuclidean x) < d / 2 at hy
    exact hy.le
  refine ⟨η, U, Euclidean.isOpen_ball, ?_, ?_, hcd, hc, hts.trans hdsub, ?_, hone⟩
  · exact Euclidean.mem_ball_self (half_pos hd)
  · intro y hy
    exact hdsub (hts (subset_tsupport η (by
      change η y ≠ 0
      rw [hone y hy]
      norm_num)))
  · intro y
    exact ⟨c.nonneg, c.le_one⟩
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
theorem periodicH1Pair_shifted_ae
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hab : a≤b) (hcd : c≤d)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (Ω : Set (CellCoordinates m)) (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (hface' : ∀ y∈Icc (c∘k.succAbove) (d∘k.succAbove), k.insertNth (d k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).1 x =
          periodicRepresentative J a b (periodicValue a b Ω _ u) x ∧
      (periodicH1Pair c d Ω (coordinatePeriodSet J (b-a))
        (periodicCellIsometry J a b c d hL hlen ha hb Ω u)).2 x =
          periodicRepresentative J a b u.val x := by
  have hv := periodicCellPullback_ae J a b c d hL hlen ha hb (periodicValue a b Ω _ u)
  have hg := periodicCellPullback_ae J a b c d hL hlen ha hb u.val
  rw [← periodicCellIsometry_value_pullback J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] at hv
  rw [← periodicCellIsometry_gradient_pullback J a b c d hL hlen ha hb Ω u] at hg
  have hv' := (ae_restrict_iff' measurableSet_Icc).mp hv
  have hg' := (ae_restrict_iff' measurableSet_Icc).mp hg
  filter_upwards [hv', hg',
    periodicH1Pair_value_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u),
    periodicH1Pair_gradient_ae c d Ω _ (periodicCellIsometry J a b c d hL hlen ha hb Ω u)]
      with x hx hy hz hw
  intro hxc
  simp only [hz, hw, cellZeroExtension, indicator_of_mem hxc]
  exact ⟨hx hxc, hy hxc⟩
theorem periodicRepresentative_locally_H1
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (hopen.inter (isOpen_cellInterior c d)) ⟨hx,hxc⟩
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  have hgcont := continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range hgcont).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  refine ⟨U,q,hU,hxU,hsub.trans inter_subset_left,?_,?_⟩
  · exact cutoff_periodicH1Pair_mem_H1Zero c d hcd Ω _ k hface' η hη hc
      (fun y hy ↦ cellInterior_subset_Icc c d (hs hy).2) hM (fun y ↦ hK _ ⟨y,rfl⟩)
      (subset_univ _) v
  · filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u]
        with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU).2)).2⟩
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
theorem periodicCellL2Extension_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Finset (Fin (m+1))) (a b c d : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (hlen : d-c=b-a)
    (ha : ∀ i, i∉J → c i=a i) (hb : ∀ i, i∉J → d i=b i)
    (f : Lp H 2 (volume.restrict (Icc a b))) :
    ∀ᵐ x ∂volume, x∈Icc c d →
      cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f) x =
        periodicRepresentative J a b f x := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp
    (periodicCellPullback_ae J a b c d hL hlen ha hb f)
  filter_upwards [h, cellZeroExtensionL2_ae c d
    (periodicCellPullback J a b c d hL hlen ha hb f)] with x hx hy
  intro hxc
  simpa only [hy, cellZeroExtension, indicator_of_mem hxc] using hx hxc
theorem periodicRepresentative_local_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω⊆transverseInterior J a b)
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y))
      (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈Ω) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ U⊆Ω ∧ q∈OAI.Analysis.PDE.Weak.H1Zero univ ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation U (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨V,q,hV,hxV,hVΩ,hq,hqe⟩ := periodicRepresentative_locally_H1
    J a b hab hL Ω hopen htrans hΩ k hk hface u x hx
  obtain ⟨c,d,_,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x (htrans hx)
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hFe : ∀ᵐ y ∂volume, y∈Icc c d → F y=periodicRepresentative J a b f y :=
    periodicCellL2Extension_ae J a b c d hL hlen ha hb f
  refine ⟨V∩cellInterior c d,q,F,hV.inter (isOpen_cellInterior c d),⟨hxV,hxc⟩,
    inter_subset_left.trans hVΩ,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak (inter_subset_left.trans hVΩ)
    · filter_upwards [hqe] with y hy
      intro hyU
      rw [(hy hyU.1).2]
    · filter_upwards [hFe] with y hy
      intro hyU
      exact hy (cellInterior_subset_Icc c d hyU.2)
  · filter_upwards [hqe,hFe] with y hy hz
    intro hyU
    exact ⟨(hy hyU.1).1,(hy hyU.1).2,hz (cellInterior_subset_Icc c d hyU.2)⟩
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.L2Dominated ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
theorem tendsto_toL2_of_dominated
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} (f : ℕ→X→H) (g : X→H)
    (hf : ∀n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (B : X→ℝ) (hB : MemLp B 2 μ)
    (hbound : ∀n, ∀x, ‖f n x‖≤B x) (hboundg : ∀x, ‖g x‖≤B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hi : Integrable (fun x ↦ (2*B x)^2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm (hB.const_mul 2).aestronglyMeasurable).mp (hB.const_mul 2)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hnorm : ∀n, ‖(hf n).toLp (f n)-hg.toLp g‖^2 = ∫x, ‖f n x-g x‖^2 ∂μ := by
    intro n
    rw [← MemLp.toLp_sub, norm_sq_toLp_eq_integral]
    rfl
  have ht : Tendsto (fun n ↦ ∫x, ‖f n x-g x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F:=fun n x ↦ ‖f n x-g x‖^2) (f:=fun _ ↦ (0:ℝ)) (fun x ↦ (2*B x)^2)
      (fun n ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖) μ :=
          ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm
        have hh : AEStronglyMeasurable (fun x ↦ ‖f n x-g x‖*‖f n x-g x‖) μ := hm.mul hm
        simpa only [pow_two] using hh) hi
      (fun n ↦ Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hB0 : 0≤B x := (norm_nonneg _).trans (hboundg x)
        have hb : ‖f n x-g x‖≤2*B x := (norm_sub_le _ _).trans (by linarith [hbound n x,hboundg x])
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2))
      (hlim.mono fun x hx ↦ by
        have ht : Tendsto (fun n ↦ f n x-g x) atTop (𝓝 (0:H)) := by
          simpa only [sub_self] using hx.sub (tendsto_const_nhds (x:=g x))
        simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
          ht.norm.pow 2)
    simpa only [integral_zero] using h
  have ht' : Tendsto (fun n ↦ ‖(hf n).toLp (f n)-hg.toLp g‖^2) atTop (𝓝 0) := by
    simpa only [hnorm] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht'
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LevelDerivative ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
theorem countable_regular_zeros {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    {x | f x=0 ∧ deriv f x≠0}.Countable := by
  apply (countable_setOfPred_isolated_right_within (s:={x | f x=0})).mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← Filter.eventually_false_iff_eq_bot]
  have hn := (hf x).hasDerivAt.eventually_ne (c:=f x) hx.2
  have hn' : ∀ᶠ y in 𝓝[{y | f y=0}∩Ioi x] x, f y≠f x :=
    hn.filter_mono (nhdsWithin_mono _ (fun y hy ↦ ne_of_gt hy.2))
  filter_upwards [hn', self_mem_nhdsWithin] with y hy hz
  exact hy (hz.1.trans hx.1.symm)
theorem deriv_zero_ae_on_level {f : ℝ→ℝ} (hf : Differentiable ℝ f) :
    ∀ᵐ x ∂volume, f x=0 → deriv f x=0 := by
  have hzero : volume {x | f x=0 ∧ deriv f x≠0}=0 :=
    (countable_regular_zeros hf).measure_zero volume
  have ha : ∀ᵐ x ∂volume, x∉{x | f x=0 ∧ deriv f x≠0} :=
    ae_iff.mpr (by simpa using hzero)
  filter_upwards [ha] with x hx hfx
  by_contra hd
  exact hx ⟨hfx,hd⟩
variable {m : ℕ}
theorem hasDerivAt_insertNth (j : Fin (m+1)) (y : Fin m→ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (j.insertNth s y : CellCoordinates m)) (Pi.single j 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i=j
  · subst i
    simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · obtain ⟨l,rfl⟩ := i.exists_succAbove_eq hi
    simpa using hasDerivAt_const t (y l)
theorem cellGradient_zero_ae_on_level {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, u x=0 → cellGradient u x=0 := by
  have hj (j : Fin (m+1)) : ∀ᵐ x ∂volume, u x=0 → cellGradient u x j=0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j
    have hp : MeasurableSet {x : CellCoordinates m | u x=0 → cellGradient u x j=0} := by
      simp only [imp_iff_not_or]
      exact (isClosed_eq hu.continuous continuous_const).measurableSet.compl.union
        (isClosed_eq (OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)) continuous_const).measurableSet
    have hpe : MeasurableSet {z : ℝ×(Fin m→ℝ) | u (e.symm z)=0 → cellGradient u (e.symm z) j=0} :=
      hp.preimage e.symm.measurable
    have hs (y : Fin m→ℝ) : ∀ᵐ t ∂volume,
        u (e.symm (t,y))=0 → cellGradient u (e.symm (t,y)) j=0 := by
      have hd (t : ℝ) := (hu.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth j y t)
      have hdiff : Differentiable ℝ (fun t ↦ u (j.insertNth t y)) :=
        fun t ↦ (hd t).differentiableAt
      have h := deriv_zero_ae_on_level hdiff
      filter_upwards [h] with t ht
      change u (j.insertNth t y)=0 → fderiv ℝ u (j.insertNth t y) (Pi.single j 1)=0
      rw [← (hd t).deriv]
      exact ht
    have hprod : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ×(Fin m→ℝ))),
        u (e.symm z)=0 → cellGradient u (e.symm z) j=0 :=
      (Measure.ae_prod_iff_ae_ae hpe).mpr ((Measure.ae_ae_comm hpe).mpr (Eventually.of_forall hs))
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) j).quasiMeasurePreserving.ae hprod
    simpa only [e, MeasurableEquiv.symm_apply_apply] using h
  filter_upwards [ae_all_iff.mpr hj] with x hx hzero
  ext j
  exact hx j hzero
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
theorem valueCutoff_zero (c : ℝ) : valueCutoff c 0=0 := by simp [valueCutoff]
theorem contDiff_valueCutoff (c : ℝ) : ContDiff ℝ ∞ (valueCutoff c) :=
  (contDiff_const.sub (zeroValueBump.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_id
theorem hasDerivAt_valueCutoff (c t : ℝ) :
    HasDerivAt (valueCutoff c) (valueCutoffSlope (c*t)) t := by
  have hb := ((zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).differentiable one_ne_zero (c*t)).hasDerivAt
  exact (((hasDerivAt_const t (1:ℝ)).sub (hb.comp t ((hasDerivAt_id t).const_mul c))).mul
    (hasDerivAt_id t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [valueCutoff]) |>.congr_deriv (by
    simp only [valueCutoffSlope, Pi.sub_apply, Function.comp_apply, id_eq]; ring)
theorem abs_valueCutoff_le (c t : ℝ) : |valueCutoff c t|≤|t| := by
  rw [valueCutoff,abs_mul,abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [zeroValueBump.nonneg (x:=c*t)])
theorem valueCutoff_eq_zero_of_small (c t : ℝ) (h : |c*t|≤1) : valueCutoff c t=0 := by
  have hb : zeroValueBump (c*t)=1 := zeroValueBump.one_of_mem_closedBall (by
    simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using h)
  simp [valueCutoff,hb]
theorem zeroValueBump_deriv_zero {s : ℝ} (hs : 2 < |s|) : deriv zeroValueBump s=0 := by
  apply deriv_of_notMem_tsupport
  rw [zeroValueBump.tsupport_eq]
  simpa [zeroValueBump,mem_closedBall,Real.dist_eq] using not_le.mpr hs
theorem valueCutoff_eq_self_of_large (c t : ℝ) (h : 2≤|c*t|) : valueCutoff c t=t := by
  have hb : zeroValueBump (c*t)=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using h)
  simp [valueCutoff,hb]
theorem valueCutoffSlope_eq_one_of_large {s : ℝ} (hs : 2 < |s|) : valueCutoffSlope s=1 := by
  have hb : zeroValueBump s=0 := zeroValueBump.zero_of_le_dist (by
    simpa [zeroValueBump,Real.dist_eq] using hs.le)
  simp [valueCutoffSlope,hb,zeroValueBump_deriv_zero hs]
theorem valueCutoffSlope_bounded : ∃C:ℝ, 0≤C ∧ ∀s, |valueCutoffSlope s|≤C := by
  have hc : Continuous (deriv zeroValueBump) :=
    (zeroValueBump.contDiff : ContDiff ℝ 1 (zeroValueBump : ℝ→ℝ)).continuous_deriv le_rfl
  obtain ⟨D,hD⟩ := (zeroValueBump.hasCompactSupport.deriv.isCompact_range hc).isBounded.exists_norm_le
  have hD0 : 0≤D := (norm_nonneg _).trans (hD _ (mem_range_self 0))
  refine ⟨2+2*D,by positivity,fun s ↦ ?_⟩
  by_cases hs : 2 < |s|
  · rw [valueCutoffSlope_eq_one_of_large hs,abs_one]
    linarith
  · have hs' : |s|≤2 := le_of_not_gt hs
    have hb : |1-zeroValueBump s|≤1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr zeroValueBump.le_one)]
      linarith [zeroValueBump.nonneg (x:=s)]
    have hd : |deriv zeroValueBump s|≤D := hD _ (mem_range_self s)
    calc
      _ ≤ |1-zeroValueBump s|+|s*deriv zeroValueBump s| := by
        simpa only [valueCutoffSlope,sub_zero,zero_sub,abs_neg] using
          (abs_sub_le (1-zeroValueBump s) 0 (s*deriv zeroValueBump s))
      _ ≤ 1+2*D := by rw [abs_mul]; gcongr
      _ ≤ 2+2*D := by linarith
theorem eventually_large_nat_mul {t : ℝ} (ht : t≠0) :
    ∀ᶠ n:ℕ in atTop, 2 < |((n:ℝ)+1)*t| := by
  have hp : 0 < |t| := abs_pos.mpr ht
  obtain ⟨N,hN⟩ := exists_nat_gt (2/|t|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN' : 2<(N:ℝ)*|t| := (div_lt_iff₀ hp).mp hN
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  nlinarith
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
theorem contDiff_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    ContDiff ℝ ∞ (truncateValue u c) := (contDiff_valueCutoff c).comp hu
theorem tsupport_truncateValue_subset (u : CellCoordinates m→ℝ) (c : ℝ) :
    tsupport (truncateValue u c)⊆tsupport u := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp only [truncateValue,hzero,valueCutoff_zero])
theorem hasCompactSupport_truncateValue {u : CellCoordinates m→ℝ}
    (hc : HasCompactSupport u) (c : ℝ) : HasCompactSupport (truncateValue u c) :=
  hc.of_isClosed_subset isClosed_closure (tsupport_truncateValue_subset u c)
theorem tsupport_truncateValue_inside {u : CellCoordinates m→ℝ} (hu : Continuous u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) (c : ℝ) :
    tsupport (truncateValue u c)⊆Ω := by
  have hsub : tsupport (truncateValue u c)⊆{x | 1≤|c*u x|} := by
    apply closure_minimal _ (isClosed_le continuous_const ((continuous_const.mul hu).abs))
    intro x hx
    exact (lt_of_not_ge (fun h ↦ hx (valueCutoff_eq_zero_of_small c (u x) h))).le
  intro x hx
  by_contra hxo
  have h := hsub hx
  change 1≤|c*u x| at h
  simp only [hz x hxo,mul_zero,abs_zero] at h
  linarith
theorem cellGradient_truncateValue {u : CellCoordinates m→ℝ} (hu : ContDiff ℝ 1 u)
    (c : ℝ) (x : CellCoordinates m) :
    cellGradient (truncateValue u c) x=valueCutoffSlope (c*u x) • cellGradient u x := by
  have h := (hasDerivAt_valueCutoff c (u x)).comp_hasFDerivAt x
    (hu.differentiable one_ne_zero x).hasFDerivAt
  change HasFDerivAt (truncateValue u c) (valueCutoffSlope (c*u x) • fderiv ℝ u x) x at h
  ext j
  change fderiv ℝ (truncateValue u c) x (Pi.single j 1)=_
  rw [h.fderiv]
  simp [cellGradient_apply]
theorem truncateValue_tendsto (u : CellCoordinates m→ℝ) (x : CellCoordinates m) :
    Tendsto (fun n:ℕ ↦ truncateValue u ((n:ℝ)+1) x) atTop (𝓝 (u x)) := by
  by_cases hx : u x=0
  · simpa only [truncateValue,hx,valueCutoff_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hx] with n hn
    exact (valueCutoff_eq_self_of_large _ _ hn.le).symm
theorem cellGradient_truncateValue_tendsto {u : CellCoordinates m→ℝ}
    (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂volume, Tendsto (fun n:ℕ ↦ cellGradient (truncateValue u ((n:ℝ)+1)) x)
      atTop (𝓝 (cellGradient u x)) := by
  filter_upwards [cellGradient_zero_ae_on_level hu] with x hx
  by_cases hzero : u x=0
  · simpa only [cellGradient_truncateValue hu,hx hzero,smul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:CellVectors m)) atTop (𝓝 0))
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_large_nat_mul hzero] with n hn
    rw [cellGradient_truncateValue hu,valueCutoffSlope_eq_one_of_large hn,one_smul]
theorem smooth_zero_extension_mem_H1Zero
    (u : CellCoordinates m→ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    {Ω : Set (CellCoordinates m)} (hz : ∀x∉Ω,u x=0) :
    OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  let v (n:ℕ) := truncateValue u ((n:ℝ)+1)
  have hv (n:ℕ) : ContDiff ℝ ∞ (v n) := contDiff_truncateValue hu _
  have hvc (n:ℕ) : HasCompactSupport (v n) := hasCompactSupport_truncateValue hc _
  have hm (n:ℕ) : OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)∈OAI.Analysis.PDE.Weak.H1Zero Ω :=
    OAI.Analysis.PDE.Weak.smoothH1Pair_mem_H1Zero _ _ _ (tsupport_truncateValue_inside hu.continuous hz _)
  suffices hconv : Tendsto (fun n ↦ OAI.Analysis.PDE.Weak.smoothH1Pair (v n) (hv n) (hvc n)) atTop
      (𝓝 (OAI.Analysis.PDE.Weak.smoothH1Pair u hu hc)) from
    isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall hm)
  apply Tendsto.prodMk_nhds
  · apply tendsto_toL2_of_dominated (fun n ↦ v n) u
      (fun n ↦ (hv n).continuous.memLp_of_hasCompactSupport (hvc n))
      (hu.continuous.memLp_of_hasCompactSupport hc) (fun x ↦ |u x|)
      (hu.continuous.memLp_of_hasCompactSupport hc).norm
    · exact fun n x ↦ abs_valueCutoff_le _ _
    · exact fun x ↦ le_rfl
    · exact Eventually.of_forall (truncateValue_tendsto u)
  · obtain ⟨C,hC,hbound⟩ := valueCutoffSlope_bounded
    let B := max C 1
    have hB : 0≤B := le_trans hC (le_max_left _ _)
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
    have hgu : MemLp (cellGradient u) 2 volume :=
      (continuous_cellGradient hu1).memLp_of_hasCompactSupport (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc)
    apply tendsto_toL2_of_dominated (fun n ↦ cellGradient (v n)) (cellGradient u)
      (fun n ↦ (continuous_cellGradient ((hv n).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient (hvc n))) hgu
      (fun x ↦ B*‖cellGradient u x‖) (hgu.norm.const_mul B)
    · intro n x
      rw [cellGradient_truncateValue hu1,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hbound _).trans (le_max_left _ _)) (norm_nonneg _)
    · intro x
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    · exact cellGradient_truncateValue_tendsto hu1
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
theorem cutoff_periodicH1Pair_mem_H1Zero_domain
    (a b : CellCoordinates m) (hab : a≤b) (Ω P : Set (CellCoordinates m))
    (k : Fin (m+1))
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (η : CellCoordinates m→ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hcell : tsupport η⊆Icc a b)
    {M K : ℝ} (hM : ∀x,|η x|≤M) (hK : ∀x,‖cellGradient η x‖≤K)
    (u : PeriodicH10 a b Ω P) :
    OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (periodicH1Pair a b Ω P u)∈OAI.Analysis.PDE.Weak.H1Zero Ω := by
  have hclosed : IsClosed {v : PeriodicH10 a b Ω P |
      OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (periodicH1Pair a b Ω P v)∈OAI.Analysis.PDE.Weak.H1Zero Ω} :=
    isClosed_closure.preimage ((OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK).continuous.comp
      (periodicH1Pair a b Ω P).continuous)
  apply closure_minimal (s:=range (periodicTestEmbedding a b Ω P)) ?_ hclosed
    (denseRange_periodicTestEmbedding a b Ω P u)
  rintro v ⟨t,rfl⟩
  change OAI.Analysis.PDE.Weak.cutoffH1Pair η _ hM hK (periodicH1Pair a b Ω P (periodicTestEmbedding a b Ω P t))∈OAI.Analysis.PDE.Weak.H1Zero Ω
  rw [cutoff_periodicH1Pair_test a b hab Ω P k hface η hη hc hcell hM hK t]
  apply smooth_zero_extension_mem_H1Zero
  intro x hx
  rw [t.property.2.1 x hx,mul_zero]
theorem periodicRepresentative_boundary_H1_equation
    (J : Finset (Fin (m+1))) (a b : CellCoordinates m) (hab : a≤b)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ z x, x+coordinatePeriodShift J (b-a) z∈Ω → x∈Ω)
    (k : Fin (m+1)) (hk : k∉J)
    (hface : ∀ y∈Icc (a∘k.succAbove) (b∘k.succAbove), k.insertNth (b k) y∉Ω)
    (u : PeriodicH10 a b Ω (coordinatePeriodSet J (b-a)))
    (A : CellCoordinates m→CellVectors m→L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : OAI.Analysis.PDE.Weak.WeakDivergenceEquation Ω
      (fun y ↦ A y (periodicRepresentative J a b u.val y)) (periodicRepresentative J a b f))
    (x : CellCoordinates m) (hx : x∈transverseInterior J a b) :
    ∃ (U : Set (CellCoordinates m)) (q : OAI.Analysis.PDE.Weak.H1Pair m)
      (F : Lp ℝ 2 (volume : Measure (CellCoordinates m))),
      IsOpen U ∧ x∈U ∧ q∈OAI.Analysis.PDE.Weak.H1Zero Ω ∧
      OAI.Analysis.PDE.Weak.WeakDivergenceEquation (Ω∩U) (fun y ↦ A y (q.2 y)) F ∧
      ∀ᵐ y ∂volume, y∈U →
        q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
        q.2 y=periodicRepresentative J a b u.val y ∧
        F y=periodicRepresentative J a b f y := by
  obtain ⟨c,d,hcd,hlen,ha,hb,hxc⟩ := exists_centered_periodic_cell J a b hab hL x hx
  have hface' := face_condition_shifted_cell J a b c d hab hL ha hb Ω hΩ k hk hface
  obtain ⟨η,U,hU,hxU,hsub,hη,hc,hs,hbounds,hone⟩ :=
    OAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau (isOpen_cellInterior c d) hxc
  have hM : ∀ y, |η y|≤1 := fun y ↦ by rw [abs_of_nonneg (hbounds y).1]; exact (hbounds y).2
  obtain ⟨K,hK⟩ := ((OAI.Analysis.PDE.Weak.hasCompactSupport_cellGradient hc).isCompact_range
    (continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))).isBounded.exists_norm_le
  let v := periodicCellIsometry J a b c d hL hlen ha hb Ω u
  let p := periodicH1Pair c d Ω (coordinatePeriodSet J (b-a)) v
  let q := OAI.Analysis.PDE.Weak.cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM (fun y ↦ hK _ ⟨y,rfl⟩) p
  let F := cellZeroExtensionL2 c d (periodicCellPullback J a b c d hL hlen ha hb f)
  have hq : q∈OAI.Analysis.PDE.Weak.H1Zero Ω := cutoff_periodicH1Pair_mem_H1Zero_domain c d hcd Ω _ k hface' η hη hc
    (hs.trans (cellInterior_subset_Icc c d)) hM (fun y ↦ hK _ ⟨y,rfl⟩) v
  have hqe : ∀ᵐ y ∂volume, y∈U →
      q.1 y=periodicRepresentative J a b (periodicValue a b Ω _ u) y ∧
      q.2 y=periodicRepresentative J a b u.val y := by
    filter_upwards [cutoffH1Pair_eq_on U hU η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM
      (fun y ↦ hK _ ⟨y,rfl⟩) hone p,
      periodicH1Pair_shifted_ae J a b c d hab hcd hL hlen ha hb Ω k hface hface' u] with y hy hz
    intro hyU
    exact ⟨(hy hyU).1.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).1,
      (hy hyU).2.trans (hz (cellInterior_subset_Icc c d (hsub hyU))).2⟩
  have hFe : ∀ᵐ y ∂volume, y∈U → F y=periodicRepresentative J a b f y := by
    filter_upwards [periodicCellL2Extension_ae J a b c d hL hlen ha hb f] with y hy
    exact fun hyU ↦ hy (cellInterior_subset_Icc c d (hsub hyU))
  refine ⟨U,q,F,hU,hxU,hq,?_,?_⟩
  · apply weakEquation_congr_on hweak inter_subset_left
    · filter_upwards [hqe] with y hy
      exact fun hyU ↦ congrArg (A y) (hy hyU.2).2
    · filter_upwards [hFe] with y hy
      exact fun hyU ↦ hy hyU.2
  · filter_upwards [hqe,hFe] with y hy hz
    exact fun hyU ↦ ⟨(hy hyU).1,(hy hyU).2,hz hyU⟩
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.ChartTest ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
theorem exists_compact_chart_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hinv : ∀ x ∈ U, P (G x) = x)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧
      (∀ x ∈ U, ψ (G x) = φ x) ∧
      (∀ x ∈ U, (fderiv ℝ ψ (G x)).comp (fderiv ℝ G x) = fderiv ℝ φ x) := by
  have hKV : G '' tsupport φ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hGU (hφU hx)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
      (hs.image hG.continuous) hV hKV (k := ⊤)
  let ψ := fun x => χ x * φ (P x)
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul (hφ.comp hP)
  have hψV : tsupport ψ ⊆ V := by
    intro x hx
    by_contra hxV
    have he : ψ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hχzero x hxV] with y hy
      simp [ψ, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  have hψs : HasCompactSupport ψ :=
    isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset hψV)
  have hψG (x) (hx : x ∈ U) : ψ (G x) = φ x := by
    by_cases hz : φ x = 0
    · simp [ψ, hinv x hx, hz]
    · have hxS : x ∈ tsupport φ := subset_tsupport φ hz
      have hc := (hχone (G x) ⟨x, hxS, rfl⟩).eq_of_nhds
      simp [ψ, hc, hinv x hx]
  refine ⟨ψ, hψ, hψs, hψV, hψG, ?_⟩
  intro x hx
  have he : (fun y => ψ (G y)) =ᶠ[𝓝 x] φ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hψG y hy
  have hc := ((hψ.differentiable (by simp) (G x)).hasFDerivAt.comp x
    (hG.differentiable (by simp) x).hasFDerivAt).fderiv
  exact hc.symm.trans he.fderiv_eq
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Pullback ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def WeakFluxEquation (μ : Measure E) (Ω : Set E) (H : E → E) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, fderiv ℝ φ x (H x) ∂μ) = ∫ x, f x * φ x ∂μ
theorem WeakFluxEquation.pullback (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {H : E → E} {f : E → ℝ} (hweak : WeakFluxEquation μ V H f) :
    WeakFluxEquation μ U
      (fun y => |(fderiv ℝ G y).det| • (fderiv ℝ P (G y) (H (G y))))
      (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
  have himage : G '' U = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hGU hy
    · intro hx
      exact ⟨P x, hPV hx, hGP x hx⟩
  have hinj : InjOn G U := by
    intro x hx y hy hxy
    have hh := congrArg P hxy
    simpa only [hPG x hx, hPG y hy] using hh
  have hchange (k : E → ℝ) : (∫ x in V, k x ∂μ) =
      ∫ y in U, |(fderiv ℝ G y).det| * k (G y) ∂μ := by
    rw [← himage]
    simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul μ
      hU.measurableSet (fun y _ => (hG.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      hinj k
  intro φ hφ hs hφU
  obtain ⟨ψ, hψ, hψs, hψV, hψG, hdψG⟩ :=
    exists_compact_chart_test hU hV hVb hG hP hGU hPG φ hφ hs hφU
  have hJQ (y) (hy : y ∈ U) :
      (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ E := by
    have he : (fun x => G (P x)) =ᶠ[𝓝 (G y)] id := by
      filter_upwards [hV.mem_nhds (hGU hy)] with x hx
      exact hGP x hx
    have hc := ((hG.differentiable (by simp) (P (G y))).hasFDerivAt.comp (G y)
      (hP.differentiable (by simp) (G y)).hasFDerivAt).fderiv
    rw [hPG y hy] at hc
    have hh := hc.symm.trans he.fderiv_eq
    simpa using hh
  have hpull (y) (hy : y ∈ U) :
      fderiv ℝ φ y (fderiv ℝ P (G y) (H (G y))) = fderiv ℝ ψ (G y) (H (G y)) := by
    have hd := congrArg (fun T => T (fderiv ℝ P (G y) (H (G y)))) (hdψG y hy)
    have hi := congrArg (fun T => T (H (G y))) (hJQ y hy)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hd hi
    rw [hi] at hd
    exact hd.symm
  have hψleft : (∫ x in V, fderiv ℝ ψ x (H x) ∂μ) =
      ∫ x, fderiv ℝ ψ x (H x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hψV ht))]
    rfl
  have hψright : (∫ x in V, f x * ψ x ∂μ) = ∫ x, f x * ψ x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hψV ht))]
    ring
  have hφleft : (∫ y in U, fderiv ℝ φ y
      (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
      ∫ y, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hy (hφU ht))]
    rfl
  have hφright : (∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ) =
      ∫ y, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hφU ht))]
    ring
  rw [← hφleft, ← hφright]
  calc
    (∫ y in U, fderiv ℝ φ y (|(fderiv ℝ G y).det| • fderiv ℝ P (G y) (H (G y))) ∂μ) =
        ∫ y in U, |(fderiv ℝ G y).det| * fderiv ℝ ψ (G y) (H (G y)) ∂μ := by
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [map_smul, smul_eq_mul, hpull y hy]
    _ = ∫ x in V, fderiv ℝ ψ x (H x) ∂μ :=
      (hchange (fun x => fderiv ℝ ψ x (H x))).symm
    _ = ∫ x in V, f x * ψ x ∂μ := by rw [hψleft, hψright]; exact hweak ψ hψ hψs hψV
    _ = ∫ y in U, (|(fderiv ℝ G y).det| * f (G y)) * φ y ∂μ := by
      rw [hchange]
      apply setIntegral_congr_fun hU.measurableSet
      intro y hy
      dsimp only
      rw [hψG y hy]
      ring
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Measure ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem chart_map_measure_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (_ : MeasurableSet U) (hV : MeasurableSet V)
    {G P : E → E} (hG : Measurable G) (hP : DifferentiableOn ℝ P V)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderivWithin ℝ P V x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply Measure.le_iff.mpr
  intro s hs
  have hinj : InjOn P V := by
    intro x hx y hy he
    have hh := congrArg G he
    simpa only [hGP x hx, hGP y hy] using hh
  have himage : P '' (s ∩ V) = G ⁻¹' s ∩ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa only [mem_preimage, hGP y hy.2] using hy.1, hPV hy.2⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨G x, ⟨hx, hGU hxU⟩, hPG x hxU⟩
  have hderiv : ∀ x ∈ s ∩ V, HasFDerivWithinAt P (fderivWithin ℝ P V x) (s ∩ V) x := by
    intro x hx
    exact (hP x hx.2).hasFDerivWithinAt.mono inter_subset_right
  rw [Measure.map_apply hG hs, Measure.restrict_apply (hs.preimage hG),
    ← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image μ (hs.inter hV) hderiv
      (hinj.mono inter_subset_right), Measure.smul_apply, smul_eq_mul]
  calc
    (∫⁻ x in s ∩ V, ENNReal.ofReal |(fderivWithin ℝ P V x).det| ∂μ) ≤
        ∫⁻ _x in s ∩ V, ENNReal.ofReal C ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hs.inter hV)] with x hx
      exact ENNReal.ofReal_le_ofReal (hC x hx.2)
    _ = ENNReal.ofReal C * μ (s ∩ V) := by simp
    _ ≤ ENNReal.ofReal C * μ s := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)
theorem chart_map_measure_le_of_fderiv (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {G P : E → E} (hG : Continuous G) (hP : Differentiable ℝ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {C : ℝ} (hC : ∀ x ∈ V, |(fderiv ℝ P x).det| ≤ C) :
    Measure.map G (μ.restrict U) ≤ ENNReal.ofReal C • μ := by
  apply chart_map_measure_le μ hU.measurableSet hV.measurableSet hG.measurable
    hP.differentiableOn hGU hPV hPG hGP
  intro x hx
  rw [fderivWithin_of_isOpen hV hx]
  exact hC x hx
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.AE ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem chart_quasiMeasurePreserving (μ : Measure E) [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {G P : E → E} (hG : Continuous G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z) :
    Measure.QuasiMeasurePreserving G (μ.restrict U) μ := by
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨hG.measurable, Measure.absolutelyContinuous_of_le_smul
    (chart_map_measure_le_of_fderiv μ hU hV hG (hP.differentiable one_ne_zero) (C := C)
      hGU hPV hPG hGP ?_)⟩
  intro y hy
  simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)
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
theorem fderiv_eq_cellGradient_pairing (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    fderiv ℝ u x (WithLp.ofLp v) = inner ℝ v (OAI.Analysis.PDE.Variational.cellGradient u x) := by
  have hv : WithLp.ofLp v = ∑ i : Fin (m + 1), v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp [PiLp.inner_apply, OAI.Analysis.PDE.Variational.cellGradient, RCLike.inner_apply, mul_comm]
theorem weakDivergenceEquation_iff_weakFluxEquation
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    WeakDivergenceEquation Ω H f ↔
      WeakFluxEquation volume Ω (fun x => WithLp.ofLp (H x)) f := by
  unfold WeakDivergenceEquation WeakFluxEquation
  simp only [fderiv_eq_cellGradient_pairing]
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
theorem chartGradientMap_apply (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) :
    chartGradientMap G x v i = inner ℝ v (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) := by
  simp [chartGradientMap, real_inner_comm]
theorem continuous_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ 1 G) : Continuous (chartGradientMap G) := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hp : Continuous (fun x => ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m + 1) => ℝ)).continuous.comp
      (by fun_prop)
  unfold chartGradientMap
  fun_prop
theorem cellGradient_comp_chart {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : DifferentiableAt ℝ G x) (hu : DifferentiableAt ℝ u (G x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) x = chartGradientMap G x (OAI.Analysis.PDE.Variational.cellGradient u (G x)) := by
  ext i
  rw [chartGradientMap_apply]
  change fderiv ℝ (u ∘ G) x (Pi.single i 1) = _
  rw [(hu.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact fderiv_eq_cellGradient_pairing u (G x)
    (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) |>.trans (real_inner_comm _ _)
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
theorem coordinateTangentMap_apply (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) : coordinateTangentMap T v = WithLp.toLp 2 (T (WithLp.ofLp v)) := rfl
theorem coordinateTangentMap_comp (T S : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    coordinateTangentMap (T.comp S) = (coordinateTangentMap T).comp (coordinateTangentMap S) := by
  ext v i
  rfl
theorem coordinateTangentMap_id :
    coordinateTangentMap (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) =
      ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
  ext v i
  rfl
theorem chartGradientMap_eq_adjoint (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    chartGradientMap G x = (coordinateTangentMap (fderiv ℝ G x)).adjoint := by
  ext v i
  rw [chartGradientMap_apply]
  have h := (coordinateTangentMap (fderiv ℝ G x)).adjoint_inner_left (EuclideanSpace.single i 1) v
  simpa [coordinateTangentMap_apply, EuclideanSpace.inner_single_right] using h.symm
theorem chartGradientMap_inverse
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen U) (hV : IsOpen V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap P (G y)).comp (chartGradientMap G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => G (P z)) =ᶠ[𝓝 (G y)] id := by
    filter_upwards [hV.mem_nhds (hGU hy)] with z hz
    exact hGP z hz
  have hd := ((hG.differentiable one_ne_zero (P (G y))).hasFDerivAt.comp (G y)
    (hP.differentiable one_ne_zero (G y)).hasFDerivAt).fderiv
  rw [hPG y hy] at hd
  have hJ : (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ _ := by
    simpa using hd.symm.trans he.fderiv_eq
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, hJ, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id
theorem chart_fderiv_inverse
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ P (G y)).comp (fderiv ℝ G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => P (G z)) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hPG z hz
  have hd := ((hP.differentiable one_ne_zero (G y)).hasFDerivAt.comp y
    (hG.differentiable one_ne_zero y).hasFDerivAt).fderiv
  simpa using hd.symm.trans he.fderiv_eq
theorem chartGradientMap_inverse_other
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap G y).comp (chartGradientMap P (G y)) = ContinuousLinearMap.id ℝ _ := by
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, chart_fderiv_inverse hU hG hP hPG hy, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id
theorem chartJacobian_ne_zero
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ G y).det ≠ 0 := by
  have hd := congrArg (fun T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m => T.det)
    (chart_fderiv_inverse hU hG hP hPG hy)
  change LinearMap.det ((fderiv ℝ P (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap) =
    LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd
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
theorem contDiff_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (chartGradientMap G) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hp : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m+1) => ℝ)).contDiff.comp
      (by
        apply contDiff_pi.mpr
        intro i
        exact (innerSL ℝ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ).contDiff.comp
          (by fun_prop))
  unfold chartGradientMap
  fun_prop
public def chartCoefficient (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  w y • (chartGradientMap P (G y)).adjoint.comp
    ((A (G y)).comp (chartGradientMap P (G y)))
theorem chartCoefficient_form (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    inner ℝ (chartCoefficient A G P w y v) v =
      w y * inner ℝ (A (G y) (chartGradientMap P (G y) v))
        (chartGradientMap P (G y) v) := by
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left]
theorem contDiff_chartCoefficient
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} {w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (chartCoefficient A G P w) := by
  have hC := (contDiff_chartGradientMap hP).comp hG
  have hCA : ContDiff ℝ ∞ (fun y => (chartGradientMap P (G y)).adjoint) :=
    (ContinuousLinearMap.adjoint : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) ≃ₗᵢ[ℝ]
      (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)).contDiff.comp hC
  unfold chartCoefficient
  fun_prop
theorem contDiff_chartJacobian {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fun y => (fderiv ℝ G y).det) :=
  (OAI.Analysis.PDE.Green.contDiff_continuousLinearMap_det (OAI.Analysis.PDE.Variational.CellCoordinates m) ∞).comp
    (hG.fderiv_right (by simp))
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.L2Pullback ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.PDE.Weak
variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
public def boundedComposeL2 (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) :
    Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ G ⟨hG, rfl⟩).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hc hbound)
theorem boundedComposeL2_ae (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) (u : Lp F 2 ν) :
    boundedComposeL2 μ ν G hG hc hbound u =ᵐ[μ] fun x => u (G x) := by
  have hm : MeasurePreserving G μ (Measure.map G μ) := ⟨hG, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hbound u))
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
theorem zeroExtendL2_ae (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : zeroExtendL2 μ U hU u =ᵐ[μ] U.indicator u :=
  zeroExtendL2Fun_ae μ U hU u
public def chartComposeL2 (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (zeroExtendL2 μ U hU).comp (boundedComposeL2 (μ.restrict U) ν G hG hc hbound)
theorem chartComposeL2_ae (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) (u : Lp F 2 ν) :
    chartComposeL2 μ ν U hU G hG hc hbound u =ᵐ[μ] U.indicator (fun x => u (G x)) := by
  have ha := (ae_restrict_iff' hU).mp (boundedComposeL2_ae (μ.restrict U) ν G hG hc hbound u)
  change zeroExtendL2 μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u) =ᵐ[μ] _
  filter_upwards [zeroExtendL2_ae μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u),
    ha] with x hx hy
  rw [hx]
  by_cases hh : x ∈ U
  · simpa [hh] using hy hh
  · simp [hh]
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
theorem chartGradientL2_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    chartGradientL2 U hU G hG hc hmap hM u =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (u (G y))) := by
  let w := boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap u
  let hJ := (continuous_chartGradientMap hG).aestronglyMeasurable (μ := volume.restrict U)
  let hB : ∀ᵐ y ∂volume.restrict U, ‖chartGradientMap G y‖ ≤ M :=
    (ae_restrict_iff' hU).mpr (Eventually.of_forall hM)
  let v := fieldMultiplierCLM (chartGradientMap G) hJ hB w
  have hw := (ae_restrict_iff' hU).mp
    (boundedComposeL2_ae (volume.restrict U) volume G hG.continuous.measurable hc hmap u)
  have hv := (ae_restrict_iff' hU).mp (fieldMultiplierCLM_ae (chartGradientMap G) hJ hB w)
  change zeroExtendL2 volume U hU v =ᵐ[volume] _
  filter_upwards [zeroExtendL2_ae volume U hU v, hw, hv] with y hy hw hv
  rw [hy]
  by_cases hh : y ∈ U
  · simp only [indicator_of_mem hh]
    exact (hv hh).trans (congrArg (chartGradientMap G y) (hw hh))
  · simp only [indicator_of_notMem hh]
public def chartH1Pair (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    H1Pair m →L[ℝ] H1Pair m :=
  (chartComposeL2 volume volume U hU G hG.continuous.measurable hc hmap).prodMap
    (chartGradientL2 U hU G hG hc hmap hM)
theorem chartH1Pair_value_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y)) :=
  chartComposeL2_ae volume volume U hU G hG.continuous.measurable hc hmap p.1
theorem chartH1Pair_gradient_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).2 =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (p.2 (G y))) :=
  chartGradientL2_ae U hU G hG hc hmap hM p.2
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
theorem chartH1Pair_smooth
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ ∞ G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ)
    (hsu : HasCompactSupport u) (hsψ : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (hψG : ∀ y ∈ U, ψ y = u (G y)) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM (smoothH1Pair u hu hsu) =
      smoothH1Pair ψ hψ hsψ := by
  have hq : Measure.QuasiMeasurePreserving G (volume.restrict U) volume :=
    ⟨hG.continuous.measurable, Measure.absolutelyContinuous_of_le_smul hmap⟩
  have hvalue := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_value_ae u hu hsu))
  have hgradient := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_gradient_ae u hu hsu))
  have hchain (y) (hy : y ∈ U) :
      OAI.Analysis.PDE.Variational.cellGradient ψ y = chartGradientMap G y (OAI.Analysis.PDE.Variational.cellGradient u (G y)) := by
    have he : ψ =ᶠ[𝓝 y] u ∘ G := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hψG z hz
    have hh := cellGradient_comp_chart (hG.differentiable (by simp) y)
      (hu.differentiable (by simp) (G y))
    have heq : OAI.Analysis.PDE.Variational.cellGradient ψ y = OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) y := by
      ext i
      exact congrArg (fun T => T (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ))
    exact heq.trans hh
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [chartH1Pair_value_ae U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_value_ae ψ hψ hsψ, hvalue] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hψG y hh]
    · rw [indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport (fun ht => hh (hψU ht))]
  · apply Lp.ext
    filter_upwards [chartH1Pair_gradient_ae U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_gradient_ae ψ hψ hsψ, hgradient] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hchain y hh]
    · rw [indicator_of_notMem hh]
      ext i
      simp only [PiLp.zero_apply, OAI.Analysis.PDE.Variational.cellGradient_apply,
        fderiv_of_notMem_tsupport ℝ (fun ht => hh (hψU ht)), zero_apply]
theorem H1Zero.chart_pullback
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hΩ : Ω ⊆ V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    {p : H1Pair m} (hp : p ∈ H1Zero Ω) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM p ∈
      H1Zero (U ∩ G ⁻¹' Ω) := by
  have hclosed : IsClosed {q : H1Pair m |
      chartH1Pair U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM q ∈
        H1Zero (U ∩ G ⁻¹' Ω)} :=
    isClosed_closure.preimage (chartH1Pair U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hclosed hp
  rintro q ⟨u, hu, hsu, huΩ, rfl⟩
  obtain ⟨ψ, hψ, hsψ, hψU, hψP, _⟩ :=
    exists_compact_chart_test hV hU hUb hP hG hPV hGP u hu hsu (huΩ.trans hΩ)
  have hψG : ∀ y ∈ U, ψ y = u (G y) := by
    intro y hy
    have hh := hψP (G y) (hGU hy)
    rwa [hPG y hy] at hh
  change chartH1Pair U hU.measurableSet G (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hc hmap hM (smoothH1Pair u hu hsu) ∈
    H1Zero (U ∩ G ⁻¹' Ω)
  rw [chartH1Pair_smooth hU G hG hc hmap hM u ψ hu hψ hsu hsψ hψU hψG]
  apply smoothH1Pair_mem_H1Zero
  have hsupport : tsupport ψ ⊆ G ⁻¹' tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport u).preimage hG.continuous)
    intro y hy
    have hyU : y ∈ U := hψU (subset_closure hy)
    apply subset_closure
    change u (G y) ≠ 0
    rwa [← hψG y hyU]
  intro y hy
  exact ⟨hψU hy, huΩ (hsupport hy)⟩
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
theorem exists_chartH1Pullback
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x) :
    ∃ T : H1Pair m →L[ℝ] H1Pair m,
      (∀ p, (T p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y))) ∧
      (∀ p, (T p).2 =ᵐ[volume]
        U.indicator (fun y => chartGradientMap G y (p.2 (G y)))) ∧
      (∀ Ω ⊆ V, ∀ p ∈ H1Zero Ω, T p ∈ H1Zero (U ∩ G ⁻¹' Ω)) := by
  have hUc : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP1.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn
    (continuous_chartGradientMap hG1).continuousOn
  have hmap : Measure.map G (volume.restrict U) ≤ ENNReal.ofReal C • volume := by
    apply chart_map_measure_le_of_fderiv volume hU hV hG.continuous
      (hP.differentiable (by simp)) hGU hPV hPG hGP
    intro y hy
    simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)
  have hb : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M :=
    fun y hy => hM y (subset_closure hy)
  refine ⟨chartH1Pair U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb,
    ?_, ?_, ?_⟩
  · exact chartH1Pair_value_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · exact chartH1Pair_gradient_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · intro Ω hΩ p hp
    exact OAI.Analysis.PDE.Weak.H1Zero.chart_pullback hU hV hUb hΩ hG hP hGU hPV hPG hGP
      ENNReal.ofReal_ne_top hmap hb hp
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Energy ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem differenceQuotient_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : X) (h : ℝ) (A : X → E →L[ℝ] E) (G : X → E) (x : X) :
    differenceQuotient v h (fun y ↦ A y (G y)) x =
      A (x + h • v) (differenceQuotient v h G x) +
        (differenceQuotient v h A x) (G x) := by
  simp only [differenceQuotient, map_smul, map_sub, smul_apply,
    sub_apply]
  module
theorem weightedYoung {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    2 * a * b ≤ lam * a ^ 2 + lam⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ hlam).mp
  have hi : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
  nlinarith [sq_nonneg (lam * a - b)]
theorem cutoff_energy_pointwise (A : E →L[ℝ] E) {lam Λ : ℝ}
    (hlam : 0 < lam) (_ : 0 ≤ Λ) (hA : ‖A‖ ≤ Λ)
    (hell : ∀ p : E, lam * ‖p‖ ^ 2 ≤ inner ℝ (A p) p)
    (η u : ℝ) (p g : E) :
    (lam / 2) * η ^ 2 * ‖p‖ ^ 2 ≤
      inner ℝ (A p) (η ^ 2 • p + (2 * η * u) • g) +
        (2 * Λ ^ 2 / lam) * u ^ 2 * ‖g‖ ^ 2 := by
  have hinner : |inner ℝ (A p) g| ≤ Λ * ‖p‖ * ‖g‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((A.le_opNorm p).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        (norm_nonneg _))
  have hcross : -(2 * |η| * |u| * (Λ * ‖p‖ * ‖g‖)) ≤
      2 * η * u * inner ℝ (A p) g := by
    have hab := neg_abs_le (2 * η * u * inner ℝ (A p) g)
    have hm := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * |η| * |u| by positivity)
    norm_num only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hab
    linarith
  have hprincipal := mul_le_mul_of_nonneg_left (hell p) (sq_nonneg η)
  have hy := weightedYoung (show 0 < lam / 2 by positivity)
    (|η| * ‖p‖) (Λ * |u| * ‖g‖)
  have hη : |η| ^ 2 = η ^ 2 := sq_abs η
  have hu : |u| ^ 2 = u ^ 2 := sq_abs u
  have hinv : (lam / 2)⁻¹ = 2 / lam := by field_simp
  rw [hinv] at hy
  simp only [mul_pow, hη, hu] at hy
  simp only [inner_add_right, real_inner_smul_right]
  simp only [div_eq_mul_inv] at hy ⊢
  nlinarith
variable [CompleteSpace E]
theorem gradient_cutoff_square {η u : E → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : E) :
    gradient (fun y ↦ η y ^ 2 * u y) x =
      η x ^ 2 • gradient u x + (2 * η x * u x) • gradient η x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_add, map_smul, map_smul,
    toDual_gradient, toDual_gradient]
  change fderiv ℝ ((fun y ↦ η y ^ 2) * u) x = _
  rw [(((hη x).hasFDerivAt.pow 2).mul (hu x).hasFDerivAt).fderiv]
  ext v
  simp
  ring
theorem gradient_differenceQuotient (v : E) (h : ℝ) {u : E → ℝ}
    (hu : Differentiable ℝ u) (x : E) :
    gradient (differenceQuotient v h u) x = differenceQuotient v h (gradient u) x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  ext w
  rw [fderiv_differenceQuotient v h hu x w]
  simp [differenceQuotient, toDual_gradient]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Coefficient ===
section
noncomputable section
open _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}
omit [NormedSpace ℝ X] in
theorem norm_cutoffL2_le (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    ‖cutoffL2 η hη hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (scalarField η) (continuous_scalarField hη).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_scalarField_le η x).trans (hM x)) u
omit [NormedSpace ℝ X] in
theorem norm_vectorProductL2_le (g : X → E) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    ‖vectorProductL2 g hg hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (vectorField g) (continuous_vectorField hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_vectorField_le g x).trans (hM x)) u
omit [NormedSpace ℝ X] in
theorem inner_cutoffL2 (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u w : Lp E 2 μ) :
    inner ℝ u (cutoffL2 η hη hM w) = inner ℝ (cutoffL2 η hη hM u) w := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM w] with x hx hy
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
theorem fieldMultiplier_inner (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u w : Lp E 2 μ) :
    inner ℝ (fieldMultiplierCLM A hA hM u) w =
      ∫ x, inner ℝ (A x (u x)) (w x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldMultiplierCLM_ae A hA hM u] with x hx
  rw [hx]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
theorem fieldMultiplier_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) (u : Lp E 2 μ) :
    lam * ‖u‖ ^ 2 ≤ inner ℝ (fieldMultiplierCLM A hA hM u) u := by
  calc
    _ = ∫ x, lam * inner ℝ (u x) (u x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (fieldMultiplierCLM A hA hM u x) (u x) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul lam)
        (L2.integrable_inner (𝕜 := ℝ) _ _)
      filter_upwards [fieldMultiplierCLM_ae A hA hM u, hell] with x hx he
      rw [hx, real_inner_self_eq_norm_sq]
      exact he _
    _ = _ := (L2.inner_def _ _).symm
omit [NormedSpace ℝ X] in
theorem cutoffL2_fieldMultiplier (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B)
    (u : Lp E 2 μ) :
    cutoffL2 η hη hM (fieldMultiplierCLM A hA hB u) =
      fieldMultiplierCLM A hA hB (cutoffL2 η hη hM u) := by
  apply Lp.ext
  filter_upwards [cutoffL2_ae η hη hM (fieldMultiplierCLM A hA hB u),
    fieldMultiplierCLM_ae A hA hB u,
    fieldMultiplierCLM_ae A hA hB (cutoffL2 η hη hM u), cutoffL2_ae η hη hM u]
    with x hx hy hz hw
  rw [hx, hy, hz, hw, map_smul]
variable [μ.IsAddRightInvariant]
theorem differenceQuotientL2_fieldMultiplier (v : X) (h : ℝ)
    (A : X → E →L[ℝ] E) (hA : Continuous A) {M D : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) (hD : ∀ x, ‖differenceQuotient v h A x‖ ≤ D)
    (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u) =
      fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hM _) (differenceQuotientL2 μ v h u) +
      fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u)
  filter_upwards [coe_differenceQuotientL2 μ v h
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u),
    fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u, ht,
    Lp.coeFn_add
      (fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u))
      (fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u),
    fieldMultiplierCLM_ae (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u),
    fieldMultiplierCLM_ae (differenceQuotient v h A)
      (continuous_differenceQuotient v h hA).aestronglyMeasurable
      (Eventually.of_forall hD) u,
    coe_differenceQuotientL2 μ v h u] with x hx hy hz hw hp hq hr
  rw [hx, hw]
  simp only [Pi.add_apply, hp, hq, hr, differenceQuotient, hy, hz,
    map_smul, map_sub, smul_apply, sub_apply]
  module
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
theorem cellGradient_translate {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (a x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y => u (y + a)) x = OAI.Analysis.PDE.Variational.cellGradient u (x + a) := by
  ext i
  change fderiv ℝ (fun y => u (y + a)) x (Pi.single i 1) = _
  have hh := ((hu (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)).fderiv
  simpa using! congrArg (fun L => L (Pi.single i 1)) hh
theorem translateH1Pair_smooth (a : OAI.Analysis.PDE.Variational.CellCoordinates m) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    translateH1Pair a (smoothH1Pair u hu hs) =
      smoothH1Pair (fun x => u (x + a)) (hu.comp (contDiff_id.add contDiff_const))
        (hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding) := by
  apply Prod.ext
  · change translateL2 volume a _ = _
    apply Lp.ext
    have hv : (smoothH1Pair u hu hs).1 =ᵐ[volume] u :=
      (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
    have ht := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hv
    filter_upwards [coe_translateL2 volume a (smoothH1Pair u hu hs).1, ht,
      ((hu.comp (contDiff_id.add contDiff_const)).continuous.memLp_of_hasCompactSupport
        (hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding)).coeFn_toLp]
      with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  · change translateL2 volume a _ = _
    apply Lp.ext
    have hv : (smoothH1Pair u hu hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).coeFn_toLp
    have ht := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hv
    have huc : ContDiff ℝ ∞ (fun x => u (x + a)) := hu.comp (contDiff_id.add contDiff_const)
    have hsc := hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding
    filter_upwards [coe_translateL2 volume a (smoothH1Pair u hu hs).2, ht,
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (huc.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hsc)).coeFn_toLp] with x hx hy hz
    exact hx.trans (hy.trans ((cellGradient_translate (hu.differentiable (by simp)) a x).symm.trans hz.symm))
theorem differenceH1Pair_smooth (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    differenceH1Pair v h (smoothH1Pair u hu hs) =
      smoothH1Pair (differenceQuotient v h u) (contDiff_differenceQuotient v h hu)
        (hasCompactSupport_differenceQuotient hs v h) := by
  apply Prod.ext
  · change differenceQuotientL2 volume v h
      ((hu.continuous.memLp_of_hasCompactSupport hs).toLp u) = _
    rw [differenceQuotientL2_toLp]
    rfl
  · change differenceQuotientL2 volume v h
      (((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).toLp (OAI.Analysis.PDE.Variational.cellGradient u)) = _
    rw [differenceQuotientL2_toLp]
    apply Lp.ext
    have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)
    have huc := contDiff_differenceQuotient v h hu
    have hsc := hasCompactSupport_differenceQuotient hs v h
    filter_upwards [(memLp_differenceQuotient volume v h hg).coeFn_toLp,
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (huc.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hsc)).coeFn_toLp] with x hx hy
    exact hx.trans ((cellGradient_differenceQuotient v h (hu.differentiable (by simp)) x).symm.trans hy.symm)
theorem H1Zero.translate {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (a : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hshift : (fun x => x + a) ⁻¹' Ω ⊆ Ω') :
    translateH1Pair a p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m | translateH1Pair a q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (translateH1Pair a).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change translateH1Pair a (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [translateH1Pair_smooth]
  apply smoothH1Pair_mem_H1Zero
  change tsupport (u ∘ (Homeomorph.addRight a)) ⊆ Ω'
  rw [tsupport_comp_eq_preimage u (Homeomorph.addRight a)]
  exact (preimage_mono hΩ).trans hshift
theorem H1Zero.difference {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (hsub : Ω ⊆ Ω') (hshift : (fun x => x + h • v) ⁻¹' Ω ⊆ Ω') :
    differenceH1Pair v h p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m | differenceH1Pair v h q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (differenceH1Pair v h).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change differenceH1Pair v h (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [differenceH1Pair_smooth]
  apply smoothH1Pair_mem_H1Zero
  exact (tsupport_differenceQuotient_subset u v h).trans
    (union_subset ((preimage_mono hΩ).trans hshift) (hΩ.trans hsub))
theorem H1Zero.tangential_difference
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) {p : H1Pair m}
    (hp : p ∈ H1Zero {x | 0 < ℓ x}) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (hv : ℓ v = 0) (h : ℝ) :
    differenceH1Pair v h p ∈ H1Zero {x | 0 < ℓ x} := by
  apply OAI.Analysis.PDE.Weak.H1Zero.difference hp v h Subset.rfl
  intro x hx
  simpa only [mem_preimage, Set.mem_ofPred_eq, map_add, map_smul, hv, smul_zero, add_zero] using hx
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
theorem WeakDivergenceEquation.congr_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H H' : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f f' : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : H =ᵐ[volume] H')
    (hf : f =ᵐ[volume] f') : WeakDivergenceEquation Ω H' f' := by
  intro φ hφ hs hΩ
  calc
    (∫ x, inner ℝ (H' x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) =
        ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      rw [hx]
    _ = ∫ x, f x * φ x := hweak φ hφ hs hΩ
    _ = ∫ x, f' x * φ x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
theorem WeakDivergenceEquation.h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f) {q : H1Pair m} (hq : q ∈ H1Zero Ω) :
    inner ℝ H q.2 = inner ℝ f q.1 := by
  have hc : IsClosed {p : H1Pair m | inner ℝ H p.2 = inner ℝ f p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
  rintro p ⟨φ, hφ, hs, hΩ, rfl⟩
  change inner ℝ H (smoothH1Pair φ hφ hs).2 = inner ℝ f (smoothH1Pair φ hφ hs).1
  have hgrad : inner ℝ H (smoothH1Pair φ hφ hs).2 =
      ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient φ :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
  have hval : inner ℝ f (smoothH1Pair φ hφ hs).1 = ∫ x, f x * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).1 =ᵐ[volume] φ :=
      (hφ.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hgrad, hval]
  exact hweak φ hφ hs hΩ
theorem WeakDivergenceEquation.h1Zero_test_memLp
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    {q : H1Pair m} (hq : q ∈ H1Zero Ω) :
    inner ℝ (hH.toLp H) q.2 = inner ℝ (hf.toLp f) q.1 := by
  exact OAI.Analysis.PDE.Weak.WeakDivergenceEquation.h1Zero_test
    (OAI.Analysis.PDE.Weak.WeakDivergenceEquation.congr_ae hweak hH.coeFn_toLp.symm hf.coeFn_toLp.symm) hq
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Adjoint ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem inner_differenceQuotientL2 (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (u w : Lp V 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) w =
      -inner ℝ u (differenceQuotientL2 μ v (-h) w) := by
  calc
    _ = ∫ x, inner ℝ (differenceQuotient v h u x) (w x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v h u] with x hx
      rw [hx]
    _ = -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) w x) ∂μ) := by
      apply integral_differenceQuotient_inner
      · exact integrable_inner_of_memLp (Lp.memLp u) (Lp.memLp w)
      · exact integrable_inner_of_memLp
          ((Lp.memLp u).comp_measurePreserving (measurePreserving_add_right μ (h • v)))
          (Lp.memLp w)
    _ = _ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v (-h) w] with x hx
      rw [hx]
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
theorem WeakDivergenceEquation.shifted_h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) (q : H1Pair m)
    (hq : differenceH1Pair v (-h) q ∈ H1Zero Ω) :
    inner ℝ (differenceQuotientL2 volume v h H) q.2 =
      -inner ℝ f (differenceQuotientL2 volume v (-h) q.1) := by
  have he := hweak.h1Zero_test hq
  change inner ℝ H (differenceQuotientL2 volume v (-h) q.2) =
    inner ℝ f (differenceQuotientL2 volume v (-h) q.1) at he
  rw [inner_differenceQuotientL2, he]
theorem WeakDivergenceEquation.shifted_h1Zero_test_bound
    {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) {q : H1Pair m}
    (hq : q ∈ H1Zero Ω')
    (hback : differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    |inner ℝ (differenceQuotientL2 volume (Pi.single j 1) h H) q.2| ≤
      ‖f‖ * ‖q.2‖ := by
  rw [hweak.shifted_h1Zero_test (Pi.single j 1) h q hback, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hq j (neg_ne_zero.mpr hh)) (norm_nonneg _))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem coercive_cutoff_energy_bound (A : E →L[ℝ] E) (P U Q R : E)
    {lam Λ F : ℝ} (hlam : 0 < lam) (_ : 0 ≤ Λ) (hF : 0 ≤ F)
    (hA : ‖A‖ ≤ Λ)
    (hell : lam * ‖P‖ ^ 2 ≤ inner ℝ (A P) P)
    (hQ : ‖Q‖ ≤ ‖P‖ + 2 * ‖U‖)
    (heq : |inner ℝ (A P) (P + (2 : ℝ) • U) + inner ℝ R Q| ≤ F * ‖Q‖) :
    ‖P‖ ^ 2 ≤
      ((F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam +
        4 * (F + ‖R‖) * ‖U‖) / lam := by
  have hcross : |inner ℝ (A P) U| ≤ Λ * ‖P‖ * ‖U‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm P).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (norm_nonneg _))
  have hr := abs_real_inner_le_norm R Q
  have he := (le_abs_self _).trans heq
  have hl := neg_abs_le (inner ℝ R Q)
  have hc := neg_abs_le (inner ℝ (A P) U)
  have hqmul := mul_le_mul_of_nonneg_left hQ (show 0 ≤ F + ‖R‖ by positivity)
  have hmain : lam * ‖P‖ ^ 2 ≤
      (F + ‖R‖ + 2 * Λ * ‖U‖) * ‖P‖ + 2 * (F + ‖R‖) * ‖U‖ := by
    simp only [inner_add_right, real_inner_smul_right] at he
    nlinarith
  have hy := weightedYoung hlam ‖P‖ (F + ‖R‖ + 2 * Λ * ‖U‖)
  apply (le_div_iff₀ hlam).mpr
  have hi : (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam =
      lam⁻¹ * (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 := by ring
  rw [hi]
  nlinarith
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
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
omit [NormedSpace ℝ X] in
theorem vectorProductL2_cutoff (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (g : X → E) (hg : Continuous g) {K : ℝ}
    (hK : ∀ x, ‖g x‖ ≤ K) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hK (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (vectorProductL2 g hg hK u) := by
  apply Lp.ext
  filter_upwards [vectorProductL2_ae g hg hK (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM (vectorProductL2 g hg hK u),
    vectorProductL2_ae g hg hK u] with x hx hy hz hw
  rw [hx, hy, hz, hw]
  simp [smul_smul]
variable {m : ℕ}
theorem cutoffH1Pair_twice_gradient (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2 =
      cutoffL2 η hη.continuous hM
        (cutoffL2 η hη.continuous hM p.2 +
          (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) := by
  change cutoffL2 η hη.continuous hM
      (cutoffL2 η hη.continuous hM p.2 +
        vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK
        (cutoffL2 η hη.continuous hM p.1) = _
  rw [vectorProductL2_cutoff, map_add, map_add, map_smul]
  module
theorem cutoffH1Pair_twice_gradient_norm (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {K : ℝ}
    (hM : ∀ x, |η x| ≤ 1) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    ‖(cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2‖ ≤
      ‖cutoffL2 η hη.continuous hM p.2‖ +
        2 * ‖vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ := by
  rw [cutoffH1Pair_twice_gradient]
  calc
    _ ≤ 1 * ‖cutoffL2 η hη.continuous hM p.2 +
        (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ :=
      norm_cutoffL2_le η hη.continuous hM _
    _ ≤ _ := by
      simpa [norm_smul] using norm_add_le
        (cutoffL2 η hη.continuous hM p.2)
        ((2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1)
theorem H1Zero.cutoff_difference_test {p : H1Pair m} (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hsub : tsupport η ⊆ Ω) (hshift : (fun x ↦ x + (-h) • v) ⁻¹' tsupport η ⊆ Ω) :
    let q := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK
      (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK (differenceH1Pair v h p))
    q ∈ H1Zero (tsupport η) ∧ differenceH1Pair v (-h) q ∈ H1Zero Ω := by
  dsimp only
  have hd := OAI.Analysis.PDE.Weak.H1Zero.difference hp v h (Subset.rfl) (subset_univ _)
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hM hK (inter_subset_left : tsupport η ∩ univ ⊆ tsupport η)
  have hcc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hM hK (inter_subset_left : tsupport η ∩ tsupport η ⊆ tsupport η)
  exact ⟨hcc, OAI.Analysis.PDE.Weak.H1Zero.difference hcc v (-h) hsub hshift⟩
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
theorem interior_difference_energy_of_admissible
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    {Ωtest : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hadmissible :
      let q := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK
          (differenceH1Pair (Pi.single j 1) h p))
      q ∈ H1Zero Ωtest ∧ differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  let T := cutoffL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) (μ := volume) η hη.continuous hηM
  let W := vectorProductL2 (μ := volume) (OAI.Analysis.PDE.Variational.cellGradient η)
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hηK
  let B := fieldMultiplierCLM (μ := volume) (fun x ↦ A (x + h • v))
    (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hAM (x + h • v))
  let R := fieldMultiplierCLM (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  let P := T (differenceQuotientL2 volume v h p.2)
  let U := W (differenceQuotientL2 volume v h p.1)
  let q := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK
    (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK (differenceH1Pair v h p))
  have hq := hadmissible
  have hQ : q.2 = T (P + (2 : ℝ) • U) :=
    cutoffH1Pair_twice_gradient η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK (differenceH1Pair v h p)
  have hQn : ‖q.2‖ ≤ ‖P‖ + 2 * ‖U‖ :=
    cutoffH1Pair_twice_gradient_norm η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK (differenceH1Pair v h p)
  have hBn : ‖B‖ ≤ Λ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hΛ
    intro z
    exact norm_fieldMultiplier_le (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hAM (x + h • v)) z
  have hBe : lam * ‖P‖ ^ 2 ≤ inner ℝ (B P) P :=
    fieldMultiplier_lower_bound _ _ _ (Eventually.of_forall fun x ↦ hell (x + h • v)) P
  have hid : inner ℝ
      (differenceQuotientL2 volume v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2)) q.2 =
      inner ℝ (B P) (P + (2 : ℝ) • U) + inner ℝ R q.2 := by
    rw [differenceQuotientL2_fieldMultiplier v h A hA hAM hDA, inner_add_left]
    congr 1
    rw [hQ, inner_cutoffL2, cutoffL2_fieldMultiplier]
  have he := hweak.shifted_h1Zero_test_bound j hh hq.1 hq.2
  change |inner ℝ (differenceQuotientL2 volume v h _) q.2| ≤ ‖f‖ * ‖q.2‖ at he
  rw [hid] at he
  have hraw := coercive_cutoff_energy_bound B P U q.2 R hlam hΛ (norm_nonneg f) hBn hBe hQn he
  have hUn : ‖U‖ ≤ K * ‖p.2‖ := by
    exact (norm_vectorProductL2_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j hh) hK0)
  have hRn : ‖R‖ ≤ D * ‖p.2‖ := norm_fieldMultiplier_le (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  have hsum : ‖f‖ + ‖R‖ + 2 * Λ * ‖U‖ ≤
      ‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hUn (show 0 ≤ 2 * Λ by positivity)]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum
  have hprod : 4 * (‖f‖ + ‖R‖) * ‖U‖ ≤
      4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖) := by
    exact mul_le_mul (by linarith) hUn (norm_nonneg _)
      (by positivity)
  exact hraw.trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hsq hlam.le) hprod) hlam.le)
theorem interior_difference_energy
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ Ω)
    (hshift : (fun x ↦ x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  exact interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hp f hweak η hη hηM hηK j hh hDA
    (OAI.Analysis.PDE.Weak.H1Zero.cutoff_difference_test hp η hη hηM hηK (Pi.single j 1) h hsub hshift)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorGeometry ===
section
noncomputable section
open Set _root_.MeasureTheory Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem exists_small_backward_shifts {S Ω : Set X} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsub : S ⊆ Ω) (v : X) (hv : ‖v‖ ≤ 1) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ (∀ n, s n ≠ 0) ∧
      ∀ n, (fun x ↦ x + (-s n) • v) ⁻¹' S ⊆ Ω := by
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_cthickening_subset_open hΩ hsub
  let s : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have hspos : ∀ n, 0 < s n := fun n ↦ div_pos hδ (by positivity)
  have hsbound : ∀ n, s n ≤ δ := by
    intro n
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨s, ?_, fun n ↦ (hspos n).ne', ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa [s, div_eq_mul_inv] using ht
  · intro n x hx
    change x + (-s n) • v ∈ S at hx
    apply hthick
    apply closedBall_subset_cthickening hx δ
    change dist x (x + (-s n) • v) ≤ δ
    simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hspos n)]
    exact (mul_le_mul_of_nonneg_left hv (hspos n).le).trans (by simpa using hsbound n)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.TestLimit ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
omit [CompleteSpace V] in
theorem tendsto_differenceQuotient (φ : X → V) (hφ : Differentiable ℝ φ)
    (v x : X) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ differenceQuotient v (s n) φ x) atTop
      (𝓝 (fderiv ℝ φ x v)) := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      (hφ (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs0⟩
  simpa only [slope, sub_zero, zero_smul, add_zero, Function.comp_def, differenceQuotient,
    vsub_eq_sub]
    using hd.tendsto_slope.comp hs'
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
theorem tendsto_integral_inner_differenceQuotient (μ : Measure X) (u φ : X → V)
    (hu : Integrable u μ) (hφ : ContDiff ℝ 1 φ) (v : X) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ ∫ x, inner ℝ (u x) (differenceQuotient v (s n) φ x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖ * (M * ‖v‖))
  · intro n
    exact hu.aestronglyMeasurable.inner
      (continuous_differenceQuotient v (s n) hφ.continuous).aestronglyMeasurable
  · exact hu.norm.mul_const _
  · intro n
    apply Eventually.of_forall
    intro x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_differenceQuotient_le φ hφ v x (hs0 n) (fun t _ ↦ hM _)) (norm_nonneg _))
  · apply Eventually.of_forall
    intro x
    exact tendsto_const_nhds.inner (tendsto_differenceQuotient φ
      (hφ.differentiable one_ne_zero) v x hs hs0)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.WeakCompactness ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
theorem exists_weak_limit_preserving_scalar_limits {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, ‖g‖ ≤ C ∧ ∀ (v : H) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l) → inner ℝ g v = l := by
  let w : ℕ → WeakDual ℝ H := fun n ↦ StrongDual.toWeakDual (toDual ℝ H (u n))
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hc : IsCompact K := WeakDual.isCompact_closedBall 0 C
  have hmem : Tendsto w atTop (𝓟 K) := by
    apply tendsto_principal.mpr
    apply Eventually.of_forall
    intro n
    change toDual ℝ H (u n) ∈ Metric.closedBall 0 C
    simpa using hC n
  obtain ⟨z, hz, hcluster⟩ := hc.exists_clusterPt hmem
  let g : H := (toDual ℝ H).symm (WeakDual.toStrongDual z)
  refine ⟨g, ?_, ?_⟩
  · change WeakDual.toStrongDual z ∈ Metric.closedBall 0 C at hz
    simpa [g] using hz
  · intro v l hl
    have hlim : Tendsto (fun a : WeakDual ℝ H ↦ a v) (map w atTop) (𝓝 l) := by
      change Tendsto (fun n ↦ inner ℝ (u n) v) atTop (𝓝 l)
      exact hl
    have hc' := hcluster.map (WeakDual.eval_continuous v).continuousAt hlim
    have he : z v = l := eq_of_nhds_neBot hc'
    change (toDual ℝ H g) v = l
    simpa [g] using he
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Derivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
public def HasWeakDirectionalDerivative (v : X) (u g : X → V) : Prop :=
  ∀ φ : X → V, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
omit [SecondCountableTopology X] [CompleteSpace V] [IsLocallyFiniteMeasure μ] in
theorem inner_differenceQuotientL2_toLp (v : X) (h : ℝ) (u : Lp V 2 μ)
    {φ : X → V} (hφ : MemLp φ 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) (hφ.toLp φ) =
      -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) φ x) ∂μ) := by
  rw [inner_differenceQuotientL2, differenceQuotientL2_toLp, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(memLp_differenceQuotient μ v (-h) hφ).coeFn_toLp] with x hx
  rw [hx]
theorem hasWeakDerivative_of_difference_limits (u g : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hlimit : ∀ (w : Lp V 2 μ) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (differenceQuotientL2 μ v (s n) u) w) atTop (𝓝 l) →
        inner ℝ g w = l) : HasWeakDirectionalDerivative μ v u g := by
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]
theorem exists_weakDerivative_of_differenceQuotient_bound (u : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) {C : ℝ}
    (hC : ∀ n, ‖differenceQuotientL2 μ v (s n) u‖ ≤ C) :
    ∃ g : Lp V 2 μ, ‖g‖ ≤ C ∧ HasWeakDirectionalDerivative μ v u g := by
  obtain ⟨g, hg, hlimit⟩ := exists_weak_limit_preserving_scalar_limits
    (fun n ↦ differenceQuotientL2 μ v (s n) u) hC
  refine ⟨g, hg, ?_⟩
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Localization ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]
theorem differenceQuotientL2_cutoff (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (differenceQuotientL2 μ v h u) +
        cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (cutoffL2_ae η hη hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, ht,
    Lp.coeFn_add (cutoffL2 η hη hM (differenceQuotientL2 μ v h u))
      (cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
        hL (translateL2 μ (h • v) u)),
    cutoffL2_ae η hη hM (differenceQuotientL2 μ v h u),
    cutoffL2_ae (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz,
    smul_eq_mul]
  module
theorem norm_differenceQuotientL2_cutoff_le (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    ‖differenceQuotientL2 μ v h (cutoffL2 η hη hM u)‖ ≤
      ‖cutoffL2 η hη hM (differenceQuotientL2 μ v h u)‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_cutoff μ η hη hM v h hL u]
  have hb := norm_cutoffL2_le (differenceQuotient v h η)
    (continuous_differenceQuotient v h hη) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans (add_le_add le_rfl hb)
variable [IsLocallyFiniteMeasure μ]
omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
theorem integrable_cutoffL2 (η : X → ℝ) (hη : Continuous η)
    (hs : HasCompactSupport η) {M : ℝ} (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    Integrable (cutoffL2 η hη hM u : X → E) μ := by
  have hu : IntegrableOn (cutoffL2 η hη hM u : X → E) (tsupport η) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport η)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (cutoffL2 η hη hM u)).restrict (tsupport η)).integrable (by norm_num)
  have he : (cutoffL2 η hη hM u : X → E) =ᵐ[μ]
      (tsupport η).indicator (cutoffL2 η hη hM u : X → E) := by
    filter_upwards [cutoffL2_ae η hη hM u] with x hx
    by_cases hxs : x ∈ tsupport η
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm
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
theorem interior_weak_gradient_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L) (hsub : tsupport η ⊆ Ω)
    (j : Fin (m + 1)) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      ‖g‖ ≤ Real.sqrt
        (((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
          4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam) + L * ‖p.2‖ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hΩ hsub v hv.le
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_weakDerivative_of_differenceQuotient_bound volume
    (cutoffL2 η hη.continuous hηM p.2)
    (integrable_cutoffL2 volume η hη.continuous hs hηM p.2) v hs0 hsn
  intro n
  have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
    intro x
    simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
      (fun t _ ↦ hDA _)
  have hηD : ∀ x, |differenceQuotient v (s n) η x| ≤ L := by
    intro x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) v x (hsn n) (fun t _ ↦ hηL _)
  have henergy := interior_difference_energy A hA.continuous hlam hΛ hD hK hAM hell
    p hp f hweak η hη hηM hηK j (hsn n) hAD hsub (hshift n)
  have hn : ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ≤ Real.sqrt E := by
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
  exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hηM v (s n) hηD p.2).trans
    (add_le_add hn le_rfl)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.CoefficientExtension ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def ellipticExtension (A : X → E →L[ℝ] E) (θ : X → ℝ) (lam : ℝ) (x : X) : E →L[ℝ] E :=
  θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ E)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem ellipticExtension_eq {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (lam : ℝ) {x : X} (hx : θ x = 1) : ellipticExtension A θ lam x = A x := by
  simp [ellipticExtension, hx]
theorem contDiff_ellipticExtension {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (lam : ℝ) :
    ContDiff ℝ 1 (ellipticExtension A θ lam) :=
  (hθ.smul hA).add ((contDiff_const.sub hθ).smul contDiff_const)
omit [NormedSpace ℝ X] in
theorem ellipticExtension_elliptic {A : X → E →L[ℝ] E} {θ : X → ℝ}
    {Ω : Set X} {lam : ℝ} (hθ : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hs : tsupport θ ⊆ Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z) :
    ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (ellipticExtension A θ lam x z) z := by
  intro x z
  by_cases hx : θ x = 0
  · simp [ellipticExtension, hx, real_inner_smul_left]
  · have hAx := hell x (hs (subset_tsupport θ hx)) z
    have hm := mul_le_mul_of_nonneg_left hAx (hθ x).1
    simp only [ellipticExtension, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith
theorem ellipticExtension_bounded_C1 [CompleteSpace E] {A : X → E →L[ℝ] E} {θ : X → ℝ}
    (hA : ContDiff ℝ 1 A) (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (lam : ℝ) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
      (∀ x, ‖ellipticExtension A θ lam x‖ ≤ M) ∧
      (∀ x, ‖fderiv ℝ (ellipticExtension A θ lam) x‖ ≤ D) := by
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (X →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let C : E →L[ℝ] E := lam • ContinuousLinearMap.id ℝ E
  let B : X → E →L[ℝ] E := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ 1 B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  obtain ⟨M, hM⟩ := (hBs.isCompact_range hB.continuous).isBounded.exists_norm_le
  have hDBs : HasCompactSupport (fderiv ℝ B) := hBs.fderiv (𝕜 := ℝ)
  have hDBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  have hDBnorm : Continuous (fun x ↦ ‖fderiv ℝ B x‖) := hDBc.norm
  obtain ⟨D, hD⟩ := (hDBs.norm.isCompact_range hDBnorm).bddAbove
  have hM0 : 0 ≤ M := (norm_nonneg (B 0)).trans (hM _ (mem_range_self 0))
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ B 0)).trans (hD (mem_range_self 0))
  have he : ellipticExtension A θ lam = fun x ↦ C + B x := by
    funext x
    dsimp [ellipticExtension, C, B]
    module
  refine ⟨‖C‖ + M, D, by positivity, hD0, ?_, ?_⟩
  · intro x
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hM _ (mem_range_self x)))
  · intro x
    rw [he]
    have hd := (((hB.differentiable one_ne_zero) x).hasFDerivAt.const_add C).fderiv
    rw [hd]
    exact hD (mem_range_self x)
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
theorem contDiff_cellGradient {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (OAI.Analysis.PDE.Variational.cellGradient η) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ η x (Pi.single i 1))
  exact (hη.fderiv_right (by simp)).clm_apply contDiff_const
theorem exists_cellGradient_derivative_bound {m : ℕ} {η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := by
  have hg := contDiff_cellGradient hη
  have hgs := hasCompactSupport_cellGradient hs
  obtain ⟨J, hJ⟩ := ((hgs.fderiv (𝕜 := ℝ)).isCompact_range
    (hg.continuous_fderiv (by simp))).isBounded.exists_norm_le
  have hJ' : ∀ x, ‖fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J := fun x ↦ hJ _ (mem_range_self x)
  exact ⟨J, (norm_nonneg _).trans (hJ' 0), hJ'⟩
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
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def coordinateDerivative (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) (i : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellCoordinates m → E :=
  fun x ↦ fderiv ℝ f x (Pi.single i 1)
public def iteratedCoordinateDerivative : List (Fin (m + 1)) →
    (OAI.Analysis.PDE.Variational.CellCoordinates m → E) → OAI.Analysis.PDE.Variational.CellCoordinates m → E
  | [], f => f
  | i :: α, f => coordinateDerivative (iteratedCoordinateDerivative α f) i
theorem iteratedCoordinateDerivative_append (α β : List (Fin (m + 1)))
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) :
    iteratedCoordinateDerivative (α ++ β) f =
      iteratedCoordinateDerivative α (iteratedCoordinateDerivative β f) := by
  induction α with
  | nil => rfl
  | cons i α ih => simp only [List.cons_append, iteratedCoordinateDerivative, ih]
theorem contDiff_coordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin (m + 1)) : ContDiff ℝ ∞ (coordinateDerivative f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
theorem contDiff_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (α : List (Fin (m + 1))) :
    ContDiff ℝ ∞ (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact contDiff_coordinateDerivative ih i
theorem hasCompactSupport_iteratedCoordinateDerivative {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : HasCompactSupport f) (α : List (Fin (m + 1))) :
    HasCompactSupport (iteratedCoordinateDerivative α f) := by
  induction α with
  | nil => exact hf
  | cons i α ih => exact ih.fderiv_apply ℝ (Pi.single i 1)
public def SmoothBounded (f : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ α : List (Fin (m + 1)), ∃ C : ℝ,
    ∀ x, ‖iteratedCoordinateDerivative α f x‖ ≤ C
theorem SmoothBounded.bound {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : SmoothBounded f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := hf.2 []
theorem SmoothBounded.partialDeriv {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative f i) := by
  refine ⟨contDiff_coordinateDerivative hf.1 i, ?_⟩
  intro α
  simpa only [iteratedCoordinateDerivative_append, iteratedCoordinateDerivative] using hf.2 (α ++ [i])
theorem smoothBounded_of_hasCompactSupport {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : SmoothBounded f := by
  refine ⟨hf, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := ((hasCompactSupport_iteratedCoordinateDerivative hs α).isCompact_range
    (contDiff_iteratedCoordinateDerivative hf α).continuous).isBounded.exists_norm_le
  exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩
theorem smoothBounded_const (c : E) : SmoothBounded (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) := by
  refine ⟨contDiff_const, ?_⟩
  have hc (α : List (Fin (m + 1))) : ∃ b : E,
      iteratedCoordinateDerivative α (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ c) = fun _ ↦ b := by
    induction α with
    | nil => exact ⟨c, rfl⟩
    | cons i α ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨0, ?_⟩
      simp only [iteratedCoordinateDerivative, hb]
      funext x
      exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] E ↦ L (Pi.single i 1))
        (hasFDerivAt_const (𝕜 := ℝ) (c := b) x).fderiv
  intro α
  obtain ⟨b, hb⟩ := hc α
  exact ⟨‖b‖, fun x ↦ by rw [hb]⟩
theorem iteratedCoordinateDerivative_add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (f + g) =
      iteratedCoordinateDerivative α f + iteratedCoordinateDerivative α g := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    exact congrArg (fun L ↦ L (Pi.single i 1))
      (((contDiff_iteratedCoordinateDerivative hf α).differentiable (by simp) x).hasFDerivAt.add
        ((contDiff_iteratedCoordinateDerivative hg α).differentiable (by simp) x).hasFDerivAt).fderiv
theorem SmoothBounded.add {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) (hg : SmoothBounded g) : SmoothBounded (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  obtain ⟨D, hD⟩ := hg.2 α
  refine ⟨C + D, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_add hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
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
theorem ellipticExtension_smoothBounded {m : ℕ}
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (lam : ℝ) : SmoothBounded (ellipticExtension A θ lam) := by
  let : NormedAddCommGroup (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    ContinuousLinearMap.toNormedSpace
  let C := lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m := fun x ↦ θ x • (A x - C)
  have hB : ContDiff ℝ ∞ B := hθ.smul (hA.sub contDiff_const)
  have hBs : HasCompactSupport B := hs.smul_right
  have heq : ellipticExtension A θ lam = (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ C) + B := by
    funext x
    change θ x • A x + (1 - θ x) • (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) =
      C + θ x • (A x - C)
    change θ x • A x + (1 - θ x) • C = C + θ x • (A x - C)
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [heq]
  exact (smoothBounded_const (m := m) C).add (smoothBounded_of_hasCompactSupport hB hBs)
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
theorem chartCoefficient_gradient
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hinv : (chartGradientMap P (G y)).comp (chartGradientMap G y) =
      ContinuousLinearMap.id ℝ _) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    chartCoefficient A G P w y (chartGradientMap G y v) =
      w y • coordinateTangentMap (fderiv ℝ P (G y)) (A (G y) v) := by
  have he : chartGradientMap P (G y) (chartGradientMap G y v) = v :=
    congrArg (fun T => T v) hinv
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply, he]
  rw [chartGradientMap_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
theorem chart_weakDivergenceEquation
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (p q : H1Pair m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : ∀ y ∈ U, w y = |(fderiv ℝ G y).det|)
    (hq : ∀ᵐ y ∂volume, y ∈ U → q.2 y = chartGradientMap G y (p.2 (G y)))
    (he : WeakDivergenceEquation (V ∩ Ω) (fun z => A z (p.2 z)) f) :
    WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => chartCoefficient A G P w y (q.2 y))
      (fun y => w y * f (G y)) := by
  have hmap : MapsTo G (U ∩ G ⁻¹' Ω) (V ∩ Ω) := fun y hy => ⟨hGU hy.1, hy.2⟩
  have hpmap : MapsTo P (V ∩ Ω) (U ∩ G ⁻¹' Ω) := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hraw := (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mp he
  have ht := hraw.pullback volume (hU.inter (hΩ.preimage hG.continuous)) (hV.inter hΩ)
    (hVb.subset inter_subset_left) hG hP hmap hpmap
    (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1)
  have hv : WeakDivergenceEquation (U ∩ G ⁻¹' Ω)
      (fun y => |(fderiv ℝ G y).det| • coordinateTangentMap (fderiv ℝ P (G y))
        (A (G y) (p.2 (G y)))) (fun y => |(fderiv ℝ G y).det| * f (G y)) := by
    apply (weakDivergenceEquation_iff_weakFluxEquation _ _ _).mpr
    exact ht
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hv Subset.rfl
  · filter_upwards [hq] with y hy
    intro hyU
    rw [hy hyU.1, chartCoefficient_gradient A G P w y
      (chartGradientMap_inverse hU hV (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hGU hPG hGP hyU.1),
      hw y hyU.1]
  · exact Eventually.of_forall (fun y hy => by rw [hw y hy.1])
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
theorem chartCoefficient_elliptic
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) {lam c M : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hM : 0 < M) (hw : c ≤ w y)
    (hCM : ‖chartGradientMap G y‖ ≤ M)
    (hinv : (chartGradientMap G y).comp (chartGradientMap P (G y)) =
      ContinuousLinearMap.id ℝ _)
    (hA : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A (G y) v) v) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (c * lam / M^2) * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v := by
  let z := chartGradientMap P (G y) v
  have he : chartGradientMap G y z = v := congrArg (fun T => T v) hinv
  have hn : ‖v‖ ≤ M * ‖z‖ := by
    rw [← he]
    exact (chartGradientMap G y).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right hCM (norm_nonneg z))
  have hs : ‖v‖^2 ≤ M^2 * ‖z‖^2 := by nlinarith [norm_nonneg v, norm_nonneg z]
  have hcz : c * lam * ‖z‖^2 ≤ w y * inner ℝ (A (G y) z) z := by
    calc
      c * lam * ‖z‖^2 = c * (lam * ‖z‖^2) := by ring
      _ ≤ c * inner ℝ (A (G y) z) z := mul_le_mul_of_nonneg_left (hA z) hc
      _ ≤ w y * inner ℝ (A (G y) z) z :=
        mul_le_mul_of_nonneg_right hw ((mul_nonneg hlam (sq_nonneg _)).trans (hA z))
  rw [chartCoefficient_form]
  calc
    (c * lam / M^2) * ‖v‖^2 = (c * lam * ‖v‖^2) / M^2 := by ring
    _ ≤ (c * lam * (M^2 * ‖z‖^2)) / M^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hlam)) (sq_nonneg M)
    _ = c * lam * ‖z‖^2 := by field_simp
    _ ≤ w y * inner ℝ (A (G y) z) z := hcz
theorem exists_smooth_positive_chartWeight
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (c : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < c ∧
      (∀ y ∈ W, c ≤ w y ∧ w y = |(fderiv ℝ G y).det|) := by
  have hd := contDiff_chartJacobian hG
  have hn := chartJacobian_ne_zero hU (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hPG hx
  rcases lt_or_gt_of_ne hn with hn | hn
  · let c := -(fderiv ℝ G x).det / 2
    let W := U ∩ {y | (fderiv ℝ G y).det < -c}
    refine ⟨W, fun y => -(fderiv ℝ G y).det, c, hU.inter (isOpen_lt hd.continuous continuous_const),
      ⟨hx, ?_⟩, inter_subset_left, hd.neg, ?_, ?_⟩
    · dsimp [c]; linarith
    · dsimp [c]; linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c]; linarith
      have hdy : (fderiv ℝ G y).det < -c := hy.2
      refine ⟨by dsimp only; linarith, ?_⟩
      rw [abs_of_neg (show (fderiv ℝ G y).det < 0 by linarith)]
  · let c := (fderiv ℝ G x).det / 2
    let W := U ∩ {y | c < (fderiv ℝ G y).det}
    refine ⟨W, fun y => (fderiv ℝ G y).det, c, hU.inter (isOpen_lt continuous_const hd.continuous),
      ⟨hx, ?_⟩, inter_subset_left, hd, ?_, ?_⟩
    · dsimp [c]; linarith
    · dsimp [c]; linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c]; linarith
      refine ⟨le_of_lt hy.2, ?_⟩
      rw [abs_of_pos (hc.trans hy.2)]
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
theorem exists_chart_local_ellipticity
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (lam' : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < lam' ∧
      (∀ y ∈ W, w y = |(fderiv ℝ G y).det|) ∧
      (∀ y ∈ W, ∀ v, lam' * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v) := by
  obtain ⟨W, w, c, hW, hxW, hWU, hw, hc, hwc⟩ :=
    exists_smooth_positive_chartWeight hU hG hP hPG hx
  let M := ‖chartGradientMap G x‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let W' := W ∩ {y | ‖chartGradientMap G y‖ < M}
  refine ⟨W', w, c * lam / M^2,
    hW.inter (isOpen_lt (continuous_chartGradientMap (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).norm continuous_const),
    ⟨hxW, by dsimp [M]; linarith⟩, inter_subset_left.trans hWU, hw,
    div_pos (mul_pos hc hlam) (sq_pos_of_pos hM), ?_, ?_⟩
  · intro y hy
    exact (hwc y hy.1).2
  · intro y hy v
    exact chartCoefficient_elliptic A G P w y hlam.le hc.le hM (hwc y hy.1).1
      (le_of_lt hy.2) (chartGradientMap_inverse_other hU (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
        (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hPG (hWU hy.1)) (hell _ (hGU (hWU hy.1))) v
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
theorem ae_fourierInv_fourier {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u : OAI.Analysis.Fourier.Wave.WaveL2 d := hf₂.toLp f
  let F : OAI.Analysis.Fourier.Wave.WaveL2 d := (Lp.fourierTransformₗᵢ (Space d) ℂ) u
  have hFAE : (F : Space d → ℂ) =ᵐ[volume] 𝓕 f :=
    OAI.Analysis.Fourier.BochnerRiesz.fourier_toLp_ae hf hf₂
  have hFi : Integrable (F : Space d → ℂ) := hF.congr hFAE.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe F hFi
  have hInv' : (u : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (F : Space d → ℂ) := by
    simpa only [F, LinearIsometryEquiv.symm_apply_apply] using hInv
  exact hf₂.coeFn_toLp.symm.trans (hInv'.trans
    (Eventually.of_forall fun x ↦ Real.fourierInv_congr_ae hFAE x))
theorem exists_contDiff_representative_of_fourier_moments {d : ℕ} {N : ℕ∞}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hF : ∀ k : ℕ, k ≤ N → Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖𝓕 f ξ‖)) :
    ∃ g : Space d → ℂ, ContDiff ℝ N g ∧ f =ᵐ[volume] g := by
  refine ⟨𝓕⁻ (𝓕 f), ?_, ?_⟩
  · have hc : ContDiff ℝ N (𝓕 (𝓕 f)) := Real.contDiff_fourier hF
    have heq : 𝓕⁻ (𝓕 f) = fun x ↦ 𝓕 (𝓕 f) (-x) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg _ _
    rw [heq]
    exact hc.comp contDiff_neg
  · have hFi : Integrable (𝓕 f) := by
      apply (integrable_norm_iff (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
      simpa only [pow_zero, one_mul] using hF 0 (by simp)
    exact ae_fourierInv_fourier hf hf₂ hFi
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
theorem integrable_moment_of_polynomial_decay {d k m : ℕ} {F : Space d → ℂ}
    (hF : AEStronglyMeasurable F) {C : ℝ} (_ : 0 ≤ C)
    (hk : d + m < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ C) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ m * ‖F ξ‖) := by
  have hdim : (Module.finrank ℝ (Space d) : ℝ) < (k : ℝ) - m := by
    have hcast : (d : ℝ) + m < k := by exact_mod_cast hk
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using (lt_sub_iff_add_lt.mpr hcast)
  have hw : Integrable (fun ξ : Space d ↦ C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m))) :=
    (integrable_one_add_norm (μ := volume) hdim).const_mul C
  apply hw.mono' ((continuous_norm.pow m).aestronglyMeasurable.mul hF.norm)
  exact Eventually.of_forall fun ξ ↦ by
    have hb : 0 < 1 + ‖ξ‖ := by positivity
    have hbp : 0 < (1 + ‖ξ‖) ^ k := pow_pos hb k
    have hdiv : ‖F ξ‖ ≤ C / (1 + ‖ξ‖) ^ k := by
      apply (le_div_iff₀ hbp).mpr
      simpa only [mul_comm] using hbound ξ
    have hm : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := by
      apply pow_le_pow_left₀ (norm_nonneg ξ)
      linarith
    have hpow : (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) =
        (1 + ‖ξ‖) ^ m / (1 + ‖ξ‖) ^ k := by
      rw [neg_sub, Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_natCast]
    calc
      ‖‖ξ‖ ^ m * ‖F ξ‖‖ = ‖ξ‖ ^ m * ‖F ξ‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (1 + ‖ξ‖) ^ m * (C / (1 + ‖ξ‖) ^ k) :=
        mul_le_mul hm hdiv (norm_nonneg _) (by positivity)
      _ = C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) := by rw [hpow]; ring
theorem exists_contDiff_representative_of_polynomial_fourier_decay {d k q : ℕ}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hk : d + q < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : Space d → ℂ, ContDiff ℝ q g ∧ f =ᵐ[volume] g := by
  apply exists_contDiff_representative_of_fourier_moments (N := q) hf hf₂
  intro m hm
  have hm' : m ≤ q := by exact_mod_cast hm
  exact integrable_moment_of_polynomial_decay
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable hC (by omega) hbound
theorem exists_C2_representative_of_polynomial_fourier_decay {d k : ℕ}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hk : d + 2 < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : Space d → ℂ, ContDiff ℝ 2 g ∧ f =ᵐ[volume] g :=
  exists_contDiff_representative_of_polynomial_fourier_decay hf hf₂ hC hk hbound
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakCompactTest ===
section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace V] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivative.test_of_compact_support
    {v : X} {u g : X → V} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → V} (hφ : ContDiff ℝ 1 φ) :
    (∫ x, inner ℝ (g x) (φ x) ∂μ) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : X) := ⟨R, R + 1, hR, by linarith⟩
  let ψ : X → V := fun x ↦ χ x • φ x
  have hψ : ContDiff ℝ 1 ψ := χ.contDiff.smul hφ
  have hψs : HasCompactSupport ψ := χ.hasCompactSupport.smul_right
  have hlocal (x : X) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    have hb : x ∈ Metric.ball (0 : X) χ.rIn := by
      simpa only [Metric.mem_ball, dist_zero_right, χ] using hRK x hx
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hb] with y hy
    simp only [ψ, hy, Pi.one_apply, one_smul]
  have hleft : (∫ x, inner ℝ (g x) (ψ x) ∂μ) =
      ∫ x, inner ℝ (g x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).eq_of_nhds]
    · simp only [hx hxK, inner_zero_left]
  have hright : (∫ x, inner ℝ (u x) (fderiv ℝ ψ x v) ∂μ) =
      ∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [(hlocal x hxK).fderiv_eq]
    · simp only [hx hxK, inner_zero_left]
  rw [← hleft, ← hright]
  exact h ψ hψ hψs
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakComplexTest ===
section
open Set _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  {μ : Measure X} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
omit [BorelSpace X] [SecondCountableTopology X] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivative.complex_test_of_compact_support
    {v : X} {u g : X → ℝ} (h : HasWeakDirectionalDerivative μ v u g)
    {K : Set X} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hg : ∀ᵐ x ∂μ, x ∉ K → g x = 0)
    {φ : X → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hgφ : Integrable (fun x ↦ (g x : ℂ) * φ x) μ)
    (huφ : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ φ x v) μ) :
    (∫ x, (g x : ℂ) * φ x ∂μ) = -(∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ) := by
  have hφd (x : X) : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have hreD (x : X) : fderiv ℝ (fun x ↦ (φ x).re) x v = (fderiv ℝ φ x v).re := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.reCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have himD (x : X) : fderiv ℝ (fun x ↦ (φ x).im) x v = (fderiv ℝ φ x v).im := by
    exact congrArg (fun L : X →L[ℝ] ℝ ↦ L v)
      ((Complex.imCLM.hasFDerivAt.comp x (hφd x)).fderiv)
  have hre := h.test_of_compact_support hK hu hg (Complex.reCLM.contDiff.comp hφ)
  have him := h.test_of_compact_support hK hu hg (Complex.imCLM.contDiff.comp hφ)
  apply Complex.ext
  · rw [Complex.neg_re]
    change Complex.reCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.reCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hgφ, ← Complex.reCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, hreD, mul_comm] using hre
  · rw [Complex.neg_im]
    change Complex.imCLM (∫ x, (g x : ℂ) * φ x ∂μ) =
      -Complex.imCLM (∫ x, (u x : ℂ) * fderiv ℝ φ x v ∂μ)
    rw [← Complex.imCLM.integral_comp_comm hgφ, ← Complex.imCLM.integral_comp_comm huφ]
    simpa [Function.comp_def, himD, mul_comm] using him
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
@[simp] theorem norm_fourierKernel {d : ℕ} (ξ x : Space d) :
    ‖fourierKernel ξ x‖ = 1 := by
  simp [fourierKernel, Real.fourierChar_apply, Complex.norm_exp]
theorem contDiff_fourierKernel {d : ℕ} (ξ : Space d) :
    ContDiff ℝ 1 (fourierKernel ξ) := by
  unfold fourierKernel
  simp only [Real.fourierChar_apply]
  change ContDiff ℝ 1 (fun x : Space d ↦
    Complex.exp (Complex.ofRealCLM (2 * Real.pi * -(inner ℝ x ξ)) * Complex.I))
  have hi : ContDiff ℝ 1 (fun x : Space d ↦ inner ℝ x ξ) :=
    ((innerSL ℝ).flip ξ).contDiff
  have hr : ContDiff ℝ 1 (fun x : Space d ↦ 2 * Real.pi * -(inner ℝ x ξ)) :=
    contDiff_const.mul hi.neg
  have hz := Complex.ofRealCLM.contDiff.comp hr
  exact (hz.mul contDiff_const).cexp
theorem fderiv_fourierKernel {d : ℕ} (ξ x v : Space d) :
    fderiv ℝ (fourierKernel ξ) x v =
      (-2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * fourierKernel ξ x := by
  simpa only [fourierKernel] using!
    Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x v ξ
theorem fourier_eq_kernel {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    𝓕 f ξ = ∫ x, f x * fourierKernel ξ x := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, fourierKernel, mul_comm]
theorem integrable_mul_fourierKernel {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (ξ : Space d) :
    Integrable (fun x ↦ f x * fourierKernel ξ x) := by
  apply hf.norm.mono'
    (hf.aestronglyMeasurable.mul (contDiff_fourierKernel ξ).continuous.aestronglyMeasurable)
  exact Eventually.of_forall fun x ↦ by simp
public def realFourier {d : ℕ} (f : Space d → ℝ) : Space d → ℂ :=
  𝓕 (fun x ↦ (f x : ℂ))
theorem realFourier_weakDerivative {d : ℕ} {v : Space d} {u g : Space d → ℝ}
    (h : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v u g)
    {K : Set (Space d)} (hK : IsCompact K)
    (huK : ∀ᵐ x, x ∉ K → u x = 0) (hgK : ∀ᵐ x, x ∉ K → g x = 0)
    (hu : Integrable u) (hg : Integrable g) (ξ : Space d) :
    realFourier g ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * realFourier u ξ := by
  let c : ℂ := 2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)
  have hd (x : Space d) : fderiv ℝ (fourierKernel ξ) x v = -c * fourierKernel ξ x := by
    rw [fderiv_fourierKernel]
    dsimp only [c]
    ring
  have hiu := integrable_mul_fourierKernel hu.ofReal ξ
  have hig := integrable_mul_fourierKernel hg.ofReal ξ
  have hid : Integrable (fun x ↦ (u x : ℂ) * fderiv ℝ (fourierKernel ξ) x v) := by
    simpa only [hd, mul_left_comm, mul_assoc] using! hiu.const_mul (-c)
  have he := h.complex_test_of_compact_support hK huK hgK (contDiff_fourierKernel ξ) hig hid
  change 𝓕 (fun x ↦ (g x : ℂ)) ξ = c * 𝓕 (fun x ↦ (u x : ℂ)) ξ
  rw [fourier_eq_kernel, fourier_eq_kernel]
  rw [he]
  simp_rw [hd]
  have hfun : (fun x ↦ (u x : ℂ) * (-c * fourierKernel ξ x)) =
      (fun x ↦ -c * ((u x : ℂ) * fourierKernel ξ x)) := by
    funext x
    ring
  rw [hfun, integral_const_mul]
  ring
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
theorem norm_realFourier_le {d : ℕ} (u : Space d → ℝ) (ξ : Space d) :
    ‖realFourier u ξ‖ ≤ ∫ x, ‖u x‖ := by
  rw [realFourier, fourier_eq_kernel]
  calc
    ‖∫ x, (u x : ℂ) * fourierKernel ξ x‖ ≤
        ∫ x, ‖(u x : ℂ) * fourierKernel ξ x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ := by simp
theorem realFourier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    realFourier (U k) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ k * realFourier (U 0) ξ := by
  have hi (j : ℕ) : j ≤ k → realFourier (U j) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) ^ j * realFourier (U 0) ξ := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjk : j < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      rw [realFourier_weakDerivative (hUD j hjk) hK (hUK j hjk.le) (hUK (j + 1) hj)
        (hUi j hjk.le) (hUi (j + 1) hj), ih hjk.le, pow_succ]
      ring
  exact hi k le_rfl
theorem norm_multiplier_iterated_weakDerivative {d k : ℕ} (v : Space d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume v (U j) (U (j + 1)))
    (ξ : Space d) :
    (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := congrArg norm (realFourier_iterated_weakDerivative v U hK hUK hUi hUD ξ)
  have he' : ‖realFourier (U k) ξ‖ =
      (2 * Real.pi * |inner ℝ v ξ|) ^ k * ‖realFourier (U 0) ξ‖ := by
    simpa only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] using he
  rw [← he']
  exact norm_realFourier_le (U k) ξ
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
theorem exists_large_coordinate {d : ℕ} (hd : 0 < d) (ξ : Space d) :
    ∃ i : Fin d, ‖ξ‖ ≤ (d : ℝ) * |ξ i| := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ |ξ j|) hne
  refine ⟨i, ?_⟩
  have heq : (∑ j : Fin d, EuclideanSpace.single j (ξ j)) = ξ := by
    ext j
    simp
  calc
    ‖ξ‖ = ‖∑ j : Fin d, EuclideanSpace.single j (ξ j)‖ := congrArg norm heq.symm
    _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (ξ j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |ξ j| := by simp
    _ ≤ ∑ _j : Fin d, |ξ i| := Finset.sum_le_sum fun j hj ↦ hmax j hj
    _ = (d : ℝ) * |ξ i| := by simp
theorem coordinate_fourier_decay {d k : ℕ} (i : Fin d)
    (U : ℕ → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ j ≤ k, ∀ᵐ x, x ∉ K → U j x = 0)
    (hUi : ∀ j ≤ k, Integrable (U j))
    (hUD : ∀ j < k, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume
      (EuclideanSpace.single i 1) (U j) (U (j + 1)))
    (ξ : Space d) :
    |ξ i| ^ k * ‖realFourier (U 0) ξ‖ ≤ ∫ x, ‖U k x‖ := by
  have he := norm_multiplier_iterated_weakDerivative
    (EuclideanSpace.single i 1) U hK hUK hUi hUD ξ
  have hi : inner ℝ (EuclideanSpace.single i 1) ξ = ξ i := by
    simpa using! EuclideanSpace.inner_single_left i (1 : ℝ) ξ
  rw [hi] at he
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [abs_nonneg (ξ i)]
theorem polynomial_decay_of_coordinate_bounds {d k : ℕ} (hd : 0 < d)
    (F : Space d → ℂ) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hbound : ∀ ξ, ‖F ξ‖ ≤ N)
    (hcoord : ∀ i : Fin d, ∀ ξ, |ξ i| ^ k * ‖F ξ‖ ≤ M) :
    ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) := by
  intro ξ
  have hradial : ‖ξ‖ ^ k * ‖F ξ‖ ≤ (d : ℝ) ^ k * M := by
    obtain ⟨i, hi⟩ := exists_large_coordinate hd ξ
    calc
      ‖ξ‖ ^ k * ‖F ξ‖ ≤ ((d : ℝ) * |ξ i|) ^ k * ‖F ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi k) (norm_nonneg _)
      _ = (d : ℝ) ^ k * (|ξ i| ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ (d : ℝ) ^ k * M := mul_le_mul_of_nonneg_left (hcoord i ξ) (by positivity)
  by_cases hsmall : ‖ξ‖ ≤ 1
  · calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ 2 ^ k * N := by
        apply mul_le_mul _ (hbound ξ) (norm_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hlarge : 1 ≤ ‖ξ‖ := (lt_of_not_ge hsmall).le
    calc
      (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ (2 * ‖ξ‖) ^ k * ‖F ξ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * (‖ξ‖ ^ k * ‖F ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * ((d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left hradial (by positivity)
      _ ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) (by positivity)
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
theorem integrable_of_memLp_two_compact_support {d : ℕ} {u : Space d → ℝ}
    (hu : MemLp u 2) {K : Set (Space d)} (hK : IsCompact K)
    (hs : ∀ᵐ x, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h, hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm
theorem exists_contDiff_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (U α) (U (i :: α))) :
    ∃ g : Space d → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  have hUi (α : List (Fin d)) (hα : α.length ≤ k) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support (hU2 α hα) hK (hUK α hα)
  let N : ℝ := ∫ x, ‖U [] x‖
  let M : ℝ := ∑ i : Fin d, ∫ x, ‖U (List.replicate k i) x‖
  have hN : 0 ≤ N := integral_nonneg fun _ ↦ norm_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hcoord (i : Fin d) (ξ : Space d) :
      |ξ i| ^ k * ‖realFourier (U []) ξ‖ ≤ M := by
    have h := coordinate_fourier_decay i (fun j ↦ U (List.replicate j i)) hK
      (fun j hj ↦ hUK _ (by simpa using hj))
      (fun j hj ↦ hUi _ (by simpa using hj))
      (fun j hj ↦ by
        simpa only [List.replicate_succ] using
          hUD (List.replicate j i) (by simpa using hj) i) ξ
    simp only [List.replicate_zero] at h
    refine h.trans ?_
    exact Finset.single_le_sum
      (f := fun j : Fin d ↦ ∫ x : Space d, ‖U (List.replicate k j) x‖)
      (fun j _ ↦ integral_nonneg fun x ↦ norm_nonneg _)
      (Finset.mem_univ i)
  have hpoly := polynomial_decay_of_coordinate_bounds hd (realFourier (U [])) hN hM
    (norm_realFourier_le (U [])) hcoord
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_polynomial_fourier_decay
    (hUi [] (by simp)).ofReal (hU2 [] (by simp)).ofReal
    (show 0 ≤ 2 ^ k * (N + (d : ℝ) ^ k * M) by positivity) hk hpoly
  refine ⟨fun x ↦ (g x).re, Complex.reCLM.contDiff.comp hg, ?_⟩
  filter_upwards [hgeq] with x hx
  simpa using congrArg Complex.re hx
theorem exists_C2_representative_of_compact_derivative_family {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → Space d → ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (U α) (U (i :: α))) :
    ∃ g : Space d → ℝ, ContDiff ℝ 2 g ∧ U [] =ᵐ[volume] g :=
  exists_contDiff_representative_of_compact_derivative_family hd hk U hK hUK hU2 hUD
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevWeakTransport ===
section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Weak
variable {X Y V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem HasWeakDirectionalDerivative.comp_measurePreserving_equiv
    {μ : Measure X} {ν : Measure Y} (e : X ≃L[ℝ] Y)
    (he : MeasurePreserving e μ ν) {v : X} {u g : Y → V}
    (h : HasWeakDirectionalDerivative ν (e v) u g) :
    HasWeakDirectionalDerivative μ v (u ∘ e) (g ∘ e) := by
  intro φ hφ hφs
  let ψ : Y → V := φ ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.symm.contDiff
  have hψs : HasCompactSupport ψ := hφs.comp_homeomorph e.symm.toHomeomorph
  have hd (y : Y) : fderiv ℝ ψ y (e v) = fderiv ℝ φ (e.symm y) v := by
    have hder := ((hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp y
      e.symm.toContinuousLinearMap.hasFDerivAt
    have hder' : HasFDerivAt ψ
        ((fderiv ℝ φ (e.symm y)).comp e.symm.toContinuousLinearMap) y := hder
    rw [hder'.fderiv]
    simp
  have htest := h ψ hψ hψs
  have hleft := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (g y) (ψ y))
  have hright := he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ inner ℝ (u y) (fderiv ℝ ψ y (e v)))
  rw [← hleft, ← hright] at htest
  simpa only [hd, ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using htest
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
theorem exists_contDiff_pi_representative_of_compact_derivative_family {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ U [] =ᵐ[volume] g := by
  let e : Space d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin d)
  have hei : MeasurePreserving e.symm := PiLp.volume_preserving_toLp (Fin d)
  let V : List (Fin d) → Space d → ℝ := fun α ↦ U α ∘ e
  have hVK (α : List (Fin d)) (hα : α.length ≤ k) :
      ∀ᵐ x, x ∉ e.symm '' K → V α x = 0 := by
    filter_upwards [he.quasiMeasurePreserving.ae (hUK α hα)] with x hx
    intro hnot
    apply hx
    intro hmem
    exact hnot ⟨e x, hmem, e.symm_apply_apply x⟩
  have hVD (α : List (Fin d)) (hα : α.length < k) (i : Fin d) :
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (EuclideanSpace.single i 1) (V α) (V (i :: α)) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative.comp_measurePreserving_equiv e he
    have hs : e (EuclideanSpace.single i 1) = Pi.single i 1 := by
      rfl
    rw [hs]
    exact hUD α hα i
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_representative_of_compact_derivative_family hd hk V
    (hK.image e.symm.continuous) hVK (fun α hα ↦ (hU2 α hα).comp_measurePreserving he) hVD
  refine ⟨g ∘ e.symm, hg.comp e.symm.contDiff, ?_⟩
  have h := hei.quasiMeasurePreserving.ae hgeq
  filter_upwards [h] with x hx
  simpa only [V, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hx
theorem exists_contDiff_pi_representative_of_compact_L2_derivatives {d k q : ℕ}
    (hd : 0 < d) (hk : d + q < k)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧ (U [] : (Fin d → ℝ) → ℝ) =ᵐ[volume] g := by
  exact exists_contDiff_pi_representative_of_compact_derivative_family hd hk
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD
theorem exists_C2_pi_representative_of_compact_derivative_family {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hU2 : ∀ α, α.length ≤ k → MemLp (U α) 2)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 g ∧ U [] =ᵐ[volume] g :=
  exists_contDiff_pi_representative_of_compact_derivative_family hd hk U hK hUK hU2 hUD
theorem exists_C2_pi_representative_of_compact_L2_derivatives {d k : ℕ}
    (hd : 0 < d) (hk : d + 2 < k)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀ α, α.length ≤ k → ∀ᵐ x, x ∉ K → U α x = 0)
    (hUD : ∀ α, α.length < k → ∀ i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 g ∧ (U [] : (Fin d → ℝ) → ℝ) =ᵐ[volume] g :=
  exists_contDiff_pi_representative_of_compact_L2_derivatives hd hk U hK hUK hUD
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
theorem contDiff_halfspaceGapCutoff (n : ℕ) : ContDiff ℝ ∞ (halfspaceGapCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem hasDerivAt_halfspaceGapCutoff (n : ℕ) (t : ℝ) :
    HasDerivAt (halfspaceGapCutoff n) (halfspaceGapSlope n t) t := by
  have h := (((Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero
    (((n:ℝ)+1)*t-1)).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul ((n:ℝ)+1)).sub_const 1)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [halfspaceGapCutoff])).congr_deriv (by
    simp [halfspaceGapSlope, mul_comm])
theorem halfspaceGapCutoff_nonneg (n : ℕ) (t : ℝ) : 0≤halfspaceGapCutoff n t :=
  Real.smoothTransition.nonneg _
theorem halfspaceGapCutoff_le_one (n : ℕ) (t : ℝ) : halfspaceGapCutoff n t≤1 :=
  Real.smoothTransition.le_one _
theorem halfspaceGapCutoff_zero {n : ℕ} {t : ℝ} (ht : ((n:ℝ)+1)*t≤1) :
    halfspaceGapCutoff n t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem eventually_gap_argument_gt_one {t : ℝ} (ht : 0<t) :
    ∀ᶠ n:ℕ in atTop, 1<((n:ℝ)+1)*t-1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/t)
  have hNt : 2<(N:ℝ)*t := (div_lt_iff₀ ht).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  nlinarith
theorem halfspaceGapCutoff_tendsto (t : ℝ) :
    Tendsto (fun n ↦ halfspaceGapCutoff n t) atTop (𝓝 (if 0<t then (1:ℝ) else 0)) := by
  split_ifs with ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gap_argument_gt_one ht] with n hn
    exact (Real.smoothTransition.one_of_one_le hn.le).symm
  · have hz n : halfspaceGapCutoff n t=0 := halfspaceGapCutoff_zero (by
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(n:ℝ)+1) (le_of_not_gt ht)
      linarith)
    simp only [hz]
    exact tendsto_const_nhds
theorem halfspaceGapSlope_eventually_zero (t : ℝ) :
    ∀ᶠ n:ℕ in atTop, halfspaceGapSlope n t=0 := by
  by_cases ht : 0<t
  · filter_upwards [eventually_gap_argument_gt_one ht] with n hn
    simp [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_right hn]
  · apply Eventually.of_forall
    intro n
    have hn : ((n:ℝ)+1)*t-1<0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(n:ℝ)+1) (le_of_not_gt ht)
      linarith
    simp [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_left hn]
theorem exists_transition_derivative_bound :
    ∃ D:ℝ,0≤D ∧ ∀t,|deriv Real.smoothTransition t|≤D := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl
  obtain ⟨D,hD⟩ := (isCompact_Icc.image hd).isBounded.exists_norm_le
  have hD0 : 0≤D := (norm_nonneg _).trans (hD _ (mem_image_of_mem _ (show (0:ℝ)∈Icc 0 1 by norm_num)))
  refine ⟨D,hD0,fun t ↦ ?_⟩
  by_cases ht : t∈Icc (0:ℝ) 1
  · exact hD _ (mem_image_of_mem _ ht)
  · rcases not_and_or.mp ht with hl|hr
    · rw [OAI.Analysis.PDE.Green.transition_deriv_zero_left (lt_of_not_ge hl),abs_zero]
      exact hD0
    · rw [OAI.Analysis.PDE.Green.transition_deriv_zero_right (lt_of_not_ge hr),abs_zero]
      exact hD0
theorem halfspaceGapSlope_mul_bound {D L : ℝ} (hD : 0≤D) (hL : 0≤L)
    (hder : ∀t,|deriv Real.smoothTransition t|≤D)
    (n : ℕ) (t z : ℝ) (hz : |z|≤L*|t|) :
    |halfspaceGapSlope n t*z|≤2*D*L := by
  have hn : 0<(n:ℝ)+1 := by positivity
  by_cases ht : ((n:ℝ)+1)*t-1∈Icc (0:ℝ) 1
  · have ht0 : 0<t := by nlinarith [ht.1]
    have ht2 : ((n:ℝ)+1)*t≤2 := by linarith [ht.2]
    rw [halfspaceGapSlope,abs_mul,abs_mul,abs_of_pos hn]
    calc
      _ ≤ ((n:ℝ)+1)*D*(L*|t|) := by gcongr; exact hder _
      _ = (((n:ℝ)+1)*t)*(D*L) := by rw [abs_of_pos ht0]; ring
      _ ≤ 2*(D*L) := mul_le_mul_of_nonneg_right ht2 (mul_nonneg hD hL)
      _ = _ := by ring
  · rcases not_and_or.mp ht with hl|hr
    · simp only [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_left (lt_of_not_ge hl),mul_zero,zero_mul,abs_zero]
      positivity
    · simp only [halfspaceGapSlope,OAI.Analysis.PDE.Green.transition_deriv_zero_right (lt_of_not_ge hr),mul_zero,zero_mul,abs_zero]
      positivity
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.LocalDerivative ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)
public def HasWeakDirectionalDerivativeOn (Ω : Set X) (v : X) (u g : X → E) : Prop :=
  ∀ φ : X → E, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)
omit [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.congr_on
    {Ω : Set X} {v : X} {u g u' g' : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = u' x)
    (hh : ∀ᵐ x ∂μ, x ∈ Ω → g x = g' x) :
    HasWeakDirectionalDerivativeOn μ Ω v u' g' := by
  intro φ hφ hs hsub
  have hl : (∫ x, inner ℝ (g x) (φ x) ∂μ) = ∫ x, inner ℝ (g' x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hr : (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) =
      ∫ x, inner ℝ (u' x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hd : fderiv ℝ φ x = 0 := by
        by_contra hd
        exact hxs ((support_fderiv_subset ℝ) hd)
      simp [hd]
  rw [← hl, ← hr]
  exact hg φ hφ hs hsub
omit [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.mono {Ω Ω' : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) (hsub : Ω' ⊆ Ω) :
    HasWeakDirectionalDerivativeOn μ Ω' v u g :=
  fun φ hφ hs hφsub ↦ hg φ hφ hs (hφsub.trans hsub)
variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivative.on
    {Ω : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivative μ v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g :=
  fun φ hφ hs _ ↦ hg φ hφ hs
omit [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivative.cutoff_eq_one
    {Ω : Set X} {η : X → ℝ} (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hone : ∀ x ∈ Ω, η x = 1)
    {v : X} {u : Lp E 2 μ} {g : X → E}
    (hg : HasWeakDirectionalDerivative μ v (cutoffL2 η hη hM u) g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g := by
  intro φ hφ hs hsub
  rw [hg φ hφ hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u] with x hx
  by_cases hxs : x ∈ tsupport φ
  · rw [hx, hone x (hsub hxs), one_smul]
  · have hd : fderiv ℝ φ x = 0 := by
      by_contra hd
      exact hxs ((support_fderiv_subset ℝ) hd)
    simp [hd]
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
theorem contDiff_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (halfspaceTest n k φ) :=
  (((contDiff_halfspaceGapCutoff n).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp (contDiff_apply ℝ ℝ k)).mul hφ
theorem halfspaceTest_support (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) :
    tsupport (halfspaceTest n k φ)⊆{x|0<x k} := by
  have hs : tsupport (halfspaceTest n k φ)⊆{x | 1≤((n:ℝ)+1)*x k} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul (continuous_apply k)))
    intro x hx
    by_contra hnot
    apply hx
    change halfspaceGapCutoff n (x k)*φ x=0
    rw [halfspaceGapCutoff_zero (le_of_not_ge hnot),zero_mul]
  intro x hx
  have h := hs hx
  have hn : 0<(n:ℝ)+1 := by positivity
  change 1≤((n:ℝ)+1)*x k at h
  change 0<x k
  nlinarith
theorem hasCompactSupport_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hs : HasCompactSupport φ) : HasCompactSupport (halfspaceTest n k φ) := hs.mul_left
theorem halfspaceTest_derivative (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) (x v : Fin d→ℝ) :
    fderiv ℝ (halfspaceTest n k φ) x v =
      halfspaceGapCutoff n (x k)*fderiv ℝ φ x v + halfspaceGapSlope n (x k)*v k*φ x := by
  have hc := (hasDerivAt_halfspaceGapCutoff n (x k)).comp_hasFDerivAt x
    (ContinuousLinearMap.proj k : (Fin d→ℝ)→L[ℝ] ℝ).hasFDerivAt
  have h := (hc.mul (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have he := congrArg (fun L : (Fin d→ℝ)→L[ℝ] ℝ ↦ L v) h
  change fderiv ℝ (halfspaceTest n k φ) x v = _ at he
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Function.comp_apply] at he
  rw [he]
  ring
theorem abs_test_le_normal {φ : (Fin d→ℝ)→ℝ} (hφ : ContDiff ℝ 1 φ)
    (k : Fin d) (hzero : ∀x,x k=0→φ x=0) {L : ℝ} (hL : ∀x,‖fderiv ℝ φ x‖≤L)
    (x : Fin d→ℝ) : |φ x|≤L*|x k| := by
  let y := Function.update x k 0
  have hy : φ y=0 := hzero y (by simp [y])
  have he : x-y=x k • Pi.single k (1:ℝ) := by
    ext j
    by_cases hj : j=k
    · subst j
      simp [y]
    · simp [y,hj]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈(univ : Set (Fin d→ℝ))) ↦ hφ.differentiable one_ne_zero z)
    (fun z _ ↦ hL z) (convex_univ : Convex ℝ (univ : Set (Fin d→ℝ)))
    (mem_univ y) (mem_univ x)
  rw [hy,sub_zero,he,norm_smul] at h
  simpa only [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] using h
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
theorem halfspace_weak_test
    (k : Fin d) (v : Fin d→ℝ) {u g : (Fin d→ℝ)→ℝ}
    (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x|0<x k} v u g)
    (φ : (Fin d→ℝ)→ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hboundary : v k=0 ∨ ∀x,x k=0→φ x=0) :
    (∫ x in {x|0<x k},g x*φ x) = -(∫ x in {x|0<x k},u x*fderiv ℝ φ x v) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0)
  obtain ⟨C,hC0,hC⟩ := exists_transition_derivative_bound
  have hnormal : ∃L:ℝ,0≤L ∧ ∀x,|v k*φ x|≤L*|x k| := by
    rcases hboundary with hv|hz
    · exact ⟨0,le_rfl,fun x ↦ by simp [hv]⟩
    · refine ⟨|v k| *D,mul_nonneg (abs_nonneg _) hD0,fun x ↦ ?_⟩
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_test_le_normal hφ k hz hD x) (abs_nonneg _)
  obtain ⟨L,hL0,hL⟩ := hnormal
  have htest (n : ℕ) : (∫ x,g x*halfspaceTest n k φ x) =
      -(∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) := by
    simpa only [RCLike.inner_apply,conj_trivial,mul_comm] using
      hd (halfspaceTest n k φ) (contDiff_halfspaceTest n k hφ)
        (hasCompactSupport_halfspaceTest n k hs) (halfspaceTest_support n k φ)
  have hnormtest (n : ℕ) (x : Fin d→ℝ) : |halfspaceTest n k φ x|≤B := by
    rw [halfspaceTest,abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans (hB x)
  have hnormder (n : ℕ) (x : Fin d→ℝ) :
      |fderiv ℝ (halfspaceTest n k φ) x v|≤D*‖v‖+2*C*L := by
    rw [halfspaceTest_derivative n k hφ]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
      apply (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans
      exact ((fderiv ℝ φ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    · rw [mul_assoc]
      exact halfspaceGapSlope_mul_bound hC0 hL0 hC n (x k) (v k*φ x) (hL x)
  let H : Set (Fin d→ℝ) := {x|0<x k}
  have hHm : MeasurableSet H := measurableSet_lt measurable_const (measurable_pi_apply k)
  have hvlim (x : Fin d→ℝ) : Tendsto (fun n ↦ halfspaceTest n k φ x) atTop (𝓝 (H.indicator φ x)) := by
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (φ x)
    simpa only [halfspaceTest,H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hdlim (x : Fin d→ℝ) : Tendsto (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (H.indicator (fun y ↦ fderiv ℝ φ y v) x)) := by
    have heq : (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) =ᶠ[atTop]
        (fun n ↦ halfspaceGapCutoff n (x k)*fderiv ℝ φ x v) := by
      filter_upwards [halfspaceGapSlope_eventually_zero (x k)] with n hn
      simp [halfspaceTest_derivative n k hφ,hn]
    apply Tendsto.congr' heq.symm
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (fderiv ℝ φ x v)
    simpa only [H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hleft : Tendsto (fun n ↦ ∫ x,g x*halfspaceTest n k φ x) atTop
      (𝓝 (∫ x in H,g x*φ x)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖*B)
    · intro n
      exact hg.aestronglyMeasurable.mul (contDiff_halfspaceTest n k hφ).continuous.aestronglyMeasurable
    · exact hg.norm.mul_const B
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormtest n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hvlim x).const_mul (g x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  have hright : Tendsto (fun n ↦ ∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (∫ x in H,u x*fderiv ℝ φ x v)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖*(D*‖v‖+2*C*L))
    · intro n
      exact hu.aestronglyMeasurable.mul
        (((contDiff_halfspaceTest n k hφ).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable
    · exact hu.norm.mul_const _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormder n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hdlim x).const_mul (u x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  exact tendsto_nhds_unique hleft (hright.neg.congr fun n ↦ (htest n).symm)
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
theorem normalScale_matrix (k : Fin d) (a : ℝ) :
    (normalScale k a : (Fin d→ℝ)→(Fin d→ℝ))=
      Matrix.toLin' (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1)) := by
  funext x
  ext i
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
theorem normalScale_matrix_det (k : Fin d) (a : ℝ) :
    Matrix.det (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1))=a := by
  simp [Matrix.det_diagonal]
theorem map_volume_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) :
    Measure.map (normalScale k a) volume=ENNReal.ofReal |a⁻¹| • volume := by
  rw [normalScale_matrix]
  have hdet := normalScale_matrix_det k a
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact ha),hdet]
theorem normalScale_single (k i : Fin d) (a : ℝ) :
    normalScale k a (Pi.single i 1)=(if i=k then a else 1) • Pi.single i 1 := by
  ext j
  by_cases hj : j=i
  · subst j
    simp
  · simp [hj]
theorem normalScale_on_boundary (k : Fin d) (a : ℝ) {x : Fin d→ℝ} (hx : x k=0) :
    normalScale k a x=x := by
  ext i
  by_cases hi : i=k <;> simp [hi,hx]
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Measure ===
section
open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
variable {d : ℕ}
theorem normalScale_quasiMeasurePreserving (k : Fin d) {a : ℝ} (ha : a≠0) :
    Measure.QuasiMeasurePreserving (normalScale k a) volume volume := by
  refine ⟨(normalScale k a).continuous.measurable,?_⟩
  rw [map_volume_normalScale k ha]
  intro s hs
  simp [hs]
theorem memLp_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {p : ENNReal} {f : (Fin d→ℝ)→ℝ} (hf : MemLp f p volume) :
    MemLp (fun x ↦ f (normalScale k a x)) p volume := by
  have hm : MemLp f p (Measure.map (normalScale k a) volume) := by
    rw [map_volume_normalScale k ha]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (normalScale k a).continuous.measurable.aemeasurable
theorem integrable_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {f : (Fin d→ℝ)→ℝ} (hf : Integrable f) :
    Integrable (fun x ↦ f (normalScale k a x)) := by
  exact (memLp_one_iff_integrable).mp (memLp_normalScale k ha (memLp_one_iff_integrable.mpr hf))
theorem integral_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) (f : (Fin d→ℝ)→ℝ) :
    (∫x,f (normalScale k a x))=|a⁻¹| *(∫x,f x) := by
  let e := (normalScaleEquiv k a ha).toHomeomorph.toMeasurableEquiv
  have he := integral_map_equiv (μ := volume) e f
  change (∫x,f x ∂Measure.map (normalScale k a) volume)=∫x,f (normalScale k a x) at he
  rw [map_volume_normalScale k ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)] at he
  exact he.symm
theorem setIntegral_normalScale_negative
    (k : Fin d) {a : ℝ} (ha : a<0) (f φ : (Fin d→ℝ)→ℝ) :
    (∫x in {x|x k<0},f (normalScale k a x)*φ x)=
      |a⁻¹| *(∫y in {y|0<y k},f y*φ (normalScale k a⁻¹ y)) := by
  have hneg : MeasurableSet {x : Fin d→ℝ|x k<0} := measurableSet_lt (measurable_pi_apply k) measurable_const
  have hpos : MeasurableSet {x : Fin d→ℝ|0<x k} := measurableSet_lt measurable_const (measurable_pi_apply k)
  let F : (Fin d→ℝ)→ℝ := {y : Fin d→ℝ|0<y k}.indicator (fun y ↦ f y*φ (normalScale k a⁻¹ y))
  have hF x : F (normalScale k a x)=
      {y : Fin d→ℝ|y k<0}.indicator (fun y ↦ f (normalScale k a y)*φ y) x := by
    have hiff : 0<normalScale k a x k ↔ x k<0 := by
      rw [normalScale_apply_same]
      constructor
      · intro h
        by_contra hn
        exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt hn))) h
      · exact fun hx ↦ mul_pos_of_neg_of_neg ha hx
    by_cases hx : x k<0
    · simp only [F,indicator,Set.mem_ofPred_eq,hx,hiff.mpr hx,ite_true,
        normalScale_comp,inv_mul_cancel₀ ha.ne,normalScale_one]
    · have hn : ¬0<normalScale k a x k := fun h ↦ hx (hiff.mp h)
      simp only [F,indicator,Set.mem_ofPred_eq,hn,hx,ite_false]
  have h := integral_normalScale k ha.ne F
  simp_rw [hF] at h
  rw [integral_indicator hneg] at h
  simpa only [F,integral_indicator hpos] using h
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
theorem reflectionExtension_eq (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : 0 < x k) :
    reflectionExtension k a c u x = u x := by
  simp [reflectionExtension, hx, not_lt.mpr hx.le]
theorem memLp_reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {p : ENNReal}
    (hu : MemLp u p volume) : MemLp (reflectionExtension k a c u) p volume := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  exact (hu.indicator hpos).add (memLp_finsetSum _ (fun j _ ↦
    ((memLp_normalScale k (ha j) hu).const_mul (c j)).indicator hneg))
theorem integrable_reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) : Integrable (reflectionExtension k a c u) := by
  exact memLp_one_iff_integrable.mp (memLp_reflectionExtension k a c ha
    (memLp_one_iff_integrable.mpr hu))
theorem integrable_mul_compact_test {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ u x * φ x) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ
  apply (hu.norm.mul_const B).mono' (hu.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  exact ae_of_all _ (fun x ↦ by
    change ‖u x * φ x‖ ≤ ‖u x‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
theorem hasCompactSupport_normalScale (k : Fin d) {a : ℝ} (ha : a ≠ 0)
    {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ φ (normalScale k a x)) := by
  apply HasCompactSupport.intro (K := normalScale k a⁻¹ '' tsupport φ)
    (hs.isCompact.image (normalScale k a⁻¹).continuous)
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hx
  refine ⟨normalScale k a x, hm, ?_⟩
  simp [normalScale_comp, ha]
theorem integral_reflectionExtension_mul (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x, reflectionExtension k a c u x * φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * |(a j)⁻¹| *
        (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  have hi0 := (integrable_mul_compact_test hu hφ hs).indicator hpos
  have hi (j : Fin N) := ((integrable_mul_compact_test
    (integrable_normalScale k (ha j).ne hu) hφ hs).const_mul (c j)).indicator hneg
  have heq (x : Fin d → ℝ) : reflectionExtension k a c u x * φ x =
      {x | 0 < x k}.indicator (fun x ↦ u x * φ x) x +
      ∑j, {x | x k < 0}.indicator (fun x ↦ c j * (u (normalScale k (a j) x) * φ x)) x := by
    simp only [reflectionExtension, add_mul, Finset.sum_mul]
    congr 1
    · by_cases hx : 0 < x k <;> simp [hx]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x k < 0 <;> simp [hx, mul_assoc]
  simp_rw [heq]
  rw [integral_add hi0 (MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi j)),
    MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi j), integral_indicator hpos]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator hneg, integral_const_mul,
    setIntegral_normalScale_negative k (ha j)]
  ring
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
theorem contDiff_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (reflectionTest k a c φ) :=
  hφ.add (ContDiff.sum (fun j _ ↦ contDiff_const.mul (hφ.comp (normalScale k (a j)⁻¹).contDiff)))
theorem hasCompactSupport_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (reflectionTest k a c φ) := by
  have ht (s : Finset (Fin N)) : HasCompactSupport
      (fun x ↦ ∑j ∈ s, c j * φ (normalScale k (a j)⁻¹ x)) := by
    induction s using Finset.induction_on with
    | empty =>
      apply HasCompactSupport.intro (K := ∅) isCompact_empty
      intro x hx
      simp
    | @insert j s hj ih =>
      have hjc : HasCompactSupport (fun x ↦ c j * φ (normalScale k (a j)⁻¹ x)) :=
        (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs).mul_left
      have heq : (fun x ↦ ∑ i ∈ insert j s, c i * φ (normalScale k (a i)⁻¹ x)) =
          (fun x ↦ c j * φ (normalScale k (a j)⁻¹ x)) +
          (fun x ↦ ∑ i ∈ s, c i * φ (normalScale k (a i)⁻¹ x)) :=
        funext fun x => by simp only [Finset.sum_insert hj, Pi.add_apply]
      exact heq ▸ hjc.add ih
  exact hs.add (ht Finset.univ)
theorem reflectionTest_derivative (k i : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    fderiv ℝ (reflectionTest k a c φ) x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * (if i = k then (a j)⁻¹ else 1))
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
  have hd := hφ.differentiable one_ne_zero
  have hs (j : Fin N) : HasFDerivAt
      (fun y ↦ c j * φ (normalScale k (a j)⁻¹ y))
      (c j • ((fderiv ℝ φ (normalScale k (a j)⁻¹ x)).comp
        (normalScale k (a j)⁻¹))) x :=
    ((hd _).hasFDerivAt.comp x (normalScale k (a j)⁻¹).hasFDerivAt).const_mul (c j)
  have he := ((hd x).hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hs j))).fderiv
  have hf : (φ + ∑j, fun y ↦ c j * φ (normalScale k (a j)⁻¹ y)) =
      reflectionTest k a c φ := by
    funext y
    simp [reflectionTest]
  rw [hf] at he
  rw [he]
  simp only [reflectionTest, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    normalScale_single, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem integral_mul_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x in {x | 0 < x k}, u x * reflectionTest k a c φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hi0 : IntegrableOn (fun x ↦ u x * φ x) {x | 0 < x k} :=
    (integrable_mul_compact_test hu hφ hs).integrableOn
  have hi (j : Fin N) : IntegrableOn
      (fun x ↦ c j * (u x * φ (normalScale k (a j)⁻¹ x))) {x | 0 < x k} :=
    ((integrable_mul_compact_test hu
    (hφ.comp (normalScale k (a j)⁻¹).continuous)
    (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs)).const_mul (c j)).integrableOn
  have he (x : Fin d → ℝ) : u x * reflectionTest k a c φ x =
      u x * φ x + ∑j, c j * (u x * φ (normalScale k (a j)⁻¹ x)) := by
    simp only [reflectionTest,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_add hi0 (integrable_finsetSum _ (fun j _ ↦ hi j)),
    integral_finsetSum _ (fun j _ ↦ hi j)]
  simp_rw [integral_const_mul]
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
theorem reflection_weight_cancel (k i : Fin d) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (c * (if i = k then a else 1) * |a⁻¹|) *
      (if i = k then a⁻¹ else 1) = c * |a⁻¹| := by
  by_cases hi : i = k
  · simp only [hi,ite_true]
    field_simp
  · simp [hi]
theorem reflectionTest_boundary (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) (hc : ∑j, c j = 1)
    (φ : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : x k = 0) :
    reflectionTest k a (fun j ↦ c j * a j * |(a j)⁻¹|) φ x = 0 := by
  have he (j : Fin N) : c j * a j * |(a j)⁻¹| = -c j := by
    rw [abs_of_neg (inv_neg''.mpr (ha j))]
    field_simp [(ha j).ne]
  simp only [reflectionTest,normalScale_on_boundary k _ hx,he,neg_mul,
    Finset.sum_neg_distrib,← Finset.sum_mul,hc,one_mul,add_neg_cancel]
theorem hasWeakDirectionalDerivative_reflection
    (k i : Fin d) (a c : Fin N → ℝ) (ha : ∀j, a j < 0)
    (hc : i = k → ∑j, c j = 1)
    {u g : (Fin d → ℝ) → ℝ} (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) u g) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectionExtension k a c u)
      (reflectionExtension k a (fun j ↦ c j * (if i = k then a j else 1)) g) := by
  intro φ hφ hs
  let c' : Fin N → ℝ := fun j ↦ c j * (if i = k then a j else 1)
  let b : Fin N → ℝ := fun j ↦ c' j * |(a j)⁻¹|
  let ψ := reflectionTest k a b φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_reflectionTest k a b hφ
  have hψs : HasCompactSupport ψ :=
    hasCompactSupport_reflectionTest k a b (fun j ↦ (ha j).ne) hs
  have hbdy : (Pi.single i (1 : ℝ) : Fin d → ℝ) k = 0 ∨ ∀x, x k = 0 → ψ x = 0 := by
    by_cases hik : i = k
    · right
      intro x hx
      simpa only [ψ,b,c',hik,ite_true] using reflectionTest_boundary k a c ha (hc hik) φ hx
    · left
      simp [Ne.symm hik]
  have he := halfspace_weak_test k (Pi.single i 1) hu hg hd ψ hψ hψs hbdy
  have hder (x : Fin d → ℝ) : fderiv ℝ ψ x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * |(a j)⁻¹|)
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
    rw [reflectionTest_derivative k i a b hφ]
    congr 2
    funext j
    exact reflection_weight_cancel k i (ha j).ne (c j)
  have hφd : Continuous (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφds : HasCompactSupport (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    hs.fderiv_apply ℝ _
  simp_rw [hder] at he
  rw [integral_mul_reflectionTest k a b (fun j ↦ (ha j).ne) hg hφ.continuous hs,
    integral_mul_reflectionTest k a _ (fun j ↦ (ha j).ne) hu hφd hφds] at he
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  simp_rw [mul_comm (φ _) (reflectionExtension k a _ g _)]
  rw [integral_reflectionExtension_mul k a _ ha hg hφ.continuous hs,
    integral_reflectionExtension_mul k a c ha hu hφd hφds]
  exact he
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
theorem isCompact_reflectedSupport (k : Fin d) (a : Fin N → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) : IsCompact (reflectedSupport k a K) :=
  hK.union (isCompact_iUnion (fun j ↦ hK.image (normalScale k (a j)⁻¹).continuous))
theorem reflectionExtension_zero_off (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
    (hu : ∀ᵐx, x ∉ K → u x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k a K → reflectionExtension k a c u x = 0 := by
  have htrans (j : Fin N) : ∀ᵐx, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := (normalScale_quasiMeasurePreserving k (ha j)).ae hu
  have hall : ∀ᵐx, ∀j, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := by
    exact ae_all_iff.mpr htrans
  filter_upwards [hu, hall] with x hx ht
  intro hnot
  have hxK : x ∉ K := fun h ↦ hnot (Or.inl h)
  have hj (j : Fin N) : normalScale k (a j) x ∉ K := by
    intro h
    apply hnot
    right
    apply mem_iUnion.mpr
    refine ⟨j,normalScale k (a j) x,h,?_⟩
    simp [normalScale_comp,ha j]
  simp only [reflectionExtension]
  have hz := hx hxK
  have ht0 (j : Fin N) := ht j (hj j)
  simp [indicator_apply,hz,ht0]
theorem integrable_of_memLp_two_compact_support_pi {u : (Fin d → ℝ) → ℝ}
    (hu : MemLp u 2) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hs : ∀ᵐx, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h,hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm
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
theorem reflectionFamilyWeight_cons (N : ℕ) (k i : Fin d) (α : List (Fin d)) (j : Fin N) :
    reflectionFamilyWeight N k (i :: α) j =
      reflectionFamilyWeight N k α j * (if i = k then reflectionNode j else 1) := by
  by_cases hi : i = k
  · subst i
    simp [reflectionFamilyWeight,pow_succ,mul_assoc]
  · simp [reflectionFamilyWeight,hi]
theorem reflectionFamilyWeight_sum {N : ℕ} (k : Fin d) (α : List (Fin d))
    (hα : α.length < N) : ∑j, reflectionFamilyWeight N k α j = 1 := by
  apply reflectionCoefficient_moment
  exact lt_of_le_of_lt List.count_le_length hα
public def reflectedDerivativeFamily (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d)) : (Fin d → ℝ) → ℝ :=
  reflectionExtension k reflectionNode (reflectionFamilyWeight N k α) (U α)
theorem reflectedDerivativeFamily_eq (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {x : Fin d → ℝ} (hx : 0 < x k) : reflectedDerivativeFamily N k U α x = U α x :=
  reflectionExtension_eq k _ _ _ hx
theorem reflectedDerivativeFamily_memLp (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hU : MemLp (U α) 2) : MemLp (reflectedDerivativeFamily N k U α) 2 :=
  memLp_reflectionExtension k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU
theorem reflectedDerivativeFamily_zero_off (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {K : Set (Fin d → ℝ)} (hU : ∀ᵐx, x ∉ K → U α x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k (@reflectionNode N) K →
      reflectedDerivativeFamily N k U α x = 0 :=
  reflectionExtension_zero_off k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU
theorem reflectedDerivativeFamily_weakDerivative (N : ℕ) (k i : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hα : α.length < N) (hUi : Integrable (U α)) (hVi : Integrable (U (i :: α)))
    (hD : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
      (Pi.single i 1) (U α) (U (i :: α))) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectedDerivativeFamily N k U α) (reflectedDerivativeFamily N k U (i :: α)) := by
  have h := hasWeakDirectionalDerivative_reflection k i reflectionNode
    (reflectionFamilyWeight N k α) reflectionNode_negative
    (fun _ ↦ reflectionFamilyWeight_sum k α hα) hUi hVi hD
  have hw : (fun j ↦ reflectionFamilyWeight N k α j *
      (if i = k then reflectionNode j else 1)) = reflectionFamilyWeight N k (i :: α) := by
    funext j
    exact (reflectionFamilyWeight_cons N k i α j).symm
  rw [hw] at h
  exact h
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
theorem exists_contDiff_halfspace_representative_of_compact_derivative_family
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hU2 : ∀α, α.length ≤ N → MemLp (U α) 2)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hUi (α : List (Fin d)) (hα : α.length ≤ N) : Integrable (U α) :=
    integrable_of_memLp_two_compact_support_pi (hU2 α hα) hK (hUK α hα)
  obtain ⟨g,hg,hgeq⟩ := exists_contDiff_pi_representative_of_compact_derivative_family
    hd hN (reflectedDerivativeFamily N k U)
    (isCompact_reflectedSupport k reflectionNode hK)
    (fun α hα ↦ reflectedDerivativeFamily_zero_off N k U α (hUK α hα))
    (fun α hα ↦ reflectedDerivativeFamily_memLp N k U α (hU2 α hα))
    (fun α hα i ↦ reflectedDerivativeFamily_weakDerivative N k i U α hα
      (hUi α hα.le) (hUi (i :: α) (by simpa using hα)) (hUD α hα i))
  refine ⟨g,hg,?_⟩
  filter_upwards [hgeq] with x hx
  intro hxk
  rw [reflectedDerivativeFamily_eq N k U [] hxk] at hx
  exact hx
theorem exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    {d N q : ℕ} (k : Fin d) (hN : d + q < N)
    (U : List (Fin d) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hUK : ∀α, α.length ≤ N → ∀ᵐx, x ∉ K → U α x = 0)
    (hUD : ∀α, α.length < N → ∀i : Fin d,
      OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
        (Pi.single i 1) (U α) (U (i :: α))) :
    ∃g : (Fin d → ℝ) → ℝ, ContDiff ℝ q g ∧
      ∀ᵐx, 0 < x k → U [] x = g x :=
  exists_contDiff_halfspace_representative_of_compact_derivative_family k hN
    (fun α ↦ U α) hK hUK (fun α _ ↦ Lp.memLp (U α)) hUD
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
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedCoordinateDerivative_map (L : E →L[ℝ] F)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    (α : List (Fin (m + 1))) :
    iteratedCoordinateDerivative α (fun x => L (f x)) =
      fun x => L (iteratedCoordinateDerivative α f x) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedCoordinateDerivative, ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      ((contDiff_iteratedCoordinateDerivative hf α).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T => T (Pi.single i 1)) hd.fderiv
theorem SmoothBounded.map (L : E →L[ℝ] F) {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E}
    (hf : SmoothBounded f) : SmoothBounded (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, ?_⟩
  intro α
  obtain ⟨C, hC⟩ := hf.2 α
  refine ⟨‖L‖ * C, ?_⟩
  intro x
  rw [iteratedCoordinateDerivative_map L hf.1]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))
theorem smoothBounded_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : SmoothBounded f := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hb := (smoothBounded_of_hasCompactSupport (hf.sub contDiff_const) hs).add
    (smoothBounded_const c)
  have heq : ((fun x => f x - c) + fun x => c) = f := by
    funext x
    simp only [Pi.add_apply, sub_add_cancel]
  rwa [heq] at hb
theorem smoothBounded_inv_of_eq_const_off_compact
    {a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (ha : ContDiff ℝ ∞ a) (hne : ∀ x, a x ≠ 0)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : ℝ)
    (he : ∀ x ∉ K, a x = c) : SmoothBounded (fun x => (a x)⁻¹) := by
  exact smoothBounded_of_eq_const_off_compact (ha.inv hne) hK c⁻¹
    (fun x hx => congrArg Inv.inv (he x hx))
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
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_fderiv_bound_of_eq_const_off_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hf : ContDiff ℝ ∞ f)
    {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K) (c : E)
    (he : ∀ x ∉ K, f x = c) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ D := by
  have hs : HasCompactSupport (fun x => f x - c) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  have hdiff : ContDiff ℝ 1 (fun x => f x - c) := (hf.sub contDiff_const).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  obtain ⟨D, hD⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hdiff.continuous_fderiv one_ne_zero)
  have heq (x) : fderiv ℝ (fun x => f x - c) x = fderiv ℝ f x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.sub_const c).fderiv
  refine ⟨D, (norm_nonneg _).trans (hD 0), ?_⟩
  intro x
  simpa only [heq] using hD x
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
theorem H1Zero.weak_derivative {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {q : H1Pair m}
    (hq : q ∈ H1Zero Ω) (j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫ x, (q.2 x) j * φ x) = -(∫ x, q.1 x * fderiv ℝ φ x (Pi.single j 1)) := by
  let dφ := fun x => fderiv ℝ φ x (Pi.single j 1)
  have hdc : Continuous dφ := OAI.Analysis.PDE.Green.continuous_directional hφ _
  have hds : HasCompactSupport dφ := hs.fderiv_apply ℝ _
  have hd : MemLp dφ 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hvc : Continuous (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := OAI.Analysis.PDE.Variational.continuous_coordinateTestVector j hφ.continuous
  have hvs : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hv : MemLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) 2 volume := hvc.memLp_of_hasCompactSupport hvs
  let Dφ := hd.toLp dφ
  let Vφ := hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ)
  have hleft (p : H1Pair m) : inner ℝ Vφ p.2 = ∫ x, φ x * (p.2 x) j := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    change inner ℝ (hv.toLp (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x) (p.2 x) = _
    rw [hx, OAI.Analysis.PDE.Variational.inner_coordinateTestVector]
  have hright (p : H1Pair m) : inner ℝ Dφ p.1 = ∫ x, dφ x * p.1 x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    change inner ℝ (hd.toLp dφ x) (p.1 x) = _
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hc : IsClosed {p : H1Pair m | inner ℝ Vφ p.2 = -inner ℝ Dφ p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  have hmain : inner ℝ Vφ q.2 = -inner ℝ Dφ q.1 := by
    apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
    rintro p ⟨u, hu, hus, _, rfl⟩
    change inner ℝ Vφ (smoothH1Pair u hu hus).2 = -inner ℝ Dφ (smoothH1Pair u hu hus).1
    rw [hleft, hright]
    have hgu : (smoothH1Pair u hu hus).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hus)).coeFn_toLp
    have hvu : (smoothH1Pair u hu hus).1 =ᵐ[volume] u :=
      (hu.continuous.memLp_of_hasCompactSupport hus).coeFn_toLp
    have hli : (∫ x, φ x * ((smoothH1Pair u hu hus).2 x) j) =
        ∫ x, φ x * fderiv ℝ u x (Pi.single j 1) := by
      apply integral_congr_ae
      filter_upwards [hgu] with x hx
      rw [hx]
      rfl
    have hri : (∫ x, dφ x * (smoothH1Pair u hu hus).1 x) = ∫ x, dφ x * u x := by
      apply integral_congr_ae
      filter_upwards [hvu] with x hx
      rw [hx]
    rw [hli, hri]
    exact OAI.Analysis.PDE.Green.integral_directional_by_parts hφ (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs (Pi.single j 1)
  rw [hleft, hright] at hmain
  simpa only [dφ, mul_comm] using hmain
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
theorem HasWeakDirectionalDerivativeOn.component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (j : Fin (m + 1)) (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x j * φ x) = -(∫ x, u x j * fderiv ℝ φ x v) := by
  have ht : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := hφ.smul contDiff_const
  have hts : HasCompactSupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) := by
    change HasCompactSupport ((fun t : ℝ => t • EuclideanSpace.single j (1 : ℝ)) ∘ φ)
    apply hs.comp_left
    simp
  have hsub : tsupport (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hΩ
    change tsupport (fun x => φ x • EuclideanSpace.single j (1 : ℝ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, zero_smul])
  have he := hd (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) ht hts hsub
  have hf (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (OAI.Analysis.PDE.Variational.coordinateTestVector j φ) x v =
        OAI.Analysis.PDE.Variational.coordinateTestVector j (fun x => fderiv ℝ φ x v) x := by
    have h := ((hφ.differentiable (by norm_num) x).hasFDerivAt.smul_const
      (EuclideanSpace.single j (1 : ℝ))).fderiv
    exact congrArg (fun L => L v) h
  have hi (w : OAI.Analysis.PDE.Variational.CellVectors m) (ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ w (OAI.Analysis.PDE.Variational.coordinateTestVector j ψ x) = w j * ψ x := by
    rw [real_inner_comm, OAI.Analysis.PDE.Variational.inner_coordinateTestVector, mul_comm]
  simpa only [hf, hi] using he
theorem H1Zero.mixed_weak_pairing {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (i j : Fin (m + 1))
    (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    (∫ x, p.2 x j * fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x, p.2 x i * fderiv ℝ φ x (Pi.single j 1) := by
  have hi : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  have hj : ContDiff ℝ 1 (fun x => fderiv ℝ φ x (Pi.single j 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hφ (by norm_num) _
  rw [OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j _ hi (hs.fderiv_apply ℝ _),
    OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp i _ hj (hs.fderiv_apply ℝ _)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact congrArg (fun t => p.1 x * t)
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm hφ (Pi.single j 1) (Pi.single i 1) x)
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
theorem memLp_cell_component {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : MemLp H 2 volume) (i : Fin (m + 1)) : MemLp (fun x => H x i) 2 volume := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact ((ContinuousLinearMap.proj i).comp e).comp_memLp' hH
theorem WeakDivergenceEquation.normal_flux_derivative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hweak : WeakDivergenceEquation Ω H f)
    (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hpartial : ∀ i, i ≠ k → ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g i x * φ x) = -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1))) :
    MemLp (fun x => -f x - ∑ i ∈ Finset.univ.erase k, g i x) 2 volume ∧
      ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x) =
        -(∫ x, H x k * fderiv ℝ φ x (Pi.single k 1)) := by
  have hsum : MemLp (fun x => ∑ i ∈ Finset.univ.erase k, g i x) 2 volume :=
    memLp_finsetSum _ (fun i _ => hg i)
  refine ⟨hf.neg.sub hsum, ?_⟩
  intro φ hφ hs hφΩ
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 volume := by
    exact (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x => H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hH i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x => g i x * φ x) :=
    (hg i).integrable_mul hφ2
  have hfφ : Integrable (fun x => f x * φ x) := hf.integrable_mul hφ2
  have he := hweak φ hφ hs hφΩ
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner] at he
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  have herase : (∑ i ∈ Finset.univ.erase k, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -(∑ i ∈ Finset.univ.erase k, ∫ x, g i x * φ x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := hpartial i (Finset.mem_erase.mp hi).1 φ hφ hs hφΩ
    linarith
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i => ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) (Finset.mem_univ k)
  rw [herase, he] at hsplit
  have hprod (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (-f x - ∑ i ∈ Finset.univ.erase k, g i x) * φ x =
        -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x := by
    rw [sub_mul, neg_mul, Finset.sum_mul]
  simp_rw [hprod]
  have hsφ : Integrable (fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) :=
    integrable_finsetSum _ (fun i _ => hgφ i)
  have hI : (∫ x, -(f x * φ x) - ∑ i ∈ Finset.univ.erase k, g i x * φ x) =
      (∫ x, -(f x * φ x)) - ∫ x, ∑ i ∈ Finset.univ.erase k, g i x * φ x :=
    integral_sub (μ := volume) (f := fun x => -(f x * φ x))
      (g := fun x => ∑ i ∈ Finset.univ.erase k, g i x * φ x) hfφ.neg hsφ
  rw [hI, integral_neg, integral_finsetSum _ (fun i _ => hgφ i)]
  linarith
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
theorem weak_division_identity
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (w : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (a u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hprod : ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, v x * φ x) = -(∫ x, (a x * u x) * fderiv ℝ φ x w)) :
    ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, ((v x - fderiv ℝ a x w * u x) / a x) * φ x) =
        -(∫ x, u x * fderiv ℝ φ x w) := by
  intro φ hφ hs hφΩ
  let ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => φ x / a x
  have hψ : ContDiff ℝ ∞ ψ := hφ.div ha hane
  have hsψ : HasCompactSupport ψ := by
    change HasCompactSupport (fun x => φ x * (a x)⁻¹)
    exact hs.mul_right
  have hψΩ : tsupport ψ ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hφΩ
    change tsupport (fun x => φ x * (a x)⁻¹) ⊆ tsupport φ
    exact tsupport_mul_subset_left
  have haψ : (fun x => a x * ψ x) = φ := by
    funext x
    dsimp [ψ]
    field_simp [hane x]
  have hD (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ φ x w = fderiv ℝ a x w * ψ x + a x * fderiv ℝ ψ x w := by
    have h := ((ha.differentiable (by simp) x).hasFDerivAt.mul
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => a y * ψ y) x = _ at h
    rw [haψ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, add_comm, mul_comm] using hh
  have hflux (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (a x * u x) * fderiv ℝ ψ x w =
        u x * fderiv ℝ φ x w - u x * (fderiv ℝ a x w * ψ x) := by
    rw [hD]
    ring
  have htest : ContDiff ℝ ∞ (fun x => fderiv ℝ a x w * ψ x) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative ha (by simp) w).mul hψ
  have hstest : HasCompactSupport (fun x => fderiv ℝ a x w * ψ x) := hsψ.mul_left
  have hi1 : Integrable (fun x => u x * fderiv ℝ φ x w) :=
    hu.integrable_mul ((OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) w).memLp_of_hasCompactSupport (p := 2)
      (hs.fderiv_apply ℝ w))
  have hi2 : Integrable (fun x => u x * (fderiv ℝ a x w * ψ x)) :=
    hu.integrable_mul (htest.continuous.memLp_of_hasCompactSupport (p := 2) hstest)
  have hi3 : Integrable (fun x => v x * ψ x) :=
    hv.integrable_mul (hψ.continuous.memLp_of_hasCompactSupport (p := 2) hsψ)
  have he := hprod ψ hψ hsψ hψΩ
  simp_rw [hflux] at he
  rw [integral_sub hi1 hi2] at he
  have hleft (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      ((v x - fderiv ℝ a x w * u x) / a x) * φ x =
        v x * ψ x - u x * (fderiv ℝ a x w * ψ x) := by
    dsimp [ψ]
    ring
  simp_rw [hleft]
  rw [integral_sub hi3 hi2]
  linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TestSmoothing ===
section
noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace OAI.Analysis.PDE.Weak
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def testBump (n : ℕ) : ContDiffBump (0 : X) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := half_pos (by positivity)
  rIn_lt_rOut := half_lt_self (by positivity)
omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem testBump_radius_tendsto :
    Tendsto (fun n => (testBump (X := X) n).rOut) atTop (𝓝 0) := by
  simpa only [testBump] using tendsto_one_div_add_atTop_nhds_zero_nat
public def smoothTestApprox (μ : Measure X) (φ : X → F) (n : ℕ) : X → F :=
  ((testBump n).normed μ ⋆[lsmul ℝ ℝ, μ] φ)
variable (μ : Measure X) [μ.IsAddHaarMeasure]
omit [CompleteSpace F] in
theorem smoothTestApprox_contDiff {φ : X → F} (hφ : Continuous φ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothTestApprox μ φ n) :=
  (testBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (testBump n).contDiff_normed hφ.locallyIntegrable
theorem smoothTestApprox_tendsto {φ : X → F} (hφ : Continuous φ) (x : X) :
    Tendsto (fun n => smoothTestApprox μ φ n x) atTop (𝓝 (φ x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous testBump_radius_tendsto hφ x
omit [CompleteSpace F] in
theorem smoothTestApprox_derivative {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (n : ℕ) (x w : X) :
    fderiv ℝ (smoothTestApprox μ φ n) x w =
      smoothTestApprox μ (fun y => fderiv ℝ φ y w) n x := by
  unfold smoothTestApprox
  rw [(hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable hφ x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    ((testBump n).contDiff_normed (μ := μ) (n := 1)).continuous.locallyIntegrable (hs.fderiv ℝ)
    (hφ.continuous_fderiv one_ne_zero) x w
theorem smoothTestApprox_derivative_tendsto {φ : X → F} (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (x w : X) :
    Tendsto (fun n => fderiv ℝ (smoothTestApprox μ φ n) x w) atTop
      (𝓝 (fderiv ℝ φ x w)) := by
  simp_rw [smoothTestApprox_derivative μ hφ hs]
  exact smoothTestApprox_tendsto μ
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
theorem smoothTestApprox_norm_le {φ : X → F} (hφ : Continuous φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (n : ℕ) (x : X) :
    ‖smoothTestApprox μ φ n x‖ ≤ 3 * B := by
  have hd : dist (smoothTestApprox μ φ n x) (φ x) ≤ 2 * B := by
    apply (testBump n).dist_normed_convolution_le hφ.aestronglyMeasurable
    intro y _
    calc
      dist (φ y) (φ x) ≤ ‖φ y‖ + ‖φ x‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * B := by linarith [hB y, hB x]
  calc
    ‖smoothTestApprox μ φ n x‖ ≤ dist (smoothTestApprox μ φ n x) (φ x) + ‖φ x‖ :=
      by simpa only [dist_zero_right] using dist_triangle (smoothTestApprox μ φ n x) (φ x) 0
    _ ≤ 3 * B := by linarith [hB x]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.TestDensity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_compact_test_cutoff {Ω K : Set X} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      ∀ x ∈ K, η x = 1 := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : X)
  let U := Ω ∩ Metric.ball (0 : X) R
  have hU : IsOpen U := hΩ.inter Metric.isOpen_ball
  have hKU : K ⊆ U := fun x hx => ⟨hKΩ hx, hKR hx⟩
  obtain ⟨η, hη, _, hone, hzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hKU (k := ⊤)
  have hsU : tsupport η ⊆ U := by
    intro x hx
    by_contra hnot
    exact ((notMem_tsupport_iff_eventuallyEq).2 (hzero x hnot)) hx
  refine ⟨η, hη, ?_, fun x hx => (hsU hx).1, fun x hx => (hone x hx).self_of_nhds⟩
  exact (isCompact_closedBall (0 : X) R).of_isClosed_subset (isClosed_tsupport η)
    (fun x hx => Metric.ball_subset_closedBall (hsU hx).2)
variable (μ : Measure X) [μ.IsAddHaarMeasure]
theorem smooth_test_identity_extends_c1
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ))
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsΩ : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  obtain ⟨η, hη, hsη, hηΩ, hone⟩ := exists_compact_test_cutoff hΩ hs.isCompact hsΩ
  have hηφ : (fun x => η x * φ x) = φ := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  let ψ : ℕ → X → ℝ := fun n x => η x * smoothTestApprox μ φ n x
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    hη.mul (smoothTestApprox_contDiff μ hφ.continuous n)
  have hsψ (n : ℕ) : HasCompactSupport (ψ n) := hsη.mul_right
  have hψΩ (n : ℕ) : tsupport (ψ n) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hηΩ
  have hψt (x : X) : Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
    have h := (tendsto_const_nhds (x := η x)).mul (smoothTestApprox_tendsto μ hφ.continuous x)
    have he : η x * φ x = φ x := congrFun hηφ x
    simpa only [ψ, he] using h
  have hDψ (n : ℕ) (x : X) : fderiv ℝ (ψ n) x w =
      η x * fderiv ℝ (smoothTestApprox μ φ n) x w +
        fderiv ℝ η x w * smoothTestApprox μ φ n x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      ((smoothTestApprox_contDiff μ hφ.continuous n).differentiable (by simp) x).hasFDerivAt).fderiv
    have hh := congrArg (fun L => L w) h
    change fderiv ℝ (ψ n) x w = _ at hh
    simpa only [ψ, add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDηφ (x : X) : fderiv ℝ φ x w = η x * fderiv ℝ φ x w + fderiv ℝ η x w * φ x := by
    have h := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => η y * φ y) x = _ at h
    rw [hηφ] at h
    have hh := congrArg (fun L => L w) h
    simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm] using hh
  have hDψt (x : X) : Tendsto (fun n => fderiv ℝ (ψ n) x w) atTop (𝓝 (fderiv ℝ φ x w)) := by
    simp_rw [hDψ]
    have h := ((tendsto_const_nhds (x := η x)).mul (smoothTestApprox_derivative_tendsto μ hφ hs x w)).add
      ((tendsto_const_nhds (x := fderiv ℝ η x w)).mul (smoothTestApprox_tendsto μ hφ.continuous x))
    rwa [← hDηφ x] at h
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  have hDφ : Continuous (fun x => fderiv ℝ φ x w) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨D, hD⟩ := (hs.fderiv_apply ℝ w).exists_bound_of_continuous hDφ
  have hη2 : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hsη
  have hDη2 : MemLp (fun x => fderiv ℝ η x w) 2 μ :=
    ((hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.memLp_of_hasCompactSupport (hsη.fderiv_apply ℝ w)
  have hL : Tendsto (fun n => ∫ x, g x * ψ n x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * (‖η x‖ * (3 * B)))
    · intro n
      exact hg.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable
    · exact hg.norm.integrable_mul (hη2.norm.mul_const _)
    · intro n
      filter_upwards with x
      simp only [ψ, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hψt x)
  have hR : Tendsto (fun n => ∫ x, u x * fderiv ℝ (ψ n) x w ∂μ) atTop
      (𝓝 (∫ x, u x * fderiv ℝ φ x w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => ‖u x‖ * (‖η x‖ * (3 * D) + ‖fderiv ℝ η x w‖ * (3 * B)))
    · intro n
      exact hu.aestronglyMeasurable.mul
        ((((hψ n).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 (ψ n)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    · exact hu.norm.integrable_mul ((hη2.norm.mul_const _).add (hDη2.norm.mul_const _))
    · intro n
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [hDψ]
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [smoothTestApprox_derivative μ hφ hs]
        exact smoothTestApprox_norm_le μ hDφ hD n x
      · exact mul_le_mul_of_nonneg_left
          (smoothTestApprox_norm_le μ hφ.continuous hB n x) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hDψt x)
  exact tendsto_nhds_unique hL (hR.neg.congr (fun n => (hweak (ψ n) (hψ n) (hsψ n) (hψΩ n)).symm))
theorem hasWeakDirectionalDerivativeOn_of_smooth
    {Ω : Set X} (hΩ : IsOpen Ω) (u g : X → ℝ)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) (w : X)
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ)) :
    HasWeakDirectionalDerivativeOn μ Ω w u g := by
  intro φ hφ hs hsub
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    smooth_test_identity_extends_c1 μ hΩ u g hu hg w hweak φ hφ hs hsub
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Product ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem tsupport_operator_apply_subset (A : X → E →L[ℝ] F) (φ : X → E) :
    tsupport (fun x ↦ A x (φ x)) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hnot
  apply hx
  change A x (φ x) = 0
  rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]
omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [CompleteSpace F] in
theorem hasCompactSupport_operator_apply (A : X → E →L[ℝ] F) {φ : X → E}
    (hs : HasCompactSupport φ) : HasCompactSupport (fun x ↦ A x (φ x)) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_operator_apply_subset A φ)
omit [NormedSpace ℝ X] [SecondCountableTopology X] [CompleteSpace E] in
theorem integrable_inner_compact_test (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (u : Lp E 2 μ) {φ : X → E} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (u x) (φ x)) μ := by
  have hp : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hs
  apply (L2.integrable_inner (𝕜 := ℝ) u (hp.toLp φ)).congr
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx]
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.operator_apply
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hsub
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := (tsupport_operator_apply_subset _ φ).trans hsub
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D :=
    hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := by
    exact ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.operator_apply_memLp
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    {u g : X → E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  have hd' : HasWeakDirectionalDerivativeOn μ Ω v (hu.toLp u) (hg.toLp g) := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hd
    · filter_upwards [hu.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [hg.coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ
    (hd'.operator_apply μ A hA (hu.toLp u) (hg.toLp g))
  · filter_upwards [hu.coeFn_toLp] with x hx
    exact fun _ ↦ congrArg (A x) hx
  · filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    intro _
    rw [hx, hy]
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
theorem HasWeakDirectionalDerivativeOn.scalar_component
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hd : HasWeakDirectionalDerivativeOn volume Ω v u g) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω v (fun x => u x j) (fun x => g x j) := by
  intro φ hφ hs hΩ
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd.component j φ hφ hs hΩ
theorem H1Zero.mixed_weak_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (i k : Fin (m + 1))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hg : MemLp g 2 volume)
    (hd : HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 g) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => p.2 x i) (fun x => g x k) := by
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _
    (memLp_cell_component (Lp.memLp p.2) i) (memLp_cell_component hg k)
  intro φ hφ hs hsub
  have he := hd.component k φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub
  rw [OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_pairing hp i k φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs] at he
  exact he
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_mul
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {Ω : Set X} {w : X}
    (a : X → ℝ) (ha : ContDiff ℝ 1 a) {u g : X → ℝ}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => a x * u x)
      (fun x => a x * g x + fderiv ℝ a x w * u x) := by
  let A : X → ℝ →L[ℝ] ℝ := fun x => a x • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ 1 A := ha.smul contDiff_const
  have hDA (x : X) : fderiv ℝ A x w = fderiv ℝ a x w • ContinuousLinearMap.id ℝ ℝ := by
    exact congrArg (fun L => L w)
      ((ha.differentiable one_ne_zero x).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv
  have he := hd.operator_apply_memLp μ A hA hu hg
  simpa only [hDA, A, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using he
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Scalar ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
omit [NormedSpace ℝ X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
theorem memLp_bounded_scalar_mul {a u : X → ℝ} (ha : Continuous a)
    (hu : MemLp u 2 μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    MemLp (fun x => a x * u x) 2 μ := by
  apply hu.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  change ‖a x * u x‖ ≤ C * ‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
omit [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] in
theorem HasWeakDirectionalDerivativeOn.scalar_identity
    {Ω : Set X} {w : X} {u g : X → ℝ}
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x w ∂μ) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hd φ hφ hs hsub
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_sub
    {Ω : Set X} {w : X} {u v g h : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hd : HasWeakDirectionalDerivativeOn μ Ω w u g)
    (he : HasWeakDirectionalDerivativeOn μ Ω w v h) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => u x - v x) (fun x => g x - h x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have hd' := hd.scalar_identity μ φ hφ hs hsub
  have he' := he.scalar_identity μ φ hφ hs hsub
  have hl : (∫ x, (g x - h x) * φ x ∂μ) =
      (∫ x, g x * φ x ∂μ) - ∫ x, h x * φ x ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hg.integrable_mul hφ2) (hh.integrable_mul hφ2)
  have hr : (∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) =
      (∫ x, u x * fderiv ℝ φ x w ∂μ) - ∫ x, v x * fderiv ℝ φ x w ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub (hu.integrable_mul hDφ2) (hv.integrable_mul hDφ2)
  have hf : (∫ x, (g x - h x) * φ x ∂μ) = -(∫ x, (u x - v x) * fderiv ℝ φ x w ∂μ) := by
    rw [hl, hr, hd', he']
    ring
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hf
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.scalar_finset_sum
    {ι : Type*} (s : Finset ι) {Ω : Set X} {w : X} (u g : ι → X → ℝ)
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (hd : ∀ i ∈ s, HasWeakDirectionalDerivativeOn μ Ω w (u i) (g i)) :
    HasWeakDirectionalDerivativeOn μ Ω w (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, g i x) := by
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hs
  have hDφ2 : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ w)
  have he : (∫ x, (∑ i ∈ s, g i x) * φ x ∂μ) =
      -(∫ x, (∑ i ∈ s, u i x) * fderiv ℝ φ x w ∂μ) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum s (f := fun i x => g i x * φ x) (fun i hi => (hg i hi).integrable_mul hφ2),
      integral_finsetSum s (f := fun i x => u i x * fderiv ℝ φ x w)
        (fun i hi => (hu i hi).integrable_mul hDφ2), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => (hd i hi).scalar_identity μ φ hφ hs hsub)
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using he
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
theorem normal_recovery_of_flux_decomposition
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    ∃ g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨g, hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub)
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
theorem H1Zero.normal_diagonal_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hU j) (hG j k)
  apply normal_recovery_of_flux_decomposition hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)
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
theorem HasWeakDirectionalDerivativeOn.of_scalar_components
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {w : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u g : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hd : ∀ j, HasWeakDirectionalDerivativeOn volume Ω w (fun x => u x j) (fun x => g x j)) :
    HasWeakDirectionalDerivativeOn volume Ω w u g := by
  intro φ hφ hs hsub
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr (j : Fin (m + 1)) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  have hpr (j) (z : OAI.Analysis.PDE.Variational.CellVectors m) : pr j z = z j := rfl
  have hc (j) : ContDiff ℝ 1 (fun x => φ x j) := (pr j).contDiff.comp hφ
  have hcs (j) : HasCompactSupport (fun x => φ x j) := hs.comp_left (map_zero (pr j))
  have hcsub (j) : tsupport (fun x => φ x j) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hnot
    have hz := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp only [hz, PiLp.zero_apply])
  have hDc (j) (x) : fderiv ℝ (fun y => φ y j) x w = (fderiv ℝ φ x w) j := by
    have h := ((pr j).hasFDerivAt.comp x (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact congrArg (fun L => L w) h
  have hp2 (j) : MemLp (fun x => φ x j) 2 volume := (hc j).continuous.memLp_of_hasCompactSupport (hcs j)
  have hdp2 (j) : MemLp (fun x => (fderiv ℝ φ x w) j) 2 volume := by
    simp_rw [← hDc]
    exact (((hc j).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hcs j).fderiv_apply ℝ w)
  have hiL (j) : Integrable (fun x => g x j * φ x j) := (memLp_cell_component hg j).integrable_mul (hp2 j)
  have hiR (j) : Integrable (fun x => u x j * (fderiv ℝ φ x w) j) :=
    (memLp_cell_component hu j).integrable_mul (hdp2 j)
  have hinner (v z : OAI.Analysis.PDE.Variational.CellVectors m) : inner ℝ v z = ∑ j, v j * z j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ (f := fun j x => g x j * φ x j) (fun j _ => hiL j),
    integral_finsetSum Finset.univ (f := fun j x => u x j * (fderiv ℝ φ x w) j)
      (fun j _ => hiR j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [hDc] using (hd j).scalar_identity volume (fun x => φ x j) (hc j) (hcs j) (hcsub j)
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
theorem H1Zero.normal_gradient_derivative
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    ∃ G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m, MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G := by
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_derivative hΩ hp k a ha hlam hM hD hpos
    H hH hcoef f hf hweak g hg hd
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = k then G x else g j x k)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = k
    · subst j
      simpa [W] using hG
    · simpa [W, hj] using memLp_cell_component (hg j) k
  refine ⟨W, hW, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW ?_⟩
  intro j
  by_cases hj : j = k
  · subst j
    simpa [W] using hGD
  · simpa [W, hj] using
      OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j) (hd j hj)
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
theorem realOperatorEntry_norm_le (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (i j) :
    ‖realOperatorEntry A i j‖ ≤ ‖A‖ := by
  exact (PiLp.norm_apply_le _ i).trans (by simpa using A.le_opNorm (EuclideanSpace.single j 1))
theorem realOperatorEntry_apply (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i) :
    A v i = ∑ j, realOperatorEntry A i j * v j := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  change pr (∑ j, A (v j • EuclideanSpace.single j 1)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, pr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, realOperatorEntry, mul_comm]
  rfl
theorem realOperatorEntry_diagonal_lower (A : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) {lam : ℝ}
    (hell : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A z) z) (k) :
    lam ≤ realOperatorEntry A k k := by
  simpa [realOperatorEntry, EuclideanSpace.inner_single_right] using hell (EuclideanSpace.single k 1)
theorem contDiff_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {n : ℕ∞ω} (hA : ContDiff ℝ n A) (i j) :
    ContDiff ℝ n (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact pr.contDiff.comp (hA.clm_apply contDiff_const)
theorem fderiv_realOperatorEntry
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j) (x v : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (fun y => realOperatorEntry (A y) i j) x v =
      realOperatorEntry (fderiv ℝ A x v) i j := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  have h := (pr.hasFDerivAt.comp x
    ((hA.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j 1) x))).fderiv
  change fderiv ℝ (fun y => realOperatorEntry (A y) i j) x = _ at h
  simpa [realOperatorEntry, pr] using congrArg (fun L => L v) h
theorem realOperatorEntry_derivative_norm_le
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) (i j l) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    ‖fderiv ℝ (fun y => realOperatorEntry (A y) i j) x (Pi.single l 1)‖ ≤ ‖fderiv ℝ A x‖ := by
  rw [fderiv_realOperatorEntry A hA]
  exact (realOperatorEntry_norm_le _ i j).trans
    (by simpa [Pi.norm_single] using (fderiv ℝ A x).le_opNorm (Pi.single l 1))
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
theorem local_halfspace_tangential_difference_energy
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ U)
    (hshift : (fun x => x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ U) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < ℓ x}) (t := smoothH1Graph univ) _ hp
    rintro q ⟨u, hu, hs, hsu, hq⟩
    exact ⟨u, hu, hs, subset_univ _, hq⟩
  apply interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hpall f hweak η hη hηM hηK j hh hDA (Ωtest := {x | 0 < ℓ x} ∩ tsupport η)
  let q := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK
    (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK
      (differenceH1Pair (Pi.single j 1) h p))
  have hd : differenceH1Pair (Pi.single j 1) h p ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hp _ htangent h
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hηM hηK
    (show tsupport η ∩ {x | 0 < ℓ x} ⊆ {x | 0 < ℓ x} ∩ tsupport η from
      fun _ hx => ⟨hx.2, hx.1⟩)
  have hq : q ∈ H1Zero ({x | 0 < ℓ x} ∩ tsupport η) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hηM hηK inter_subset_right
  refine ⟨hq, OAI.Analysis.PDE.Weak.H1Zero.difference hq _ (-h) ?_ ?_⟩
  · exact fun x hx => ⟨hx.1, hsub hx.2⟩
  · intro x hx
    refine ⟨?_, hshift hx.2⟩
    change 0 < ℓ x
    have hpos : 0 < ℓ (x + (-h) • Pi.single j 1) := hx.1
    simpa only [map_add, map_smul, htangent, smul_zero, add_zero] using hpos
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
theorem local_halfspace_tangential_weak_gradient_derivative
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      ‖g‖ ≤ Real.sqrt
        (((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
          4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam) + L * ‖p.2‖ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_weakDerivative_of_differenceQuotient_bound volume
    (cutoffL2 η hη.continuous hηM p.2)
    (integrable_cutoffL2 volume η hη.continuous hs hηM p.2) v hs0 hsn
  intro n
  have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
    intro x
    simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
      (fun t _ ↦ hDA _)
  have hηD : ∀ x, |differenceQuotient v (s n) η x| ≤ L := by
    intro x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) v x (hsn n) (fun t _ ↦ hηL _)
  have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
    p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
  have hn : ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ≤ Real.sqrt E := by
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
  exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hηM v (s n) hηD p.2).trans
    (add_le_add hn le_rfl)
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
theorem local_halfspace_gradient_weak_derivatives_on_plateau
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) (hone : ∀ x ∈ V, η x = 1) (hVU : V ⊆ U) :
    ∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g := by
  let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have htan : ∀ j, ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      j ≠ k → HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
    intro j
    by_cases hj : j = k
    · exact ⟨0, fun h => False.elim (h hj)⟩
    · obtain ⟨g, _, hg⟩ := local_halfspace_tangential_weak_gradient_derivative ℓ A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
        hlam hΛ hD hK hAM hDA hell p hp f hU hweak η hη hs hsub hηM hηK hηL j
        (by simp [ℓ, Ne.symm hj])
      exact ⟨g, fun _ => hg⟩
  choose g hg using htan
  let Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k} ∩ V
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const (continuous_apply k)).inter hV
  have hder (j) (hj : j ≠ k) : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) p.2 (g j) :=
    (hg j hj).cutoff_eq_one volume hη.continuous hηM (fun x hx => hone x hx.2)
  let H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m := fun x => A x (p.2 x)
  have hH : MemLp H 2 volume :=
    fieldMultiplier_memLp A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2
  have hweakH : WeakDivergenceEquation Ω H f := by
    have he := hweak.congr_ae
      (fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      Filter.EventuallyEq.rfl
    exact fun φ hφ hs hsub => he φ hφ hs (fun x hx => ⟨(hsub hx).1, hVU (hsub hx).2⟩)
  obtain ⟨G, hG, hGD⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_derivative hΩ hp k
    (fun i j x => realOperatorEntry (A x) i j)
    (fun i j => contDiff_realOperatorEntry A hA i j) hlam
    (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
    (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) i j l x).trans (hDA x))
    (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
    H hH (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) hweakH
    (fun j => g j) (fun j => Lp.memLp (g j)) hder
  intro j
  by_cases hj : j = k
  · subst j
    refine ⟨hG.toLp G, ?_⟩
    apply hGD.congr_on volume (Eventually.of_forall (fun _ _ => rfl))
    filter_upwards [hG.coeFn_toLp] with x hx
    exact fun _ => hx.symm
  · exact ⟨g j, hder j hj⟩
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
theorem h1ZeroSubmodule_coe (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    (h1ZeroSubmodule Ω : Set (H1Pair m)) = H1Zero Ω := rfl
public abbrev H1Hilbert (m : ℕ) := WithLp 2 (H1Pair m)
public def h1HilbertEquiv : H1Hilbert m ≃L[ℝ] H1Pair m :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _
public def h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Hilbert m) :=
  (h1ZeroSubmodule Ω).comap h1HilbertEquiv.toLinearMap
theorem isClosed_h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    IsClosed (h1ZeroHilbertSubmodule Ω : Set (H1Hilbert m)) :=
  (smoothH1Submodule Ω).isClosed_topologicalClosure.preimage h1HilbertEquiv.continuous
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SubspaceCompactness ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak
theorem exists_weak_limit_in_submodule {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Submodule ℝ H) (hS : IsClosed (S : Set H))
    (u : ℕ → H) (hu : ∀ n, u n ∈ S) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ g : H, g ∈ S ∧ ‖g‖ ≤ C ∧ ∀ (φ : H →L[ℝ] ℝ) (l : ℝ),
      Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ g = l := by
  let : CompleteSpace S := hS.completeSpace_coe
  let us : ℕ → S := fun n ↦ ⟨u n, hu n⟩
  obtain ⟨gs, hgs, hlimit⟩ := exists_weak_limit_preserving_scalar_limits us hC
  refine ⟨gs, gs.property, hgs, ?_⟩
  intro φ l hl
  let φs : S →L[ℝ] ℝ := φ.comp S.subtypeL
  let v : S := (toDual ℝ S).symm φs
  have hv (w : S) : inner ℝ w v = φs w := by
    rw [real_inner_comm]
    change toDual ℝ S v w = φs w
    simp [v]
  have he := hlimit v l (by simpa [hv, φs, us] using hl)
  simpa [hv, φs] using he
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
theorem exists_H1_derivative_of_difference_bounds
    (p : H1Pair m) (hp0 : Integrable (p.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ))
    (hp1 : Integrable (p.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m))
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hadm : ∀ n, differenceH1Pair v (s n) p ∈ H1Zero Ω)
    {C0 C1 : ℝ}
    (h0 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.1‖ ≤ C0)
    (h1 : ∀ n, ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ C1) :
    ∃ q : H1Pair m, q ∈ H1Zero Ω ∧
      HasWeakDirectionalDerivative volume v p.1 q.1 ∧
      HasWeakDirectionalDerivative volume v p.2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ _
  let e : H1Hilbert m ≃L[ℝ] H1Pair m := h1HilbertEquiv
  let u : ℕ → H1Hilbert m := fun n ↦ e.symm (differenceH1Pair v (s n) p)
  have hu (n : ℕ) : u n ∈ h1ZeroHilbertSubmodule Ω := by
    change e (e.symm (differenceH1Pair v (s n) p)) ∈ h1ZeroSubmodule Ω
    rw [e.apply_symm_apply]
    exact hadm n
  have hb (n : ℕ) : ‖u n‖ ≤ ‖e.symm.toContinuousLinearMap‖ * max C0 C1 := by
    refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change max ‖differenceQuotientL2 volume v (s n) p.1‖
      ‖differenceQuotientL2 volume v (s n) p.2‖ ≤ max C0 C1
    exact max_le_max (h0 n) (h1 n)
  obtain ⟨g, hg, -, hlimit⟩ := exists_weak_limit_in_submodule
    (h1ZeroHilbertSubmodule Ω) (isClosed_h1ZeroHilbertSubmodule Ω) u hu hb
  refine ⟨e g, hg, ?_, ?_⟩
  · apply hasWeakDerivative_of_difference_limits volume p.1 (e g).1 hp0 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.1) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).1 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).1 = l at he
    simpa only [real_inner_comm] using he
  · apply hasWeakDerivative_of_difference_limits volume p.2 (e g).2 hp1 v hs hs0
    intro w l hl
    let φ : H1Hilbert m →L[ℝ] ℝ := (innerSL ℝ w).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap)
    have hφ (n : ℕ) : φ (u n) = inner ℝ (differenceQuotientL2 volume v (s n) p.2) w := by
      change inner ℝ w (e (e.symm (differenceH1Pair v (s n) p))).2 = _
      rw [e.apply_symm_apply]
      exact real_inner_comm _ _
    have he := hlimit φ l (by simpa only [hφ] using hl)
    change inner ℝ w (e g).2 = l at he
    simpa only [real_inner_comm] using he
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.VectorDifference ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]
theorem differenceQuotientL2_vectorProduct (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    differenceQuotientL2 μ v h (vectorProductL2 g hg hM u) =
      vectorProductL2 g hg hM (differenceQuotientL2 μ v h u) +
        vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (vectorProductL2_ae g hg hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (vectorProductL2 g hg hM u),
    vectorProductL2_ae g hg hM u, ht,
    Lp.coeFn_add (vectorProductL2 g hg hM (differenceQuotientL2 μ v h u))
      (vectorProductL2 (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
        hL (translateL2 μ (h • v) u)),
    vectorProductL2_ae g hg hM (differenceQuotientL2 μ v h u),
    vectorProductL2_ae (differenceQuotient v h g) (continuous_differenceQuotient v h hg)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz]
  module
theorem norm_differenceQuotientL2_vectorProduct_le
    (g : X → E) (hg : Continuous g) {M L : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, ‖differenceQuotient v h g x‖ ≤ L) (u : Lp ℝ 2 μ) :
    ‖differenceQuotientL2 μ v h (vectorProductL2 g hg hM u)‖ ≤
      M * ‖differenceQuotientL2 μ v h u‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_vectorProduct μ g hg hM v h hL u]
  have hb := norm_vectorProductL2_le (differenceQuotient v h g)
    (continuous_differenceQuotient v h hg) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans
    (add_le_add (norm_vectorProductL2_le g hg hM _) hb)
variable [IsLocallyFiniteMeasure μ]
omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
theorem integrable_vectorProductL2 (g : X → E) (hg : Continuous g)
    (hs : HasCompactSupport g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    Integrable (vectorProductL2 g hg hM u : X → E) μ := by
  have hu : IntegrableOn (vectorProductL2 g hg hM u : X → E) (tsupport g) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport g)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (vectorProductL2 g hg hM u)).restrict (tsupport g)).integrable (by norm_num)
  have he : (vectorProductL2 g hg hM u : X → E) =ᵐ[μ]
      (tsupport g).indicator (vectorProductL2 g hg hM u : X → E) := by
    filter_upwards [vectorProductL2_ae g hg hM u] with x hx
    by_cases hxs : x ∈ tsupport g
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, smul_zero]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm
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
theorem exists_H1_tangential_derivative_cutoff
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p
  have hpη : pη ∈ H1Zero {x | 0 < ℓ x} :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK inter_subset_right
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.tangential_difference ℓ hpη (Pi.single j 1) htangent (s n))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl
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
theorem local_halfspace_tangential_H1_derivative
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < ℓ x})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
     {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < ℓ x} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hsub : tsupport η ⊆ U)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L)
    (j : Fin (m + 1)) (htangent : ℓ (Pi.single j 1) = 0) :
    ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < ℓ x} ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hU hsub v hv.le
  obtain ⟨J, _, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_H1_tangential_derivative_cutoff ℓ p hp η hη hs
    hηM hηK j htangent hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) v x (hsn n) (fun t _ => hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ => hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ => hDA _)
    have henergy := local_halfspace_tangential_difference_energy ℓ A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j htangent (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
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
theorem local_halfspace_H2_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam Λ D : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hweak : WeakDivergenceEquation ({x | 0 < x k} ∩ U)
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 g) ∧
      (∀ j : Fin (m + 1), j ≠ k → ∃ q : H1Pair m, q ∈ H1Zero {x | 0 < x k} ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume ({x | 0 < x k} ∩ V) (Pi.single j 1) p.2 q.2) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨η, hη, hηrange, hone, hzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall x₀ (r / 2)) (isOpen_ball : IsOpen (ball x₀ r))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  have hηsupp : tsupport η ⊆ ball x₀ r := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x hnot)) hx
  have hs : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) (isBounded_ball.subset hηsupp)
  have hηM : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have hηone : ∀ x ∈ ball x₀ (r / 2), η x = 1 := fun x hx =>
    (hone x (ball_subset_closedBall hx)).eq_of_nhds
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨L, hL⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)
  refine ⟨ball x₀ (r / 2), isOpen_ball, mem_ball_self (by positivity), (ball_subset_ball (by linarith)).trans hrU, ?_, ?_⟩
  · exact local_halfspace_gradient_weak_derivatives_on_plateau k A hA hlam hΛ hD hK0 hAM hDA hell
      p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL isOpen_ball hηone ((ball_subset_ball (by linarith)).trans hrU)
  · intro j hj
    let ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
    obtain ⟨q, hq, hv, hg⟩ := local_halfspace_tangential_H1_derivative ℓ A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      hlam hΛ hD hK0 hAM hDA hell p hp f hU hweak η hη hs (hηsupp.trans hrU) hηM hK hL j
      (by simp [ℓ, Ne.symm hj])
    have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on (ball x₀ (r / 2)) isOpen_ball η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hK hηone p
    refine ⟨q, hq, ?_, ?_⟩
    · apply (hv.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).1
      · exact Eventually.of_forall fun _ _ => rfl
    · apply (hg.on).congr_on volume
      · filter_upwards [he] with x hx
        exact fun hxs => (hx hxs.2).2
      · exact Eventually.of_forall fun _ _ => rfl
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
theorem normal_recovery_formula
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    (k : Fin (m + 1)) (t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ht : ∀ i, MemLp (t i) 2 volume)
    (hpartial : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1)
      (fun x => H x i) (t i))
    (a u K v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : ContDiff ℝ ∞ a) (hane : ∀ x, a x ≠ 0)
    (hu : MemLp u 2 volume) (hK : MemLp K 2 volume) (hv : MemLp v 2 volume)
    (hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K v)
    (hdecomp : ∀ x, H x k = a x * u x + K x)
    {M N : ℝ} (hDa : ∀ x, ‖fderiv ℝ a x (Pi.single k 1)‖ ≤ M)
    (hInv : ∀ x, ‖(a x)⁻¹‖ ≤ N) :
    let g := fun x => (-f x - ∑ i ∈ Finset.univ.erase k, t i x -
      v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
    MemLp g 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) u g := by
  let q : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => -f x - ∑ i ∈ Finset.univ.erase k, t i x
  obtain ⟨hq, hqweak⟩ := hweak.normal_flux_derivative hH hf k t ht (by
    intro i hi φ hφ hs hsub
    exact (hpartial i hi).scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub)
  have hDq : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => H x k) q :=
    hasWeakDirectionalDerivativeOn_of_smooth volume hΩ _ _ (memLp_cell_component hH k) hq _ hqweak
  have hsub := hDq.scalar_sub volume (memLp_cell_component hH k) hK hq hv hDK
  have hau : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1)
      (fun x => a x * u x) (fun x => q x - v x) := by
    apply hsub.congr_on volume
    · filter_upwards with x
      intro _
      rw [hdecomp]
      ring
    · filter_upwards with x
      intro _
      rfl
  let g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) / a x
  have hDac : Continuous (fun x => fderiv ℝ a x (Pi.single k 1)) :=
    ((ha.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnum : MemLp (fun x => q x - v x - fderiv ℝ a x (Pi.single k 1) * u x) 2 volume :=
    (hq.sub hv).sub (memLp_bounded_scalar_mul volume hDac hu hDa)
  have hg : MemLp g 2 volume := by
    have h := memLp_bounded_scalar_mul volume (ha.continuous.inv₀ hane) hnum hInv
    simpa only [g, div_eq_mul_inv, Pi.inv_apply, mul_comm] using h
  refine ⟨hg, ?_⟩
  apply hasWeakDirectionalDerivativeOn_of_smooth volume hΩ u g hu hg
  exact weak_division_identity (Pi.single k 1) a u (fun x => q x - v x) ha hane hu (hq.sub hv)
    (fun φ hφ hs hsub => hau.scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub)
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
theorem H1Zero.normal_diagonal_formula
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1))
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i)) :
    let G := fun x =>
      (-f x -
        ∑ i ∈ Finset.univ.erase k, ∑ j,
          (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
        ∑ j ∈ Finset.univ.erase k,
          (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j) -
        fderiv ℝ (a k k) x (Pi.single k 1) * p.2 x k) / a k k x
    MemLp G 2 volume ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) (fun x => p.2 x k) G := by
  have hU (j) : MemLp (fun x => p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hG (i j) : MemLp (fun x => g i x j) 2 volume := memLp_cell_component (hg i) j
  have hDa (i j l) : Continuous (fun x => fderiv ℝ (a i j) x (Pi.single l 1)) :=
    (((ha i j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 (a i j)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hprod (i j) : MemLp (fun x => a i j x * p.2 x j) 2 volume :=
    memLp_bounded_scalar_mul volume (ha i j).continuous (hU j) (hM i j)
  let t : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun i x =>
    ∑ j, (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
  have ht (i) : MemLp (t i) 2 volume := by
    apply memLp_finsetSum
    intro j _
    exact (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
      (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i))
  have hpartial (i) (hi : i ≠ k) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (fun x => H x i) (t i) := by
    have hh := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume Finset.univ
      (fun j x => a i j x * p.2 x j)
      (fun j x => a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)
      (fun j _ => hprod i j)
      (fun j _ => (memLp_bounded_scalar_mul volume (ha i j).continuous (hG i j) (hM i j)).add
        (memLp_bounded_scalar_mul volume (hDa i j i) (hU j) (hD i j i)))
      (fun j _ => ((hd i hi).scalar_component j).scalar_mul volume (a i j)
        ((ha i j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hU j) (hG i j))
    apply hh.congr_on volume
    · filter_upwards with x
      intro _
      exact (hcoef x i).symm
    · filter_upwards with x
      intro _
      rfl
  let K : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k, a k j x * p.2 x j
  let V : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x => ∑ j ∈ Finset.univ.erase k,
    (a k j x * g j x k + fderiv ℝ (a k j) x (Pi.single k 1) * p.2 x j)
  have hK : MemLp K 2 volume := memLp_finsetSum _ (fun j _ => hprod k j)
  have hV : MemLp V 2 volume := memLp_finsetSum _ (fun j _ =>
    (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
      (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k)))
  have hDK : HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) K V := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_finset_sum volume (Finset.univ.erase k)
    · intro j _
      exact hprod k j
    · intro j _
      exact (memLp_bounded_scalar_mul volume (ha k j).continuous (hG j k) (hM k j)).add
        (memLp_bounded_scalar_mul volume (hDa k j k) (hU j) (hD k j k))
    · intro j hj
      exact (OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j k (g j) (hg j)
        (hd j (Finset.mem_erase.mp hj).1)).scalar_mul volume (a k j)
          ((ha k j).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hU j) (hG j k)
  apply normal_recovery_formula hΩ hweak hH hf k t ht hpartial
    (a k k) (fun x => p.2 x k) K V (ha k k)
    (fun x => ne_of_gt (hlam.trans_le (hpos x))) (hU k) hK hV hDK
  · intro x
    rw [hcoef]
    exact (Finset.sum_erase_add Finset.univ (fun j => a k j x * p.2 x j)
      (Finset.mem_univ k)).symm.trans (add_comm _ _)
  · exact hD k k k
  · intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlam.trans_le (hpos x)))]
    exact inv_anti₀ hlam (hpos x)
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
theorem local_weak_gradient_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : HasCompactSupport θ)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθsub : tsupport θ ⊆ Ω)
    (hθone : ∀ x ∈ U, θ x = 1)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηsub : tsupport η ⊆ U)
    (hηone : ∀ x ∈ V, η x = 1) (j : Fin (m + 1)) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 g := by
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ 1 B := contDiff_ellipticExtension hA (hθ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) lam
  obtain ⟨M, D, hM0, hD0, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 hA (hθ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hθs lam
  have hBe : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B x z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hweakB : WeakDivergenceEquation U
      (fieldMultiplierCLM B hB.continuous.aestronglyMeasurable (Eventually.of_forall hBM) p.2) f := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hweak hUΩ
    · filter_upwards [fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
        (Eventually.of_forall hBM) p.2] with x hx
      intro hxu
      rw [hx, show B x = A x from ellipticExtension_eq lam (hθone x hxu)]
    · exact Eventually.of_forall fun _ _ ↦ rfl
  have hηg := hasCompactSupport_cellGradient hηs
  obtain ⟨K, hK⟩ := (hηg.isCompact_range
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))).isBounded.exists_norm_le
  have hK' : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K := fun x ↦ hK _ (mem_range_self x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  have hηd := hηs.fderiv (𝕜 := ℝ)
  obtain ⟨L, hL⟩ := (hηd.isCompact_range
    ((hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hL' : ∀ x, ‖fderiv ℝ η x‖ ≤ L := fun x ↦ hL _ (mem_range_self x)
  obtain ⟨g, _, hg⟩ := interior_weak_gradient_derivative B hB hlam hM0 hD0 hK0 hBM hBD hBe
    p hp f hU hweakB η hη hηs hηM hK' hL' hηsub j
  exact ⟨g, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative.cutoff_eq_one volume hη.continuous hηM hηone hg⟩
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
theorem interior_H2_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∀ j : Fin (m + 1), ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 g := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hxU
  refine ⟨V, hV, hxV, hVU.trans hUΩ, ?_⟩
  intro j
  exact local_weak_gradient_derivative A hA hlam hU hUΩ hell p hp f hweak
    θ hθ hθs hθrange hθsub hθone η hη hηs
    (fun y ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
    hηsub hηone j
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
theorem exists_H1_derivative_cutoff_of_weighted_difference_bounds
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    {M K L J C : ℝ} (hM : ∀ x, |η x| ≤ M)
    (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hL : ∀ n x, |differenceQuotient (Pi.single j 1) (s n) η x| ≤ L)
    (hJ : ∀ n x, ‖differenceQuotient (Pi.single j 1) (s n) (OAI.Analysis.PDE.Variational.cellGradient η) x‖ ≤ J)
    (hC : ∀ n, ‖cutoffL2 η hη.continuous hM
      (differenceQuotientL2 volume (Pi.single j 1) (s n) p.2)‖ ≤ C) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p).2 q.2 := by
  let pη := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hM hK p
  have hpη : pη ∈ H1Zero univ :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hM hK (subset_univ _)
  have hv0 : Integrable (pη.1 : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :=
    integrable_cutoffL2 volume η hη.continuous hηs hM p.1
  have hv1 : Integrable (pη.2 : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) := by
    have ha := integrable_cutoffL2 volume η hη.continuous hηs hM p.2
    have hb := integrable_vectorProductL2 volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))
      (hasCompactSupport_cellGradient hηs) hK p.1
    exact (ha.add hb).congr (Lp.coeFn_add _ _).symm
  apply exists_H1_derivative_of_difference_bounds pη hv0 hv1 (Pi.single j 1) hs hs0
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference hpη _ _ (subset_refl _) (subset_univ _))
    (fun n ↦ OAI.Analysis.PDE.Weak.H1Zero.difference_bound hpη j (hs0 n))
  intro n
  change ‖differenceQuotientL2 volume (Pi.single j 1) (s n)
    (cutoffL2 η hη.continuous hM p.2 +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hK p.1)‖ ≤
    (C + L * ‖p.2‖) + (K * ‖p.2‖ + J * ‖p.1‖)
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hM
      (Pi.single j 1) (s n) (hL n) p.2).trans (add_le_add (hC n) le_rfl)
  · apply (norm_differenceQuotientL2_vectorProduct_le volume (OAI.Analysis.PDE.Variational.cellGradient η)
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) hK
      (Pi.single j 1) (s n) (hJ n) p.1).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j (hs0 n))
        ((norm_nonneg _).trans (hK 0))) le_rfl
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
theorem interior_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L) (hsub : tsupport η ⊆ Ω)
    (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK p).1 q.1 ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hηK p).2 q.2 := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hΩ hsub v hv.le
  obtain ⟨J, -, hJ⟩ := exists_cellGradient_derivative_bound hη hs
  have hg : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient η) := (contDiff_cellGradient hη).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_H1_derivative_cutoff_of_weighted_difference_bounds p hp η hη hs
    hηM hηK j hs0 hsn (L := L) (J := J) (C := Real.sqrt E)
  · intro n x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) v x (hsn n) (fun t _ ↦ hηL _)
  · intro n x
    simpa only [hv, mul_one] using
      norm_differenceQuotient_le (OAI.Analysis.PDE.Variational.cellGradient η) hg v x (hsn n) (fun t _ ↦ hJ _)
  · intro n
    have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
      intro x
      simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
        (fun t _ ↦ hDA _)
    have henergy := interior_difference_energy A hA.continuous hlam hΛ hD hK hAM hell
      p hp f hweak η hη hηM hηK j (hsn n) hAD hsub (hshift n)
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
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
theorem local_H1_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hV : IsOpen V)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    (θ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθs : HasCompactSupport θ)
    (hθrange : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθsub : tsupport θ ⊆ Ω)
    (hθone : ∀ x ∈ U, θ x = 1)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηsub : tsupport η ⊆ U)
    (hηone : ∀ x ∈ V, η x = 1) (j : Fin (m + 1)) :
    ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ 1 B := contDiff_ellipticExtension hA (hθ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) lam
  obtain ⟨M, D, hM0, hD0, hBM, hBD⟩ :=
    ellipticExtension_bounded_C1 hA (hθ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hθs lam
  have hBe : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B x z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hweakB : WeakDivergenceEquation U
      (fieldMultiplierCLM B hB.continuous.aestronglyMeasurable (Eventually.of_forall hBM) p.2) f := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hweak hUΩ
    · filter_upwards [fieldMultiplierCLM_ae B hB.continuous.aestronglyMeasurable
        (Eventually.of_forall hBM) p.2] with x hx
      intro hxu
      rw [hx, show B x = A x from ellipticExtension_eq lam (hθone x hxu)]
    · exact Eventually.of_forall fun _ _ ↦ rfl
  obtain ⟨K, hK⟩ := ((hasCompactSupport_cellGradient hηs).isCompact_range
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))).isBounded.exists_norm_le
  have hK' : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K := fun x ↦ hK _ (mem_range_self x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' 0)
  obtain ⟨L, hL⟩ := ((hηs.fderiv (𝕜 := ℝ)).isCompact_range
    ((hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hL' : ∀ x, ‖fderiv ℝ η x‖ ≤ L := fun x ↦ hL _ (mem_range_self x)
  obtain ⟨q, hq, hq0, hq1⟩ := interior_H1_derivative B hB hlam hM0 hD0 hK0 hBM hBD hBe
    p hp f hU hweakB η hη hηs hηM hK' hL' hηsub j
  have he := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on V hV η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hK' hηone p
  refine ⟨q, hq, ?_, ?_⟩
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq0.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).1
    · exact Eventually.of_forall fun _ _ ↦ rfl
  · apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hq1.on
    · filter_upwards [he] with x hx
      exact fun hxs ↦ (hx hxs).2
    · exact Eventually.of_forall fun _ _ ↦ rfl
theorem interior_H1_derivatives_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (p.2 x)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∀ j : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.1 q.1 ∧
        HasWeakDirectionalDerivativeOn volume V (Pi.single j 1) p.2 q.2 := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  obtain ⟨η, V, hV, hxV, hVU, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hU hxU
  refine ⟨V, hV, hxV, hVU.trans hUΩ, ?_⟩
  intro j
  exact local_H1_derivative A hA hlam hU hUΩ hV hell p hp f hweak
    θ hθ hθs hθrange hθsub hθone η hη hηs
    (fun y ↦ by rw [abs_of_nonneg (hηrange y).1]; exact (hηrange y).2)
    hηsub hηone j
end OAI.Analysis.PDE.Weak
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m12 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |OAI.Analysis.PDE.Variational.valueCutoffSlope s| ≤ C
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m12
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
