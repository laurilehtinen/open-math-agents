import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree proves the open Extended Riemann Hypothesis leaf (`H1`)
of the landed Artin primitive root reduction by partitioning the 1,005-module (~7.06 MB)
pure-Mathlib ERH proof into 14 reductions and 15 leaf proofs (29 files, each <= 490 KB).
All `scl`, `pulse_bound`, and `generic_point` calls were replaced with direct pure Mathlib
proofs, and all disallowed `set_option`, `attribute`, `notation`, and `@[...]` directives
were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.Analysis.AffineBernstein.SphereIsometry ===
section
namespace OAI
noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace AffineBernstein
open intervalIntegral
open scoped Pointwise
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
public def linearIsometrySphereHomeomorph (f : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:F) 1 :=
  f.toHomeomorph.sets (by ext x; simp)
@[simp] lemma linearIsometrySphereHomeomorph_coe (f : E ≃ₗᵢ[ℝ] F)
    (e : Metric.sphere (0:E) 1) :
    ((linearIsometrySphereHomeomorph f e : Metric.sphere (0:F) 1) : F) = f e := rfl
lemma linearIsometrySphere_cone_preimage (f : E ≃ₗᵢ[ℝ] F)
    (s : Set (Metric.sphere (0:F) 1)) :
    f ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) =
      Ioo (0:ℝ) 1 • (Subtype.val '' ((linearIsometrySphereHomeomorph f) ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    let d : Metric.sphere (0:E) 1 := ⟨f.symm e,by
      simp⟩
    refine ⟨t,ht,d,⟨d,?_,rfl⟩,?_⟩
    · change linearIsometrySphereHomeomorph f d ∈ s
      have hd : linearIsometrySphereHomeomorph f d = e := by ext; simp [d]
      rwa [hd]
    · apply f.injective
      simpa [d] using h
  · rintro ⟨t,ht,y,⟨e,he,rfl⟩,h⟩
    refine ⟨t,ht,f e,⟨linearIsometrySphereHomeomorph f e,he,rfl⟩,?_⟩
    rw [← h,map_smul]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
theorem linearIsometrySphere_measurePreserving (f : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (linearIsometrySphereHomeomorph f)
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(linearIsometrySphereHomeomorph f).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereHomeomorph f).measurable hs,
    Measure.toSphere_apply' _ ((linearIsometrySphereHomeomorph f).measurable hs),
    Measure.toSphere_apply' _ hs,← linearIsometrySphere_cone_preimage]
  have hp (t : Set F) : volume (f ⁻¹' t) = volume t := by
    calc
      volume (f ⁻¹' t) = (Measure.map f volume) t :=
        (f.toHomeomorph.measurableEmbedding.map_apply volume t).symm
      _ = volume t := congrArg (fun μ : Measure F => μ t) f.measurePreserving.map_eq
  rw [hp,f.toLinearEquiv.finrank_eq]
end AffineBernstein
end
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.AffinePatch ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.ConvexPatch ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Set Filter
open scoped Topology
private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.GaussianAbsolute ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory ProbabilityTheory Real Set
section
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.GaussianTies ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.Increment ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Finset
section Increments
variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)
public def DiminishingIncrements : Prop :=
  ∀ ⦃I A : Finset α⦄ ⦃z : α⦄, I.Nonempty → I ⊆ A → z ∉ A →
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I
public def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
variable {δ}
theorem diminishingIncrements_union (h : DiminishingIncrements δ)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A)
    (S : Finset α) (hdis : Disjoint S A) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    obtain ⟨hzA, hSA⟩ := Finset.disjoint_insert_left.mp hdis
    have step := h (I := I ∪ S) (A := A ∪ S) (z := z) (hne.mono (Finset.subset_union_left (s₂ := S)))
      (Finset.union_subset_union hIA (Finset.Subset.refl S))
      (by simpa only [Finset.mem_union, not_or] using And.intro hzA hz)
    rw [Finset.union_insert, Finset.union_insert]
    linarith [ih hSA]
theorem intersectingSubmodular_iff_diminishingIncrements :
    IntersectingSubmodular δ ↔ DiminishingIncrements δ := by
  constructor
  · intro h I A z hI hIA hz
    have hinter : A ∩ insert z I = I := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      grind
    have hunion : A ∪ insert z I = insert z A := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hIA]
    have h' := h (A := A) (B := insert z I) (by simpa only [hinter] using hI)
    rw [hinter, hunion] at h'
    linarith
  · intro h A B hAB
    have h' := diminishingIncrements_union h hAB Finset.inter_subset_left
      (B \ A) Finset.sdiff_disjoint
    have heq : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [heq, Finset.union_sdiff_self_eq_union] at h'
    linarith
end Increments
section IntegerWeights
variable {ι : Type*} [Fintype ι]
theorem firstWeight_eq_sq (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = (g - h) ^ 2 := by
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs]
  ring
theorem firstWeight_eq_zero_iff (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = 0 ↔ g = h := by
  rw [firstWeight_eq_sq g h v₁ v hs]
  simp [sub_eq_zero]
theorem secondWeight_eq_sum_sq (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = ∑ j, (v j - v₁) ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (2 : ℤ) _ v₁]
  rw [← Finset.mul_sum, hs]
  simp
  ring
theorem secondWeight_eq_zero_iff (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = 0 ↔ ∀ j, v j = v₁ := by
  rw [secondWeight_eq_sum_sq v₁ v hs, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]
end IntegerWeights
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.IntervalMoments ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PatchIncrement ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open scoped Classical
theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact intersectingSubmodular_iff_diminishingIncrements.mp hsub hI hIA hz
theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PlacementConvexity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open scoped Pointwise
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
public def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith
omit [Module ℝ E] in
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.RieszSplit ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity
private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.SegmentAdditivity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
private def translates (S : Finset E) (v : E) : ℕ → Finset E
  | 0 => S
  | n + 1 => S ∪ (translates S v n + {v})
private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left
private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)
private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith
variable [NormedSpace ℝ E]
theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.SphereProjections ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory Metric Set
open scoped InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure (sphere (0 : E) 1))
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : (sphere (0 : E) 1) | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : (sphere (0 : E) 1) ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : (sphere (0 : E) 1) | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : (sphere (0 : E) 1) ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : (sphere (0 : E) 1)) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  have hcf (μ : Measure (sphere (0 : E) 1)) :
      charFun (μ.map Subtype.val) z = charFun (μ.map (p z)) 1 := by
    rw [charFun_apply, charFun_apply, integral_map measurable_subtype_coe.aemeasurable
      (by fun_prop), integral_map (hp z).aemeasurable (by fun_prop)]
    simp [p]
  rw [hcf ξ, hcf η, hproj z]
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.HemisphereMoments ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory Set
open scoped RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.SpineConditioning ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}
theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := intersectingSubmodular_iff_diminishingIncrements.mp hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith
theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip
theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PatchContinuity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Filter Set
open scoped Classical Topology
section
variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}
private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h
theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx
theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TangentPrice ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Filter Set
open scoped Topology
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PatchPrice ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter Set
open scoped Classical Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)
public def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))
theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.EuclideanPrice ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open scoped Classical
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2
namespace DiagonalPriceLawsOn
variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
include H
theorem mono_patch {C' : Set E} (h : C' ⊆ C) : DiagonalPriceLawsOn C' δ where
  monotone := H.monotone
  submodular := H.submodular
  jointlyConvex P hP hPC := H.jointlyConvex P hP fun p hp ↦ ⟨h (hPC p hp).1, h (hPC p hp).2⟩
  wire a ha b hb := H.wire a (h ha) b (h hb)
  triangle_le a ha b hb c hc := H.triangle_le a (h ha) b (h hb) c (h hc)
theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha
theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb
theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))
end DiagonalPriceLawsOn
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PatchHull ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}
theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]
theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PatchPullback ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
section
open scoped Classical
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TangentProperties ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
section
open Filter
open scoped Topology Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}
theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC
theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub
theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq
theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TriangleAdditivity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto
theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TriangleDensity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff
section
public noncomputable def gaussianAbsProfile (a : ℝ) : ℝ :=
  ∫ x, |x + a| ∂gaussianReal 0 1
private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H
private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _
theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h
theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop
theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)
theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)
open scoped RealInnerProductSpace
theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TriangleMeasure ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private theorem integrable_sphere {ρ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure ρ]
    {f : (Metric.sphere (0 : E) 1) → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private theorem hemisphere_hinge_limit (ρ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : (Metric.sphere (0 : E) 1), max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : (Metric.sphere (0 : E) 1) => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]
private theorem abs_projection_hemisphere_eq {μ ν : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : (Metric.sphere (0 : E) 1), max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : (Metric.sphere (0 : E) 1)) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure (Metric.sphere (0 : E) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : (Metric.sphere (0 : E) 1) | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : (Metric.sphere (0 : E) 1)) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : (Metric.sphere (0 : E) 1) → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : (Metric.sphere (0 : E) 1) => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)
theorem eq_of_triangle_integrals (μ ν : Measure (Metric.sphere (0 : E) 1))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : (Metric.sphere (0 : E) 1), max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.Width ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)
theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _
theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm
theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0
public def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}
theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const
public def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E
theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x
omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)
theorem hasDerivWithinAt_meanWidth_insert {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    HasDerivWithinAt
      (fun h : ℝ ↦ meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _))
      (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  apply ((tendsto_meanWidth_insert_smul_sub h0 v).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : (0 : ℝ) < h := hh
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmove := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hp.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hp.ne'] at hmove
  simp only [Function.comp_apply, slope_def_field, zero_smul, Finset.insert_eq_of_mem h0,
    sub_zero, hmove, meanWidth_smul S hS (inv_nonneg.mpr hp.le)]
  ring
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)
public def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)
public def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}
theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u
theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]
theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [BorelSpace E] in
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]
theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.PriceContinuity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
section
open scoped RealInnerProductSpace Classical Pointwise
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))
private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TriangleSpan ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Set MeasureTheory
open scoped CompactlySupported
section
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf
section
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem dense_span_triangleSupports :
    Dense (Submodule.span ℝ (triangleSupports E) : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  have htri := h _ ⟨0, v, w, rfl⟩
  simpa only [sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty _ _), Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, inner_zero_right, max_assoc] using htri
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.TriangleWidth ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]
private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.MinkowskiDensity ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private def InvariantUnder (D : (S : Finset E) → S.Nonempty → ℝ)
    (P : Finset E) (hP : P.Nonempty) : Prop :=
  ∀ (S : Finset E) (hS : S.Nonempty), D (S + P) (hS.add hP) = D S hS
omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_zero (D : (S : Finset E) → S.Nonempty → ℝ) :
    InvariantUnder D {0} (Finset.singleton_nonempty _) := by
  intro S hS
  simp [show ({0} : Finset E) = 0 from rfl]
omit [InnerProductSpace ℝ E] in
private theorem invariantUnder_add {D : (S : Finset E) → S.Nonempty → ℝ}
    {P Q : Finset E} {hP : P.Nonempty} {hQ : Q.Nonempty}
    (hp : InvariantUnder D P hP) (hq : InvariantUnder D Q hQ) :
    InvariantUnder D (P + Q) (hP.add hQ) := by
  intro S hS
  simpa only [add_assoc] using (hq (S + P) (hS.add hP)).trans (hp S hS)
private theorem span_difference_of_triangles (D : (S : Finset E) → S.Nonempty → ℝ)
    (htri : ∀ a b c : E, InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _))
    {f : C(sphere (0 : E) 1, ℝ)} (hf : f ∈ Submodule.span ℝ (triangleSupports E)) :
    ∃ (P M : Finset E) (hP : P.Nonempty) (hM : M.Nonempty),
      InvariantUnder D P hP ∧ InvariantUnder D M hM ∧
        f = sphereSupport P hP - sphereSupport M hM := by
  induction hf using Submodule.closure_induction with
  | zero =>
    refine ⟨{0}, {0}, _, _, invariantUnder_zero D, invariantUnder_zero D, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := hx
    obtain ⟨Q, N, hQ, hN, q, n, rfl⟩ := hy
    refine ⟨P + Q, M + N, hP.add hQ, hM.add hN, invariantUnder_add p q, invariantUnder_add m n, ?_⟩
    rw [sphereSupport_add P Q hP hQ, sphereSupport_add M N hM hN]
    abel
  | smul_mem r g hg =>
    obtain ⟨a, b, c, rfl⟩ := hg
    let T : Finset E := {a, b, c}
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have scaled (s : ℝ) (hs : 0 ≤ s) :
        s • sphereSupport T hT =
          sphereSupport {s • a, s • b, s • c} (Finset.insert_nonempty _ _) := by
      ext u
      have h := support_smul T hT (u : E) hs
      change s * support T hT (u : E) = support {s • a, s • b, s • c} (Finset.insert_nonempty _ _) (u : E)
      simpa [T, Finset.image_insert] using h.symm
    by_cases hr : 0 ≤ r
    · refine ⟨{r • a, r • b, r • c}, {0}, _, _, htri _ _ _, invariantUnder_zero D, ?_⟩
      rw [sphereSupport_zero, sub_zero]
      exact scaled r hr
    · refine ⟨{0}, {-r • a, -r • b, -r • c}, _, _, invariantUnder_zero D, htri _ _ _, ?_⟩
      rw [sphereSupport_zero, zero_sub, ← scaled (-r) (by linarith)]
      simp [T]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (hadd : ∀ (S : Finset E), S.Nonempty → ∀ a b c : E,
      δ (S + {a, b, c}) = δ S + δ {a, b, c})
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
        |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (a b c : E) : InvariantUnder D {a, b, c} (Finset.insert_nonempty _ _) := by
    intro Q hQ
    simp only [D, hadd Q hQ, htriangle, meanWidth_add Q _ hQ (Finset.insert_nonempty _ _),
      meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hp := htriangle (0 : E) 0 0
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hp hw
    simp [D, hp, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    obtain ⟨P, M, hP, hM, p, m, rfl⟩ := span_difference_of_triangles D tri hg
    have hclose (u : E) (hu : u ∈ sphere (0 : E) 1) :
        |support (S + M) (hS.add hM) u - support P hP u| ≤ ε := by
      let v : sphere (0 : E) 1 := ⟨u, hu⟩
      rw [dist_eq_norm] at hd
      have h := ((sphereSupport S hS - (sphereSupport P hP - sphereSupport M hM)).norm_coe_le_norm v).trans hd.le
      change |support S hS u - (support P hP u - support M hM u)| ≤ ε at h
      rw [support_add S M hS hM]
      convert h using 2
      ring
    have hp : D P hP = 0 := by
      have h := (p {0} (Finset.singleton_nonempty _)).trans h0
      simpa only [show ({0} : Finset E) = 0 from rfl, zero_add] using h
    have hm := m S hS
    have hpclose := hC ε hε (S + M) P (hS.add hM) hP hclose
    have hwclose := abs_meanWidth_sub_le (S + M) P (hS.add hM) hP hclose
    calc
      |D S hS| = |(δ (S + M) - δ P) -
          (meanWidth (S + M) (hS.add hM) - meanWidth P hP)| := by
        rw [← hm]
        unfold D at hp ⊢
        congr 1
        linarith
      _ ≤ _ := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add hpclose hwclose)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using (tendsto_const_nhds (x := C + A)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  have htriangle (a b c : E) : δ {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    apply le_antisymm (hupper a b c)
    have hab : ({0, b - a} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbc : ({0, c - b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    have hbody : δ (({a, b, c} : Finset E) + {-a, -b, -c}) =
        dist a b + dist b c + dist c a := by
      rw [triangle_add_neg_eq_segments, hseg _ (hab.add hbc), hseg _ hab, hpair]
      simp [dist_eq_norm']
    have hbound := hsum {a, b, c} {-a, -b, -c} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
    rw [hbody] at hbound
    have hneg := hupper (-a) (-b) (-c)
    simp only [dist_neg_neg] at hneg
    linarith
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ htriangle
    (price_add_triangle δ hsum hseg htriangle)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS
theorem homogeneousFlatLaw
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S)
    (htriangle : ∀ a b c : E, δ {a, b, c} = (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) :
    δ S = meanWidth S hS := by
  apply homogeneousFlatLaw_of_triangle_le δ hjoint hmono hsubmod hscale _ _ S hS
  · intro a b
    simpa [dist_comm b a] using htriangle a b b
  · exact fun a b c ↦ (htriangle a b c).le
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.WidthPartition ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)
theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]
theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.LocalPatch ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))
variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)
include hmono hsub hhull
omit [BorelSpace E] in
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.FlatPatch ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.CenteredFlatLaw ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
noncomputable section
open Filter Set
open scoped Topology Classical
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {δ : Finset E → ℝ}
theorem DiagonalPriceLawsOn.hasTangentMeanWidth (H : DiagonalPriceLawsOn C δ) {y : E}
    (hy : y ∈ interior C) : HasTangentMeanWidth δ y := by
  obtain ⟨D, hD⟩ := exists_tangentPriceAt H.jointlyConvex hy (H.singleton (interior_subset hy))
    H.nonneg
  have hpair (a b : E) : D {a,b} = dist a b := by
    have hAB : ({a,b} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply tendsto_nhds_unique (hD _ hAB)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    simp only [Finset.image_insert, Finset.image_singleton, H.wire _ (hmem a (by simp)) _ (hmem b (by simp)),
      dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  have htriangle (a b c : E) : D {a,b,c} ≤ (dist a b + dist b c + dist c a) / 2 := by
    have hABC : ({a,b,c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    apply le_of_tendsto (hD _ hABC)
    filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy {a,b,c}]
      with h (hh : 0 < h) hsub
    have hmem (x : E) (hx : x ∈ ({a,b,c} : Finset E)) := hsub (Finset.mem_image_of_mem _ hx)
    have htri := H.triangle_le _ (hmem a (by simp)) _ (hmem b (by simp)) _ (hmem c (by simp))
    simp only [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hh] at htri
    simp only [Finset.image_insert, Finset.image_singleton, div_le_iff₀ hh]
    linarith only [htri]
  intro S hS
  have hflat := homogeneousFlatLaw_of_triangle_le D (hD.jointlyConvex hy H.jointlyConvex)
    (fun _ _ hne hst ↦ hD.monotone hy (fun _ _ _ h _ ↦ H.monotone h) hne hst)
    (hD.intersectingSubmodular hy (fun _ _ _ _ hab ↦ H.submodular hab)) hD.homogeneous hpair htriangle S hS
  rw [← hflat]
  exact hD S hS
theorem centeredFlatDiagonalLaw (H : DiagonalPriceLawsOn C δ) (hC : Convex ℝ C)
    (h0int : (0 : E) ∈ interior C) (S : Finset E) (hS0 : 0 ∈ S) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S ⟨0,hS0⟩ := by
  have hS : S.Nonempty := ⟨0, hS0⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 1) (x : E) (hx : x ∈ S) : t • x ∈ C := by
    simpa using hC (interior_subset h0int) (hSC hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply flatDiagonalLaw_of_tangentMeanWidth δ H.monotone H.submodular hS0
    (H.singleton (interior_subset h0int))
  · intro t ht T hT
    refine H.jointlyConvex.price_union_of_subset_convexHull hC (fun _ _ _ h _ ↦ H.monotone h)
      _ T (hS.image _) ?_ hT
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hl t (Ioo_subset_Icc_self ht) x hx
  · simpa using H.jointlyConvex.convexOn_dilation S hS 0 (convex_Icc (0 : ℝ) 1)
      (fun t ht x hx ↦ by simpa using hl t ht x hx)
  · exact continuousOn_price_image δ (fun _ _ _ h ↦ H.monotone h) H.submodular
      (fun _ hx _ hy ↦ H.pair hx hy) S hS (fun x t ↦ t • x)
      (fun x hx t ht ↦ hl t ht x hx) (by fun_prop)
  · intro t ht v hv
    apply H.hasTangentMeanWidth
    simpa using hC.combo_interior_self_mem_interior h0int (hSC hv)
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.LinearAlgebra.SpectralBooks.WidthSphere ===
section
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks
open MeasureTheory Metric AffineBernstein
open scoped ENNReal InnerProductSpace
section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def segmentMoment (e : (sphere (0 : E) 1)) := ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), (e : E)⟫_ℝ ∂(Measure.toSphere (volume : Measure E))
theorem segmentMoment_pos (e : (sphere (0 : E) 1)) : 0 < segmentMoment e := by
  have he : ‖(e : E)‖ = 1 := by simp
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := e)
  · exact continuous_const.max (continuous_subtype_val.inner continuous_const)
  · exact HasCompactSupport.of_compactSpace _
  · exact fun _ ↦ le_max_left _ _
  · simp [he]
theorem segmentMoment_eq (u v : (sphere (0 : E) 1)) : segmentMoment u = segmentMoment v := by
  let g := Submodule.reflection (ℝ ∙ ((u : E) - v))ᗮ
  have huv : g u = v := Submodule.reflection_sub (by simp)
  have h := (linearIsometrySphere_measurePreserving g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : (sphere (0 : E) 1) ↦ max 0 ⟪(n : E), (v : E)⟫_ℝ)
  unfold segmentMoment
  convert h using 1
  apply integral_congr_ae
  filter_upwards with n
  simp [← huv, g.inner_map_map]
public def widthSphereMeasure (e : (sphere (0 : E) 1)) : Measure (sphere (0 : E) 1) := ENNReal.ofReal (segmentMoment e)⁻¹ • (Measure.toSphere (volume : Measure E))
theorem widthSphereMeasure_eq (e v : (sphere (0 : E) 1)) : widthSphereMeasure e = widthSphereMeasure v := by
  simp only [widthSphereMeasure, segmentMoment_eq e v]
public instance (e : (sphere (0 : E) 1)) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite (Measure.toSphere (volume : Measure E)) ENNReal.ofReal_ne_top
public instance (e : (sphere (0 : E) 1)) : Measure.IsOpenPosMeasure (widthSphereMeasure e) :=
  Measure.isOpenPosMeasure_smul (Measure.toSphere (volume : Measure E)) (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (segmentMoment_pos e)))
theorem widthSphereMeasure_rotation (e : (sphere (0 : E) 1)) (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (linearIsometrySphereHomeomorph g) (widthSphereMeasure e) (widthSphereMeasure e) :=
  (linearIsometrySphere_measurePreserving g).smul_measure _
theorem widthSphereMeasure_segment (e v : (sphere (0 : E) 1)) :
    ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), (v : E)⟫_ℝ ∂widthSphereMeasure e = 1 := by
  rw [widthSphereMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (segmentMoment_pos e).le)]
  change (segmentMoment e)⁻¹ * segmentMoment v = 1
  rw [segmentMoment_eq v e, inv_mul_cancel₀ (segmentMoment_pos e).ne']
theorem widthSphereMeasure_segment_from_zero (e : (sphere (0 : E) 1)) (v : E) :
    ∫ n : (sphere (0 : E) 1), max 0 ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let w : (sphere (0 : E) 1) := ⟨NormedSpace.normalize v, by simp [NormedSpace.norm_normalize hv]⟩
  have hw : ‖v‖ • (w : E) = v := NormedSpace.norm_smul_normalize v
  calc
    _ = ∫ n : (sphere (0 : E) 1), ‖v‖ * max 0 ⟪(n : E), (w : E)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      conv_lhs => rw [← hw, real_inner_smul_right]
      rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
    _ = _ := by rw [integral_const_mul, widthSphereMeasure_segment, mul_one]
theorem widthSphereMeasure_inner (e : (sphere (0 : E) 1)) (v : E) :
    ∫ n : (sphere (0 : E) 1), ⟪(n : E), v⟫_ℝ ∂widthSphereMeasure e = 0 := by
  let g : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (widthSphereMeasure_rotation e g).integral_comp
    (linearIsometrySphereHomeomorph g).measurableEmbedding (fun n : (sphere (0 : E) 1) ↦ ⟪(n : E), v⟫_ℝ)
  simp [g, integral_neg] at h
  linarith
theorem widthSphereMeasure_segment_length (e : (sphere (0 : E) 1)) (x y : E) :
    ∫ n : (sphere (0 : E) 1), max ⟪(n : E), x⟫_ℝ ⟪(n : E), y⟫_ℝ ∂widthSphereMeasure e = dist x y := by
  have hsub : Continuous (fun n : (sphere (0 : E) 1) ↦ max 0 ⟪(n : E), (y - x)⟫_ℝ) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hx : Continuous (fun n : (sphere (0 : E) 1) ↦ ⟪(n : E), x⟫_ℝ) := continuous_subtype_val.inner continuous_const
  calc
    _ = ∫ n : (sphere (0 : E) 1), ⟪(n : E), x⟫_ℝ + max 0 ⟪(n : E), (y - x)⟫_ℝ ∂widthSphereMeasure e := by
      apply integral_congr_ae
      filter_upwards with n
      rw [inner_sub_right, add_max, add_zero, add_sub_cancel]
    _ = _ := by
      rw [integral_add (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hsub.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        widthSphereMeasure_inner, widthSphereMeasure_segment_from_zero, zero_add, dist_eq_norm, norm_sub_rev]
end
end
end SpectralBooks
end LinearAlgebra
end OAI
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Interpolate ===
section
open Finset Polynomial
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
theorem exists_decoder {F I A D : Type*} [Field F] [Finite I] [Finite A]
    [Fintype D] [DecidableEq (I → A)] {f : A → F} (hf : Function.Injective f)
    {s : D → F} (hs : Function.Injective s) (hs0 : ∀ d, s d ≠ 0)
    (hcard : Nat.card I * Nat.card A < Fintype.card D) :
    ∃ K : D → (I → F) → (I → A) → F, ∀ (a : I → A) (z : I → F) (b : I → A),
      (∑ d, K d (fun i => z i + s d * f (a i)) b) = if a = b then 1 else 0 := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype A
  let L := Lagrange.basis univ f
  let t (d : D) := (s d)⁻¹
  let weight (d : D) := (Lagrange.basis univ t d).eval 0
  refine ⟨fun d y b => (∏ i, (L (b i)).eval (t d * y i)) * weight d, ?_⟩
  intro a z b
  let p := ∏ i, (L (b i)).comp (X * C (z i) + C (f (a i)))
  have hp : p.natDegree ≤ Fintype.card I * Fintype.card A := by
    dsimp [p]
    refine (natDegree_prod_le _ _).trans ?_
    convert Finset.sum_le_sum (g := fun _ => Fintype.card A) ?_ using 1
    · simp
    intro i _
    refine natDegree_comp_le.trans ?_
    conv_rhs => rw [← mul_one (Fintype.card A)]
    apply Nat.mul_le_mul
    · unfold L
      rw [Lagrange.natDegree_basis hf.injOn (mem_univ _)]
      exact Nat.sub_le _ _
    · compute_degree!
  have hd : p.degree < (#(univ : Finset D) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast hp.trans_lt (by simpa [Nat.card_eq_fintype_card] using hcard)
  calc
    _ = ∑ d, p.eval (t d) * weight d := by
      simp only [p, eval_prod, eval_comp, eval_add, eval_mul, eval_X, eval_C, mul_add, t,
        inv_mul_cancel_left₀ (hs0 _)]
    _ = p.eval 0 := by
      have ht : Function.Injective t := inv_injective.comp hs
      conv_rhs => rw [Lagrange.eq_interpolate ht.injOn hd]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp [weight]
    _ = _ := by
      have h (x y : A) : (L y).eval (f x) = if x = y then 1 else 0 := by
        split_ifs with h
        · subst y
          exact Lagrange.eval_basis_self hf.injOn (mem_univ _)
        · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
      simp [p, eval_prod, eval_comp, h, prod_ite_zero, ← funext_iff]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter Set
open scoped Topology
public structure Bend where
  I : Type
  [fin : Fintype I]
  center : I → ℝ
  slope : I → ℝ
  intercept : I → ℝ
  main : I
public noncomputable instance _inst_bend_fin (b : Bend) : Fintype b.I := b.fin
namespace Bend
variable (b : Bend)
public instance : Nonempty b.I := ⟨b.main⟩
public def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)
public structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  center_mem (i) : b.center i ∈ Icc d u
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    |Real.log s - Real.log (b.center i)| ≤ ρ
private lemma tangent_close {κ δ x y s v e e' : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hnear : dist s x < δ / 2)
    (he : e' - e < κ * δ ^ 2 / 2)
    (h : κ * (2 * x) * s + (κ * (v - x ^ 2) + e) ≤
      κ * (2 * y) * s + (κ * (v - y ^ 2) + e')) :
    dist s y < δ := by
  rw [Real.dist_eq] at hnear ⊢
  have h₁ : (s - x) ^ 2 < (δ / 2) ^ 2 := sq_lt_sq.mpr (lt_of_lt_of_le hnear (le_abs_self _))
  rw [← abs_of_pos hδ, ← sq_lt_sq]
  apply lt_of_mul_lt_mul_left _ hκ.le
  linarith [mul_lt_mul_of_pos_left h₁ hκ, mul_nonneg hκ.le (sq_nonneg δ)]
lemma exists_valid {d u ρ η : ℝ}
    (hd : 0 < d) (hu : d ≤ u) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ b : Bend, ∀ᶠ θ in 𝓝 0, b.Valid d u ρ η θ := by
  have hc : IsCompact (Icc d u) := isCompact_Icc
  have hcl : ContinuousOn Real.log (Icc d u) :=
    continuousOn_id.log fun _ hx => (hd.trans_le hx.1).ne'
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hcl) _ hρ
  obtain ⟨t, ht, htfin, ht'⟩ := hc.finite_cover_balls (half_pos hδ)
  let T := insert d t
  have htT : T ⊆ Icc d u := insert_subset_iff.mpr ⟨left_mem_Icc.mpr hu, ht⟩
  let := (htfin.insert d).fintype
  let v := u ^ 2 + 1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (div_pos hη hv)
  have hκη := (lt_div_iff₀ hv).mp hκ'
  let b : Bend := {
    I := T
    center := fun i => i.val
    slope := fun i => κ * (2 * i.val)
    intercept := fun i => κ * (v - i.val ^ 2)
    main := ⟨d, mem_insert _ _⟩ }
  have hc' (i : b.I) : b.center i ∈ Icc d u := htT i.property
  have hp (i : b.I) : 0 < b.center i := hd.trans_le (hc' i).1
  have hs (i : b.I) : b.slope i ∈ Ioo 0 η := by
    change κ * (2 * b.center i) ∈ _
    refine ⟨mul_pos hκ (by have := hp i; positivity),
      (mul_le_mul_of_nonneg_left ?_ hκ.le).trans_lt hκη⟩
    dsimp only [v]
    linarith [(hc' i).2, sq_nonneg (u - 1)]
  have cont (i : b.I) :
      ContinuousAt (fun θ : b.I → ℝ => b.intercept i + θ i) 0 :=
    continuousAt_const.add (continuous_apply i).continuousAt
  have ei : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, b.intercept i + θ i ∈ Ioo 0 η := by
    rw [eventually_all]
    intro i
    apply (cont i).eventually
    apply isOpen_Ioo.mem_nhds
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) ∈ _
    refine ⟨mul_pos hκ (sub_pos.mpr <|
      (pow_le_pow_left₀ (hp i).le (hc' i).2 2).trans_lt (lt_add_one _)),
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hκ.le).trans_lt hκη⟩
  have et : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, i ≠ b.main →
      b.intercept i + θ i < b.intercept b.main + θ b.main := by
    simp only [eventually_all]
    intro i hi
    apply (cont i).eventually_lt (cont b.main)
    have hci : d < b.center i := (hc' i).1.lt_of_ne (fun he => hi (Subtype.ext he.symm))
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) < κ * (v - d ^ 2)
    gcongr
  have eδ : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i j, θ i - θ j < κ * δ ^ 2 / 2 := by
    simp only [eventually_all]
    intro i j
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simp only [Pi.zero_apply, sub_self]
    positivity
  refine ⟨b, ?_⟩
  filter_upwards [ei, et, eδ] with θ he ht₀ heδ
  refine ⟨hc', hs, he, ht₀, ?_⟩
  intro i s hsi hm
  obtain ⟨x, hx, hnear⟩ := mem_iUnion₂.mp (ht' hsi)
  let j : b.I := ⟨x, mem_insert_of_mem _ hx⟩
  rw [← Real.dist_eq]
  exact (hlog s hsi _ (hc' i)
    (tangent_close hκ hδ hnear (heδ i j) (hm j))).le
public def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s
lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)
lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩
variable {b} {θ φ : b.I → ℝ}
lemma value_loss {s : ℝ} {i : b.I} (hi : b.value θ s = b.piece θ i s) :
    b.value θ s - b.value φ s ≤ θ i - φ i := by
  rw [hi]
  calc
    _ ≤ _ := sub_le_sub_left (b.piece_le_value φ i s) _
    _ = _ := by unfold piece; ring
lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ioo 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h.slope_mem i).1.le hs) (h.intercept_mem i).1,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩
end Bend
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter MeasureTheory Set
open scoped NNReal Topology
variable {ι : Type}
public structure Lowering (Ω : Set (ι → ℝ)) (B : (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ → ℝ) : Prop where
  mono : MonotoneOn B Ω
  convex (x) (hx : x ∈ Ω) : ConvexOn ℝ (Ici 0) (C x)
  agrees {x y} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 ≤ t)
    (hxy : ∀ i, y i = x i - t) : C x t = B y
variable {Ω : Set (ι → ℝ)} {B : (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ → ℝ}
section
variable [Fintype ι]
private lemma entry_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
private lemma lipschitz (h : Lowering Ω B C) {r : ℝ} (hr : 0 < r)
    (hΩ : {x | ‖x‖ ≤ 4 * r} ⊆ Ω) :
    ∃ K, LipschitzOnWith K B (Metric.ball 0 r) := by
  let hi : ι → ℝ := fun _ => 4 * r
  let lo : ι → ℝ := fun _ => -(4 * r)
  have hn : 0 ≤ 4 * r := by positivity
  have hhi : hi ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [hi, Real.norm_eq_abs, abs_of_nonneg hn, le_refl]))
  have hlo : lo ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [lo, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn, le_refl]))
  have hdiff : 0 ≤ B hi - B lo :=
    sub_nonneg.mpr (h.mono hlo hhi fun _ => neg_le_self hn)
  let K : ℝ≥0 := ⟨(B hi - B lo) / r, div_nonneg hdiff hr.le⟩
  have key (x y : ι → ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      B x - B y ≤ K * dist x y := by
    by_cases e : x = y
    · simp [e]
    let t := dist x y
    have ht : 0 < t := dist_pos.mpr e
    have ht' : t ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    have hx' : x ∈ Ω := hΩ (show ‖x‖ ≤ _ by linarith)
    have hy' : y ∈ Ω := hΩ (show ‖y‖ ≤ _ by linarith)
    let z := fun i => x i + r
    let w := fun i => x i - t
    have hz : z ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [z]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hw : w ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [w]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hrt : 0 ≤ r + t := (add_pos hr ht).le
    have hs := (h.convex _ hz).slope_mono_adjacent
      self_mem_Ici (mem_Ici.mpr hrt) hr (lt_add_of_pos_right _ ht)
    rw [h.agrees hz hz le_rfl (by simp), h.agrees hz hx' hr.le (by simp [z]),
      h.agrees hz hw hrt (by intro; dsimp [w, z]; ring),
      sub_zero, add_sub_cancel_left] at hs
    have hwy := h.mono hw hy' fun i => by
      apply sub_le_iff_le_add'.mpr
      rw [← sub_le_iff_le_add]
      simpa only [Pi.sub_apply, t, dist_eq_norm] using le_of_abs_le (entry_le_norm (x - y) i)
    apply (sub_le_sub_left hwy _).trans
    apply (div_le_iff₀ ht).mp
    rw [← neg_sub, neg_div]
    apply (neg_le_neg hs).trans
    rw [← neg_div, neg_sub]
    refine div_le_div_of_nonneg_right (sub_le_sub (h.mono hz hhi ?_) (h.mono hlo hx' ?_)) hr.le
    · intro i; unfold z hi
      linarith [le_of_abs_le (entry_le_norm x i)]
    · intro i; unfold lo
      linarith [(abs_le.mp (entry_le_norm x i)).1]
  refine ⟨K, .of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x y hx hy, by rw [dist_comm]; exact key y x hy hx⟩
end
variable [Finite ι]
private lemma differentiable (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0) :
    ∃ x : ι → ℝ, Ω ∈ 𝓝 x ∧ DifferentiableAt ℝ B x := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  let r := s / 5
  have hr : 0 < r := by unfold r; positivity
  have sub : {x | ‖x‖ ≤ 4 * r} ⊆ Ω := by
    apply subset_trans _ hsΩ
    intro x (hx : ‖x‖ ≤ _)
    rw [Metric.mem_ball, dist_zero_right]
    unfold r at hx
    linarith
  have sub' : Metric.ball 0 r ⊆ Ω := by
    apply subset_trans _ sub
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le.trans (by linarith)
  obtain ⟨_, hLip⟩ := lipschitz h hr sub
  let μ : Measure (ι → ℝ) := volume
  have pos := Metric.isOpen_ball.measure_pos μ
    ⟨(0 : ι → ℝ), Metric.mem_ball_self hr⟩
  by_contra hno
  apply pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp <|
    hLip.ae_differentiableWithinAt_of_mem (μ := μ))
  intro x hx he
  have hn := Metric.isOpen_ball.mem_nhds hx
  exact hno ⟨x, mem_of_superset hn sub', (he hx).differentiableAt hn⟩
private lemma deriv_le {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h0 : f 0 = g 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) :
    f' ≤ g' := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [hle, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, slope_def_field, h0, sub_zero]
  gcongr
private lemma deriv_cost {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt B D x) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ => B (x - t • a)) (-D a) 0 := by
  let := Fintype.ofFinite ι
  have ha := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_sub x
  have hh : HasFDerivAt B D (x - (0 : ℝ) • a) := by simpa using hD
  simpa only [one_smul, map_neg] using! hh.comp_hasDerivAt 0 ha
omit [Finite ι] in
private lemma nearby {x : ι → ℝ} (hx : Ω ∈ 𝓝 x) (a : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x - t • a ∈ Ω := by
  have hc : ContinuousAt (fun t : ℝ => x - t • a) 0 := by fun_prop
  exact hc.eventually (by simpa using hx)
section
variable {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
private lemma derivative_mono (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x) : Monotone D := by
  intro a b hab
  apply neg_le_neg_iff.mp
  apply deriv_le (deriv_cost hD b) (deriv_cost hD a) (by simp)
  filter_upwards [(nearby hx b).filter_mono nhdsWithin_le_nhds,
    (nearby hx a).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hb ha (ht : 0 < t)
  exact h.mono hb ha (fun i => sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hab i) ht.le) _)
private lemma cost_le_peak_mul (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x)
    {peak : ℝ} (hp : 0 < peak) :
    B x - C x peak ≤ peak * D 1 := by
  have hx' := mem_of_mem_nhds hx
  have h0 := h.agrees hx' hx' le_rfl (by simp)
  have hd : HasDerivWithinAt (C x) (-D 1) (Ici 0) 0 := by
    apply (deriv_cost hD 1).hasDerivWithinAt.congr_of_eventuallyEq _ (by simpa)
    filter_upwards [(nearby hx 1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hy ht using h.agrees hx' hy ht (by simp)
  have hs := (h.convex _ hx').le_slope_of_hasDerivWithinAt self_mem_Ici hp.le hp hd
  rw [slope_def_field, h0, sub_zero, le_div_iff₀ hp] at hs
  linarith
variable {V : Type}
private lemma derivative_bound
    (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x) (hD : HasFDerivAt B D x)
    {fee U M : ℝ} (hf : 0 ≤ fee)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hPF : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    D (∑ v ∈ s, w v • a v) ≤ fee * D 1 + U := by
  let b : ι → ℝ := (fee / M) • 1
  have hf₁ := (deriv_cost hD b).const_mul M
  have hf₂ : HasDerivAt (fun t : ℝ => ∑ v ∈ s, w v * B (x - t • a v) + t * U)
      (∑ v ∈ s, w v * (-D (a v)) + 1 * U) 0 := by
    refine HasDerivAt.add ?_ ((hasDerivAt_id' _).mul_const U)
    exact HasDerivAt.fun_sum fun v _ => (deriv_cost hD (a v)).const_mul _
  have hd := deriv_le hf₁ hf₂ (by simp [← Finset.sum_mul, hw]) (by
    filter_upwards [hPF, (nearby hx b).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with c hc hy (hc0 : 0 < c)
    rw [h.agrees (mem_of_mem_nhds hx) hy (by positivity) (by intro; simp [b]; ring)] at hc
    exact hc)
  have he : M * -D b = -(fee * D 1) := by
    dsimp only [b]
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [he] at hd
  simp_rw [mul_neg, Finset.sum_neg_distrib, one_mul] at hd
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  linarith
end
theorem penalty_bound {V : Type} {peak fee surplus U b base M : ℝ}
    (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0)
    (hp : 0 < peak) (hz : ∀ x ∈ Ω, C x peak ≤ base)
    (hb : ∀ x ∈ Ω, b ≤ B x)
    (hf : 0 ≤ fee) (hs : 0 ≤ surplus)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hgain : ∀ i, fee + surplus ≤ ∑ v ∈ s, w v * a v i)
    (hPF : ∀ x, Ω ∈ 𝓝 x → ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    surplus * (b - base) ≤ peak * U := by
  obtain ⟨x, hx, D, hD⟩ := differentiable h hΩ
  have hx' := mem_of_mem_nhds hx
  have c₁ := (sub_le_sub (hb x hx') (hz x hx')).trans (cost_le_peak_mul h hx hD hp)
  have c₂ := derivative_bound h hx hD hf hw hm (hPF x hx)
  have c₃ : D ((fee + surplus) • 1) ≤ _ :=
    (derivative_mono h hx hD (by intro i; simpa [Finset.sum_apply] using hgain i)).trans c₂
  rw [map_smul, smul_eq_mul, add_mul, add_le_add_iff_left] at c₃
  calc
    _ ≤ surplus * (peak * D 1) := by gcongr
    _ = peak * (surplus * D 1) := mul_left_comm ..
    _ ≤ _ := by gcongr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LogInterval ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Real
variable {s t r z : ℝ}
lemma mem_log_Icc :
    s ∈ Set.Icc (exp (z - r)) (exp (z + r)) ↔ 0 < s ∧ |log s - z| ≤ r := by
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs := (exp_pos _).trans_le hs₁
    rw [← le_log_iff_exp_le hs] at hs₁
    rw [← log_le_iff_le_exp hs] at hs₂
    exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    rintro ⟨hs, hs₁, hs₂⟩
    exact ⟨(le_log_iff_exp_le hs).mp (by linarith),
      (log_le_iff_le_exp hs).mp (by linarith)⟩
lemma abs_sub_le_of_log_close
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : |log s - log t| ≤ r) :
    |s - t| ≤ 2 * r * s := by
  rw [abs_sub_comm] at h ⊢
  rw [← div_le_iff₀ hs]
  convert (abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)) using 1
  rw [exp_sub, exp_log ht, exp_log hs, div_sub_one hs.ne']
  rw [abs_div, abs_of_pos hs]
lemma le_abs_sub_of_log_far
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : r ≤ |log s - log t|) :
    r * s ≤ 2 * |s - t| := by
  rcases le_total r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' hs.le).trans (by positivity)
  have hexp := add_one_le_exp r
  rcases le_abs.mp h with h | h
  · have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log hs, exp_log ht, le_div_iff₀ ht] at h'
    calc
      _ = r * (s - t) + r * t := by ring
      _ ≤ |s - t| + |s - t| := by
        refine add_le_add ?_ (le_trans ?_ (le_abs_self _))
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
            (mul_le_of_le_one_left (abs_nonneg _) hr)
        · linarith
      _ = _ := by ring
  · rw [neg_sub] at h
    have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log ht, exp_log hs, le_div_iff₀ hs] at h'
    linarith [neg_le_abs (s - t), abs_nonneg (s - t)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
public structure Radius where
  outer : ℝ
  outer_pos : 0 < outer
  outer_small : outer ≤ 1 / 4
namespace Radius
variable (r : Radius)
public def inner : ℝ := r.outer / 1000
lemma inner_pos : 0 < r.inner := div_pos r.outer_pos (by norm_num)
lemma inner_small : r.inner ≤ 1 / 4 := by unfold inner; linarith [r.outer_small]
end Radius
public inductive Stage
| first
| second
| third
namespace Stage
public def depth : Stage → ℝ
| first => 1 / 2
| second => 1 / 5
| third => 1 / 16
lemma depth_bounds (i : Stage) : 1 / 16 ≤ i.depth ∧ i.depth ≤ 1 / 2 := by
  cases i <;> norm_num [depth]
public def CanBack (source target : Stage) : Prop := target.depth ≤ source.depth / 2
lemma first_canBack : first.CanBack second := by norm_num [CanBack, depth]
lemma second_canBack : second.CanBack third := by norm_num [CanBack, depth]
end Stage
public structure Batch where
  stage : Stage
  center : ℝ
namespace Batch
variable (b : Batch) (r : Radius)
public def scale : ℝ := exp b.center
lemma scale_pos : 0 < b.scale := exp_pos _
lemma log_scale : log b.scale = b.center := log_exp _
public def left : ℝ := exp (b.center - r.outer)
public def right : ℝ := exp (b.center + r.outer)
public def window : Set ℝ := Set.Icc (b.left r) (b.right r)
public def core : Set ℝ := Set.Icc (exp (b.center - r.inner)) (exp (b.center + r.inner))
public def halfCore : Set ℝ :=
  Set.Icc (exp (b.center - r.inner / 2)) (exp (b.center + r.inner / 2))
lemma left_pos : 0 < b.left r := exp_pos _
lemma left_lt_scale : b.left r < b.scale := exp_lt_exp.mpr (by linarith [r.outer_pos])
lemma scale_lt_right : b.scale < b.right r := exp_lt_exp.mpr (by linarith [r.outer_pos])
private lemma exp_outer_le : exp r.outer ≤ 2 := by
  have hro : |r.outer| ≤ 1 := by rw [abs_of_pos r.outer_pos]; linarith [r.outer_small]
  have h := (abs_le.mp (abs_exp_sub_one_le hro)).2
  rw [abs_of_pos r.outer_pos] at h
  linarith [r.outer_small]
lemma half_scale_le_left : b.scale / 2 ≤ b.left r := by
  rw [left, exp_sub]
  exact div_le_div_of_nonneg_left b.scale_pos.le (exp_pos _) (exp_outer_le r)
lemma right_le : b.right r ≤ b.scale * 2 := by
  rw [right, exp_add]
  exact mul_le_mul_of_nonneg_left (exp_outer_le r) b.scale_pos.le
variable {b r} {s : ℝ}
lemma mem_window : s ∈ b.window r ↔ 0 < s ∧ |log s - b.center| ≤ r.outer :=
  mem_log_Icc
lemma mem_core : s ∈ b.core r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner :=
  mem_log_Icc
lemma mem_halfCore : s ∈ b.halfCore r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner / 2 :=
  mem_log_Icc
lemma halfCore_subset_window : b.halfCore r ⊆ b.window r := by
  intro s hs
  rw [mem_halfCore] at hs
  exact mem_window.mpr ⟨hs.1, hs.2.trans (by unfold Radius.inner; linarith [r.outer_pos])⟩
lemma core_of_near_halfCore {t : ℝ} (hs : s ∈ b.halfCore r) (ht : 0 < t)
    (hnear : |log t - log s| ≤ r.inner / 2) : t ∈ b.core r := by
  rw [mem_halfCore] at hs
  exact mem_core.mpr ⟨ht, (abs_sub_le _ (log s) _).trans (by linarith [hs.2])⟩
end Batch
public abbrev Block := List Batch
public abbrev Hist := List Block
public def backed (r : Radius) (hist : Hist) (target : Stage) (s : ℝ) : Prop :=
  ∃ b ∈ hist.flatten, b.stage.CanBack target ∧ s ∈ b.halfCore r
public def Covers (r : Radius) (hist : Hist) (ell : ℝ) : Prop :=
  ∀ᶠ s in Filter.atTop, ∃ n : ℕ, ∃ b ∈ hist.flatten, s / ell ^ n ∈ b.core r
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter
variable {r : Radius}
public structure Pool (r : Radius) (cap : ℝ) (stage : Stage) (hist : Hist) (centers : Finset ℝ) :
    Prop where
  apart : (centers : Set ℝ).Pairwise (fun z y => 2 * r.inner ≤ |z - y|)
  bound : ∀ z ∈ centers, z + r.inner ≤ cap
  used : ∀ z ∈ centers, Batch.mk stage z ∈ hist.flatten
variable {cap : ℝ} {stage : Stage} {hist : Hist} {centers : Finset ℝ}
private lemma Pool.enlarge (hp : Pool r cap stage hist centers) :
    ∀ᶠ z : ℝ in atBot, z ∉ centers ∧
      Pool r cap stage ([⟨stage, z⟩] :: hist) (insert z centers) := by
  have ev : ∀ᶠ z : ℝ in atBot, ∀ y ∈ centers, z ≤ y - 2 * r.inner :=
    (eventually_all_finset centers).mpr fun _ _ => eventually_le_atBot _
  filter_upwards [eventually_le_atBot (cap - r.inner), ev] with z hzcap hz
  constructor
  · intro h
    linarith [hz z h, r.inner_pos]
  constructor
  · rw [Finset.coe_insert]
    intro x hx y hy hne
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · contradiction
      · exact le_abs.mpr (Or.inr (by linarith [hz y hy]))
    · rcases hy with rfl | hy
      · exact le_abs.mpr (Or.inl (by linarith [hz x hx]))
      · exact hp.apart hx hy hne
  · simpa only [Finset.forall_mem_insert] using And.intro (show z + r.inner ≤ cap by linarith)
      hp.bound
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp only [List.flatten_cons, List.mem_append]
      exact Or.inr (hp.used x hx)
private lemma hit (target : ℝ) {period : ℝ} (hperiod : 0 < period)
    {P : ℝ → Prop} (hp : ∀ᶠ z in atBot, P z) : ∃ a : ℕ, P (target - a * period) := by
  obtain ⟨B, hB⟩ := eventually_atBot.1 hp
  obtain ⟨a, ha⟩ := exists_nat_gt ((target - B) / period)
  exact ⟨a, hB _ (by linarith [(div_lt_iff₀ hperiod).mp ha])⟩
public def Grow (cost : Hist → ℝ) (base : Hist) (stage : Stage) (step : ℝ) : Prop :=
  ∀ hist : Hist, base.flatten ⊆ hist.flatten →
    ∀ᶠ z : ℝ in atBot, cost ([⟨stage, z⟩] :: hist) ≤ cost hist + step
variable {cost : Hist → ℝ} {base : Hist} {step : ℝ}
private lemma assemble (grow : Grow cost base stage step) (r : Radius) (cap : ℝ)
    {period : ℝ} (hperiod : 0 < period) (target : ℕ → ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧
      cost hist ≤ cost base + n * step ∧
      base.flatten ⊆ hist.flatten ∧
      ∀ i < n, ∃ a : ℕ, target i - a * period ∈ centers := by
  induction n with
  | zero =>
    refine ⟨base, ∅, ⟨?_, ?_, ?_⟩, ?_, ?_, List.Subset.refl _, ?_⟩ <;> simp
  | succ n ih =>
    obtain ⟨hist, centers, hp, hn, hc, hbase, ht⟩ := ih
    obtain ⟨a, hcost, hnew, hp'⟩ := hit (target n) hperiod
      ((grow hist hbase).and hp.enlarge)
    refine ⟨_, _, hp', by rw [Finset.card_insert_of_notMem hnew, hn], hcost.trans ?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      linarith
    · rw [List.flatten_cons]
      exact fun _ h => List.mem_append_right _ (hbase h)
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · exact ⟨a, Finset.mem_insert_self ..⟩
      · obtain ⟨j, hj⟩ := ht i h
        exact ⟨j, Finset.mem_insert_of_mem hj⟩
lemma Grow.pool (grow : Grow cost base stage step) (r : Radius) (cap : ℝ) (n : ℕ) :
    ∃ (hist : Hist) (centers : Finset ℝ), Pool r cap stage hist centers ∧
      centers.card = n ∧ cost hist ≤ cost base + n * step := by
  obtain ⟨_, _, hp, hn, hc, _⟩ := assemble grow r cap one_pos (fun _ => 0) n
  exact ⟨_, _, hp, hn, hc⟩
lemma Grow.covers (grow : Grow cost base stage step) (r : Radius)
    {ell : ℝ} (hell : 1 < ell) {n : ℕ} (hn : 0 < n) (hmesh : log ell / n ≤ r.inner) :
    ∃ hist, Covers r hist ell ∧ cost hist ≤ cost base + n * step := by
  let mesh := log ell / n
  have hell' : 0 < log ell := log_pos hell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < mesh := div_pos hell' hn'
  obtain ⟨hist, _, hp, _, hc, _, ht⟩ :=
    assemble grow r 0 hell' (fun i => i * mesh) n
  refine ⟨hist, ?_, hc⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := ht i (Nat.mod_lt k hn)
  have hpow : 0 < ell ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, hp.used _ ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log ell - (i * mesh - a * log ell) = log s - k * mesh := by
    rw [← hdiv, show log ell = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hk₁)]
  exact le_trans (by linarith : log s - k * mesh ≤ mesh) hmesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Tune ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Filter Real
open scoped Topology
public structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16
public structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b
lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Tent ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology
public structure Line where
  a : ℝ
  b : ℝ
public def Line.eval (l : Line) (x : ℝ) := l.a * x + l.b
public instance : CoeFun Line (fun _ ↦ ℝ → ℝ) := ⟨Line.eval⟩
namespace Line
theorem apply (l : Line) (x : ℝ) : l x = l.a * x + l.b := rfl
@[simp] theorem mk_apply (a b x : ℝ) : (Line.mk a b) x = a * x + b := rfl
@[simp] theorem apply_zero (l : Line) : l 0 = l.b := by simp [apply]
theorem continuous (l : Line) : Continuous l := by
  exact (continuous_const.mul continuous_id).add continuous_const
theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _
theorem anti {l : Line} (h : l.a ≤ 0) : Antitone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonpos_left h' h) _
public def lower (l : Line) (r : ℝ) : Line := ⟨l.a, l.b - r⟩
@[simp] theorem lower_a (l : Line) (r : ℝ) : (l.lower r).a = l.a := rfl
@[simp] theorem lower_b (l : Line) (r : ℝ) : (l.lower r).b = l.b - r := rfl
@[simp] theorem lower_apply (l : Line) (r x : ℝ) : l.lower r x = l x - r :=
  (add_sub_assoc ..).symm
@[simp] theorem lower_zero (l : Line) : l.lower 0 = l := by cases l; simp [lower]
end Line
public structure Tent where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [ne : Nonempty I]
  head : I → Line
  row : Line
  side : J → Line
  head_pos : ∀ i, 0 < (head i).a
  row_neg : row.a < 0
  side_neg : ∀ j, (side j).a < 0
  head_neg : ∀ i, (head i).b < 0
  head_lt : ∀ i, (head i).b < row.b
  side_lt : ∀ j, (side j).b < row.b
public noncomputable instance _inst_tent_finI (t : Tent) : Fintype t.I := t.finI
public noncomputable instance _inst_tent_finJ (t : Tent) : Fintype t.J := t.finJ
public noncomputable instance _inst_tent_ne (t : Tent) : Nonempty t.I := t.ne
namespace Tent
variable (t : Tent) {x y : ℝ}
public def f (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.head · x)
public def branch : Option t.J → Line
  | none => t.row
  | some j => t.side j
public def g (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.branch · x)
public def W (x : ℝ) : ℝ := min (t.f x) (t.g x)
theorem head_le (x : ℝ) (i : t.I) : t.head i x ≤ t.f x :=
  Finset.le_sup' (t.head · x) (Finset.mem_univ i)
theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)
theorem side_le (x : ℝ) (j : t.J) : t.side j x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ (some j))
theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]
theorem f_lt : t.f x < y ↔ ∀ i, t.head i x < y := by simp [f]
theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]
theorem g_lt : t.g x < y ↔ t.row x < y ∧ ∀ j, t.side j x < y := by simp [g, branch, Option.forall]
theorem continuous_f : Continuous t.f :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)
theorem continuous_g : Continuous t.g :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)
theorem continuous_W : Continuous t.W := t.continuous_f.min t.continuous_g
theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)
theorem g_anti : Antitone t.g := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.anti (l := t.branch i) (by
    cases i with
    | none => exact t.row_neg.le
    | some j => exact (t.side_neg j).le) h)
theorem f_neg : t.f 0 < 0 := t.f_lt.mpr fun i ↦ by simpa using t.head_neg i
theorem f_lt_row : t.f 0 < t.row.b := t.f_lt.mpr fun i ↦ by simpa using t.head_lt i
@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le
@[simp] theorem W_zero : t.W 0 = t.f 0 := min_eq_left (by simpa using t.f_lt_row.le)
public def ValidCut (d : ℝ) : Prop := 0 < d ∧ t.f d ≤ 0 ∧ t.f d ≤ t.g d
theorem exists_validCut : ∃ d, t.ValidCut d := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), t.ValidCut d := by
    have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < 0 :=
      t.continuous_f.continuousAt.eventually (gt_mem_nhds t.f_neg)
    have h₂ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < t.g d :=
      t.continuous_f.continuousAt.eventually_lt t.continuous_g.continuousAt
        (by simpa using t.f_lt_row)
    filter_upwards [self_mem_nhdsWithin, (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with d hd h
    exact ⟨hd, h.1.le, h.2.le⟩
  exact h.exists
theorem W_le (x : ℝ) : t.W x ≤ t.row.b := by
  rcases le_total x 0 with h | h
  · exact (min_le_left _ _).trans ((t.f_mono h).trans t.f_lt_row.le)
  · exact (min_le_right _ _).trans ((t.g_anti h).trans (le_of_eq t.g_zero))
theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)
public def straight (u v : Line) (hu : 0 < u.a) (hv : v.a < 0)
    (hneg : u.b < 0) (hlt : u.b < v.b) : Tent where
  I := Unit
  J := Empty
  head _ := u
  row := v
  side := fun i ↦ i.elim
  head_pos _ := hu
  row_neg := hv
  side_neg := fun i ↦ i.elim
  head_neg _ := hneg
  head_lt _ := hlt
  side_lt := fun i ↦ i.elim
@[simp] theorem f_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).f x = u x :=
  le_antisymm ((f_le _).mpr fun _ ↦ le_rfl) (head_le (straight u v hu hv hn hl) x ())
@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)
public def damp (r p q : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0 + max p 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0 + max q 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  head_lt i := by
    simp only [Line.lower_b]
    linarith only [(t.head_lt i), le_max_right p 0]
  side_lt j := by
    simp only [Line.lower_b]
    linarith only [(t.side_lt j), le_max_right q 0]
public def lower (r : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le (le_max_right _ _))
  head_lt i := sub_lt_sub_right (t.head_lt i) _
  side_lt j := sub_lt_sub_right (t.side_lt j) _
@[simp] theorem lower_zero : t.lower 0 = t := by simp [lower]; rfl
@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]
@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]
@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]
end Tent
public structure Sensors (R L : Type) where
  I : Type
  [fin : Fintype I]
  tent : I → Tent
  z : I → L → R
public noncomputable instance _inst_sensors_fin {R L : Type} (s : Sensors R L) : Fintype s.I := s.fin
namespace Sensors
variable {R R' L : Type} (S T : Sensors R L)
public def empty : Sensors R L := ⟨Empty, Empty.elim, Empty.elim⟩
public def append : Sensors R L where
  I := S.I ⊕ T.I
  tent := Sum.elim S.tent T.tent
  z := Sum.elim S.z T.z
public instance : Append (Sensors R L) := ⟨append⟩
public def lower (r : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).lower (r i)
  z := S.z
@[simp] theorem lower_zero : S.lower (fun _ => 0) = S := by simp [lower]; rfl
public def damp (r p q : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).damp (r i) (p i) (q i)
  z := S.z
public def map (f : R → R') : Sensors R' L where
  I := S.I
  tent := S.tent
  z i := f ∘ S.z i
public def Has (z : L → R) (t : Tent) : Prop := ∃ i, S.z i = z ∧ S.tent i = t
@[simp] theorem has (i : S.I) : S.Has (S.z i) (S.tent i) := ⟨i, rfl, rfl⟩
variable {S} {z : L → R} {t : Tent}
theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩
theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩
theorem Has.map (f : R → R') (h : S.Has z t) : (S.map f).Has (f ∘ z) t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩
variable (S)
theorem lower_append (r : S.I → ℝ) (r' : T.I → ℝ) :
    (S ++ T).lower (Sum.elim r r') = S.lower r ++ T.lower r' := by
  change (S.append T).lower _ = (S.lower r).append _
  unfold append lower
  congr 1
  funext i
  cases i <;> rfl
theorem sum_append {M : Type*} [AddCommMonoid M] (f : (S ++ T).I → M) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover ===
section
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
public def Tent.Small (t : Tent) (C : ℝ) : Prop :=
  |t.row.a| ≤ C ∧ (∀ i, |(t.head i).a| ≤ C) ∧ (∀ j, |(t.side j).a| ≤ C)
namespace Sensors
variable {R L : Type}
public def Covers (S : Sensors R L) (z : L → R) (q : ℕ) (v : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)
public def CoversSmall (S : Sensors R L) (z : L → R) (q : ℕ) (v C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ t.Small C ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)
variable {S T : Sensors R L} {z : L → R} {q : ℕ} {v C : ℝ}
theorem Covers.mono (h : S.Covers z q v)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) :
    T.Covers z q v := by
  filter_upwards [h] with s hs
  obtain ⟨n, t, h, h'⟩ := hs
  exact ⟨n, t, hST h, h'⟩
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
public structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s < peak
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Perturb ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter Set
open scoped Topology
public structure Perturb (t : Tent) (d u peak ρ ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  center : I → ℝ
  center_mem (i) : center i ∈ Icc d u
  tent : (I → ℝ) → Tent
  region : Set (I → ℝ)
  region_mem : region ∈ 𝓝 0
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧ |Real.log s - Real.log (center i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)
public noncomputable instance _inst_perturb_fin {t : Tent} {d u peak ρ ε : ℝ} (p : Perturb t d u peak ρ ε) : Fintype p.I := p.fin
public noncomputable instance _inst_perturb_ne {t : Tent} {d u peak ρ ε : ℝ} (p : Perturb t d u peak ρ ε) : Nonempty p.I := p.ne
variable {t : Tent} {d u peak ρ ε : ℝ}
lemma Perturb.shift (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (s) :
    ((P.tent θ).lower r).W s = (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  obtain ⟨j, hj, _⟩ := P.loss h' h s
  rw [Tent.W_lower, max_eq_left hr]
  linarith [hshift i, hshift j]
lemma Perturb.mono (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region) (hle : θ ≤ φ) (s) :
    (P.tent θ).W s ≤ (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  exact sub_nonpos.mp (hi.trans (sub_nonpos.mpr (hle i)))
private lemma realize {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0) :
    ∃ t' : Tent, ∀ s,
      t'.f s = t.f s + b.value θ s ∧
      t'.g s = t.g s + b.value θ s ∧
      t'.W s = t.W s + b.value θ s := by
  classical
  let lift (l : Line) (i : b.I) : Line :=
    ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩
  have heval (l : Line) (i) (s) : lift l i s = l s + b.piece θ i s := by
    simp only [lift, Line.apply, Bend.piece]
    ring
  have neg (j) (i) : (lift (t.branch j) i).a < 0 :=
    (add_lt_add_right (h.slope_mem i).2 _).trans_le (htail j)
  have lt (l : Line) (i) (hl : l.b < t.row.b) : (lift l i).b < (lift t.row b.main).b := by
    apply add_lt_add_of_lt_of_le hl
    rcases eq_or_ne i b.main with rfl | hi
    · exact le_rfl
    · exact (h.top i hi).le
  let t' : Tent := {
    I := t.I × b.I
    J := {j : Option t.J × b.I // j ≠ (none, b.main)}
    head := fun ⟨i, k⟩ => lift (t.head i) k
    row := lift t.row b.main
    side := fun ⟨⟨j, k⟩, _⟩ => lift (t.branch j) k
    head_pos := fun ⟨i, k⟩ => add_pos (t.head_pos i) (h.slope_mem k).1
    row_neg := neg none _
    side_neg := fun ⟨⟨_, _⟩, _⟩ => neg _ _
    head_neg := fun ⟨i, k⟩ =>
      (add_lt_add_right (h.intercept_mem k).2 _).trans_le (hhead i)
    head_lt := fun ⟨i, k⟩ => lt _ k (t.head_lt i)
    side_lt := by
      rintro ⟨⟨j, k⟩, hne⟩
      cases j with
      | none =>
        exact add_lt_add_right (h.top _ (fun he => hne (Prod.ext rfl he))) _
      | some j => exact lt _ k (t.side_lt j)
  }
  refine ⟨t', fun s => ?_⟩
  obtain ⟨k, hk⟩ := b.exists_active θ s
  have upper (l : Line) (j) (v) (hl : l s ≤ v) : lift l j s ≤ v + b.value θ s :=
    (heval _ _ _).trans_le (add_le_add hl (b.piece_le_value _ _ _))
  have hf : t'.f s = _ := le_antisymm
    (t'.f_le.mpr fun ⟨i, _⟩ => upper _ _ _ (t.head_le s i)) (by
      rw [hk, ← le_sub_iff_add_le]
      refine t.f_le.mpr fun i => ?_
      rw [le_sub_iff_add_le, ← heval]
      exact t'.head_le s (i, k))
  have hg : t'.g s = _ := le_antisymm
    (t'.g_le.mpr ⟨upper _ _ _ (t.row_le s), fun ⟨⟨j, k⟩, _⟩ =>
      upper (t.branch j) k _ (Finset.le_sup' (fun j => t.branch j s) (Finset.mem_univ j))⟩)
    (by
      rw [hk, ← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro j _
      rw [le_sub_iff_add_le, ← heval]
      by_cases e : (j, k) = (none, b.main)
      · cases e; exact t'.row_le _
      exact t'.side_le s ⟨(j, k), e⟩)
  exact ⟨hf, hg, by simp [Tent.W, hf, hg, min_add_add_right]⟩
theorem perturb (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) :
    Nonempty (Perturb t d u peak ρ ε) := by
  obtain ⟨s₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le)
    t.continuous_W.continuousOn
  have eh : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, (t.head i).b + η ≤ 0 := by
    rw [eventually_all]
    intro i
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa using t.head_neg i)
  have et : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ j, (t.branch j).a + η ≤ 0 := by
    rw [eventually_all]
    intro j
    have : (t.branch j).a < 0 := by
      cases j with
      | none => exact t.row_neg
      | some j => exact t.side_neg j
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa)
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᶠ η in 𝓝 (0 : ℝ), η * (u + 1) ≤ r := by
    have hc : ContinuousAt (fun η => η * (u + 1)) 0 := by fun_prop
    exact hc.eventually (ge_mem_nhds (by simpa))
  have all := eh.and (et.and <| (small _ hε).and <|
    (small _ (neg_pos.mpr h.f_neg)).and <| (small _ (neg_pos.mpr h.g_neg)).and <|
    small _ (sub_pos.mpr (h.bound s₀)))
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, (hη : 0 < η), hh, ht, hsmall, hf, hg, hb⟩ :=
    (pos.and
      (all.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  obtain ⟨b, he⟩ := Bend.exists_valid h.pos h.lt.le hρ hη
  let region := {θ | b.Valid d u ρ η θ}
  have : Nonempty Tent := ⟨t⟩
  choose! tent eq using fun (θ) (hv : b.Valid d u ρ η θ) => realize hv hh ht
  have small' {θ} (hv : θ ∈ region) {s} (hs : s ∈ Icc d u) :
      b.value θ s < η * (u + 1) :=
    (Bend.Valid.value_mem hv (h.pos.le.trans hs.1)).2.trans_le
      (mul_le_mul_of_nonneg_left (by gcongr; exact hs.2) hη.le)
  have cut {θ} (hv : θ ∈ region) : (tent θ).ValidCut d := by
    refine ⟨h.pos, ?_⟩
    rw [(eq θ hv d).1, (eq θ hv d).2.1]
    refine ⟨?_, by gcongr; exact h.f_lt.le⟩
    linarith only [small' hv (left_mem_Icc.mpr h.lt.le), hf]
  have loc {θ} (hv : θ ∈ region) {s} (hs : 0 < (tent θ).W s) : s ∈ Icc d u := by
    constructor
    · by_contra! hlt
      exact hs.not_ge ((cut hv).nonpos hlt.le)
    · have hgu : (tent θ).g u ≤ 0 := by
        rw [(eq θ hv u).2.1]
        linarith only [hg, small' hv (right_mem_Icc.mpr h.lt.le)]
      by_contra! hlt
      exact hs.not_ge ((min_le_right _ _).trans (((tent θ).g_anti hlt.le).trans hgu))
  refine ⟨{
    I := b.I
    center := b.center
    center_mem := (mem_of_mem_nhds he).center_mem
    tent := tent
    region := region
    region_mem := he
    anchor := ?_
    cut := cut
    bound := ?_
    loss := ?_
  }⟩
  · intro θ hv s hs
    have hs' : 0 ≤ s := by
      by_contra! hlt
      exact hs.not_ge ((min_le_left _ _).trans ((t.f_mono hlt.le).trans t.f_neg.le))
    rw [(eq θ hv s).2.2]
    exact le_add_of_nonneg_right (Bend.Valid.value_mem hv hs').1.le
  · intro θ hv s
    rcases le_or_gt ((tent θ).W s) 0 with hs | hs
    · exact hs.trans hp.le
    rw [(eq θ hv s).2.2]
    have : t.W s ≤ t.W s₀ := hmax (loc hv hs)
    linarith only [this, hb, small' hv (loc hv hs)]
  · intro θ φ hv hv' s
    obtain ⟨i, hi⟩ := b.exists_active θ s
    refine ⟨i, ?_, fun hs => ⟨loc hv hs, Bend.Valid.close hv i (loc hv hs) ?_, ?_⟩⟩
    · rw [(eq θ hv s).2.2, (eq φ hv' s).2.2, add_sub_add_left_eq_sub]
      exact Bend.value_loss hi
    · rw [← hi]; exact fun j => b.piece_le_value θ j s
    · rw [(eq θ hv s).2.2]
      exact add_le_add_right ((small' hv (loc hv hs)).le.trans hsmall) _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
variable {n : ℕ} {R L : Type}
variable (shape : Batch → Tent) (z : Fin n → L → R)
public def fresh (block : Block) : Sensors R L where
  I := Fin block.length × Fin n
  tent i := shape (block.get i.1)
  z i := z i.2
public def install (S : Sensors R L) : Hist → Sensors R L
  | [] => S
  | block :: hist => install S hist ++ fresh shape z block
variable {S : Sensors R L}
lemma install_has_old (hist : Hist) {w : L → R} {t : Tent} (h : S.Has w t) :
    (install shape z S hist).Has w t := by
  induction hist with
  | nil => exact h
  | cons _ _ ih => exact ih.inl _
lemma install_has (S : Sensors R L) (j : Fin n) {b : Batch} {hist : Hist}
    (hb : b ∈ hist.flatten) :
    (install shape z S hist).Has (z j) (shape b) := by
  induction hist with
  | nil => simp at hb
  | cons block hist ih =>
    rw [install]
    rw [List.flatten_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
      exact Sensors.Has.inr _ ⟨(i, j), rfl, rfl⟩
    · exact (ih hb).inl _
variable {r : Radius} {hist : Hist}
lemma Covers.install_covers {ell : ℕ} {v D : ℝ} (hc : Covers r hist ell)
    (hsmall : ∀ b, (shape b).Small D)
    (hcore : ∀ b, ∀ x ∈ b.core r, v * x ≤ (shape b).W x)
    (S : Sensors R L) (j : Fin n) :
    (install shape z S hist).CoversSmall (z j) ell v D := by
  filter_upwards [hc] with x hx
  obtain ⟨k, b, hb, hx⟩ := hx
  exact ⟨k, shape b, install_has shape z S j hb, hsmall b, hcore b _ hx⟩
variable {block : Block} {lo hi : ℝ}
private lemma sum_inv_left (r : Radius) (hlo : 0 < lo)
    (hb : ∀ b ∈ block, lo ≤ b.scale) :
    ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r ≤
      n * (block.length * (2 / lo)) := by
  have card : Fintype.card (fresh shape z block).I = block.length * n := by
    change Fintype.card (Fin block.length × Fin n) = _
    simp
  calc
    _ ≤ ∑ _i : (fresh shape z block).I, 2 / lo := by
      refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ (Batch.left_pos ..) hlo).mpr ?_
      have mem : block.get i.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
      linarith [(block.get i.1).half_scale_le_left r, hb _ mem]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_mul]
      ring
lemma normalize_bound (r : Radius) {before after U gain : ℝ} (hU : 0 ≤ U)
    (hg : 2 ≤ gain) (hn : 0 < n) (hlo : 0 < lo) (hhi : 0 < hi)
    (hb : ∀ b ∈ block, lo ≤ b.scale)
    (h : gain / 2 * (after - before) ≤ hi * (U + 4 * exp (-gain / 2) *
      ∑ i : (fresh shape z block).I, 1 / (block.get i.1).left r)) :
    after / n ≤ before / n + hi * (U / n) +
      8 * exp (-gain / 2) * block.length * (hi / lo) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases le_total after before with hab | hba
  · exact (div_le_div_of_nonneg_right hab hn'.le).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rw [add_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn']
  refine (le_mul_of_one_le_left (sub_nonneg.mpr hba)
    (show 1 ≤ gain / 2 by linarith)).trans (h.trans ?_)
  calc
    _ ≤ hi * (U + 4 * exp (-gain / 2) * (n * (block.length * (2 / lo)))) := by
      gcongr
      exact sum_inv_left shape z r hlo hb
    _ = _ := by field_simp; ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Near ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
open Real
variable {a C S : ℝ}
public def near (ha : 0 < a) (hC : a < C) (hS : 0 < S) : Tent :=
  have hC' := ha.trans hC
  have hp := mul_pos hC' hS
  .straight ⟨a + C, -(C * S)⟩ ⟨a - C, C * S⟩ (add_pos ha hC') (sub_neg.mpr hC)
    (neg_neg_of_pos hp) ((neg_neg_of_pos hp).trans hp)
variable (ha : 0 < a) (hC : a < C) (hS : 0 < S) {s r : ℝ}
lemma f_near (s : ℝ) : (near ha hC hS).f s = a * s + C * (s - S) := by
  simp only [near, f_straight, Line.mk_apply]
  ring
lemma g_near (s : ℝ) : (near ha hC hS).g s = a * s - C * (s - S) := by
  simp only [near, g_straight, Line.mk_apply]
  ring
lemma W_near (s : ℝ) : (near ha hC hS).W s = a * s - C * |s - S| := by
  rw [W, f_near, g_near, sub_eq_add_neg (a * s), min_add_add_left]
  have hm (x : ℝ) : min x (-x) = -|x| := by
    change min x (-x) = -max x (-x)
    simpa only [min_comm, neg_neg] using min_neg_neg x (-x)
  rw [hm, abs_mul, abs_of_pos (ha.trans hC)]
  rfl
lemma near_left (hs : s < S) : (near ha hC hS).f s < (near ha hC hS).g s := by
  rw [f_near, g_near]
  linarith only [mul_neg_of_pos_of_neg (ha.trans hC) (sub_neg.mpr hs)]
lemma near_right (hs : S < s) : (near ha hC hS).g s < (near ha hC hS).f s := by
  rw [f_near, g_near]
  linarith only [mul_pos (ha.trans hC) (sub_pos.mpr hs)]
lemma near_peak (s : ℝ) : (near ha hC hS).W s ≤ a * S := by
  rw [W_near]
  have : a * (s - S) ≤ C * |s - S| := calc
    _ ≤ a * |s - S| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (abs_nonneg _)
  linarith only [this]
lemma near_validCut (hs : 0 < s) (hs' : s ≤ S / 2) : (near ha hC hS).ValidCut s := by
  refine ⟨hs, ?_, (near_left _ _ _ (hs'.trans_lt (half_lt_self hS))).le⟩
  rw [f_near]
  have hn : s - S ≤ -s := by linarith
  linarith only [mul_le_mul_of_nonneg_left hn (ha.trans hC).le,
    mul_le_mul_of_nonneg_right hC.le hs.le]
lemma near_reach (hs : 0 < s) (hr : r ≤ 1) (h : |log s - log S| ≤ r) :
    (a - C * (2 * r)) * s ≤ (near ha hC hS).W s := by
  rw [W_near, sub_mul, mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_log_close hs hS hr h) (ha.trans hC).le) _
lemma near_support (hr : r ≤ 1) (hsteep : 2 * a < C * r)
    (h : 0 ≤ (near ha hC hS).W s) : 0 < s ∧ |log s - log S| < r := by
  let t := near ha hC hS
  have hs : 0 < s :=
    lt_of_not_ge fun hn => (not_lt_of_ge (h.trans (min_le_left _ _)))
      ((t.f_mono hn).trans_lt t.f_neg)
  refine ⟨hs, lt_of_not_ge fun hfar => ?_⟩
  rw [W_near, sub_nonneg] at h
  have hd := le_abs_sub_of_log_far hs hS hr hfar
  linarith only [h, mul_le_mul_of_nonneg_left hd (ha.trans hC).le,
    mul_lt_mul_of_pos_right hsteep hs]
lemma near_small :
    let t := near ha hC hS
    |t.row.a| ≤ 2 * C ∧ (∀ i, |(t.head i).a| ≤ 2 * C) ∧ ∀ j, |(t.side j).a| ≤ 2 * C := by
  refine ⟨?_, fun _ => ?_, fun j => Empty.elim j⟩
  · change |a - C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |a + C| ≤ 2 * C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real
variable (r : Radius) (b : Batch)
private def steep (r : Radius) : ℝ := 4 / r.outer
private lemma steep_pos : 0 < steep r := div_pos (by norm_num) r.outer_pos
private lemma depth_lt : b.stage.depth < steep r :=
  lt_of_le_of_lt b.stage.depth_bounds.2
    ((lt_div_iff₀ r.outer_pos).mpr (by linarith [r.outer_small]))
public def shape : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) b.stage.depth_bounds.1)
    (depth_lt r b) b.scale_pos
public def bound : ℝ := 2 * steep r
lemma bound_pos : 0 < bound r := mul_pos (by norm_num) (steep_pos r)
lemma shape_small : (shape r b).Small (bound r) := Tent.near_small ..
variable {r b} {x : ℝ}
private lemma shape_neg (h : r.outer ≤ |log x - b.center|) :
    (shape r b).W x < 0 := by
  by_contra! hn
  have steep' : 2 * b.stage.depth < steep r * r.outer := by
    rw [steep, div_mul_cancel₀ _ r.outer_pos.ne']
    linarith [b.stage.depth_bounds.2]
  rw [← b.log_scale] at h
  exact h.not_gt (Tent.near_support _ _ _ (by linarith [r.outer_small]) steep' hn).2
lemma shape_window (r : Radius) {hi : ℝ} (hhi : b.scale ≤ hi) :
    (shape r b).Window (b.left r) (b.right r) hi := by
  have hl : (shape r b).f (b.left r) < (shape r b).g (b.left r) :=
    Tent.near_left _ _ _ (b.left_lt_scale r)
  have hr : (shape r b).g (b.right r) < (shape r b).f (b.right r) :=
    Tent.near_right _ _ _ (b.scale_lt_right r)
  refine ⟨b.left_pos r, (b.left_lt_scale r).trans (b.scale_lt_right r), ?_, hl, ?_, ?_⟩
  · rw [← min_eq_left hl.le]
    apply shape_neg
    rw [Batch.left, log_exp]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [← min_eq_right hr.le]
    apply shape_neg
    rw [Batch.right, log_exp]
    exact le_abs.mpr (Or.inl (by linarith))
  · intro s
    refine (Tent.near_peak _ _ _ s).trans_lt (lt_of_lt_of_le ?_ hhi)
    exact mul_lt_of_lt_one_left b.scale_pos (by linarith [b.stage.depth_bounds.2])
private lemma shape_high (hx : x ∈ b.core r) :
    (3 / 4 * b.stage.depth) * x ≤ (shape r b).W x := by
  obtain ⟨hx₀, hx⟩ := Batch.mem_core.mp hx
  rw [← b.log_scale] at hx
  refine le_trans ?_ (Tent.near_reach _ _ _ hx₀ (by linarith [r.inner_small]) hx)
  refine mul_le_mul_of_nonneg_right ?_ hx₀.le
  rw [show steep r * (2 * r.inner) = 8 / 1000 by
    unfold steep Radius.inner
    have := r.outer_pos
    field_simp
    ring]
  linarith [b.stage.depth_bounds.1]
lemma shape_high_core (hx : x ∈ b.core r) :
    1 / 100 * x ≤ (shape r b).W x :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.1])
    (Batch.mem_core.mp hx).1.le) (shape_high hx)
private lemma shape_low (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ (b.stage.depth + 1 / 100) * x := by
  rw [shape, Tent.W_near]
  linarith [hx.1, mul_nonneg (steep_pos r).le (abs_nonneg (x - b.scale))]
lemma shape_low_core (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ 3 / 4 * x :=
  (shape_low hx).trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.2])
    (Batch.mem_window.mp hx).1.le)
lemma shape_low_boost {b₀ : Batch} (hback : b₀.stage.CanBack b.stage)
    (hx : 0 < x) {p : ℝ} (hp : 0 < p) (hxp : x * p ∈ b₀.halfCore r)
    {y : ℝ} (hy : y ∈ b.window r) (hnear : |log y - log x| ≤ r.inner / 2) :
    (shape r b).W y + b.left r / 100 ≤ (shape r b₀).W (p * y) / p := by
  have hy₀ := (Batch.mem_window.mp hy).1
  have hcore : p * y ∈ b₀.core r := by
    refine Batch.core_of_near_halfCore hxp (mul_pos hp hy₀) ?_
    rwa [mul_comm p y, log_mul hy₀.ne' hp.ne', log_mul hx.ne' hp.ne',
      add_sub_add_right_eq_sub]
  refine (shape_low hy).trans ((le_div_iff₀ hp).mpr (le_trans ?_ (shape_high hcore)))
  rw [mul_assoc, mul_comm y p]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos hp hy₀).le
  unfold Stage.CanBack at hback
  linarith [b₀.stage.depth_bounds.1]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Ulim ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set
variable {I X : Type} [TopologicalSpace X]
public def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}
namespace ulim
variable {U : Ultrafilter I} {S : I → Set X} {x : X}
lemma isClosed (U : Ultrafilter I) (S : I → Set X) : IsClosed (ulim U S) := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx h
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨y, hy, hyV⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hV)).exists
  exact hy (mem_prod_iff.mpr ⟨D, hD, V, hyV, h⟩)
lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩
lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))
lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib
lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'
lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))
end ulim
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
public inductive Expr (C L : Type)
  | diag (z : ℤ) (keep : C → Bool)
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)
namespace Expr
variable {C L : Type}
public def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T
public def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves
public def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass
theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg
public def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w
public def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P
public def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂
theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]
end Expr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.RigidBase ===
section
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox
public noncomputable def atValue (t : EReal) : Filter EReal :=
  𝓝 t ⊓ principal {u | t ≠ ⊥ → t ≠ ⊤ → u = t}
theorem atValue_le (t : EReal) : atValue t ≤ 𝓝 t :=
  inf_le_left
theorem eventually_eq (x : ℝ) : ∀ᶠ u in atValue x, u = ↑x := by
  have h : ∀ᶠ u in atValue x, (x : EReal) ≠ ⊥ → (x : EReal) ≠ ⊤ → u = ↑x :=
    (inf_le_right : atValue x ≤ _)
      (mem_principal_self _)
  exact h.mono fun _ hu ↦ hu (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
theorem eventually_cmp (t : EReal) (x : ℝ) :
    ∀ᶠ u in atValue t, (u ≤ ↑x ↔ t ≤ ↑x) ∧ (↑x ≤ u ↔ ↑x ≤ t) := by
  rcases lt_trichotomy t (x : EReal) with h|h|h
  · have h' : ∀ᶠ u in atValue t, u < ↑x :=
      atValue_le t (gt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_true hu.le h.le, iff_of_false hu.not_ge h.not_ge⟩
  · subst t
    exact (eventually_eq x).mono fun _ hu ↦ by subst_vars; exact ⟨.rfl, .rfl⟩
  · have h' : ∀ᶠ u in atValue t, ↑x < u :=
      atValue_le t (lt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_false hu.not_ge h.not_ge, iff_of_true hu.le h.le⟩
variable {E I α : Type*}
public noncomputable def approx (obs : I → E → EReal) (t : I → EReal) : Filter E :=
  ⨅ i, comap (obs i) (atValue (t i))
theorem tendsto_approx {f : α → E} {l : Filter α}
    {obs : I → E → EReal} {t : I → EReal} :
    Tendsto f l (approx obs t) ↔ ∀ i, Tendsto (fun x ↦ obs i (f x)) l (atValue (t i)) := by
  simp only [approx, tendsto_iInf, tendsto_comap_iff]
  rfl
theorem tendsto_obs (obs : I → E → EReal) (t : I → EReal) (i : I) :
    Tendsto (obs i) (approx obs t) (atValue (t i)) :=
  tendsto_approx.mp tendsto_id i
variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
theorem approx_neBot (obs : I → E →ₗ[ℝ] ℝ) {x : α → E} {l : Filter α} [l.NeBot]
    {t : I → EReal} (h : ∀ i, Tendsto (fun j ↦ ↑(obs i (x j))) l (𝓝 (t i))) :
    (approx (fun i x ↦ ↑(obs i x)) t).NeBot := by
  let F := {i // t i ≠ ⊥ ∧ t i ≠ ⊤}
  let y : F → ℝ := fun i ↦ (t i.val).toReal
  have hy (i) : (↑(y i) : EReal) = t i.val := EReal.coe_toReal i.property.2 i.property.1
  let p : E →ₗ[ℝ] F → ℝ := LinearMap.pi fun i ↦ obs i.val
  have hp : Tendsto (fun j ↦ p (x j)) l (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i ↦ EReal.tendsto_coe.mp ?_
    rw [hy]
    exact h i.val
  let z : p.range :=
    ⟨y, p.range.closed_of_finiteDimensional.mem_of_tendsto hp
        (.of_forall fun j ↦ ⟨x j, rfl⟩)⟩
  let δ (j : α) := z - p.rangeRestrict (x j)
  have hδ : Tendsto δ l (𝓝 0) := by
    have hp' : Tendsto (fun j ↦ p.rangeRestrict (x j)) l (𝓝 z) :=
      tendsto_subtype_rng.mpr hp
    simpa only [sub_self] using (tendsto_const_nhds (x := z)).sub hp'
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  refine Tendsto.neBot (f := fun j ↦ x j + s (δ j)) (x := l)
    (tendsto_approx.mpr fun i ↦ tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (.of_forall ?_)⟩)
  · have hc : Tendsto (fun j ↦ (obs i (s (δ j)) : EReal)) l (𝓝 (0 : ℝ)) := by
      apply EReal.tendsto_coe.mpr
      simpa only [map_zero, Function.comp_def, LinearMap.comp_apply] using
        (((obs i).comp s).continuous_of_finiteDimensional.tendsto 0).comp hδ
    have hc' : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (t i, (0 : ℝ)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    simpa only [Function.comp_def, map_add, EReal.coe_add, EReal.coe_zero, add_zero] using
      hc'.tendsto.comp ((h i).prodMk_nhds hc)
  · intro j hb ht
    have he : p.rangeRestrict (s (δ j)) = δ j :=
      LinearMap.ext_iff.mp hs (δ j)
    have he' : p.rangeRestrict (x j + s (δ j)) = z := by
      rw [map_add, he]
      exact add_sub_cancel _ _
    let k : F := ⟨i, hb, ht⟩
    change ((p.rangeRestrict (x j + s (δ j))).val k : EReal) = t i
    rw [he']
    exact hy k
end OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']
public structure IsSplit (hold : C → R → Prop) (x : R) (xs : C → R) : Prop where
  sum_eq : (∑ c, xs c) = x
  held : ∀ c, hold c (xs c)
theorem IsSplit.map {hold : C → R → Prop} {x : R} {xs : C → R}
    (hs : IsSplit hold x xs) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c x, hold c x → hold' c (f x)) :
    IsSplit hold' (f x) (fun c => f (xs c)) :=
  ⟨by rw [← map_sum, hs.sum_eq], fun c => hf c _ (hs.held c)⟩
variable [DecidableEq C]
public inductive Run (hold : C → R → Prop) (letters : L → R) :
    Expr C L → (C → R) → (C → R) → Prop
  | diag (z : ℤ) (keep : C → Bool) (x : C → R) :
      Run hold letters (.diag z keep) x (fun c => (if keep c then z else 0) • x c)
  | block {dst src : C} {l : L} {x ys : C → R}
      (hs : IsSplit hold (letters l * x src) ys) :
      Run hold letters (.block dst src l) x (Pi.single dst (ys dst))
  | add {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F x y) (hG : Run hold letters G x z) :
      Run hold letters (.add F G) x (y + z)
  | mul {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F y z) (hG : Run hold letters G x y) :
      Run hold letters (.mul F G) x z
variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}
theorem Run.map (h : Run hold letters e x y) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Run hold' (fun l => f (letters l)) e (fun c => f (x c)) (fun c => f (y c)) := by
  induction h with
  | diag z keep x =>
    simp only [map_zsmul]
    exact .diag ..
  | @block dst src l x ys hs =>
    have hmap := hs.map f hf
    rw [map_mul] at hmap
    have heq : (fun c => f ((Pi.single dst (ys dst) : C → R) c)) =
        Pi.single dst (f (ys dst)) := by
      ext c
      simp only [Pi.single_apply, apply_ite f, map_zero]
    rw [heq]
    exact .block (ys := fun c => f (ys c)) hmap
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact Run.add ih jh
  | mul _ _ ih jh =>
    exact .mul ih jh
theorem Run.held (h : Run hold letters e x y) (hx : ∀ c, hold c (x c))
    (hz : ∀ c, hold c 0)
    (ha : ∀ c u v, hold c u → hold c v → hold c (u + v))
    (hm : ∀ c (n : ℤ) u, hold c u → hold c (n • u)) :
    ∀ c, hold c (y c) := by
  induction h with
  | diag => exact fun c => hm _ _ _ (hx c)
  | block hs =>
    intro c
    rw [Pi.single_apply]
    split
    · subst c
      exact hs.held _
    · exact hz _
  | add _ _ ih jh => exact fun c => ha _ _ _ (ih hx c) (jh hx c)
  | mul _ _ ih jh => exact ih (jh hx)
public def Trace (hold : C → R → Prop) (letters : L → R) (anchor : R)
    (e : Expr C L) (ends : Finset C) (r : R) : Prop :=
  ∃ x z, IsSplit hold anchor x ∧ Run hold letters e x z ∧ r = ∑ c ∈ ends, z c
theorem Trace.map {anchor : R} {ends : Finset C} {r : R}
    (h : Trace hold letters anchor e ends r) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Trace hold' (fun l => f (letters l)) (f anchor) e ends (f r) := by
  obtain ⟨_, _, hs, hr, rfl⟩ := h
  exact ⟨_, _, hs.map f hf, hr.map f hf, map_sum f _ _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
public structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B
namespace Params
variable (p : Params)
public def k : ℕ := 4 * p.m * p.B
public def d : ℕ := 2 * p.m * p.B
public def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)
public def b : ℝ := 10 / ((p.q : ℝ) * p.k)
public def V : ℝ := ((p.m : ℝ) * p.M) ^ 40
public def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60
public def r : ℕ := p.B ^ 400
public def tol : ℝ := Real.exp (-((p.B : ℝ) ^ 40))
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Chunks ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
variable (p : Params)
public def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u
public def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8
private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    by_contra h
    have h : p.B ≤ i := Nat.le_of_not_lt h
    have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hmul : Real.exp (1 / 3) * Real.exp (-(1 / 3)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 3 : ℝ)]
    have hexp2 : Real.exp 2 < 16 := by
      calc Real.exp 2 = Real.exp (1 / 3) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
        _ < 16 := by norm_num
    have hlt : Real.exp 2 ^ p.B < 16 ^ p.B :=
      pow_lt_pow_left₀ hexp2 (Real.exp_pos _).le hB.ne'
    have hle : (16 : ℝ) ^ p.B ≤ 16 ^ i := pow_le_pow_right₀ (by norm_num) h
    have hlu : l * u ≤ Real.exp 2 ^ p.B := by
      calc l * u ≤ (p.m : ℝ) ^ 2 := by nlinarith
        _ ≤ Real.exp p.B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.m_upper 2
        _ = Real.exp 2 ^ p.B := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    linarith
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')
theorem freq_pos {u : ℝ} (hu : 0 < u) (i : Fin p.B) : 0 < freq p u i := by
  have hq : 0 < p.q := lt_of_lt_of_le (by decide) p.q_lower
  have hB : 0 < p.B := hq.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
  unfold freq chunkStart Params.a Params.k
  positivity
theorem exists_good_freq {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    have hB1 : 1 ≤ p.B := le_trans (by decide) (p.q_lower.trans p.B_lower)
    exact_mod_cast (le_self_pow₀ hB1 (by decide : 500 ≠ 0)).trans p.m_lower
  have hq0 : (0 : ℝ) < p.q := by linarith
  have hB0 : (0 : ℝ) < p.B := by linarith
  have hm0 : (0 : ℝ) < p.m := by linarith
  have hcs : 0 < chunkStart p u i := by unfold chunkStart; positivity
  have ha : 0 < p.a := by unfold Params.a Params.k; push_cast; positivity
  have hb : p.b = 100 * p.a := by unfold Params.a Params.b; ring
  have hs0 : 0 < s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold freq; nlinarith
  · have h1 : l * s < (16 * chunkStart p u i) * (800 * p.a) := by nlinarith
    have h2 : 102400 * freq p u i ≤ p.q * freq p u i :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold freq; positivity)
    unfold freq at h2 ⊢
    linarith
  · have hM : 1000 * (p.q : ℝ) ≤ p.M := p.M_lower
    have hm1 : (1 : ℝ) ≤ p.m := by linarith
    have hM1 : (1 : ℝ) ≤ p.M := by linarith
    have hdenom : 160 * (p.q : ℝ) * p.m * p.B < p.V := by
      have hqM : 160 * (p.q : ℝ) < p.M := by linarith
      calc 160 * (p.q : ℝ) * p.m * p.B
          = (160 * (p.q : ℝ)) * (p.m * p.B) := by ring
        _ < p.M * (p.m * p.B) := mul_lt_mul_of_pos_right hqM (by positivity)
        _ ≤ p.M * (p.m * p.m) := by gcongr
        _ ≤ p.M ^ 2 * (p.m * p.m) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = ((p.m : ℝ) * p.M) ^ 2 := by ring
        _ ≤ ((p.m : ℝ) * p.M) ^ 40 := pow_le_pow_right₀ (by nlinarith) (by decide)
    have hpa : p.a / 4 = 1 / (160 * (p.q : ℝ) * p.m * p.B) := by
      unfold Params.a Params.k; push_cast; ring
    have h1 : 1 < p.V * (p.a / 4) := by
      rw [hpa, mul_one_div, one_lt_div (by positivity)]
      exact hdenom
    have hV : 0 < p.V := by unfold Params.V; positivity
    nlinarith
theorem inv_freq_le {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hpow : (1 : ℝ) ≤ 16 ^ i.val := one_le_pow₀ (by norm_num)
  have hfreq : freq p u i = (16 : ℝ) ^ i.val / (320 * p.q * p.m * p.B * u) := by
    unfold freq chunkStart Params.a Params.k; push_cast; ring
  rw [hfreq, inv_div]
  calc 320 * (p.q : ℝ) * p.m * p.B * u / 16 ^ i.val
      ≤ 320 * (p.q : ℝ) * p.m * p.B * u := div_le_self (by positivity) hpow
    _ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
        have h320 : 320 * (p.q : ℝ) ≤ (p.B : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h320 (show 0 ≤ (p.m : ℝ) * p.B * u by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
public inductive Letter (B : ℕ)
  | bit
  | low (j : Fin B)
  | pad (j : Fin B)
  deriving DecidableEq
namespace Letter
variable {B : ℕ}
@[simp]
public def scaled : Letter B → ℕ
  | bit => 0
  | low _ | pad _ => 1
@[simp]
public def cost : Letter B → ℕ
  | bit | pad _ => 0
  | low _ => 1
public def isPad (x : Letter B) : Prop :=
  ∃ j, x = pad j
public def equiv (B : ℕ) : Letter B ≃ Option (Fin B ⊕ Fin B) where
  toFun
    | bit => none
    | low j => some (.inl j)
    | pad j => some (.inr j)
  invFun
    | none => bit
    | some (.inl j) => low j
    | some (.inr j) => pad j
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl
public instance : Fintype (Letter B) := Fintype.ofEquiv _ (equiv B).symm
@[simp]
theorem card (B : ℕ) : Fintype.card (Letter B) = 2 * B + 1 := by
  simp [Fintype.card_congr (equiv B), two_mul]
end Letter
noncomputable section
variable {C R : Type*} [Ring R] {B : ℕ}
open Classical in
public def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp
open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 :=
  rfl
variable [Fintype C] [DecidableEq C]
public structure Pot (C R : Type*) [Ring R] [Fintype C] [DecidableEq C] where
  grade : ℕ → ℕ → AddSubgroup (Matrix C C R)
  mono {d e c g : ℕ} : d ≤ e → g ≤ c → grade d c ≤ grade e g
  one_mem : 1 ∈ grade 0 0
  mul_mem {d e c g : ℕ} {x y : Matrix C C R} :
    x ∈ grade d c → y ∈ grade e g → x * y ∈ grade (d + e) (c + g)
  mask_mem {d c : ℕ} (p : C → C → Prop) {x : Matrix C C R} :
    x ∈ grade d c → mask p x ∈ grade d c
public structure WindowTest (t : C → ℝ) (a b : ℝ) (m : ℕ) (T : Letter B → Matrix C C R)
    (p : Pot C R) where
  chunk : Fin B
  lo : Matrix C C R
  mid : Matrix C C R
  hi : Matrix C C R
  pool : Set (Matrix C C R)
  commute {x y} : x ∈ pool → y ∈ pool → Commute x y
  letter_pool x : T x ∈ pool
  lo_pool : lo ∈ pool
  mid_pool : mid ∈ pool
  hi_pool : hi ∈ pool
  idem : T .bit * T .bit = T .bit
  low_sub_pad j : T (.low j) - T (.pad j) = T .bit
  split : lo + mid + hi = T (.low chunk)
  letter_mem x : T x ∈ p.grade 1 0
  lo_mem : lo ∈ p.grade 1 0
  mid_mem : mid ∈ p.grade 1 1
  hi_mem : hi ∈ p.grade 1 0
  lo_mask_mem : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m
  hi_mask_mem : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m
public def Criterion (t : C → ℝ) (a b : ℝ) (m k : ℕ) (T : Letter B → Matrix C C R)
    (corr : Matrix C C R) : Prop :=
  ∀ (p : Pot C R), WindowTest t a b m T p →
    ∃ x ∈ p.grade (2*k) m, ∃ y ∈ p.grade (2*k) 0,
      T .bit - corr = x + y ∧ ∀ i j : C, y i j ≠ 0 → t i - t j < 2 * k * a
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
public structure IsCorrection (p : Params) {C : Type} [Fintype C] [DecidableEq C]
    (t : C → ℝ) (f : Expr C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ 2 * p.k
  cost : f.deg Letter.cost ≤ p.d - p.m
  homogeneous : f.Homogeneous Letter.scaled p.d
  leaves : (f.leaves : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30)
  mass : (f.mass : ℝ) ≤ Real.exp (p.m * (p.B : ℝ) ^ 30)
  forces : f.Forces (fun i j l => l.isPad ∧ p.a ≤ t i - t j)
  criterion {R : Type} [Ring R] (T : Letter p.B → Matrix C C R) :
    Criterion t p.a p.b p.m p.k T (f.eval T)
public def FormulaThm : Prop :=
  ∀ (p : Params) {C : Type} [Fintype C] [DecidableEq C] (t : C → ℝ),
    (Fintype.card C : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) →
    (∀ i j, t i - t j ≤ 4 / p.q) →
    ∃ f, IsCorrection p t f
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Rep ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
public structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q
public noncomputable instance _inst_setup_fin (s : Setup) : Fintype s.C := s.finite
public noncomputable instance _inst_setup_dec (s : Setup) : DecidableEq s.C := s.dec
public def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))
lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)
lemma Setup.base_pos (p : Setup) : 0 < p.base := by
  have := p.base_ge
  omega
lemma Setup.blocks_le_base (p : Setup) : Fintype.card p.C ^ 2 ≤ p.base :=
  le_trans (le_max_right ..) (le_max_left ..)
public structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R
public noncomputable instance _inst_input_ring {p : Setup} (i : Input p) : Ring i.R := i.ring
public abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R
public def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j
public structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop
namespace Charge
public instance : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩
public instance : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩
@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false
@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl
theorem ext {x y : Charge} (h1 : x.deg = y.deg) (h2 : x.low = y.low)
    (h3 : x.scaled = y.scaled) (h4 : x.force = y.force) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
public instance : AddCommMonoid Charge where
  nsmul := nsmulRec
  zero_add _ := by apply Charge.ext <;> simp
  add_zero _ := by apply Charge.ext <;> simp
  add_assoc _ _ _ := by apply Charge.ext <;> simp [add_assoc, or_assoc]
  add_comm _ _ := by apply Charge.ext <;> simp [add_comm, or_comm]
end Charge
variable {p : Setup}
public structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ
public def Rep (n : ℕ) (c : Charge) (x : Val p) : Prop :=
  ∃ f, Cert (p.base ^ n) c x f
namespace Rep
variable {n : ℕ} {c d : Charge} {x y : Val p}
lemma weaken (h : Rep n c x) (hdeg : c.deg ≤ d.deg) (hlow : c.low ≤ d.low)
    (hscaled : c.scaled = d.scaled) (hforce : d.force → c.force) : Rep n d x := by
  have hp : 1 ≤ p.base ^ n := one_le_pow₀ p.base_pos
  obtain ⟨f, hf⟩ := h
  exact ⟨f, {
    deg := hf.deg.trans hdeg
    cost := hf.cost.trans hlow
    homogeneous := hscaled ▸ hf.homogeneous
    forces := fun hd => hf.forces (hforce hd)
    leaves := hf.leaves.trans (Nat.mul_le_mul_left _ hdeg)
    mass := hf.mass.trans (pow_le_pow_right₀ hp hdeg)
    eq := hf.eq
  }⟩
private lemma increase {v w : ℕ} {f : Expr p.C (Letter p.B)}
    (h : Cert v c x f) (hle : v ≤ w) : Cert w c x f :=
  { h with
    leaves := h.leaves.trans (Nat.mul_le_mul_right _ hle)
    mass := h.mass.trans (Nat.pow_le_pow_left hle _) }
lemma mono {n' : ℕ} (h : Rep n c x) (hle : n ≤ n') : Rep n' c x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, increase hf (pow_le_pow_right₀ p.base_pos hle)⟩
lemma zero : Rep n c (0 : Val p) := by
  refine ⟨.diag 0 (fun _ => false), ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inl rfl
  · exact fun _ => rfl
  · exact Nat.zero_le _
  · exact one_le_pow₀ (one_le_pow₀ p.base_pos)
  · simp [Expr.eval]
private lemma add_cert {v w : ℕ} {f g : Expr p.C (Letter p.B)}
    (hf : Cert v c x f) (hg : Cert w c y g) (hc : 0 < c.deg) :
    Cert (v + w) c (x + y) (f.add g) where
  deg := max_le hf.deg hg.deg
  cost := max_le hf.cost hg.cost
  homogeneous := And.intro hf.homogeneous hg.homogeneous
  forces h := And.intro (hf.forces h) (hg.forces h)
  leaves := by
    rw [add_mul]
    exact add_le_add hf.leaves hg.leaves
  mass := (add_le_add hf.mass hg.mass).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hc.ne')
  eq τ := by rw [Pi.add_apply, Expr.eval, hf.eq, hg.eq]
lemma sum {ι : Type*} {s : Finset ι} {u : ι → Val p}
    (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact zero
  have h : ∃ f, Cert (p.base ^ n * s.card) c (∑ i ∈ s, u i) f := by
    clear hs
    induction hne using Finset.Nonempty.cons_induction with
    | singleton i => simpa [Rep] using hu i (Finset.mem_singleton_self i)
    | cons i s hi _ ih =>
        obtain ⟨f, hf⟩ := hu i (by simp)
        obtain ⟨g, hg⟩ := ih (fun j hj => hu j (by simp [hj]))
        rw [Finset.sum_cons, Finset.card_cons, mul_add, mul_one, add_comm _ (p.base ^ n)]
        exact ⟨_, add_cert hf hg hc⟩
  obtain ⟨f, hf⟩ := h
  refine ⟨f, increase hf ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hs
lemma add (hc : 0 < c.deg) (hx : Rep n c x) (hy : Rep n c y) :
    Rep (n + 1) c (x + y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨_, increase (add_cert hf hg hc) ?_⟩
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ (by have := p.base_ge; omega)
open Expr
lemma mul (hx : Rep n c x) (hy : Rep n d y) :
    Rep n (c + d) (x * y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨f.mul g, ?_⟩
  constructor
  · exact add_le_add hf.deg hg.deg
  · exact add_le_add hf.cost hg.cost
  · exact ⟨_, _, rfl, hf.homogeneous, hg.homogeneous⟩
  · exact Or.imp hf.forces hg.forces
  · rw [Charge.add_deg, mul_add]
    exact add_le_add hf.leaves hg.leaves
  · rw [Charge.add_deg, pow_add]
    exact Nat.mul_le_mul hf.mass hg.mass
  · intro τ
    rw [Pi.mul_apply, eval, hf.eq, hg.eq]
lemma diag (z : ℤ) (hz : z.natAbs ≤ 1) (b : p.C → Bool) :
    Rep (p := p) n 0 (fun τ => Matrix.diagonal fun i => if b i then (z : τ.R) else 0) := by
  refine ⟨.diag z b, ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inr rfl
  · exact False.elim
  · exact Nat.zero_le _
  · simpa [mass] using hz
  · intro τ
    simp [eval]
lemma one : Rep n 0 (1 : Val p) := by
  convert diag (p := p) (n := n) 1 le_rfl (fun _ => true) using 1
  funext τ
  simp
lemma neg (hx : Rep n c x) : Rep n c (-x) := by
  have h : Rep n 0 (-1 : Val p) := by
    convert diag (p := p) (n := n) (-1) le_rfl (fun _ => true) using 1
    funext τ
    ext i j
    by_cases h : i = j <;> simp [h]
  simpa using h.mul hx
lemma zsmul (hx : Rep n c x) (z : ℤ) (hz : z.natAbs ≤ p.base ^ c.deg) :
    Rep (n + 1) c (z • x) := by
  let a : Expr p.C (Letter p.B) := .diag z (fun _ => true)
  have ha : a.mass ≤ p.base ^ c.deg := max_le (one_le_pow₀ p.base_pos) hz
  obtain ⟨f, hf⟩ := hx
  refine ⟨a.mul f, ?_⟩
  constructor
  · simpa [Expr.deg, a] using hf.deg
  · simpa [Expr.deg, a] using hf.cost
  · exact ⟨0, _, zero_add _, Or.inr rfl, hf.homogeneous⟩
  · exact fun h => Or.inr (hf.forces h)
  · simpa [Expr.leaves, a] using
      hf.leaves.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ p.base_pos (Nat.le_succ n)))
  · rw [pow_succ', mul_pow]
    exact Nat.mul_le_mul ha hf.mass
  · intro τ
    have hae : a.eval τ.T = z • 1 := by
      ext i j
      by_cases h : i = j <;> simp [a, eval, h]
    rw [Pi.smul_apply, Expr.eval, hae, smul_mul_assoc, one_mul, hf.eq]
lemma nsmul (hx : Rep n c x) (k : ℕ) (hk : k ≤ p.base ^ c.deg) :
    Rep (n + 1) c (k • x) := by
  simpa using hx.zsmul k hk
private lemma of_blocks (hc : 0 < c.deg)
    (h : ∀ i j, Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c x := by
  have he : x = ∑ ij : p.C × p.C, fun τ => Matrix.single ij.1 ij.2 (x τ ij.1 ij.2) := by
    funext τ
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact sum hc (by simpa [pow_two] using p.blocks_le_base) (fun _ _ => h _ _)
private lemma mask_of_blocks (hc : 0 < c.deg)
    (P : p.C → p.C → Prop)
    (h : ∀ i j, P i j → Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  apply of_blocks hc
  intro i j
  simp only [mask_apply]
  by_cases hp : P i j
  · simpa [hp] using h i j hp
  · simp only [hp, ↓reduceIte, Matrix.single_zero]
    exact zero
lemma masked (hx : Rep n c x) (hc : 0 < c.deg) (P : p.C → p.C → Prop) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  have e (i : p.C) : Rep (p := p) n 0 (fun _ => Matrix.single i i 1) := by
    convert diag (p := p) (n := n) 1 le_rfl (fun j => decide (i = j)) using 1
    funext τ
    ext r s
    simp [Matrix.single_apply, Matrix.diagonal_apply]
    grind
  apply mask_of_blocks hc
  intro i j _
  convert ((e i).mul hx).mul (e j) using 1
  · simp
  · funext τ
    simp
private lemma block (i j : p.C) (l : Letter p.B) (P : Prop) (h : P → Mark i j l) :
    Rep (p := p) 0 ⟨1, l.cost, l.scaled, P⟩
      (fun τ => Matrix.single i j (τ.T l i j)) := by
  refine ⟨.block i j l, ?_⟩
  constructor
  · exact le_rfl
  · exact le_rfl
  · rfl
  · exact h
  · simp [Expr.leaves]
  · simp [mass]
  · simp [Expr.eval]
lemma letter (l : Letter p.B) : Rep (p := p) 1 ⟨1, l.cost, l.scaled, False⟩ (fun τ => τ.T l) :=
  of_blocks Nat.zero_lt_one fun i j => block i j l False False.elim
lemma masked_pad (j : Fin p.B) :
    Rep (p := p) 1 ⟨1, 0, 1, True⟩
      (fun τ => mask (fun i j => p.a ≤ p.t i - p.t j) (τ.T (.pad j))) :=
  mask_of_blocks (x := fun τ : Input p => τ.T (.pad j)) Nat.zero_lt_one _
    fun i i' hi => block i i' (.pad j) True fun _ => ⟨⟨j, rfl⟩, hi⟩
end Rep
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Estimates ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
open Real
variable (p : Params)
public def Q : ℝ := exp ((p.B : ℝ) ^ 50)
public def overhead : ℝ := 10000 * (log (Q p)) ^ 2
theorem base_le_Q : (p.B : ℝ) ≤ Q p := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast le_trans (by decide) (p.q_lower.trans p.B_lower)
  unfold Q
  calc (p.B : ℝ) ≤ (p.B : ℝ) ^ 50 := le_self_pow₀ hB (by decide)
    _ ≤ exp ((p.B : ℝ) ^ 50) := by linarith [add_one_le_exp ((p.B : ℝ) ^ 50)]
theorem cells_le_Q : exp ((p.B : ℝ) ^ 4) ≤ Q p := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast le_trans (by decide) (p.q_lower.trans p.B_lower)
  exact exp_le_exp.mpr (pow_le_pow_right₀ hB (by decide))
theorem walls_le_Q : p.Z ≤ Q p := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hM0 : 0 ≤ p.M := le_trans (by positivity) p.M_lower
  unfold Q Params.Z
  calc ((p.m : ℝ) * p.M) ^ 60
      ≤ (exp p.B * exp p.B) ^ 60 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul p.m_upper p.M_upper hM0 (exp_pos _).le) 60
    _ = exp (120 * (p.B : ℝ)) := by
        rw [← exp_add, ← exp_nat_mul]; push_cast; ring_nf
    _ ≤ exp ((p.B : ℝ) ^ 50) := exp_le_exp.mpr <|
        (by nlinarith : 120 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
theorem overhead_nonneg : 0 ≤ overhead p := by unfold overhead; positivity
theorem birth {n : ℕ} (hn : n ≤ exp ((p.B : ℝ) ^ 30)) :
    1 / Q p + n * (1 / Q p) ≤ p.tol := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have h1 : (1 : ℝ) ≤ exp ((p.B : ℝ) ^ 30) := one_le_exp (by positivity)
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hnum : 1 + (n : ℝ) ≤ exp (1 + (p.B : ℝ) ^ 30) := by
    calc 1 + (n : ℝ) ≤ 2 * exp ((p.B : ℝ) ^ 30) := by linarith
      _ ≤ exp 1 * exp ((p.B : ℝ) ^ 30) := mul_le_mul_of_nonneg_right h2e (exp_pos _).le
      _ = exp (1 + (p.B : ℝ) ^ 30) := (exp_add ..).symm
  have hexp : 1 + (p.B : ℝ) ^ 30 - (p.B : ℝ) ^ 50 ≤ -((p.B : ℝ) ^ 40) := by
    have h1' : (1 : ℝ) ≤ (p.B : ℝ) ^ 40 := one_le_pow₀ (by linarith)
    have h30 : (p.B : ℝ) ^ 30 ≤ (p.B : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by decide)
    have h40 : 3 * (p.B : ℝ) ^ 40 ≤ (p.B : ℝ) ^ 50 := by
      calc 3 * (p.B : ℝ) ^ 40 ≤ p.B * (p.B : ℝ) ^ 40 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (p.B : ℝ) ^ 41 := by ring
        _ ≤ (p.B : ℝ) ^ 50 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith
  unfold Q Params.tol
  calc 1 / exp ((p.B : ℝ) ^ 50) + n * (1 / exp ((p.B : ℝ) ^ 50))
      = (1 + (n : ℝ)) / exp ((p.B : ℝ) ^ 50) := by ring
    _ ≤ exp (1 + (p.B : ℝ) ^ 30) / exp ((p.B : ℝ) ^ 50) :=
        div_le_div_of_nonneg_right hnum (exp_pos _).le
    _ = exp (1 + (p.B : ℝ) ^ 30 - (p.B : ℝ) ^ 50) := (exp_sub ..).symm
    _ ≤ exp (-((p.B : ℝ) ^ 40)) := exp_le_exp.mpr hexp
variable (η : ℝ) {C : Type}
public def splitCharge (f : Expr C (Letter p.B)) : ℝ :=
  f.deg (fun _ => 1) * ((p.B : ℝ) ^ 3 + overhead p) + f.deg Letter.cost * η
public def charge (f : Expr C (Letter p.B)) : ℝ :=
  log f.mass + splitCharge p η f
variable {η}
theorem charge_nonneg (hη : 0 ≤ η) (f : Expr C (Letter p.B)) : 0 ≤ charge p η f := by
  have hm : 0 ≤ log f.mass := log_nonneg (by exact_mod_cast f.mass_pos)
  have := overhead_nonneg p
  unfold charge splitCharge
  positivity
theorem exp_charge (f : Expr C (Letter p.B)) :
    exp (charge p η f) = f.mass * exp (splitCharge p η f) := by
  rw [charge, exp_add, exp_log (Nat.cast_pos.mpr f.mass_pos)]
variable (η)
theorem charge_diag (z : ℤ) (keep : C → Bool) (i : C) :
    |((if keep i then z else 0 : ℤ) : ℝ)| ≤ exp (charge p η (.diag z keep)) := by
  rw [exp_charge]
  split <;> simp [Expr.mass, splitCharge, Expr.deg]
theorem charge_block (i j : C) (l : Letter p.B) :
    charge p η (.block i j l) = ((p.B : ℝ) ^ 3 + l.cost * η) + overhead p := by
  simp [charge, splitCharge, Expr.mass, Expr.deg]
  ring
theorem charge_mul (f g : Expr C (Letter p.B)) :
    charge p η (.mul f g) = charge p η f + charge p η g := by
  have hm (e : Expr C (Letter p.B)) : (e.mass : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr e.mass_pos.ne'
  simp only [charge, splitCharge, Expr.mass, Expr.deg, Nat.cast_mul, Nat.cast_add]
  rw [log_mul (hm _) (hm _)]
  ring
variable {η}
theorem charge_add (hη : 0 ≤ η) (h : ℝ) (f g : Expr C (Letter p.B)) :
    exp (h + charge p η f) + exp (h + charge p η g) ≤
      exp (h + charge p η (.add f g)) := by
  have := overhead_nonneg p
  rw [exp_add, exp_add, exp_add, ← mul_add, exp_charge, exp_charge, exp_charge,
    Expr.mass, Nat.cast_add, add_mul]
  simp only [splitCharge, Expr.deg]
  gcongr <;> simp
theorem width_with_charge [Fintype C] [DecidableEq C] {t : C → ℝ}
    (hη : 0 ≤ η) {f : Expr C (Letter p.B)} (hf : IsCorrection p t f) :
    p.B + overhead p + charge p η f + (p.B : ℝ) ^ 4 ≤
      ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 := by
  have hB_nat : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast hB_nat
  have hm : (1 : ℝ) ≤ p.m := by
    exact_mod_cast (pow_pos (by omega : 0 < p.B) 500).trans_le p.m_lower
  have hmd : p.m ≤ p.d := by
    unfold Params.d
    have : 1 ≤ 2 * p.B := by omega
    nlinarith
  have hc : (f.deg Letter.cost : ℝ) ≤ (p.d : ℝ) - p.m := by exact_mod_cast hf.cost
  unfold charge splitCharge overhead Q
  rw [log_exp]
  have hlog : log (f.mass : ℝ) ≤ p.m * (p.B : ℝ) ^ 30 :=
    (log_le_log (Nat.cast_pos.mpr f.mass_pos) hf.mass).trans_eq (log_exp _)
  have hdeg : (f.deg (fun _ => 1) : ℝ) ≤ 8 * p.m * p.B := by
    have h1 : (f.deg (fun _ => 1) : ℝ) ≤ 2 * p.k := by exact_mod_cast hf.deg
    unfold Params.k at h1
    push_cast at h1
    linarith
  have hcost : (f.deg Letter.cost : ℝ) * η ≤ ((p.d : ℝ) - p.m) * η :=
    mul_le_mul_of_nonneg_right hc hη
  have hB1 : (p.B : ℝ) ≤ (p.B : ℝ) ^ 100 := le_self_pow₀ (by linarith) (by decide)
  have hB3 : (p.B : ℝ) ^ 3 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB4 : (p.B : ℝ) ^ 4 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB30 : (p.B : ℝ) ^ 30 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB100 : ((p.B : ℝ) ^ 50) ^ 2 = (p.B : ℝ) ^ 100 := by ring
  have hdeg_term : (f.deg (fun _ => 1) : ℝ) * ((p.B : ℝ) ^ 3 + 10000 * ((p.B : ℝ) ^ 50) ^ 2) ≤
      8 * p.m * p.B * (10001 * (p.B : ℝ) ^ 100) := by
    rw [hB100]
    exact mul_le_mul hdeg (by linarith) (by positivity) (by positivity)
  have hcoeff : 10002 + (p.m : ℝ) + 80008 * p.m * p.B ≤ p.m * (p.B : ℝ) ^ 2 := by nlinarith
  have hmain : (10002 + (p.m : ℝ) + 80008 * p.m * p.B) * (p.B : ℝ) ^ 100 ≤ p.m * (p.B : ℝ) ^ 200 := by
    calc (10002 + (p.m : ℝ) + 80008 * p.m * p.B) * (p.B : ℝ) ^ 100
        ≤ p.m * (p.B : ℝ) ^ 2 * (p.B : ℝ) ^ 100 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = p.m * (p.B : ℝ) ^ 102 := by ring
      _ ≤ p.m * (p.B : ℝ) ^ 200 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
  have hmass : (p.m : ℝ) * (p.B : ℝ) ^ 30 ≤ p.m * (p.B : ℝ) ^ 100 :=
    mul_le_mul_of_nonneg_left hB30 (by positivity)
  linarith
theorem width_le_Q (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ) ^ 402) :
    ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 ≤ Q p := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hdm : (p.d : ℝ) - p.m ≤ 2 * p.m * p.B := by
    unfold Params.d; push_cast; linarith [Nat.cast_nonneg (α := ℝ) p.m]
  have h1 : ((p.d : ℝ) - p.m) * η ≤ 2 * p.m * (p.B : ℝ) ^ 403 := by
    calc ((p.d : ℝ) - p.m) * η ≤ (2 * p.m * p.B) * (p.B : ℝ) ^ 402 :=
          mul_le_mul hdm hη' hη (by positivity)
      _ = 2 * p.m * (p.B : ℝ) ^ 403 := by ring
  have h2 : (p.B : ℝ) ^ 200 ≤ (p.B : ℝ) ^ 403 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3 : (p.m : ℝ) * (p.B : ℝ) ^ 200 ≤ p.m * (p.B : ℝ) ^ 403 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hBe : (p.B : ℝ) ≤ exp p.B := by linarith [add_one_le_exp (p.B : ℝ)]
  unfold Q
  calc ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200
      ≤ 3 * p.m * (p.B : ℝ) ^ 403 := by linarith
    _ ≤ p.m * (p.B : ℝ) ^ 404 := by
        calc 3 * (p.m : ℝ) * (p.B : ℝ) ^ 403
            = p.m * (3 * (p.B : ℝ) ^ 403) := by ring
          _ ≤ p.m * (p.B * (p.B : ℝ) ^ 403) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
          _ = p.m * (p.B : ℝ) ^ 404 := by ring
    _ ≤ exp p.B * exp p.B ^ 404 :=
        mul_le_mul p.m_upper (pow_le_pow_left₀ (by positivity) hBe 404) (by positivity) (exp_pos _).le
    _ = exp (405 * (p.B : ℝ)) := by rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
    _ ≤ exp ((p.B : ℝ) ^ 50) := exp_le_exp.mpr <|
        (by nlinarith : 405 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
public def Series (α R : Type*) := Multiset α → R
namespace Series
variable {α β R : Type*} [Ring R]
public instance : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))
public def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl
theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h
public def ofCoeff (p : Multiset α → R) : Series α R := p
@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl
public instance : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum
theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl
@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]
public instance : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by apply Series.ext; intro _; simp [coeff_mul]
  mul_zero _ := by apply Series.ext; intro _; simp [coeff_mul]
  left_distrib _ _ _ := by apply Series.ext; intro _; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by apply Series.ext; intro _; simp [coeff_mul, add_mul, Multiset.sum_map_add]
public def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl
theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  apply Series.ext; intro _
  simp [coeff_mul, coeff_D, add_comm]
open Classical in
public def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by apply Series.ext; intro _; simp
  map_add' _ _ := by apply Series.ext; intro _; simp; split <;> simp
open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl
@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]
@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  apply Series.ext; intro _
  simp [coeff_D, coeff_const]
theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]
theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]
public instance : Ring (Series α R) where
  mul_assoc f g h := by
    apply Series.ext; intro s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by apply Series.ext; intro _; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by apply Series.ext; intro _; exact (coeff_mul_const _ _ _).trans (mul_one _)
@[simp]
theorem const_one : const (1 : R) = (1 : Series α R) :=
  rfl
open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl
@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _
@[simp]
theorem D_one (x : α) : D x (1 : Series α R) = 0 :=
  D_const _ _
theorem const_mul (x y : R) :
    const (x * y) = (const x : Series α R) * const y := by
  apply Series.ext; intro _
  rw [coeff_const_mul, coeff_const, coeff_const]
  split <;> simp
public def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl
theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  apply Series.ext; intro _; simp [coeff_D, coeff_pull]
@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  apply Series.ext; intro _
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl
theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  apply Series.ext; intro s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]
public def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)
variable {T : α → R}
theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl
@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]
theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc
theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)
theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]
theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  apply Series.ext; intro _; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]
theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  apply Series.ext; intro _; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]
theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  apply Series.ext; intro s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl
end Series
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
public inductive Side
  | fast
  | slow
public def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u
public def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : (Series α (Matrix C C R)) →+ (Series α (Matrix C C R)) where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by apply Series.ext; intro _; simp
  map_add' _ _ := by apply Series.ext; intro _; simp
theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl
variable (t : C → ℝ)
public def iterate (u : ℝ) (T : α → (Matrix C C R)) : ℕ → (Series α (Matrix C C R)) × (Series α (Matrix C C R))
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))
theorem coeff_iterate_empty (u : ℝ) (T : α → (Matrix C C R)) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]
public def fast (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1
public def slow (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2
public def window (a b : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  fast t a T * expo T * slow t b T
public def mark (u : ℝ) (T : α → (Matrix C C R)) (L : (Matrix C C R)) : (Series α (Matrix C C R)) :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)
public def insertWindow (a b : ℝ) (T : α → (Matrix C C R)) (x : α) : (Series α (Matrix C C R)) :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T
public structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool
variable {B : ℕ}
namespace Term
theorem ext {x y : Term B} (h1 : x.slots = y.slots) (h2 : x.pad = y.pad)
    (h3 : x.high = y.high) (h4 : x.extra = y.extra) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
public def eval (a b : ℝ) (T : Letter B → (Matrix C C R)) (e : Term B) : (Matrix C C R) :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)
public structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m
end Term
public def HasTemplate (B : ℕ) (a b : ℝ) (m k : ℕ) : Prop :=
  ∃ (s : Finset (Term B)) (c : Term B → ℤ),
    s.card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ s, Term.Bounds m k e) ∧
    (∀ e, (c e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type*} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ s, c e • e.eval t a b T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Counting ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
variable {α : Type*} [DecidableEq α] {n B : ℕ}
private def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩
private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)
theorem card_antidiagonal_le [Fintype α] {s : Multiset α} (h : s.card ≤ n) :
    s.antidiagonal.toFinset.card ≤ (n + 1) ^ Fintype.card α := by
  have ha (x : s.antidiagonal.toFinset) : x.val.1 + x.val.2 = s :=
    Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp x.property)
  have hc (x : s.antidiagonal.toFinset) : x.val.1.card ≤ n :=
    calc
      _ ≤ x.val.1.card + x.val.2.card := Nat.le_add_right _ _
      _ ≤ n := by rw [← Multiset.card_add, ha]; exact h
  let f := fun x => counts _ (hc x)
  have hi : Function.Injective f := by
    intro x y e
    have e₁ := counts_inj e
    have eq := (ha x).trans (ha y).symm
    rw [e₁] at eq
    exact Subtype.ext (Prod.ext e₁ (add_left_cancel eq))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi
theorem exists_term_finset (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    ∃ s : Finset (Term B), (∀ e, e ∈ s ↔ Term.Bounds m k e) ∧
      s.card ≤ (2 * k + 1) ^ (2 * B + 4) := by
  let P (e : Term B) := Term.Bounds m k e
  let f (x : Subtype P) :
      ((Letter B → Fin (2 * k + 1)) × Fin B × Fin (2 * k + 1) × Bool) :=
    (counts x.val.slots (by have := x.property.degree; omega),
      x.val.pad, ⟨x.val.high, by have := x.property.degree; omega⟩, x.val.extra)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Term.ext (counts_inj h.1) h.2.1 h.2.2.1 h.2.2.2)
  let := Fintype.ofInjective f hi
  refine ⟨Finset.univ.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro e
    simp [P]
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Letter.card] at h
  rw [Finset.card_map, Finset.card_univ]
  apply h.trans
  rw [show 2 * B + 4 = 2 * B + 1 + (1 + (1 + 1)) by omega, pow_add _ (2 * B + 1)]
  apply Nat.mul_le_mul_left
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Newton ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
variable {R α : Type*} [Ring R]
namespace Series
public def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0
variable {n m : ℕ} {f g : Series α R}
theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]
theorem Vanishes.sub (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f - g) := by
  intro s hs
  rw [map_sub, hf _ hs, hg _ hs, sub_self]
theorem Vanishes.add (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro s hs
  rw [map_add, hf _ hs, hg _ hs, add_zero]
theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim
theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf
theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)
theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]
theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  apply Series.ext; intro s
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]
theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih
end Series
open Series
variable {C : Type*} [Fintype C] [DecidableEq C]
variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)
theorem Series.Vanishes.cut {f : (Series α (Matrix C C R))} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]
theorem cut_fast_add_slow (n : ℕ) (f : (Series α (Matrix C C R))) :
    cut .fast t u n f + cut .slow t u n f = f := by
  apply Series.ext; intro s; ext i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all
private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n + n) ((1 - p) * x * (1 - q) - 1) := by
  have ex : x = p + q + 1 := by rw [he, sub_add_cancel]
  have e : (1 - p) * x * (1 - q) - 1 =
      p * x * q - p * (x - 1) - (x - 1) * q := by rw [ex]; noncomm_ring
  rw [e]
  exact (((hp.mul_right _).mul hq).sub (hp.mul h)).sub (h.mul hq)
private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)
private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩
@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1
@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes n (fast t u T - x) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).1]
    exact sub_self _
  have hb : Vanishes n (slow t u T - y) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).2]
    exact sub_self _
  have hc : Vanishes n (x * expo T * y - 1) :=
    fun s hs => vanish_error _ _ _ _ s (hs.trans hlt)
  have e :
      fast t u T * expo T * slow t u T - 1 =
        (fast t u T - x) * expo T * slow t u T +
        x * expo T * (slow t u T - y) + (x * expo T * y - 1) := by noncomm_ring
  rw [e]
  exact (((ha.mul_right _).mul_right _).add (hb.mul_left _)).add hc
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Packed ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window Series
public def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩
@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl
@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  apply Charge.ext <;> simp [charge]
lemma charge_add {B : ℕ} (s t : Multiset (Letter B)) :
    charge (s + t) = charge s + charge t := by
  apply Charge.ext <;> simp [charge]
public abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)
variable {p : Setup}
public def Packed (n : ℕ) (c : Charge) (f : Family p) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ))
namespace Packed
variable {c d : Charge} {n n' : ℕ} {f g : Family p}
lemma mono (hf : Packed n c f) (h : n ≤ n') : Packed n' c f :=
  fun _ hs => (hf _ hs).mono h
lemma const {x : Val p} (hx : Rep n c x) : Packed n c (fun τ => const (x τ)) := by
  intro s _
  by_cases hs : s = 0
  · simpa [hs]
  · simp only [coeff_const, if_neg hs]
    exact Rep.zero
lemma one : Packed n 0 (1 : Family p) :=
  const Rep.one
lemma expo : Packed (p := p) 1 0 (fun τ => expo τ.T) := by
  have aux (l : List (Letter p.B)) :
      Rep (p := p) 1 (charge (l : Multiset (Letter p.B))) (fun τ => (l.map τ.T).prod) := by
    induction l with
    | nil =>
      simp only [Multiset.coe_nil, charge_zero, List.map_nil, List.prod_nil]
      exact Rep.one
    | cons a l ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, charge_add]
      simp only [List.map_cons, List.prod_cons]
      apply Rep.mul _ ih
      simpa [charge] using Rep.letter (p := p) a
  intro s _
  simpa [coeff_expo] using aux s.toList
lemma sub (hf : Packed n c f) (hg : Packed n c g) (hc : 0 < c.deg) :
    Packed (n + 1) c (f - g) := by
  intro s hs
  simp only [Pi.sub_apply, map_sub]
  simp only [sub_eq_add_neg]
  exact Rep.add (by simp; omega) (hf s hs) (hg s hs).neg
lemma mul (hf : Packed n c f) (hg : Packed n d g) : Packed (n + 2) (c + d) (f * g) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simp only [Pi.mul_apply, coeff_mul_empty]
    apply Rep.mono (n := n) _ (by omega)
    simpa only [charge_zero, add_zero] using! (hf _ hs).mul (hg _ hs)
  have hpos : 0 < s.card := Multiset.card_pos.mpr h
  let pairs := s.antidiagonal
  have hcard : pairs.toFinset.card ≤ p.base :=
    calc
      _ ≤ (2 * p.k + 1) ^ Fintype.card (Letter p.B) := card_antidiagonal_le hs
      _ ≤ (2 * p.k + 1) ^ (2 * p.B + 4) :=
        Nat.pow_le_pow_right (by omega) (by rw [Letter.card]; omega)
      _ ≤ _ := le_max_right ..
  let term (ij : Multiset (Letter p.B) × Multiset (Letter p.B)) : Val p :=
    (fun τ => coeff ij.1 (f τ) * coeff ij.2 (g τ))
  have he : (fun τ => coeff s ((f * g) τ)) = ∑ ij ∈ pairs.toFinset, pairs.count ij • term ij := by
    funext τ
    rw [Pi.mul_apply, coeff_mul, Finset.sum_multiset_map_count, Finset.sum_apply]
    rfl
  rw [he]
  apply Rep.sum (by simp only [Charge.add_deg, charge_deg]; omega) hcard
  rintro ⟨i, j⟩ hij
  have hsum : i + j = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hij)
  apply Rep.nsmul
  · have hbound : i.card + j.card ≤ 2 * p.k := by rwa [← Multiset.card_add, hsum]
    rw [← hsum, charge_add, add_add_add_comm]
    exact (hf _ (by omega)).mul (hg _ (by omega))
  · calc
      _ ≤ pairs.card := Multiset.count_le_card _ _
      _ = 2 ^ s.card := Multiset.card_antidiagonal s
      _ ≤ p.base ^ (c + d + charge s).deg := by
        simp only [Charge.add_deg, charge_deg]
        have := p.base_ge
        gcongr <;> omega
lemma cut (hf : Packed n c f) (hc : 0 < c.deg) (side : Side) (u : ℝ) (offset : ℕ) :
    Packed (n + 1) c (fun τ => cut side p.t u offset (f τ)) := by
  intro s hs
  simp only [coeff_cut]
  exact (hf _ hs).masked (by simp; omega) _
lemma correct (hf : Packed n 0 f) (h : ∀ τ, coeff 0 (f τ) = 1) (side : Side) (u : ℝ) :
    Packed (n + 1) 0 (fun τ => 1 - Window.cut side p.t u 0 (f τ - 1)) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0, coeff_cut, h]
    exact Rep.one
  · simp only [map_sub, coeff_one, coeff_cut, if_neg hs0, map_zero, sub_zero, zero_sub]
    exact ((hf _ hs).masked (by simp [Multiset.card_pos.mpr hs0]) _).neg
lemma newton (p : Setup) (u : ℝ) (n : ℕ) :
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).1) ∧
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).2) := by
  induction n with
  | zero => exact ⟨one, one⟩
  | succ n ih =>
    let x : Family p := fun τ => (iterate p.t u τ.T n).1
    let y : Family p := fun τ => (iterate p.t u τ.T n).2
    let sandwich : Family p := fun τ => x τ * Series.expo τ.T * y τ
    have he : Packed (7 * n + 5) 0 sandwich := by
      simpa only [add_zero] using!
        (ih.1.mul (expo.mono (by omega))).mul (ih.2.mono (by omega))
    have he0 (τ) : coeff 0 (sandwich τ) = 1 := by simp [sandwich, x, y, coeff_iterate_empty]
    rw [show 7 * (n + 1) + 1 = 7 * n + 5 + 1 + 2 from by omega]
    constructor
    · simpa only [add_zero] using! (he.correct he0 .fast u).mul (ih.1.mono (by omega))
    · have hy : Packed (7 * n + 5 + 1) 0 y := ih.2.mono (by omega)
      simpa only [add_zero] using! hy.mul (he.correct he0 .slow u)
lemma factors (hn : 2 * p.k < 2 ^ n) (u : ℝ) :
    Packed (7 * n + 1) 0 (fun τ => fast p.t u τ.T) ∧
    Packed (7 * n + 1) 0 (fun τ => slow p.t u τ.T) := by
  obtain ⟨hx, hy⟩ := newton p u n
  constructor
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).1]
    exact hx s hs
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).2]
    exact hy s hs
lemma insert (hn : 2 * p.k < 2 ^ n) (j : Fin p.B) :
    Packed (7 * n + 11) ⟨1, 0, 1, True⟩
      (fun τ => insertWindow p.t p.a p.b τ.T (.pad j)) := by
  let shift : Charge := ⟨1, 0, 1, True⟩
  let l : Val p := fun τ => mask (fun r s => p.a ≤ p.t r - p.t s) (τ.T (.pad j))
  let w : Family p := fun τ => window p.t p.a p.b τ.T
  have hpre (u : ℝ) : Packed (7 * n + 3) 0 (fun τ => fast p.t u τ.T * Series.expo τ.T) := by
    simpa only [add_zero] using! (factors hn u).1.mul (expo.mono (by omega))
  have hw : Packed (7 * n + 5) 0 w := by
    simpa only [add_zero] using! (hpre p.a).mul ((factors hn p.b).2.mono (by omega))
  have hm (u : ℝ) : Packed (7 * n + 8) shift (fun τ => mark p.t u τ.T (l τ)) := by
    have hl : Rep 1 shift l := Rep.masked_pad j
    have h := ((hpre u).mul ((const hl).mono (by omega))).mul
      ((factors hn u).2.mono (by omega))
    rw [add_zero, zero_add] at h
    exact h.cut Nat.zero_lt_one .fast u 1
  replace hw : Packed (7 * n + 8) 0 w := hw.mono (by omega)
  have h₁ := hw.mul (hm p.b)
  have h₂ := (hm p.a).mul hw
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂ Nat.zero_lt_one
end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window Series
variable (p : Setup)
private def rounds : ℕ := p.B ^ 2
private theorem two_k_add_one_le : (2 * p.k + 1 : ℝ) ≤ Real.exp (9 * p.B) := by
  have h1 : (1 : ℝ) ≤ Real.exp p.B := Real.one_le_exp (Nat.cast_nonneg _)
  have h8 : 8 * (p.B : ℝ) + 1 ≤ Real.exp (8 * p.B) := by
    linarith [Real.add_one_le_exp (8 * (p.B : ℝ))]
  calc (2 * p.k + 1 : ℝ) = 8 * p.B * p.m + 1 := by unfold Params.k; push_cast; ring
    _ ≤ 8 * p.B * Real.exp p.B + 1 * Real.exp p.B := by
        nlinarith [p.m_upper, Nat.cast_nonneg (α := ℝ) p.B]
    _ = (8 * p.B + 1) * Real.exp p.B := by ring
    _ ≤ Real.exp (8 * p.B) * Real.exp p.B :=
        mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    _ = Real.exp (9 * p.B) := by rw [← Real.exp_add]; ring_nf
private theorem covers : 2 * p.k < 2 ^ rounds p := by
  have hB : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hR : ((2 * p.k : ℕ) : ℝ) < ((2 ^ rounds p : ℕ) : ℝ) := by
    calc ((2 * p.k : ℕ) : ℝ) < (2 * p.k + 1 : ℝ) := by push_cast; linarith
      _ ≤ Real.exp (9 * p.B) := two_k_add_one_le p
      _ = Real.exp 1 ^ (9 * p.B) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; ring_nf
      _ ≤ (4 : ℝ) ^ (9 * p.B) := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _
      _ = (2 : ℝ) ^ (18 * p.B) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (9 * p.B) = 18 * p.B by omega]
      _ ≤ (2 : ℝ) ^ (p.B ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((2 ^ rounds p : ℕ) : ℝ) := by unfold rounds; push_cast; rfl
  exact_mod_cast hR
private def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩
private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · have : (100 : ℝ) ≤ (p.B : ℝ) ^ 8 :=
        (by linarith : (100 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
      push_cast
      linarith [Real.add_one_le_exp ((p.B : ℝ) ^ 8)]
    · calc ((Fintype.card p.C ^ 2 : ℕ) : ℝ) = (Fintype.card p.C : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ Real.exp ((p.B : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.cells 2
        _ = Real.exp (2 * (p.B : ℝ) ^ 4) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        _ ≤ Real.exp ((p.B : ℝ) ^ 8) := Real.exp_le_exp.mpr <| by
            have hB4 : (2 : ℝ) ≤ (p.B : ℝ) ^ 4 :=
              (by linarith : (2 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ p.B) 4]
  · calc (((2 * p.k + 1) ^ (2 * p.B + 4) : ℕ) : ℝ)
        = (2 * p.k + 1 : ℝ) ^ (2 * p.B + 4) := by push_cast; rfl
      _ ≤ Real.exp (9 * p.B) ^ (2 * p.B + 4) :=
          pow_le_pow_left₀ (by positivity) (two_k_add_one_le p) _
      _ = Real.exp ((2 * (p.B : ℝ) + 4) * (9 * p.B)) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp ((p.B : ℝ) ^ 8) := Real.exp_le_exp.mpr <| by
          have h2 : 18 * (p.B : ℝ) + 36 ≤ (p.B : ℝ) ^ 2 := by nlinarith
          have h3 : (2 * (p.B : ℝ) + 4) * (9 * p.B) ≤ (p.B : ℝ) ^ 3 := by
            calc (2 * (p.B : ℝ) + 4) * (9 * p.B) = (18 * p.B + 36) * p.B := by ring
              _ ≤ (p.B : ℝ) ^ 2 * p.B := mul_le_mul_of_nonneg_right h2 (by linarith)
              _ = (p.B : ℝ) ^ 3 := by ring
          exact h3.trans (pow_le_pow_right₀ (by linarith) (by decide))
private theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  calc ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ)
      = (p.base : ℝ) ^ (7 * rounds p + 13) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 8) ^ (7 * rounds p + 13) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (base_bound p) _
    _ = Real.exp ((7 * (p.B : ℝ) ^ 2 + 13) * (p.B : ℝ) ^ 8) := by
        rw [← Real.exp_nat_mul]; unfold rounds; push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) := Real.exp_le_exp.mpr <| by
        have h1 : 7 * (p.B : ℝ) ^ 2 + 13 ≤ (p.B : ℝ) ^ 8 :=
          (by nlinarith : 7 * (p.B : ℝ) ^ 2 + 13 ≤ (p.B : ℝ) ^ 3).trans
            (pow_le_pow_right₀ (by linarith) (by decide))
        calc (7 * (p.B : ℝ) ^ 2 + 13) * (p.B : ℝ) ^ 8
            ≤ (p.B : ℝ) ^ 8 * (p.B : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (p.B : ℝ) ^ 16 := by ring
private theorem leaves_bound :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hk : ((2 * p.k : ℕ) : ℝ) ≤ Real.exp (9 * p.B) := by
    have := two_k_add_one_le p; push_cast; linarith
  calc ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ)
      = ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) * ((2 * p.k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) * Real.exp (9 * p.B) :=
        mul_le_mul (capacity p) hk (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((p.B : ℝ) ^ 16 + 9 * p.B) := (Real.exp_add ..).symm
    _ ≤ Real.exp ((p.B : ℝ) ^ 30) := Real.exp_le_exp.mpr <| by
        have h1 : 9 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 16 :=
          (by nlinarith : 9 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
            (pow_le_pow_right₀ (by linarith) (by decide))
        calc (p.B : ℝ) ^ 16 + 9 * p.B ≤ 2 * (p.B : ℝ) ^ 16 := by linarith
          _ ≤ (p.B : ℝ) * (p.B : ℝ) ^ 16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (p.B : ℝ) ^ 17 := by ring
          _ ≤ (p.B : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith) (by decide)
private theorem mass_bound :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  calc ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ)
      = ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ^ (2 * p.k) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) ^ (2 * p.k) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (capacity p) _
    _ = Real.exp (((2 * p.k : ℕ) : ℝ) * (p.B : ℝ) ^ 16) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (p.m * (p.B : ℝ) ^ 30) := Real.exp_le_exp.mpr <| by
        have h1 : 8 * (p.B : ℝ) ^ 17 ≤ (p.B : ℝ) ^ 30 := by
          calc 8 * (p.B : ℝ) ^ 17 ≤ p.B * (p.B : ℝ) ^ 17 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (p.B : ℝ) ^ 18 := by ring
            _ ≤ (p.B : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith) (by decide)
        calc ((2 * p.k : ℕ) : ℝ) * (p.B : ℝ) ^ 16
            = (p.m : ℝ) * (8 * (p.B : ℝ) ^ 17) := by unfold Params.k; push_cast; ring
          _ ≤ (p.m : ℝ) * (p.B : ℝ) ^ 30 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
private theorem tail (extra : Bool) :
    Rep (p := p) 1 ⟨1, 0, 0, False⟩ (fun τ => if extra then τ.T .bit else 1) := by
  cases extra
  · exact Rep.one.weaken (by simp) (by simp) rfl id
  · exact Rep.letter .bit
private theorem rep_term (e : Term p.B) (h : Term.Bounds p.m p.k e) :
    Rep (7 * rounds p + 11) (total p) (fun τ => e.eval p.t p.a p.b τ.T) := by
  obtain ⟨deg, scaled, cost⟩ := h
  let bits := Multiset.replicate e.high (Letter.bit (B := p.B))
  have hbits : charge bits = ⟨e.high, 0, 0, False⟩ := by
    apply Charge.ext <;> simp [bits, charge]
  have ins := Packed.insert (covers p) e.pad e.slots (by omega)
  have high := (Packed.factors (covers p) p.b).1 bits (by simp [bits]; omega)
  rw [hbits, zero_add] at high
  have core := ins.mul (high.mono (by omega))
  refine (core.mul ((tail p e.extra).mono (by omega))).weaken ?_ ?_ ?_ ?_
  · simp [total]; omega
  · simpa [charge, total, Params.d] using cost
  · simpa [charge, total, Params.d, add_comm] using scaled
  · simp
private theorem solve
    (ht : HasTemplate.{0, 0} p.t p.B p.a p.b p.m p.k) :
    ∃ f, IsCorrection p.toParams p.t f := by
  obtain ⟨s, c, hcard, hb, hc, hcand⟩ := ht
  have hd : 0 < (total p).deg := by
    change 0 < 2 * p.k
    have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
    unfold Params.k; positivity
  have hr : Rep (p := p) (7 * rounds p + 13) (total p)
      (∑ e ∈ s, c e • (fun τ => e.eval p.t p.a p.b τ.T)) := by
    apply Rep.sum hd (hcard.trans (le_max_right ..))
    intro e he
    apply (rep_term p e (hb _ he)).zsmul
    apply (hc e).trans
    change 2 ^ (12 * p.k) ≤ p.base ^ (2 * p.k)
    rw [show 12 * p.k = 6 * (2 * p.k) from by omega, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide) p.base_ge) _
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, {
    deg := hf.deg
    cost := hf.cost
    homogeneous := hf.homogeneous
    leaves := (Nat.cast_le.mpr hf.leaves).trans (leaves_bound p)
    mass := (Nat.cast_le.mpr hf.mass).trans (mass_bound p)
    forces := hf.forces trivial
    criterion := ?_
  }⟩
  intro R _ T
  have he := hf.eq { R, T }
  simp only [Finset.sum_apply, Pi.smul_apply] at he
  rw [he]
  exact hcand T
theorem of_template
    (template : ∀ {C : Type} [Fintype C] [DecidableEq C] {t : C → ℝ} {a b : ℝ}
      {B m k : ℕ},
      0 < m → 0 < B → k = 4 * m * B → 0 < a → a ≤ b →
      (∀ i j, t i - t j < 2 * (m : ℝ) * B * b) →
      HasTemplate.{0, 0} t B a b m k) :
    FormulaThm := by
  intro p C _ _ t cells span
  apply solve { p with C, t, cells, span }
  change HasTemplate t p.B p.a p.b p.m p.k
  have hq : 0 < p.q := lt_of_lt_of_le (by decide) p.q_lower
  have hB : 0 < p.B := hq.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
  apply template
  · exact hm
  · exact hB
  · rfl
  · unfold Params.a Params.k; positivity
  · have ha : 0 < p.a := by unfold Params.a Params.k; positivity
    have hb : p.b = 100 * p.a := by unfold Params.a Params.b; ring
    linarith
  · intro i j
    refine (span _ _).trans_lt ?_
    unfold Params.b Params.k
    push_cast
    have hEq : 2 * (p.m : ℝ) * p.B * (10 / (p.q * (4 * p.m * p.B))) = 5 / p.q := by
      field_simp; ring
    rw [hEq]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Slope ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {α R : Type*} [Ring R]
namespace Series
variable {ι : Type*} [AddCommMonoid ι]
public def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)
variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}
theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)
theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _
variable [SetLike.GradedMonoid G]
theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)
theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)
theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg
theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s
theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList
end Series
variable {C : Type*}
public def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)
theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'
public def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup (Matrix C C R) where
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne)
  add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM
theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : (Matrix C C R)}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)
variable [Fintype C] [DecidableEq C]
public instance (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, if_neg hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))
public abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Graded (slope side t u) Multiset.cardHom n f
theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim
theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)
theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  apply Series.ext; intro s; ext i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact if_pos (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)
theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f
theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f
variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)
public def fastFactor : (Series α (Matrix C C R)) := expo T * slow t u T
public def slowFactor : (Series α (Matrix C C R)) := fast t u T * expo T
theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]
theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)
theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..
theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])
theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]
private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩
theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s
theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s
theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)
theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Cancellation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)
theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..
theorem window_eq_slow :
    window t a b T = slowFactor t a T * slow t b T := rfl
theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]
theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]
theorem window_mul_slowFactor :
    window t a b T * slowFactor t b T = slowFactor t a T := by
  rw [window_eq_slow, mul_assoc, slow_mul_slowFactor, mul_one]
theorem slow_mul_window :
    slow t a T * window t a b T = slow t b T := by
  rw [window_eq_slow, ← mul_assoc, slow_mul_slowFactor, one_mul]
public def X : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
public def Y : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
theorem X_apply (L : (Matrix C C R)) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl
theorem Y_apply (L : (Matrix C C R)) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl
variable {u a b}
theorem X_mask (h : a ≤ u) (L : (Matrix C C R)) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h
theorem Y_mask (h : u ≤ b) (L : (Matrix C C R)) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)
variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc
theorem insertion :
    X t u T (T x) = fast t u T * D x (fastFactor t u T) ∧
    Y t u T (T x) = D x (slowFactor t u T) * slow t u T := by
  have hf : OnSide .fast t u 1 (fast t u T * D x (fastFactor t u T)) :=
    (onSide_fast t u T).mul_left ((onSide_fastFactor t u T).derivative x)
  have hs : OnSide .slow t u 1 (D x (slowFactor t u T) * slow t u T) :=
    ((onSide_slowFactor t u T).derivative x).mul_right (onSide_slow t u T)
  have h : fast t u T * D x (expo T) * slow t u T =
      fast t u T * D x (fastFactor t u T) + D x (slowFactor t u T) * slow t u T := by
    rw [factorization t u, D_mul, mul_add, add_mul, ← mul_assoc _ (fastFactor t u T),
      fast_mul_fastFactor, one_mul, mul_assoc, mul_assoc, slowFactor_mul_slow, mul_one]
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, h, map_add, hf.cut_eq,
      hs.cut_fast, add_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, h, map_add,
      hf.cut_slow, hs.cut_eq, zero_add]
theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(insertion t b hc x).1, (insertion t a hc x).1, ← mul_assoc, window_mul_fast,
    ← fastFactor_mul_window t a b T, D_mul, mul_add, ← mul_assoc, ← mul_assoc,
    fast_mul_fastFactor, one_mul, add_sub_cancel_left]
theorem D_window_slow :
    D x (window t a b T) =
      Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x) := by
  rw [(insertion t a hc x).2, (insertion t b hc x).2, mul_assoc, slow_mul_window,
    ← window_mul_slowFactor t a b T, D_mul, add_mul, mul_assoc, mul_assoc,
    slowFactor_mul_slow, mul_one, add_sub_cancel_right]
theorem window_multilinear (s : Multiset α) :
    ∃ h : (Matrix C C R) →+ (Matrix C C R), ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : (Matrix C C R) →+ (Series α (Matrix C C R)) :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩
variable {a b}
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Credit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (u a b : ℝ)
section
variable {T : α → Matrix C C R}
section
variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)
theorem pull_cut (side : Side) (n : ℕ) (f : (Series α (Matrix C C R))) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  apply Series.ext; intro _; simp [coeff_cut, coeff_pull]
include hc
theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]
theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  apply Series.ext; intro s
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]
theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  apply Series.ext; intro s
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]
theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]
end
public def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup (Matrix C C R) := p.grade d.1 d.2
public instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem
public abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Graded (pathGrade p) (Multiset.cardHom.prod c) d f
variable {p : Pot C R} {c : Multiset α →+ ℕ}
theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x
theorem scored_cut {f : (Series α (Matrix C C R))} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)
variable (he : Scored p c 0 (expo T))
include he
private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩
theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s
theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s
theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)
theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he
theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)
variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))
private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]
end
private structure Color (p : Pot C R) (pool : Set (Matrix C C R)) where
  val : (Matrix C C R)
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool
variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)
include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Span ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
universe u v
open Series
public structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e
namespace Series
variable {α R : Type*} [Ring R]
theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]
end Series
namespace Problem
variable {C : Type u} (q : Problem C)
public def d : ℕ := 2 * q.m * q.B
theorem k_eq : q.k = 2 * q.d := q.hk'
variable [Fintype C] [DecidableEq C]
public structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p
public noncomputable instance _inst_test_ring {C : Type u} {q : Problem C} [Fintype C] [DecidableEq C] (t : Test q) : Ring t.R := t.ring
public abbrev Family := (x : q.Test) → Matrix C C x.R
public def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))
public def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x
variable {q}
variable {f g : q.Family} {n : ℕ}
theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)
theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩
theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]
theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩
theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]
theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)
theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)
theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
section
variable {B : ℕ}
private def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)
variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)
private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]
private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']
private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']
private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)
private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]
private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]
private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]
end
variable (q)
private def batch : Multiset (Fin q.B) := (2 * q.m) • Finset.univ.val
omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]
omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]
public def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x
private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]
private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  ·
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  ·
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))
private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h
private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  ·
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by simp)
  ·
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost
end Problem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
universe u v
open Series
variable {C : Type u} [Fintype C] [DecidableEq C]
namespace Problem
noncomputable section
variable (q : Problem C)
private def bit : q.Family :=
  fun x => x.T .bit
private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem
private def H (i j : ℕ) : q.Family :=
  fun x => coeff (Multiset.replicate i .bit)
    ((D .bit)^[j] (fast q.t q.a x.T) * expo x.T)
private def f (i j : ℕ) : q.Family := q.H i j * q.bit
private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl
private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl
private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]
private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]
private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]
private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl
private theorem good_slow (i n : ℕ) (hi : q.k ≤ i) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (q.hk.trans_le hi).ne' huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)
private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) := by
  induction i generalizing j with
  | zero => exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))
private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))
private theorem good_f (i j n : ℕ) (h : i + j + n + 1 = 2 * q.k) :
    q.Good (6 * q.k + n) (q.f i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : q.k ≤ i
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))
private theorem good_bit : q.Good (12 * q.k) q.bit := by
  have := q.hk
  apply ((good_f q 0 0 (2 * q.k - 1) (by omega)).mono (n' := 12 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]
private theorem to_template (hcard : q.terms.card ≤ (2 * q.k + 1) ^ (2 * q.B + 4)) :
    HasTemplate.{u, v} q.t q.B q.a q.b q.m q.k := by
  obtain ⟨c, hc, herr⟩ := good_bit.{u, v} q
  refine ⟨q.terms, c, hcard, fun e => (q.mem_terms e).mp, hc, ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h
end
end Problem
theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    HasTemplate t B a b m k := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨terms, hmem, hcard⟩ := exists_term_finset m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm, terms
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology NumberField
noncomputable section
public structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s
public def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]
lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))
namespace IsContinuation
variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg
theorem eq_of_agrees (hf : Differentiable ℂ f)
    (hf' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta K s) : g = f := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hg.entire.analyticAt z)
    (fun z _ ↦ hf.analyticAt z) (z₀ := 2)
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.eqOn z hz, hf' z hz]
theorem unique (hf : IsContinuation K f) : g = f :=
  hg.eq_of_agrees hf.entire hf.eqOn
theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)
theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt
theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt
theorem order_one : meromorphicOrderAt (meromorphicZeta g) 1 = ↑(-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (hg.meromorphicOn 1 (Set.mem_univ _))]
  refine ⟨g, hg.entire.analyticAt 1, hg.one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
  rw [meromorphicZeta, div_eq_mul_inv, mul_comm, smul_eq_mul, zpow_neg, zpow_one]
theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤ :=
  hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) (by simp [hg.order_one])
theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hg.order_one, iff_false_intro hg.one_ne_zero]
    simp
  · rw [lt_iff_le_and_ne, and_iff_right (hg.analyticAt hs).meromorphicOrderAt_nonneg,
      ne_comm, Ne, (hg.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff,
      not_ne_iff, meromorphicZeta_zero_iff hs]
end IsContinuation
theorem dedekindZeta_meromorphicContinuation :
  ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g →
    (∀ h, IsContinuation K h → g = h) ∧
    let f := fun s : ℂ => g s / (s - 1)
    MeromorphicNFOn f Set.univ ∧
    (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
    meromorphicOrderAt f 1 = ↑(-1 : ℤ) ∧
    (∀ s, s ≠ 1 → AnalyticAt ℂ f s) ∧
    (∀ s, 0 < meromorphicOrderAt f s ↔ g s = 0) :=
  fun _ _ _ _ hg =>
    ⟨fun _ => hg.unique, fun s _ => hg.meromorphicNFAt s, fun _ => hg.meromorphicZeta_eq,
      hg.order_one, fun _ => hg.analyticAt, fun _ => hg.order_pos_iff⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
open Filter MeasureTheory Metric Set Topology
variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
theorem hasDerivAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    HasDerivAt (fun z => ∫ w, f z w ∂μ) (∫ w, deriv (f · w) x ∂μ) x := by
  have hx := mem_of_mem_nhds hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hi (z : ℂ) (hz : z ∈ s) : Integrable (f z) μ :=
    hb.mono' (hm z hz) (h.mono fun _ hw => (hw z hz).2)
  rw [hasDerivAt_iff_tendsto_slope]
  have sp : s ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds hs
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun z w => slope (f · w) x z)
    (f := fun w => deriv (f · w) x) (l := 𝓝[≠] x)
    _ ?_ ?_ ((hb.add hb).div_const r) ?_).congr' ?_
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module]
    exact ((hm _ hz).sub (hm _ hx)).const_smul ((z - x)⁻¹)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
      with z hz (hne : z ≠ x)
    filter_upwards [h] with w hw
    rw [slope_def_module, norm_smul, norm_inv, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      inv_mul_le_iff₀ (dist_pos.mpr hne), mul_comm (dist z _)]
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := (f · w))
      (fun y hy => (hw y (hrs hy)).1.differentiableWithinAt) ?_ hz
    intro y hy
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hw y (hrs hy)).2 (hw x hx).2)
  · exact h.mono fun _ hw => hasDerivAt_iff_tendsto_slope.mp (hw x hx).1.hasDerivAt
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module, integral_smul, integral_sub (hi _ hz) (hi _ hx)]
theorem differentiableAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    DifferentiableAt ℂ (fun z => ∫ w, f z w ∂μ) x :=
  (hasDerivAt_integral hs hm hb h).differentiableAt
end OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Shares ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base
namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}
theorem ext {a b : Shares ι x} (h1 : a.base = b.base) (h2 : a.part = b.part) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl
public instance [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => if_neg h), if_pos rfl]
public instance [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty
end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Kernel ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]
open scoped Classical in
public structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
variable {q e : ℕ} [Fact q.Prime]
section Naturality
variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)
private def via (g : WittVector q R →+* S) (f : (TruncatedWittVector q e) R → S)
    (h : ∀ x, f (truncate e x) = g x) : (TruncatedWittVector q e) R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]
public def map (f : R →+* S) : (TruncatedWittVector q e) R →+* (TruncatedWittVector q e) S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)
@[simp]
theorem coeff_map (f : R →+* S) (x : (TruncatedWittVector q e) R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl
private theorem pow_zero [CharP R q] : (q : (TruncatedWittVector q e) R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne
variable (q e) in
public def teich : R →*₀ (TruncatedWittVector q e) R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
@[simp]
theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]
end Naturality
section Approximation
variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)
private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩
private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']
include b in
variable (e) in
private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ (TruncatedWittVector q e) R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* (TruncatedWittVector q e) R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl
end Approximation
variable (q e) in
theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ (TruncatedWittVector q e) (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]
public structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc
variable (q e) in
theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨{ grid := Finset.univ.image f
            card := ?_
            unit_pow := ?_
            enc := (map f).toAddMonoidHom.comp b.toAddMonoidHom
            injective := ?_
            inside := ?_
            covers := ?_ }⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne f h)
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _ this, map_one]
  · intro x y h
    change map f (b x) = map f (b y) at h
    apply b.injective
    ext i
    apply f.injective
    rw [← coeff_map, h, coeff_map]
  · intro x i
    change (map f (b x)).coeff i ∈ _
    rw [coeff_map]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), ?_⟩
    change map f (b _) = y
    rw [AddEquiv.apply_symm_apply]
    ext i
    rw [coeff_map, TruncatedWittVector.coeff_mk, hx]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Signal ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public abbrev Signal (R L X : Type) [CommRing R] := L → MvPolynomial X R
namespace Signal
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
public def C : (L → R) →ₐ[R] Signal R L X :=
  AlgHom.pi fun l =>
    (Algebra.ofId R (MvPolynomial X R)).comp (Pi.evalAlgHom R _ l)
theorem C_apply (f : L → R) (l : L) :
    C (X := X) f l = MvPolynomial.C (f l) := rfl
public def var (x : X) : Signal R L X := fun _ => MvPolynomial.X x
theorem var_apply (x : X) (l : L) :
    var (R := R) x l = MvPolynomial.X x := rfl
public def rename (f : X → Y) : Signal R L X →ₐ[R] Signal R L Y :=
  AlgHom.pi fun l => (MvPolynomial.rename f).comp (Pi.evalAlgHom R _ l)
theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl
public def map (f : R →+* S) : Signal R L X →+* Signal S L X :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)
theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl
public def comap (f : L' → L) : Signal R L X →ₐ[R] Signal R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)
theorem comap_apply (f : L' → L) (z : Signal R L X) (l : L') :
    comap f z l = z (f l) := rfl
@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]
theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _
theorem map_rename (f : X → Y) (g : R →+* S) (z : Signal R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => MvPolynomial.map_rename _ _ _
theorem comap_rename (f : X → Y) (g : L' → L) (z : Signal R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl
@[simp]
theorem rename_C (f : X → Y) (z : L → R) : rename f (C z) = C z :=
  funext fun _ => MvPolynomial.rename_C _ _
@[simp]
theorem rename_var (f : X → Y) (x : X) :
    rename (R := R) (L := L) f (var x) = var (f x) :=
  funext fun _ => MvPolynomial.rename_X _ _
@[simp]
theorem map_C (f : R →+* S) (z : L → R) : map (X := X) f (C z) = C (f ∘ z) :=
  funext fun _ => MvPolynomial.map_C _ _
@[simp]
theorem map_var (f : R →+* S) (x : X) : map (L := L) f (var x) = var x :=
  funext fun _ => MvPolynomial.map_X _ _
@[simp]
theorem comap_C (f : L' → L) (z : L → R) : comap (X := X) f (C z) = C (z ∘ f) := rfl
@[simp]
theorem comap_var (f : L' → L) (x : X) : comap (R := R) f (var x) = var x := rfl
public def lin {ι : Type} [Fintype ι] (a : ι → R) (z : ι → Signal R L X) : Signal R L X :=
  ∑ i, a i • z i
@[simp]
theorem rename_lin {ι : Type} [Fintype ι] (f : X → Y)
    (a : ι → R) (z : ι → Signal R L X) :
    rename f (lin a z) = lin a (fun i => rename f (z i)) := by
  simp [lin]
end Signal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Weight ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public abbrev BoseWeight (R L X : Type) [CommRing R] := L → MvPowerSeries X R
namespace BoseWeight
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
public def rename [Finite X] (f : X → Y) : BoseWeight R L X →ₐ[R] BoseWeight R L Y :=
  AlgHom.pi fun l => (MvPowerSeries.rename f).comp (Pi.evalAlgHom R _ l)
theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl
public def map (f : R →+* S) : BoseWeight R L X →+* BoseWeight S L X :=
  RingHom.pi fun l => (MvPowerSeries.map f).comp (Pi.evalRingHom _ l)
theorem map_apply (f : R →+* S) (z : BoseWeight R L X) (l : L) :
    map f z l = MvPowerSeries.map f (z l) := rfl
public def comap (f : L' → L) : BoseWeight R L X →ₐ[R] BoseWeight R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)
theorem comap_apply (f : L' → L) (z : BoseWeight R L X) (l : L') :
    comap f z l = z (f l) := rfl
@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]
theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _
theorem map_rename [Finite X] (f : X → Y) (g : R →+* S) (z : BoseWeight R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => (MvPowerSeries.rename_map _ _ _).symm
theorem comap_rename [Finite X] (f : X → Y) (g : L' → L) (z : BoseWeight R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl
public def prod [Finite X] [Finite Y] (w : BoseWeight R L X) (u : BoseWeight R L' Y) :
    BoseWeight R (L × L') (X ⊕ Y) :=
  comap Prod.fst (rename Sum.inl w) * comap Prod.snd (rename Sum.inr u)
@[simp]
theorem prod_one_one [Finite X] [Finite Y] :
    prod (R := R) (L := L) (L' := L') (X := X) (Y := Y) 1 1 = 1 := by
  simp [prod]
end BoseWeight
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
public abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)
public structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d
namespace Word
variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}
public instance : CoeFun (Word n d) (fun _ => Fin n → D) := ⟨Word.val⟩
theorem ext {a b : Word n d} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr
  exact funext h
@[simp] theorem sum_eq_simp (a : Word n d) : ∑ i, a.val i = d := a.sum_eq
theorem le [PartialOrder D] [CanonicallyOrderedAdd D] (a : Word n d) (i : Fin n) :
    a i ≤ d :=
  (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ a j)) (Finset.mem_univ i)).trans_eq a.sum_eq
private theorem finite [PartialOrder D] [CanonicallyOrderedAdd D] [LocallyFiniteOrderBot D] :
    Finite (Word n d) :=
  .of_injective (fun a i => (⟨a i, a.le i⟩ : Set.Iic d)) <|
    fun _ _ h => ext (fun i => congrArg Subtype.val (congrFun h i))
public instance {d : ℕ} : Finite (Word n d) := finite
public instance {X I : Type*} {d : Deg X I} : Finite (Word n d) := by
  classical
  exact finite
public def prodEquiv {D' : Type*} [AddCommMonoid D'] (n : ℕ) (d : D × D') :
    Word n d ≃ (Word n d.1 × Word n d.2) where
  toFun a :=
    (⟨fun i => (a i).1, by rw [← Prod.fst_sum, sum_eq]⟩,
     ⟨fun i => (a i).2, by rw [← Prod.snd_sum, sum_eq]⟩)
  invFun p :=
    ⟨fun i => (p.1 i, p.2 i), Prod.ext
      (by rw [Prod.fst_sum]; exact sum_eq _)
      (by rw [Prod.snd_sum]; exact sum_eq _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def axesEquiv {I : Type*} [Finite I] (n : ℕ) (d : I →₀ D) :
    Word n d ≃ ((j : I) → Word n (d j)) where
  toFun a j := ⟨fun i => a i j, by rw [← Finsupp.finsetSum_apply, sum_eq]⟩
  invFun p :=
    ⟨fun i => Finsupp.equivFunOnFinite.symm (fun j => p j i), Finsupp.ext fun j =>
      by simp [Finsupp.finsetSum_apply]⟩
  left_inv a := ext fun i => by simp
  right_inv p := by ext; simp
end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Count ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open Filter Real Asymptotics
open scoped Topology
variable {X I : Type*} [DecidableEq X] [DecidableEq I]
private theorem block_count (x : X →₀ ℕ) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • x)).card / n) atTop (𝓝 0) := by
  have h (i) (hi : i ∈ x.support) :
      Tendsto (fun n : ℕ => log (x i * (n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => x i * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.const_mul_atTop
        (by have := Finsupp.mem_support_iff.mp hi; positivity)
    apply IsLittleO.tendsto_div_nhds_zero
    apply (isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO
    refine ((isBigO_refl _ _).const_mul_left _).add
      (isLittleO_const_left.mpr (.inr ?_)).isBigO
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_finsetSum x.support h
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finsupp.card_Iic, Finsupp.support_smul_eq hn.ne', Nat.cast_prod]
  simp only [Nat.card_Iic, Finsupp.smul_apply, smul_eq_mul, mul_comm n, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  rw [log_prod (by intros; positivity)]
  simp only [div_eq_mul_inv, Finset.sum_mul]
theorem count (d : Deg X I) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • d)).card / n) atTop (𝓝 0) := by
  have h := (block_count d.1).add (block_count d.2)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  have e : Finset.Iic (n • d) = Finset.Iic (n • d.1) ×ˢ Finset.Iic (n • d.2) := by
    ext
    simp only [Finset.mem_Iic, Finset.mem_product]
    rfl
  rw [e, Finset.card_product, Nat.cast_mul, log_mul, add_div]
  all_goals
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, Finset.mem_Iic.mpr le_rfl⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Geometric ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
open Real Filter
open scoped Topology
variable {n : ℕ}
theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]
theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)
theorem hasSum_card (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    HasSum (fun d : ℕ => Nat.card (Word n d) * q ^ d) ((1 / (1 - q)) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [card, show ∀ d, m.succ + d - 1 = d + m from by omega, Nat.choose_symm_add]
  rw [div_pow, one_pow]
  exact hasSum_choose_mul_geometric_of_norm_lt_one m (by rwa [norm_of_nonneg hq₀])
theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n :=
  le_hasSum (hasSum_card hn hq₀ hq) d (fun _ _ => by positivity)
theorem sharp_card_weight {q B : ℝ} (hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  have hid : Tendsto (fun x => x) (𝓝[<] q) (𝓝 q) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (tendsto_const_nhds.div (tendsto_const_nhds.sub hid)
    (sub_ne_zero.mpr hq.ne'))
  filter_upwards [Ioo_mem_nhdsLT hq₀] with x ⟨hx₀, hx⟩
  by_contra! hlt
  obtain ⟨m, _, hm⟩ := exists_nat_pow_near (le_max_left 1 (1 - x / q)⁻¹)
    ((one_lt_div₀ hB).mpr hlt)
  rw [div_pow, lt_div_iff₀' (by positivity)] at hm
  refine hm.not_ge (le_trans (b := B ^ (m + 1) * (1 - x / q)⁻¹) ?_ ?_)
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hs := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq₀).mpr hx)
    refine hasSum_le (fun d => ?_) (hasSum_card hn hx₀.le (hx.trans hq)) (hs.mul_left _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ hn d) (by positivity))
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq₀.ne']
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => sharp_card_weight (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)
namespace LocalData
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)
public def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p
theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)
public def coeff (j : ℕ) : K := D.pi ^ j / j.factorial
section
variable [CharZero K]
public def exp (n : ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)
theorem coeff_exp (n j : ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring
variable [Fact p.Prime]
theorem pi_ne_zero : D.pi ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
theorem s_ne_zero : D.s ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
end
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open PowerSeries
open scoped MvPowerSeries.WithPiTopology
private lemma nonarch_of_linear (A : Type*) [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] : NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.mp hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, h⟩
private lemma sum_mul {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [IsLinearTopology A A] [T2Space A]
    {f g : PowerSeries A} {s t u : A}
    (sf : HasSum (fun n => coeff n f) s) (sg : HasSum (fun n => coeff n g) t)
    (su : HasSum (fun n => coeff n (f * g)) u) : u = s * t := by
  have := nonarch_of_linear A
  have h := sf.summable.mul_of_nonarchimedean sg.summable
  rw [← su.tsum_eq, ← sf.tsum_eq, ← sg.tsum_eq,
    sf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg.summable h]
  simp only [coeff_mul]
variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}
private lemma exp_sum [UniformSpace R] [DiscreteUniformity R]
    {f : MvPowerSeries σ R} (hf : HasSubst f) :
    HasSum (fun n => coeff n (rescale f (exp (MvPowerSeries σ R))))
      (subst f (exp R)) := by
  rw [← coe_substAlgHom hf, substAlgHom_eq_aeval]
  convert! hasSum_aeval hf.hasEval (exp R) using 1
  ext n : 1
  rw [coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    Algebra.smul_def, mul_comm]
theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  apply sum_mul (f := rescale f (exp (MvPowerSeries σ R)))
    (g := rescale g (exp (MvPowerSeries σ R))) (exp_sum hf) (exp_sum hg)
  rw [exp_mul_exp_eq_exp_add]
  exact exp_sum (hf.add hg)
omit [Algebra ℚ R] in
theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Integral ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open MvPowerSeries
variable {K σ : Type*} [Field K]
public def IntegralSeries (v : AbsoluteValue K ℝ) (x : MvPowerSeries σ K) : Prop :=
  ∀ d, v (coeff d x) ≤ 1
namespace IntegralSeries
variable {v : AbsoluteValue K ℝ} {x y : MvPowerSeries σ K}
lemma one : IntegralSeries v (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp
private lemma sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {f : ι → K} (s : Finset ι)
    (h : ∀ i, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simp) (fun i _ => h i)
lemma mul (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (hy : IntegralSeries v y) :
    IntegralSeries v (x * y) := by
  classical
  intro d
  rw [coeff_mul]
  refine sum_le_one hv _ fun _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hx _)).trans (hy _)
lemma pow (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (n : ℕ) :
    IntegralSeries v (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx
lemma smul (hx : IntegralSeries v x) {a : K} (ha : v a ≤ 1) :
    IntegralSeries v (a • x) := by
  intro d
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans (hx _)
lemma rename [Finite σ] {τ : Type*} (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (e : σ → τ) : IntegralSeries v (rename e x) := by
  intro d
  rw [coeff_rename]
  exact sum_le_one hv _ fun _ => hx _
lemma univariate {f : PowerSeries K} :
    IntegralSeries v f ↔ ∀ n, v (PowerSeries.coeff n f) ≤ 1 := by
  refine ⟨fun h n => h _, fun h d => ?_⟩
  rw [show d = Finsupp.single () (d ()) by ext; simp]
  exact h _
lemma subst (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (hx' : PowerSeries.HasSubst x) {f : PowerSeries K} (hf : IntegralSeries v f) :
    IntegralSeries v (PowerSeries.subst x f) := by
  intro d
  rw [PowerSeries.coeff_subst hx', finsum_eq_sum _ (PowerSeries.coeff_subst_finite hx' f d)]
  refine sum_le_one hv _ fun i => ?_
  rw [smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (univariate.mp hf i)).trans (hx.pow hv i d)
end IntegralSeries
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {p : ℕ}
section
variable {K : Type*} [Field K]
lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩
variable [hp : Fact p.Prime]
lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]
end
variable [hp : Fact p.Prime]
public def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial
lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj).le
lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  rw [← padicValNat_mul_div_factorial (p := p) j, padicValNat_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith
lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 :=
        add_le_add (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]
variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)
lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]
lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]
lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring
lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.ArtinHasse ===
section
noncomputable section
open PowerSeries
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime]
section Criterion
private lemma coeff_mul_leading {K : Type*} [CommRing K] (n : ℕ) (f g : PowerSeries K)
    (hz : ∀ i < n, coeff i f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hij hn
    have hij : i + j = n := by simpa using hij
    rw [hz, zero_mul]
    simp only [Ne, Prod.mk.injEq] at hn
    omega
private lemma expand_zmod (f : PowerSeries (ZMod p)) :
    expand p hp.out.ne_zero f = f ^ p := by
  have h : map (frobenius (ZMod p) p) (expand p hp.out.ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at h
  exact h
private lemma coeff_error {K : Type*} [CommRing K] {f g t : PowerSeries K}
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * g = f ^ p)
    {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i (f - t) = 0) :
    coeff n (expand p hp.out.ne_zero t * g - t ^ p) = coeff n (f - t) * p := by
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (expand p hp.out.ne_zero (f - t)) = 0 := by
    rw [coeff_expand]
    exact ite_eq_right_iff.mpr fun _ =>
      hl _ ((Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self hn hp.out.one_lt))
  have h : coeff n (expand p hp.out.ne_zero (f - t) * g) = 0 := by
    rw [coeff_mul_leading _ _ _ (fun i hi => hz i hi.le), hz n le_rfl, zero_mul]
  rw [map_sub, sub_mul, heq, map_sub, sub_eq_zero] at h
  have ht : constantCoeff t = 1 := by
    symm
    simpa [sub_eq_zero, h0] using hl 0 hn
  rw [map_sub, ← h, ← map_sub, ← (Commute.all f t).mul_geom_sum₂,
    coeff_mul_leading _ _ _ hl]
  simp [h0, ht]
private theorem dwork {K A : Type*} [Field K] [CharZero K] [CommRing A]
    (φ : A →+* K) (r : A →+* ZMod p)
    (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    {f : PowerSeries K} {g : PowerSeries A}
    (hg : map r g = 1)
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * map φ g = f ^ p)
    (n : ℕ) :
    ∃ a, φ a = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, by simp [h0]⟩
    let t : PowerSeries A := mk fun i => if hi : i < n then (ih i hi).choose else 0
    have ht (i) (hi : i < n) : coeff i (f - map φ t) = 0 := by
      simp only [map_sub, coeff_map, t, coeff_mk, dif_pos hi, (ih i hi).choose_spec, sub_self]
    let E := expand p hp.out.ne_zero t * g - t ^ p
    have hE : map r E = 0 := by
      rw [show E = _ - _ from rfl, map_sub, map_mul, hg, map_pow, map_expand, expand_zmod,
        mul_one, sub_self]
    obtain ⟨a, ha⟩ := hr (coeff n E) (by rw [← coeff_map, hE, map_zero])
    refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero) ?_⟩
    calc
      _ = coeff n (map φ E) := by rw [coeff_map, ha, map_mul, map_natCast]
      _ = _ := by
        unfold E
        rw [map_sub, map_mul, map_pow, map_expand, coeff_error h0 heq hn ht, mul_comm]
        simp [t]
end Criterion
variable {K : Type*} [Field K]
variable (K) in
open scoped Classical in
public def logSeries (q : ℕ) : PowerSeries K :=
  mk fun n => if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0
open scoped Classical in
lemma coeff_logSeries (q n : ℕ) :
    coeff n (logSeries K q) = if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0 :=
  coeff_mk _ _
lemma constantCoeff_logSeries (q : ℕ) : constantCoeff (logSeries K q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp
lemma hasSubst_logSeries (q : ℕ) : HasSubst (logSeries K q) :=
  .of_constantCoeff_zero' (constantCoeff_logSeries q)
variable [CharZero K]
variable (K) in
public def series (q : ℕ) : PowerSeries K :=
  subst (logSeries K q) (exp K)
private lemma logSeries_eq :
    expand p hp.out.ne_zero (logSeries K p) + (p : K) • X = (p : K) • logSeries K p := by
  classical
  ext n
  rw [map_add, map_smul, map_smul, coeff_X]
  by_cases h : p ∣ n
  · have hn : n ≠ 1 := fun e => hp.out.not_dvd_one (e ▸ h)
    obtain ⟨m, rfl⟩ := h
    have he : (∃ j : ℕ, p * m = p ^ j) ↔ (∃ j : ℕ, m = p ^ j) := by
      constructor
      · rintro ⟨_ | j, hj⟩
        · rw [pow_zero] at hj; contradiction
        · rw [pow_succ'] at hj
          exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, (pow_succ' ..).symm⟩
    rw [coeff_expand_mul, if_neg hn, smul_zero, add_zero, coeff_logSeries, coeff_logSeries]
    simp only [he]
    split
    · rw [Nat.cast_mul, mul_inv, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    · rw [smul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ h, zero_add, coeff_logSeries]
    by_cases hn : n = 1
    · subst n
      rw [if_pos rfl, if_pos ⟨0, (pow_zero _).symm⟩, Nat.cast_one, inv_one]
    · rw [if_neg hn, if_neg]
      rintro ⟨_ | j, rfl⟩
      · exact hn (pow_zero _)
      · exact h (dvd_pow_self _ (Nat.succ_ne_zero _))
private lemma series_eq :
    expand p hp.out.ne_zero (series K p) * rescale (p : K) (exp K) = (series K p) ^ p := by
  rw [series, ← subst_pow (hasSubst_logSeries _), exp_pow_eq_rescale_exp,
    subst_rescale _ (hasSubst_logSeries _), ← logSeries_eq,
    subst_exp_add (.of_constantCoeff_zero' (by rw [constantCoeff_expand,
      constantCoeff_logSeries])) (.smul_X' _), rescale_eq_subst, expand_apply,
      subst_comp_subst_apply (hasSubst_logSeries _) (.X_pow hp.out.ne_zero), expand_apply]
private lemma constantCoeff_series (q : ℕ) : constantCoeff (series K q) = 1 := by
  rw [series, constantCoeff_eq, constantCoeff_subst (hasSubst_logSeries _),
    finsum_eq_single _ 0]
  · simp
  · intro i hi
    rw [map_pow, ← constantCoeff_eq, constantCoeff_logSeries, zero_pow hi, smul_zero]
private lemma coeff_rescale_aux {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A))
    (n : ℕ) :
    ∃ a, φ a = coeff n (rescale (p : K) (exp K)) ∧ r a = coeff n 1 := by
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp⟩
  let k := n.factorial.factorization p
  let m := ordCompl[p] n.factorial
  have hk : k < n := (Nat.factorization_def _ hp.out).trans_lt
    (padicValNat_factorial_lt_of_ne_zero p hn.ne')
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    (hu m (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero))
  refine ⟨b * p ^ (n - k), ?_, ?_⟩
  · have h : n.factorial = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm,
      ← map_natCast φ, ← map_mul]
    rw [h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : A), hb, one_mul,
      ← pow_add, Nat.add_sub_of_le hk.le, map_pow, map_natCast]
  · rw [map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, coeff_one, if_neg hn.ne']
private lemma coeff_lift {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A)) (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    (n : ℕ) :
    ∃ a, φ a = coeff n (series K p) := by
  choose g h₁ h₂ using coeff_rescale_aux φ r hu
  have hg : map φ (mk g) = rescale (p : K) (exp K) := by
    ext i; rw [coeff_map, coeff_mk, h₁]
  refine dwork (g := mk g) φ r hr ?_ (constantCoeff_series _) ?_ n
  · ext i; rw [coeff_map, coeff_mk, h₂]
  · rw [hg, series_eq]
theorem integral {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (hv' : v p < 1) (n : ℕ) :
    v (coeff n (series K p)) ≤ 1 := by
  let M : Submonoid ℤ :=
    { carrier := {z | v z = 1 ∧ IsUnit (z : ZMod p)}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨by rw [Int.cast_mul, map_mul, hx, hy, mul_one],
          by rw [Int.cast_mul]; exact hx'.mul hy'⟩ }
  let A := Localization M
  let φ : A →+* K :=
    IsLocalization.lift (M := M) (g := Int.castRingHom K) fun z => isUnit_iff_ne_zero.mpr <| by
      have h : v z.val = 1 := z.property.1
      exact fun he => zero_ne_one <| by rwa [show (z.val : K) = 0 from he, map_zero] at h
  let r : A →+* ZMod p :=
    IsLocalization.lift (M := M) (g := Int.castRingHom (ZMod p)) fun z => z.property.2
  have hu (m : ℕ) (hm : ¬p ∣ m) : IsUnit (m : A) := by
    have hm' : (m : ℤ) ∈ M := by
      constructor
      · rw [Int.cast_natCast]
        exact LocalData.av_natCast_of_not_dvd hp.out hv hv' hm
      · rw [Int.cast_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hm
    simpa using IsLocalization.map_units A (⟨_, hm'⟩ : M)
  have hr (a) (ha : r a = 0) : (p : A) ∣ a := by
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
    have hb : (p : ℤ) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast r]
      simp only [eq_intCast] at h
      rw [← h, map_mul, ha, zero_mul]
    rw [← (IsLocalization.map_units A d).dvd_mul_right, h]
    simpa using map_dvd (algebraMap ℤ A) hb
  obtain ⟨a, ha⟩ := coeff_lift φ r hu hr n
  obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
  have hvd : v (d.val : K) = 1 := d.property.1
  have he := congrArg (fun z => v (φ z)) h
  simp only [eq_intCast, map_mul, ha, map_intCast, hvd, mul_one] at he
  rw [he]
  exact hv.apply_intCast_le_one
end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Dwork ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open PowerSeries
variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}
lemma integral_exp_zero (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (D.exp 0) := by
  refine IntegralSeries.univariate.mpr fun j => ?_
  rw [D.coeff_exp, pow_zero, one_pow, mul_one]
  exact D.av_coeff hv hv' j
lemma av_p_mul_s_pow (hv' : v p < 1) {n : ℕ} (hn : n ≤ p) : v (p * D.s ^ n) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)).ne'
      (v.pos (pow_ne_zero _ D.s_ne_zero)).ne',
    map_pow, Real.log_pow, D.log_s, neg_mul, mul_neg, ← sub_eq_add_neg,
    mul_left_comm (n : ℝ), ← mul_one_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le) ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [sub_nonneg, ← mul_div_assoc, div_le_one (sq_pos_of_pos hp0), sq]
  exact mul_le_mul (by exact_mod_cast hn) (by linarith)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) hp0.le
private lemma slope (w : AbsoluteValue K ℝ) :
    (p : ℝ) ^ 2 * Real.log (w (D.pi * D.s)) =
      Real.log (w D.pi) + 2 * Real.log (w p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [map_mul, Real.log_mul (w.pos D.pi_ne_zero).ne' (w.pos D.s_ne_zero).ne',
    D.log_pi, D.log_s]
  have hp0 := lt_trans zero_lt_one hp1
  field_simp [(sub_pos.mpr hp1).ne']
  ring
omit [CharZero K] in
private lemma log_pi_nonpos (hv' : v p < 1) : Real.log (v D.pi) ≤ 0 := by
  rw [D.log_pi]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))
private lemma av_alpha (hv' : v p < 1) : v (D.pi * D.s) ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_nonpos_iff (v.nonneg _),
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hp0), slope]
  linarith only [log_pi_nonpos D hv', Real.log_nonpos (v.nonneg _) hv'.le]
private lemma slope_large (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    (p : ℝ) ^ j * Real.log (v (D.pi * D.s)) ≤
      Real.log (v D.pi) + j * Real.log (v p) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  induction j, hj using Nat.le_induction with
  | base => rw [slope, Nat.cast_ofNat]
  | succ j hj ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc (p : ℝ) j]
    refine add_le_add ?_ (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos (v.nonneg _) hv'.le))
    · exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ (p : ℝ))
        (log_pi_nonpos D hv')).trans_eq (one_mul _)
    · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg j)]
private lemma av_term (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    v (D.pi⁻¹ * ((D.pi * D.s) ^ (p ^ j) * ((p : K) ^ j)⁻¹)) ≤ 1 := by
  have h1 := pow_ne_zero j (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero)
  have h2 := pow_ne_zero (p ^ j) (mul_ne_zero D.pi_ne_zero D.s_ne_zero)
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (inv_ne_zero D.pi_ne_zero)).ne'
      (v.pos (mul_ne_zero h2 (inv_ne_zero h1))).ne',
    map_mul, Real.log_mul (v.pos h2).ne' (v.pos (inv_ne_zero h1)).ne',
    map_inv₀, map_inv₀, map_pow, map_pow, Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_pow, Nat.cast_pow]
  linarith only [slope_large D hv' j hj]
private def principal : PowerSeries K :=
  (D.pi * D.s) • X - (D.pi * D.s ^ p) • X ^ p
private def tail : PowerSeries K :=
  D.pi⁻¹ • (principal D - rescale (D.pi * D.s) (ArtinHasse.logSeries K p))
private lemma coeff_p :
    (D.pi * D.s) ^ p * (p : K)⁻¹ = -(D.pi * D.s ^ p) := by
  have h : D.pi ^ p = -p * D.pi := by
    rw [← D.pi_spec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [mul_pow, h, ← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  ring
private lemma tail_integral (hv' : v p < 1) : IntegralSeries v (tail D) := by
  refine IntegralSeries.univariate.mpr fun n => ?_
  simp only [tail, principal, map_smul, map_sub, coeff_X, coeff_X_pow, smul_eq_mul,
    coeff_rescale, ArtinHasse.coeff_logSeries]
  by_cases hn : n = 1
  · subst n
    rw [if_pos rfl, if_neg hp.out.one_lt.ne, if_pos ⟨0, (pow_zero _).symm⟩]
    simp
  by_cases hp' : n = p
  · rw [if_neg hn, if_pos hp', if_pos ⟨1, hp'.trans (pow_one _).symm⟩,
      hp', coeff_p]
    simp
  rw [if_neg hn, if_neg hp', mul_zero, mul_zero, sub_zero, zero_sub, mul_neg, v.map_neg]
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      rw [Nat.cast_pow]
      apply av_term D hv'
      match j with
      | 0 => exact (hn (pow_zero _)).elim
      | 1 => exact (hp' (pow_one _)).elim
      | _+2 => omega
  · simp
omit [CharZero K] [Fact p.Prime] in
private lemma coeff_zero_log :
    constantCoeff (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    ArtinHasse.constantCoeff_logSeries, mul_zero]
omit [CharZero K] in
private lemma hasSubst_tail : HasSubst (tail D) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [tail, principal, PowerSeries.smul_eq_C_mul, coeff_zero_log, hp.out.ne_zero]
lemma dwork_integral (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (subst ((D.pi * D.s) • (X : PowerSeries K)
      - (D.pi * D.s ^ p) • X ^ p) (PowerSeries.exp K)) := by
  have h : principal D = rescale (D.pi * D.s) (ArtinHasse.logSeries K p) + D.pi • tail D := by
    rw [tail, smul_smul, mul_inv_cancel₀ D.pi_ne_zero, one_smul, add_sub_cancel]
  change IntegralSeries v (subst (principal D) _)
  rw [h, subst_exp_add (.of_constantCoeff_zero' (coeff_zero_log D))
    ((hasSubst_tail D).smul' D.pi)]
  apply IntegralSeries.mul hv
  · have he : subst (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) (PowerSeries.exp K) =
        rescale (D.pi * D.s) (ArtinHasse.series K p) := by
      rw [rescale_eq_subst, rescale_eq_subst, ArtinHasse.series,
        subst_comp_subst_apply (ArtinHasse.hasSubst_logSeries _) (.smul_X' _)]
    rw [he]
    refine IntegralSeries.univariate.mpr fun n => ?_
    rw [coeff_rescale, map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (av_alpha D hv'))).trans
      (ArtinHasse.integral hv hv' _)
  · rw [← subst_rescale _ (hasSubst_tail D)]
    have e := D.integral_exp_zero hv hv'
    rw [exp, pow_zero, mul_one] at e
    exact (tail_integral D hv').subst hv (hasSubst_tail D) e
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Hull ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
public def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}
public def hull (f : A → ℝ) (x : A) := sInf (offers f x)
lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩
lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩
variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf
lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _
lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩
lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)
lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)
lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩
lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩
lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)
lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)
lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}
section
public def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b
public def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c
public def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end
lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩
variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]
include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])
include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1
include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]
include splitter dself dsymm
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}
public def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card
@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]
@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]
@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]
theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs
open scoped BigOperators
public abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}
theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]
variable (K : Type*) [CommRing K] {Q b : ℕ}
public def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0
public def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0
private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp
private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply]
  erw [contract_create_entry (b := b + 1) K i j R S, create_contract_entry (b := b) K i j R S]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]
lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)
open Real in
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band ===
section
noncomputable section
open Set
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1
namespace Band
variable (B : Band)
public def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2
public def card : ℕ := B.intervals.card
public def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)
public def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier
public structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r
lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]
lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩
lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1
lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc
lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim
public def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset
lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  simp [primes]
public def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p
end Band
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Net ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
open Primes Real Set
variable (r : Resolution)
private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _
private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩
public def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)
public instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance
private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le
lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]
variable {B : Band} {x : ℝ}
private def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)
private lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _
private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))
private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩
variable {v s : ℝ}
lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]
private lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]
public def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)
variable (hv : 0 < v)
lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))
lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩
lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps ===
section
noncomputable section
open Set Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
section Single
variable {a b : ℝ} (ha : 0 < a) (hab : a < b)
public def single (ha : 0 < a) (hab : a < b) : Band where
  intervals := {(a, b)}
  pos := by simpa using ha
  lt := by simpa using hab
  separated := by simp
@[simp] lemma card_single : (single ha hab).card = 1 := by simp [card, single]
@[simp] lemma carrier_single : (single ha hab).carrier = Icc a b := by simp [carrier, single]
@[simp] lemma logLength_single : (single ha hab).logLength = log b - log a := by
  simp [logLength, single]
lemma fundamental_single {r : ℝ} (hr : 1 < r) (hb : b = r * a) :
    (single ha hab).Fundamental r := by
  subst b
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨?_, by simp [log_mul hr0.ne' ha.ne']⟩
  intro x hx
  obtain ⟨n, ⟨hl, hu⟩, _⟩ := existsUnique_add_zsmul_mem_Ico (log_pos hr) (log x) (log a)
  refine ⟨n, ?_⟩
  rw [carrier_single, mul_comm r]
  have hp : 0 < x * r ^ n := by positivity
  rw [mem_Icc, ← log_le_log_iff ha hp, ← log_le_log_iff hp (mul_pos ha hr0),
    log_mul hx.ne' (by positivity), log_zpow, log_mul ha.ne' hr0.ne']
  simpa using And.intro hl hu.le
end Single
section Div
variable (B : Band) {k : ℝ} (hk : 0 < k)
public def div (hk : 0 < k) : Band where
  intervals := B.intervals.image fun i => (i.1 / k, i.2 / k)
  pos i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact div_pos (B.pos i hi) hk
  lt i hi' := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    exact (div_lt_div_iff_of_pos_right hk).mpr (B.lt i hi)
  separated i hi' j hj' h := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    simpa [div_le_div_iff_of_pos_right hk] using B.separated i hi j hj (by rintro rfl; exact h rfl)
include hk in
private lemma div_inj :
    Function.Injective (fun i : ℝ × ℝ => (i.1 / k, i.2 / k)) := by
  simp [Function.Injective, div_left_inj' hk.ne']
@[simp] lemma card_div : (B.div hk).card = B.card :=
  Finset.card_image_of_injective _ (div_inj hk)
@[simp] lemma logLength_div : (B.div hk).logLength = B.logLength := by
  simp only [logLength, div, Finset.sum_image (div_inj hk).injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [log_div ((B.pos i hi).trans (B.lt i hi)).ne' hk.ne', log_div (B.pos i hi).ne' hk.ne']
  exact sub_sub_sub_cancel_right _ _ _
lemma mem_carrier_div {x} : x ∈ (B.div hk).carrier ↔ k * x ∈ B.carrier := by
  simp [mem_carrier, div, mem_Icc, div_le_iff₀' hk, le_div_iff₀' hk]
lemma mem_interior_div {x} : x ∈ interior (B.div hk).carrier ↔ k * x ∈ interior B.carrier := by
  let f := Homeomorph.mulLeft₀ k hk.ne'
  rw [show (B.div hk).carrier = f ⁻¹' B.carrier from ext (fun _ => B.mem_carrier_div hk),
    ← Homeomorph.preimage_interior]
  rfl
lemma Fundamental.div {B : Band} {r k : ℝ} (h : B.Fundamental r) (hk : 0 < k) :
    (B.div hk).Fundamental r := by
  refine ⟨?_, by rw [logLength_div, h.length]⟩
  intro x hx
  obtain ⟨n, hn⟩ := h.covers (k*x) (mul_pos hk hx)
  exact ⟨n, by rwa [mem_carrier_div, ← mul_assoc]⟩
end Div
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain
public def WidthLE {R : Type*} [Semiring R] (x : R) (h : ℝ) : Prop :=
  ∀ σ : R →+* ℂ, ‖σ x‖ ≤ Real.exp h
public def digitCost (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  Real.log q / Module.finrank ℚ K
public structure DigitPrime (K : Type) [Field K] [NumberField K] where
  q : ℕ
  prime_q : Nat.Prime q
  p : HeightOneSpectrum (𝓞 K)
  β : ℕ → 𝓞 K
  β_zero : β 0 = 1
  span_β (j) : Ideal.span {β j} = p.asIdeal ^ j
  red (j : ℕ) : 𝓞 K →+* ZMod (q ^ j)
  ker_red (j) : RingHom.ker (red j) = p.asIdeal ^ j
  rep (j : ℕ) : ZMod (q ^ j) → 𝓞 K
  red_rep (j) (x) : red j (rep j x) = x
  C : ℝ
  C_pos : 0 < C
  width_rep' (j) (x) : WidthLE (rep j x) (j * digitCost K q + C)
  width_β' (j) : WidthLE (β j) (j * digitCost K q + C)
  β_lower' (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp ((j : ℝ) * digitCost K q - C) ≤ ‖σ (β j)‖
public abbrev HasDigitPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ P : DigitPrime K, n < P.q
namespace DigitPrime
@[simp] theorem β_zero_simp {K : Type} [Field K] [NumberField K] (P : DigitPrime K) : P.β 0 = 1 := P.β_zero
@[simp] theorem red_rep_simp {K : Type} [Field K] [NumberField K] (P : DigitPrime K) (j : ℕ) (x : ZMod (P.q ^ j)) : P.red j (P.rep j x) = x := P.red_rep j x
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
public instance : Fact (Nat.Prime P.q) := ⟨P.prime_q⟩
public abbrev c : ℝ := digitCost K P.q
public abbrev α : 𝓞 K := P.β 1
public def res : 𝓞 K →+* ZMod P.q :=
  (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp (P.red 1)
public def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)
end DigitPrime
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace WidthLE
section Semiring
variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}
lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')
lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le
lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp
lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)
lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]
lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le
lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _
lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)
lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]
lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))
variable {ι : Type*} {s : Finset ι} {f : ι → R}
lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs
lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge
end Semiring
lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)
section Ring
variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}
lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]
lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ
lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg
end Ring
end WidthLE
open NumberField
variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩
omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))
omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _
lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'
lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
open NumberField
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
lemma q_pos : 0 < P.q := P.prime_q.pos
lemma q_one_lt : 1 < P.q := P.prime_q.one_lt
lemma c_pos : 0 < P.c :=
  div_pos (Real.log_pos (by exact_mod_cast P.q_one_lt))
    (by exact_mod_cast Module.finrank_pos)
lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x
lemma width_repOne (x) : WidthLE (P.repOne x) (P.c + P.C) := by
  unfold repOne
  exact (P.width_rep 1 _).mono (by simp)
lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j
lemma width_α : WidthLE P.α (P.c + P.C) :=
  (P.width_β 1).mono (by simp)
lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ
lemma span_α : Ideal.span {P.α} = P.p.asIdeal := by
  rw [α, P.span_β, pow_one]
lemma β_ne_zero (j) : P.β j ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, P.span_β]
  exact pow_ne_zero _ P.p.ne_bot
lemma α_ne_zero : P.α ≠ 0 := P.β_ne_zero _
lemma β_dvd_β {i j : ℕ} (h : i ≤ j) : P.β i ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, P.span_β, P.span_β]
  exact Ideal.pow_le_pow_right h
lemma α_dvd_β {j : ℕ} (h : 0 < j) : P.α ∣ P.β j := P.β_dvd_β h
lemma β_pow_dvd_β {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
    P.span_β, P.span_β, ← pow_mul]
  exact Ideal.pow_le_pow_right h
lemma α_pow_dvd_β {j t : ℕ} (h : t ≤ j) : P.α ^ t ∣ P.β j :=
  P.β_pow_dvd_β (by simpa using h)
open Classical in
public def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0
lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dif_pos h]
  exact (Classical.choose_spec h).symm
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dif_neg hd]
    exact WidthLE.zero
public def div (j : ℕ) (x : 𝓞 K) : 𝓞 K :=
  P.divPow j 1 x
lemma mul_div {j} {x} (h : P.β j ∣ x) :
    P.β j * P.div j x = x := by
  simpa [div] using P.mul_divPow (i := j) (t := 1) (x := x) (by simpa)
lemma div_mul {j} {x} (h : P.β j ∣ x) :
    P.div j x * P.β j = x := by rw [mul_comm, P.mul_div h]
lemma width_div (j) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.div j x) (h - j * P.c + P.C) := by
  exact (P.width_divPow j 1 hx).mono (by push_cast; exact le_of_eq (by ring))
public def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.β j)
lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.β j :=
  P.mul_divPow (P.β_pow_dvd_β h)
lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.β j := by rw [mul_comm, P.mul_quotPow h]
lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_β j)).mono (le_of_eq (by ring))
public def quot (j i : ℕ) : 𝓞 K :=
  P.div i (P.β j)
lemma mul_quot {i j} (h : i ≤ j) :
    P.β i * P.quot j i = P.β j :=
  P.mul_div (P.β_dvd_β h)
lemma quot_mul {i j} (h : i ≤ j) :
    P.quot j i * P.β i = P.β j := by rw [mul_comm, P.mul_quot h]
lemma width_quot (j i) : WidthLE (P.quot j i) (j * P.c - i * P.c + 2 * P.C) :=
  (P.width_div i (P.width_β j)).mono (le_of_eq (by ring))
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K} {h : ℝ}
lemma absNorm_span_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
      ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    Nat.cast_natAbs]
  norm_cast
lemma WidthLE.absNorm_span_le (hx : WidthLE x h) :
    Ideal.absNorm (Ideal.span {x}) ≤ Real.exp (finrank ℚ K * h) := by
  rw [absNorm_span_eq_prod, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun v _ => pow_nonneg (apply_nonneg v _) _)
    (fun v _ => pow_le_pow_left₀ (apply_nonneg v _) (hx.place v) _)
lemma WidthLE.eq_of_sub_mem (hx : WidthLE x h) (hy : WidthLE y h) {I : Ideal (𝓞 K)}
    (hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I) (he : x - y ∈ I) :
    x = y := by
  by_contra hne
  have hp : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rwa [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot, sub_eq_zero]
  have hle := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr he))
  exact not_le_of_gt hi ((Nat.cast_le.mpr hle).trans (hx.sub_same hy).absNorm_span_le)
lemma WidthLE.eq_of_map_eq (hx : WidthLE x h) (hy : WidthLE y h)
    {m : ℕ} (hm : 0 < m) (hl : finrank ℚ K * (h + Real.log 2) < Real.log m)
    (f : 𝓞 K →+* ZMod m) (he : f x = f y) : x = y := by
  apply hx.eq_of_sub_mem hy (I := RingHom.ker f) _ (by rw [RingHom.mem_ker, map_sub, he, sub_self])
  have e : Ideal.absNorm (RingHom.ker f) = m :=
    (Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)).toEquiv).trans
      (Nat.card_zmod _)
  rw [e]
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp hl
public abbrev WidthBox (K : Type*) [Field K] [NumberField K] (h : ℝ) :=
  {x : 𝓞 K // WidthLE x h}
private lemma box_bound (K : Type*) [Field K] [NumberField K] (h : ℝ) :
    Finite (WidthBox K h) ∧
    Nat.card (WidthBox K h) ≤ (2 * Real.exp h + 1) ^ finrank ℚ K := by
  let m := ⌊2 * Real.exp h⌋₊ + 1
  have hm : 2 * Real.exp h < m := by
    simpa [m] using Nat.lt_floor_add_one (2 * Real.exp h)
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have e : Ideal.absNorm I = m ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hi : Real.exp (finrank ℚ K * (h + Real.log 2)) < Ideal.absNorm I := by
    rw [e, Nat.cast_pow, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    exact pow_lt_pow_left₀ hm (by positivity) Module.finrank_pos.ne'
  have : Finite (𝓞 K ⧸ I) := Nat.card_pos_iff.mp (show 0 < Ideal.absNorm I from
    Nat.cast_pos.mp ((Real.exp_pos _).trans hi)) |>.2
  let f : WidthBox K h → 𝓞 K ⧸ I := fun x => Ideal.Quotient.mk I x.val
  have hinj : Function.Injective f := fun x y he =>
    Subtype.ext (x.prop.eq_of_sub_mem y.prop hi (Ideal.Quotient.eq.mp he))
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : Nat.card (WidthBox K h) ≤ Ideal.absNorm I :=
    show _ ≤ Nat.card (𝓞 K ⧸ I) from Nat.card_le_card_of_injective f hinj
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [e, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [m] using Nat.floor_le (by positivity : 0 ≤ 2 * Real.exp h)) _
public instance : Finite (WidthBox K h) := (box_bound K h).1
public instance : Nonempty (WidthBox K h) := ⟨0, WidthLE.zero⟩
lemma log_card_widthBox_le (K : Type*) [Field K] [NumberField K] {h : ℝ} (hh : 0 ≤ h) :
    Real.log (Nat.card (WidthBox K h)) ≤ finrank ℚ K * (h + Real.log 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos), Real.exp_nat_mul, Real.exp_add,
    Real.exp_log (by norm_num)]
  exact (box_bound K h).2.trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box ===
section
open Filter Real
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
public structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'
section
namespace Box
variable {R : Type*} [CommRing R] (b : Box R)
theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)
public instance : Nonempty b.C := b.nonempty_C.to_subtype
public instance : Nonempty b.W := b.nonempty_W.to_subtype
public instance : Nonempty b.Z := b.nonempty_Z.to_subtype
public def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
public instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩
end Box
end
private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith
variable {R : Type*} [CommRing R] [CharZero R]
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hn, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)
open NumberField
theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Balance ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField NumberField.mixedEmbedding
variable (K : Type*) [Field K] [NumberField K]
private lemma cone_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x = 1 →
      ∀ v, |Real.log (normAtPlace v x)| ≤ C := by
  classical
  obtain ⟨t, hsub, ht⟩ : ∃ t, fundamentalCone.normLeOne K ⊆ t ∧ IsCompact t := by
    obtain ⟨r, hr⟩ := (fundamentalCone.isBounded_normLeOne K).subset_closedBall (0 : mixedSpace K)
    exact ⟨_, hr, isCompact_closedBall _ _⟩
  let s := t ∩ {x | mixedEmbedding.norm x = 1}
  have hs : IsCompact s :=
    ht.inter_right (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  let f (x : mixedSpace K) (v) := Real.log (normAtPlace v x)
  have hf : ContinuousOn f s := by
    refine continuousOn_pi.mpr fun v => (continuous_normAtPlace v).continuousOn.log ?_
    intro x hx
    exact mixedEmbedding.norm_ne_zero_iff.mp
      (by rw [show mixedEmbedding.norm x = 1 from hx.2]; exact one_ne_zero) v
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  refine ⟨max C 1, by positivity, ?_⟩
  intro x hx hnorm v
  have hxs : x ∈ s :=
    ⟨hsub (fundamentalCone.mem_normLeOne.mpr ⟨hx, hnorm.le⟩), hnorm⟩
  exact (norm_le_pi_norm (f x) v).trans ((hC x hxs).trans (le_max_left _ _))
theorem exists_balanced_generator :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (𝓞 K)) (h : ℝ), I.IsPrincipal →
      I.absNorm = Real.exp (Module.finrank ℚ K * h) →
        ∃ y, Ideal.span {y} = I ∧ ∀ σ : 𝓞 K →+* ℂ,
          Real.exp (h - C) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (h + C) := by
  obtain ⟨C, hpos, hC⟩ := cone_bound K
  refine ⟨C, hpos, ?_⟩
  rintro I h ⟨x, hx⟩ hnorm
  change I = Ideal.span {x} at hx
  rw [hx, absNorm_span_eq_prod] at hnorm
  have hnx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    simpa only [mixedEmbedding.norm_apply, normAtPlace_apply] using hnorm
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hnx]; positivity)
  let y : 𝓞 K := u * x
  refine ⟨y, (Ideal.span_singleton_mul_left_unit u.isUnit x).trans hx.symm, ?_⟩
  have e : u • mixedEmbedding K x = mixedEmbedding K y :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  let z := Real.exp (-h) • mixedEmbedding K y
  have hz : z ∈ fundamentalCone K :=
    fundamentalCone.smul_mem_of_mem hu (Real.exp_pos _).ne'
  have hnz : mixedEmbedding.norm z = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hnx, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' y]
  let v := InfinitePlace.mk σ'
  change _ ≤ v y ∧ v y ≤ _
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu v
  rw [normAtPlace_apply] at hy
  have hlog := hC _ hz hnz v
  rw [normAtPlace_smul, abs_of_pos (Real.exp_pos _), normAtPlace_apply,
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, abs_le] at hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
variable (K : Type*) [Field K] [NumberField K]
private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv
public def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1
lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity
variable {K}
private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _
private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le
variable {h : ℝ}
private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx
lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i
variable {x : 𝓞 K}
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Expansion ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
private def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h
private def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2
private def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)
private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le
private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega
open Module
private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring
open NumberField Filter Real
section
public structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)
public noncomputable instance _inst_exp_fin {K : Type} [Field K] [NumberField K] {B : ℕ} (e : Expansion K B) : Fintype e.Idx := e.fintype
theorem expansion (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    have hexp1 : exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have hmul : exp (1 / 2) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; norm_num
      have h2 : exp (1 / 2) ≤ 2 := by nlinarith [exp_pos (1 / 2 : ℝ)]
      calc exp 1 = exp (1 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
        _ ≤ 4 := by nlinarith [exp_pos (1 / 2 : ℝ)]
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    let N := max (max (⌈exp C⌉₊ + 1) (8 * Fintype.card I + 1)) (max 5 ⌈C⌉₊)
    refine (eventually_ge_atTop N).mono fun B hB => ?_
    have hN1 : ⌈exp C⌉₊ + 1 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hB
    have hN2 : 8 * Fintype.card I + 1 ≤ B := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hB
    have hN3 : 5 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hB
    have hN4 : ⌈C⌉₊ ≤ B := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hB
    refine ⟨?_, ?_, ?_⟩
    · have heB : exp (B : ℝ) ≤ 4 ^ B := by
        calc exp (B : ℝ) = exp 1 ^ B := by rw [← exp_nat_mul, mul_one]
          _ ≤ 4 ^ B := pow_le_pow_left₀ (exp_pos _).le hexp1 B
      have hC : exp C < (4 : ℝ) ^ B := by
        have h1 : exp C < B := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN1)
        have h2 : (B : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast Nat.lt_two_pow_self
        exact h1.trans (h2.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) B))
      calc exp ((B : ℝ) + C) = exp (B : ℝ) * exp C := exp_add _ _
        _ ≤ 4 ^ B * exp C := mul_le_mul_of_nonneg_right heB (exp_pos _).le
        _ < 4 ^ B * 4 ^ B := mul_lt_mul_of_pos_left hC (by positivity)
        _ = (2 : ℝ) ^ (4 * B) := by rw [← mul_pow, show (4 : ℝ) * 4 = 2 ^ 4 by norm_num, ← pow_mul]
    · calc Fintype.card I * (2 * (4 * B))
          = (8 * Fintype.card I) * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right B (by omega)
        _ = B ^ 2 := by ring
        _ ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    · have hCB : C ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hN4)
      have hB5 : (5 : ℝ) ≤ B := by exact_mod_cast hN3
      calc (2 : ℝ) ^ (4 * B) ≤ exp 1 ^ (4 * B) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = exp ((4 * B : ℕ) : ℝ) := by rw [← exp_nat_mul, mul_one]
        _ ≤ exp ((B : ℝ) ^ 2 - C) := exp_le_exp.mpr (by push_cast; nlinarith)
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
open NumberField
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
lemma surjective_red (j) : Function.Surjective (P.red j) :=
  fun x => ⟨_, P.red_rep j x⟩
lemma red_eq_zero {j} {x} : P.red j x = 0 ↔ P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red, ← P.span_β, Ideal.mem_span_singleton]
@[simp] lemma red_β (j) : P.red j (P.β j) = 0 := P.red_eq_zero.mpr (dvd_refl _)
@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]
lemma surjective_res : Function.Surjective P.res :=
  fun x => ⟨_, P.res_repOne x⟩
lemma res_eq_zero {x} : P.res x = 0 ↔ P.α ∣ x := by
  simp [res, α, P.red_eq_zero]
@[simp] lemma res_α : P.res P.α = 0 := P.res_eq_zero.mpr (dvd_refl _)
lemma ker_res : RingHom.ker P.res = P.p.asIdeal := by
  rw [← P.span_α]
  ext
  rw [RingHom.mem_ker, P.res_eq_zero, Ideal.mem_span_singleton]
public def equiv : 𝓞 K ⧸ P.p.asIdeal ≃+* ZMod P.q :=
  (Ideal.quotEquivOfEq P.ker_res.symm).trans
    (RingHom.quotientKerEquivOfSurjective P.surjective_res)
@[simp] lemma equiv_mk (x) : P.equiv (Ideal.Quotient.mk _ x) = P.res x := rfl
public def trunc {j n : ℕ} (hj : j ≤ n) : ZMod (P.q ^ n) →+* ZMod (P.q ^ j) :=
  ZMod.castHom (pow_dvd_pow P.q hj) _
lemma trunc_surjective {j n} (hj : j ≤ n) : Function.Surjective (P.trunc hj) :=
  ZMod.ringHom_surjective _
@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have d : P.β n ∣ k - x := P.red_eq_zero.mp (by rw [map_sub, map_intCast, hk, sub_self])
  have := P.red_eq_zero.mpr ((P.β_dvd_β hj).trans d)
  rw [map_sub, map_intCast] at this
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp this
@[simp] lemma trunc_trunc {i j n} (hi : i ≤ j) (hj : j ≤ n) (x) :
    P.trunc hi (P.trunc hj x) = P.trunc (hi.trans hj) x := by
  obtain ⟨x, rfl⟩ := P.surjective_red n x
  simp
lemma red_β_mul_eq_zero {j} {x} : P.red (j + 1) (P.β j * x) = 0 ↔ P.res x = 0 := by
  rw [P.red_eq_zero, P.res_eq_zero,
    ← mul_dvd_mul_iff_left (c := x) (P.β_ne_zero j)]
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton, P.span_β, P.span_β, P.span_α, pow_succ]
lemma red_β_mul_eq {j} {x y} :
    P.red (j + 1) (P.β j * x) = P.red (j + 1) (P.β j * y) ↔ P.res x = P.res y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, P.red_β_mul_eq_zero, map_sub, sub_eq_zero]
public def layer (j : ℕ) : ZMod P.q →+ ZMod (P.q ^ (j + 1)) where
  toFun x := P.red (j + 1) (P.β j * P.repOne x)
  map_zero' := by rw [P.red_β_mul_eq_zero, P.res_repOne]
  map_add' x y := by rw [← map_add, ← mul_add, P.red_β_mul_eq, map_add]; simp
lemma layer_res (j x) : P.layer j (P.res x) = P.red (j + 1) (P.β j * x) :=
  P.red_β_mul_eq.mpr (P.res_repOne _)
lemma layer_injective (j) : Function.Injective (P.layer j) := by
  intro x y h
  have := P.red_β_mul_eq.mp h
  rwa [P.res_repOne, P.res_repOne] at this
lemma layer_exact (j) : Function.Exact (P.layer j) (P.trunc (Nat.le_succ j)) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := P.surjective_red _ y
    rw [P.trunc_red, P.red_eq_zero]
    rintro ⟨x, rfl⟩
    exact ⟨P.res x, P.layer_res j x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := P.surjective_res x
    rw [P.layer_res, P.trunc_red, map_mul, P.red_β, zero_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))
open scoped Classical in
public structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val
public def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues
open Complex Filter
open scoped Topology ComplexConjugate
variable {w w' : Nat.Primes → ℂ} {r r' : ℂ → ℂ}
lemma zero : HasResidues (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun z _ => by simp [analyticAt_const], fun z _ => by simp⟩
lemma add (h : HasResidues w r) (h' : HasResidues w' r') :
    HasResidues (fun p => w p + w' p) (fun z => r z + r' z) := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  refine ⟨fun z => F z + F' z, fun z hz => ?_, fun z hz => ?_⟩
  · apply ((ha z hz).add (ha' z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring
  · exact ⟨by simp [(hs z hz).1, (hs' z hz).1],
      by simpa [add_mul] using (hs z hz).2.add (hs' z hz).2⟩
lemma mul (h : HasResidues w r) (c : ℂ) :
    HasResidues (fun p => c * w p) (fun z => c * r z) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz => ?_⟩
  · apply (analyticAt_const (v := c) |>.mul (ha z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.mul_apply]; ring
  · exact ⟨by simp [(hs z hz).1],
      by simpa [mul_assoc] using (hs z hz).2.mul_left c⟩
lemma sum {ι : Type*} {t : Finset ι} {w : ι → Nat.Primes → ℂ} {r : ι → ℂ → ℂ}
    (h : ∀ i ∈ t, HasResidues (w i) (r i)) :
    HasResidues (fun p => ∑ i ∈ t, w i p) (fun z => ∑ i ∈ t, r i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma congr_cofinite (h : HasResidues w r) (he : w =ᶠ[cofinite] w') :
    HasResidues w' r := by
  classical
  suffices HasResidues (fun p => w' p - w p) (fun _ => 0) by
    simpa using this.add h
  have hb : {p | w p ≠ w' p}.Finite := he
  let F (z : ℂ) := ∑ p ∈ hb.toFinset,
    (w' p - w p) * Complex.exp ((1 - z) * ↑(Real.log p.val))
  refine ⟨F, fun z _ => ?_, fun z _ => ⟨rfl, hasSum_sum_of_ne_finset_zero ?_⟩⟩
  · simp only [zero_div, sub_zero]
    unfold F
    fun_prop
  · intro p hp
    have : w p = w' p := by simpa using hp
    simp [this]
lemma tendsto_residue {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    Tendsto (fun s => (s - z) * F s) (𝓝[≠] z) (𝓝 c) := by
  have h' : Tendsto (fun s => (s - z) * (F s - c / (s - z)) + c) (𝓝 z) (𝓝 c) := by
    simpa using ((tendsto_id.sub_const z).mul h.continuousAt).add_const c
  refine (h'.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z)
  field_simp [sub_ne_zero.mpr hs]
  ring
lemma meromorphic {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    MeromorphicAt F z := by
  have : MeromorphicAt (fun s => c / (s - z)) z := by fun_prop
  simpa [Pi.add_def] using h.meromorphicAt.add this
lemma unique (h : HasResidues w r) (h' : HasResidues w r')
    {z : ℂ} (hz : 1 / 2 < z.re) :
    r z = r' z := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  have hm : MeromorphicOn (F - F') {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (meromorphic (ha z hz)).sub (meromorphic (ha' z hz))
  have he : meromorphicOrderAt (F - F') 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s h
    exact sub_eq_zero.mpr ((hs s h).2.unique (hs' s h).2)
  have hz' : meromorphicOrderAt (F - F') z = ⊤ := by
    by_contra hz'
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected hz (by norm_num) hz' he
  refine tendsto_nhds_unique ((tendsto_residue (ha z hz)).congr' ?_)
    (tendsto_residue (ha' z hz))
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with s h
  exact congrArg ((s - z) * ·) (sub_eq_zero.mp h)
lemma finite (h : HasResidues w r) {s : Set ℂ}
    (hs : IsCompact s) (hRe : ∀ z ∈ s, 1 / 2 < z.re) :
    (s ∩ Function.support r).Finite := by
  obtain ⟨F, ha, -⟩ := h
  have hm : MeromorphicOn F s := fun z hz => meromorphic (ha z (hRe z hz))
  refine (hs.finite_sdiff_of_mem_codiscreteWithin hm.analyticAt_mem_codiscreteWithin).subset ?_
  rintro z ⟨hz, hr⟩
  refine ⟨hz, fun han => hr ?_⟩
  exact tendsto_nhds_unique (tendsto_residue (ha z (hRe z hz)))
    (tendsto_residue (by simpa using han))
lemma conjugate (h : HasResidues w r) :
    HasResidues (fun p => conj (w p)) (fun z => conj (r (conj z))) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => conj (F (conj z)), fun z hz => ?_, fun z hz => ?_⟩
  · let G := fun s => F s - r (conj z) / (s - conj z)
    have : AnalyticAt ℂ G (conj z) := ha (conj z) hz
    have h' : AnalyticAt ℂ (conj ∘ G ∘ conj) z := by
      rw [analyticAt_iff_eventually_differentiableAt] at this ⊢
      filter_upwards [(continuous_conj.tendsto z).eventually this] with s hs
      exact differentiableAt_conj_conj_iff.mpr hs
    simpa [Function.comp_def, G] using h'
  · obtain ⟨hr, hsum⟩ := hs (conj z) hz
    refine ⟨by simp [hr], ?_⟩
    simpa only [Function.comp_def, map_mul, ← exp_conj, map_sub, map_one, conj_conj,
      conj_ofReal] using hsum.map conj continuous_conj
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped ComplexConjugate
lemma PrimeAnalytic.conj {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d) {z : ℂ} (hz : 1 / 2 < z.re) :
    r (conj z) = conj (r z) := by
  have h' : HasResidues (fun p => w p) (fun z => conj (r (conj z))) := by
    simpa using h.hasResidues.conjugate
  simpa using h.hasResidues.unique h' (z := conj z) hz
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
variable {v : ℝ}
public def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)
lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity
lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop
lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]
lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))
lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]
lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)
public def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)
lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop
lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]
open Complex (I)
private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring
public def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)
lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)
lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]
lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith
lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm
public def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)
lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]
lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt
lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]
lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) =
    Complex.reCLM (r * intervalFactor b z * kernel v t z)
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Bounds ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
public def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)
lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le
public structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T
namespace Window
variable {δ c T t : ℝ} (h : Window δ c T t)
include h
lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le
lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]
lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]
lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]
lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos
lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]
lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]
lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]
end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate
open Complex (I)
public def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)
lemma integrable_norm_kernel {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => ‖kernel v t (2 + y * I)‖) := by
  have he (y : ℝ) : ‖kernel v t (2 + y * I)‖ =
      Real.exp (t + v / 2) * Real.exp (-(v / 2) * y ^ 2) := by
    rw [norm_kernel, ← Real.exp_add]
    congr 1
    simp
    ring
  simp_rw [he]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
public def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)
public def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)
lemma massTwo_nonneg (w : Nat.Primes → ℝ) : 0 ≤ massTwo w :=
  tsum_nonneg (fun _ => by positivity)
variable {F : ℂ → ℂ} {w : Nat.Primes → ℝ}
private lemma norm_term (p : Nat.Primes) {z : ℂ} (hz : z.re = 2) :
    ‖(w p : ℂ) * Complex.exp ((1 - z) * Real.log p.val)‖ =
      |w p| * Real.exp (-Real.log p.val) := by
  generalize Real.log p.val = x
  norm_num [Complex.norm_exp, hz]
lemma AtTwo.mass (h : AtTwo F w) :
    HasSum (fun p => |w p| * Real.exp (-Real.log p.val)) (massTwo w) := by
  have hs := (h 2 (by norm_num)).summable.norm
  exact (hs.congr fun p => norm_term p (by norm_num)).hasSum
lemma AtTwo.bound (h : AtTwo F w) {z : ℂ} (hz : z.re = 2) :
    ‖F z‖ ≤ massTwo w :=
  (h z hz).norm_le_of_bounded h.mass fun p => (norm_term p hz).le
lemma AtTwo.hasSum_density (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasSum (fun p => w p * density v (Real.log p.val - t))
      (vertical (fun z => F z * kernel v t z)).re := by
  have rz (y : ℝ) : (2 + y * I).re = 2 := by simp
  have hs : HasSum
      (fun p : Nat.Primes => ∫ y : ℝ,
        (w p : ℂ) * Complex.exp ((1 - (2 + y * I)) * Real.log p.val) *
          kernel v t (2 + y * I))
      (∫ y : ℝ, F (2 + y * I) * kernel v t (2 + y * I)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun p (y : ℝ) => |w p| * Real.exp (-Real.log p.val) * ‖kernel v t (2 + y * I)‖)
    · intro p
      unfold kernel
      fun_prop
    · intro p
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_term _ (rz y)]
    · exact Eventually.of_forall fun _ => h.mass.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_norm_kernel hv t).const_mul _
    · exact Eventually.of_forall fun y => (h _ (rz y)).mul_right _
  refine (Complex.hasSum_re (hs.div_const (2 * π))).congr_fun fun p => ?_
  simp_rw [mul_assoc, integral_const_mul, inversion hv]
  rw [mul_left_comm, mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
lemma AtTwo.integrable_vertical (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => F (2 + y * I) * kernel v t (2 + y * I)) := by
  have hc : Continuous (fun y : ℝ => F (2 + y * I)) := by
    have he (y : ℝ) := (h (2 + y * I) (by simp)).tsum_eq
    simp_rw [← he]
    exact continuous_tsum (fun _ => by fun_prop) h.mass.summable
      (fun p y => (norm_term p (by simp)).le)
  refine ((integrable_norm_kernel hv t).const_mul (massTwo w)).mono' ?_ ?_
  · unfold kernel
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _)
lemma AtTwo.vertical_le (h : AtTwo F w) {v t E : ℝ}
    (hv : 0 < v) (hE : 0 ≤ E) (s : Finset Nat.Primes)
    (hout : ∀ p ∉ s, density v (Real.log p.val - t) ≤ Real.exp (-Real.log p.val) * E) :
    (vertical (fun z => F z * kernel v t z)).re ≤
      (∑ p ∈ s, w p * density v (Real.log p.val - t)) + massTwo w * E := by
  let f (p : Nat.Primes) := w p * density v (Real.log p.val - t)
  have hs : HasSum (fun p => if p ∈ s then f p else 0) (∑ p ∈ s, f p) := by
    rw [show ∑ p ∈ s, f p = ∑ p ∈ s, if p ∈ s then f p else 0 from
      Finset.sum_congr rfl (fun _ hp => (if_pos hp).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hp => if_neg hp)
  refine hasSum_le ?_ (h.hasSum_density hv t) (hs.add (h.mass.mul_right E))
  intro p
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hp
    rw [zero_add, mul_assoc]
    exact mul_le_mul (le_abs_self _) (hout p hp) (density_nonneg _ _) (abs_nonneg _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter
open scoped Topology ComplexConjugate
public def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Choice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι κ τ : Type*}
private theorem potential_step (T : Finset τ) (u x : τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ t ∈ T, |x t| ≤ M) (h : ∑ t ∈ T, exp (u t) * x t ≤ 0) :
    ∑ t ∈ T, exp (x t + u t) ≤ (∑ t ∈ T, exp (u t)) * exp (M ^ 2) := by
  calc
    _ ≤ ∑ t ∈ T, exp (u t) * (exp (M ^ 2) + x t) := by
      apply sum_le_sum
      intro t ht
      rw [add_comm, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hs : x t ^ 2 ≤ M ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2
      have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hx t ht).trans hM))).2
      linarith [add_one_le_exp (M ^ 2)]
    _ ≤ _ := by
      simp_rw [mul_add]
      rwa [sum_add_distrib, ← Finset.sum_mul, add_le_iff_nonpos_right]
private theorem potential (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (loss : ι → κ → τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ i, ∀ k ∈ K, ∀ t ∈ T, |loss i k t| ≤ M)
    (hresp : ∀ i (w : τ → ℝ), (∀ t, 0 ≤ w t) →
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0)
    (I : Finset ι) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, exp (∑ i ∈ I, loss i (a i) t) ≤ T.card * exp (I.card * M ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hK
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    let u t := ∑ j ∈ I, loss j (a j) t
    obtain ⟨k, hk, hresp'⟩ := hresp i (fun t ↦ exp (u t)) (fun _ ↦ (exp_pos _).le)
    let a' j := if j = i then k else a j
    refine ⟨a', ?_, ?_⟩
    · intro j
      dsimp [a']
      split
      · exact hk
      · exact ha j
    · have hsum (t : τ) :
          ∑ j ∈ insert i I, loss j (a' j) t = loss i k t + u t := by
        rw [sum_insert hi, show a' i = k by simp [a'], add_right_inj]
        refine sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [a', hji]
      simp only [hsum, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, exp_add, ← mul_assoc]
      apply (potential_step T u (loss i k) hM (hx i k hk) hresp').trans
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
private theorem average_le (K : Finset κ) {p f : κ → ℝ} {y : ℝ}
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : ∑ k ∈ K, p k ≤ 1) (hy : 0 ≤ y)
    (hf : ∀ k ∈ K, f k ≤ y) :
    ∑ k ∈ K, p k * f k ≤ y :=
  calc
    _ ≤ ∑ k ∈ K, p k * y :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k hk) (hp k hk)
    _ ≤ y := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hy hprob
theorem choose_options [Fintype ι] (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (score : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hprob : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, score i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : T.card ≤ exp (θ * ε - Fintype.card ι * (θ * M) ^ 2)) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * score i k t ≤ (∑ i, score i (a i) t) + ε := by
  let base i t := ∑ k ∈ K, p i k * score i k t
  let loss i k t := θ * (base i t - score i k t)
  have hx (i : ι) (k : κ) (hk : k ∈ K) (t : τ) (ht : t ∈ T) :
      |loss i k t| ≤ θ * M := by
    have h0 : 0 ≤ base i t := sum_nonneg fun j hj ↦
      mul_nonneg (hp i j hj) (hs i j hj t ht).1
    have h1 : base i t ≤ M :=
      average_le K (hp i) (hprob i) hM (fun j hj ↦ (hs i j hj t ht).2)
    dsimp [loss]
    rw [abs_mul, abs_of_pos hθ]
    obtain ⟨h2, h3⟩ := hs i k hk t ht
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hθ.le <;> linarith
  have resp (i : ι) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) :
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0 := by
    let total k := ∑ t ∈ T, w t * score i k t
    obtain ⟨k, hk, hk'⟩ := K.exists_max_image total hK
    have htotal : 0 ≤ total k := sum_nonneg fun t ht ↦
      mul_nonneg (hw t) (hs i k hk t ht).1
    refine ⟨k, hk, ?_⟩
    suffices ∑ t ∈ T, w t * base i t ≤ total k by
      calc
        _ = θ * ((∑ t ∈ T, w t * base i t) - total k) := by
          dsimp [loss, total]
          rw [← sum_sub_distrib, mul_sum]
          apply sum_congr rfl
          intros; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr this)
    calc
      _ = ∑ j ∈ K, p i j * total j := by
        simp only [base, total, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ mul_left_comm _ _ _
      _ ≤ total k := average_le K (hp i) (hprob i) htotal hk'
  obtain ⟨a, ha, H⟩ := potential T hK loss hsmall hx resp univ
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have h : ∑ i, loss i (a i) t ≤ θ * ε := by
    apply exp_le_exp.mp
    refine le_trans ?_ (H.trans ?_)
    · exact single_le_sum (fun t _ ↦ (exp_pos (∑ i, loss i (a i) t)).le) ht
    · rw [card_univ]
      rwa [← le_div_iff₀ (exp_pos _), ← exp_sub]
  rw [show ∑ i, loss i (a i) t = θ * ∑ i, (base i t - score i (a i) t)
        by rw [mul_sum], sum_sub_distrib] at h
  rw [add_comm _ ε, ← sub_le_iff_le_add]
  exact le_of_mul_le_mul_left h hθ
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset
noncomputable section
section
public structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))
namespace Mesh
variable {B : ℝ} {N : ℕ} (g : Mesh B N)
public def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B
public def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B
theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _
theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i
private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1
theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h
theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩
end Mesh
end
private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]
variable {B : ℝ} {N : ℕ}
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ if_pos i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := if_pos i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith
public def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q
theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1)
    (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hn0 : 0 < (N : ℝ) := by positivity
  have hlo' : B / N / 2 ≤ d := by
    linarith only [hlo, div_le_self (by positivity : 0 ≤ B / N / 2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo hn0.le,
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, ?_⟩
  intro t k p hp q hq i j hpi hqj
  obtain rfl | hne := eq_or_ne i j
  · by_contra h
    apply not_le.mpr (hspace p hp q hq h)
    rw [abs_le]
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp hpi
    obtain ⟨hq₁, hq₂⟩ := abs_le.mp hqj
    constructor <;> linarith
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have he : (n : ℝ) = i.val - (j.val : ℝ) := Nat.cast_sub (show j.val ≤ i.val from hji.le)
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [he, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  have havoid : 6 * δ < |d - (x p - x q) / n| :=
    hd (n, p, q) (mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_product.mpr ⟨hp, hq⟩⟩)
  exfalso
  apply not_le.mpr havoid
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open Finset Real
variable {ι : Type*} {B R : ℝ} {N : ℕ}
theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact if_neg (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ if_neg (h i hi))]
    exact hM
private def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋
private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]
private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith
private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring
namespace Mesh
public def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0
private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0
variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}
private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 2 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 2 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [if_neg hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [if_pos hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← if_pos h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [if_pos hl'] at this
    linarith [hW' y]
private theorem expected_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t)
        + (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hexp : (∑ p ∈ P, w p * g.inclusion W R (3 * δ) (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R (3 * δ) (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j hi hj
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R (3 * δ) (x p + t) +
        (g.boundaryCharge R (3 * δ) (x p + t) + 2 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)
private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]
private theorem score_mono (g : Mesh B N) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin N) (k : ℤ)
    {r r' t t' : ℝ} (h : |t - t'| ≤ r - r') :
    g.score P x w r i k t ≤ g.score P x w r' i k t' := by
  obtain ⟨ht, ht'⟩ := abs_le.mp h
  apply sum_le_sum
  intro p hp
  split
  · rename_i hh
    rw [if_pos (by constructor <;> linarith [hh.1, hh.2])]
  · split <;> [exact hw p hp; exact le_rfl]
private theorem exists_net (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * R / δ + 1 ∧
      ∀ t : ℝ, |t| ≤ R → ∃ y ∈ T, |t - y| ≤ δ := by
  refine ⟨(range (⌊2 * R / δ⌋₊ + 1)).image (fun i : ℕ ↦ i * δ - R), ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
    refine ⟨⌊(t + R) / δ⌋₊ * δ - R, ?_, ?_⟩
    · apply mem_image_of_mem
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ t + R by linarith) hδ.le)
      have h₁ := Nat.lt_floor_add_one ((t + R) / δ)
      rw [le_div_iff₀ hδ] at h₀
      rw [div_lt_iff₀ hδ] at h₁
      rw [abs_le]
      constructor <;> linarith
theorem sample (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : 2 * R / δ + 1 ≤ exp (θ * ε - N * (θ * M) ^ 2)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, |t| ≤ R →
        (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
          ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ (hw p hp).1
  have hW' : ∀ z, W z ≤ 1 := fun z ↦ by simpa using hprob z {0}
  obtain ⟨T, hcard, hnet⟩ := exists_net (show 0 ≤ R by linarith) hδ
  obtain ⟨a, ha, hround⟩ := choose_options (ε := ε) T ⟨0, zero_mem_periods hB hR⟩
    (g.score P x w (2 * δ)) (fun i k ↦ W (g.left i k))
    (fun _ _ _ ↦ hW _) (fun _ ↦ hprob _ _) hM
    (fun _ _ _ _ _ ↦ g.bounded_score hspace hM hw (by positivity) _ _ _)
    hθ hsmall (by simpa using hcard.trans hunion)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have ⟨h₀, h₁⟩ := (mem_periods hB _).mp (ha i)
    have ⟨h₀', h₁'⟩ := g.bounds i (a i)
    exact ⟨h₀.trans h₀', h₁'.trans h₁⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := hnet t ht
    apply (g.expected_bound hR hW hW' hlip hM hw hdisp t).trans
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hround y hy).trans ?_)
    ·
      refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (g.score_mono hw' i k (by linarith)) (hW _)
    ·
      refine add_le_add ?_ le_rfl
      apply sum_le_sum
      intro i _
      exact g.score_mono hw' i (a i) (by rw [abs_sub_comm]; linarith)
end Mesh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale ===
section
noncomputable section
open Filter Real Set
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
public def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100
public structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength
public structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1
public def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w
public structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c
public structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H
namespace Scale
public def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
public def X : ℝ := Xval s.b s.m
lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl
lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge
lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)
lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m
lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m
lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)
lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity
lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap
lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b
lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b
lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m
lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)
end Scale
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
public def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60
public def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
public def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..
public def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w
public structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb
public def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)
public def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

namespace OAI.ERH
public def _m1 : Prop := ∀ h : ℝ, 0 ≤ h → Real.log (Nat.card (OAI.NumberTheory.ExtendedRiemannHypothesis.WidthBox ℚ h)) ≤ Module.finrank ℚ ℚ * (h + Real.log 3)
end OAI.ERH

section

noncomputable section

namespace ERHBridge

open NumberField Filter
open scoped Topology Classical

private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

theorem erh_of_criticalLine
    (hCL : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)) :
    type_of% @ERH.extended_riemann_hypothesis := by
  intro K _ _ Z hZ s h0 h1 hs
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  letI : NumberField ι.fieldRange := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, _, heq, hline⟩ := hCL ι.fieldRange
  let M : ℂ → ℂ := fun z => g z / (z - 1)
  have hM_an : AnalyticOnNhd ℂ M {1}ᶜ := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    have hdiff : DifferentiableOn ℂ M {1}ᶜ :=
      hg.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const 1))
        (fun w hw => sub_ne_zero.mpr (by simpa using hw))
    exact hdiff.analyticOnNhd isOpen_compl_singleton z hz
  have hEv : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hEq : Set.EqOn Z M {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton) hM_an
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    filter_upwards [hEv] with z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [hZ.2 z hz, dedekindZeta_eq e]
    simp only [M, heq z hz, mul_div_cancel_left₀ _ hz1]
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  have hMs : M s = 0 := (hEq hne).symm.trans hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hgs : g s = 0 := (div_eq_zero_iff.mp hMs).resolve_right hs1
  exact hline s h0 h1 hgs

end ERHBridge
end


namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1
def H1 : Prop := OAI.ERH._m1
def H2 : Prop := OAI.ERH._m1 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1.H1 :=
  fun h1 h2 K _ _ => @ERHBridge.erh_of_criticalLine (h2 h1) K _ _

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1
