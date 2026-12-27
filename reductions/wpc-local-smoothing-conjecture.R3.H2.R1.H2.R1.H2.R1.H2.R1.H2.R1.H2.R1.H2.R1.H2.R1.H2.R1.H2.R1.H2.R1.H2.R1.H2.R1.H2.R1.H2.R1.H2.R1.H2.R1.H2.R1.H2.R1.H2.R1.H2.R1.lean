import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointWithinBase ===
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff BoundedContinuousFunction Convex
namespace OAI.Analysis.Normed.Function.Holder
variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ Z] in
theorem joint_parameter_mean_value {A : Type*} {u : Z} {v w : A → Z} {l : Filter A}
    (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    {f : A → Z → F} {f' : A → Z → Z →L[ℝ] F}
    (hd : ∀ᶠ p in l ×ˢ 𝓝 u, HasFDerivAt (f p.1) (f' p.1 p.2) p.2)
    {φ : Z →L[ℝ] F} (hc : Tendsto (Function.uncurry f') (l ×ˢ 𝓝 u) (𝓝 φ)) :
    (fun a => f a (v a) - f a (w a) - φ (v a-w a)) =o[l] (fun a => v a-w a) := by
  rw [isLittleO_iff]
  intro ε hε
  have hd' : ∀ᶠ a in l, ∀ z ∈ [w a -[ℝ] v a], HasFDerivAt (f a) (f' a z) z := by
    have hh : ∀ᶠ p in l ×ˢ 𝓝[univ] u, HasFDerivAt (f p.1) (f' p.1 p.2) p.2 := by
      simpa only [nhdsWithin_univ] using hd
    exact hh.segment_of_prod_nhdsWithin hw hv (by simp)
  have hc' : ∀ᶠ a in l, ∀ z ∈ [w a -[ℝ] v a], ‖f' a z-φ‖ < ε := by
    have hh := (Metric.tendsto_nhds.mp hc) ε hε
    simp only [dist_eq_norm] at hh
    have hh' : ∀ᶠ p in l ×ˢ 𝓝[univ] u, ‖f' p.1 p.2-φ‖ < ε := by
      simpa only [nhdsWithin_univ,Function.uncurry] using! hh
    exact hh'.segment_of_prod_nhdsWithin hw hv (by simp)
  filter_upwards [hd',hc'] with a ha hb
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (ha z hz).hasFDerivWithinAt) (fun z hz => (hb z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
theorem hasFDerivWithinAt_joint_bcf
    {U : Set Z} {S K : Set E} (hU : IsOpen U) (hSK : S ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U)
    (p : Z × E) (hp : p ∈ U ×ˢ S)
    (hsp : HasFDerivWithinAt (boundedZeroExtension (a p.1))
      (boundedZeroExtension (b p.1) p.2) S p.2) :
    HasFDerivWithinAt (fun q : Z × E => boundedZeroExtension (a q.1) q.2)
      (jointBCFDerivative a b p) (U ×ˢ S) p := by
  have ha' : ContinuousOn (fderiv ℝ a) U :=
    ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hpart : ContinuousOn
      (fun q : Z × E => (zeroEvalCLM K q.2).comp (fderiv ℝ a q.1)) (U ×ˢ S) := by
    apply continuousOn_clm_apply.mpr
    intro v
    simpa only [ContinuousLinearMap.comp_apply,zeroEvalCLM_apply] using
      continuousOn_joint_bcf hSK (fun z => fderiv ℝ a z v) (ha'.clm_apply continuousOn_const)
  let l : Filter (Z × E) := 𝓝 p.1 ×ˢ 𝓝[S] p.2
  have hl : 𝓝[U ×ˢ S] p = l := by
    rw [nhdsWithin_prod_eq, hU.nhdsWithin_eq hp.1]
  have hmap : Tendsto (fun t : (Z × E) × Z => (t.2,t.1.2))
      (l ×ˢ 𝓝 p.1) l :=
    tendsto_snd.prodMk (tendsto_snd.comp tendsto_fst)
  have hc : Tendsto
      (fun t : (Z × E) × Z => (zeroEvalCLM K t.1.2).comp (fderiv ℝ a t.2))
      (l ×ˢ 𝓝 p.1) (𝓝 ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1))) := by
    have ht := hpart p hp
    rw [ContinuousWithinAt,hl] at ht
    exact ht.comp hmap
  have hparam :
      (fun q : Z × E => boundedZeroExtension (a q.1) q.2 -
        boundedZeroExtension (a p.1) q.2 -
          ((zeroEvalCLM K p.2).comp (fderiv ℝ a p.1)) (q.1-p.1))
        =o[l] (fun q : Z × E => q.1-p.1) := by
    apply joint_parameter_mean_value
      (f := fun q z => boundedZeroExtension (a z) q.2)
      (f' := fun q z => (zeroEvalCLM K q.2).comp (fderiv ℝ a z))
      tendsto_fst tendsto_const_nhds
    · filter_upwards [tendsto_snd.eventually (hU.mem_nhds hp.1)] with t ht
      have hd := (((ha t.2 ht).contDiffAt (hU.mem_nhds ht)).differentiableAt
        (by norm_num)).hasFDerivAt
      have hv := (zeroEvalCLM K t.1.2).hasFDerivAt.comp t.2 hd
      simpa only [Function.comp_def,zeroEvalCLM_apply] using! hv
    · exact hc
  have hspace := hsp.isLittleO.comp_tendsto
    (tendsto_snd : Tendsto (Prod.snd : Z × E → E) l (𝓝[S] p.2))
  have hb₁ : (fun q : Z × E => q.1-p.1) =O[l] (fun q : Z × E => q-p) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun q => by
      simpa only [one_mul,Prod.fst_sub] using! norm_fst_le (q-p))
  have hb₂ : (fun q : Z × E => q.2-p.2) =O[l] (fun q : Z × E => q-p) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun q => by
      simpa only [one_mul,Prod.snd_sub] using! norm_snd_le (q-p))
  rw [hasFDerivWithinAt_iff_isLittleO,hl]
  have hs := (hparam.trans_isBigO hb₁).add (hspace.trans_isBigO hb₂)
  convert hs using 1
  funext q
  simp only [jointBCFDerivative,ContinuousLinearMap.coprod_apply,
    Prod.fst_sub,Prod.snd_sub,ContinuousLinearMap.comp_apply,zeroEvalCLM_apply,
    Function.comp_def]
  abel
theorem joint_bcf_contDiff_one_within [FiniteDimensional ℝ E]
    {U : Set Z} {S K : Set E} (hU : IsOpen U) (hSK : S ⊆ K)
    (a : Z → K →ᵇ F) (b : Z → K →ᵇ (E →L[ℝ] F))
    (ha : ContDiffOn ℝ 1 a U) (hb : ContinuousOn b U)
    (hsp : ∀ z ∈ U, ∀ x ∈ S, HasFDerivWithinAt (boundedZeroExtension (a z))
      (boundedZeroExtension (b z) x) S x) :
    ContDiffOn ℝ 1 (fun q : Z × E => boundedZeroExtension (a q.1) q.2) (U ×ˢ S) := by
  apply OAI.Analysis.PDE.Dirichlet.contDiffOn_succ_of_derivative_field 0 (G := jointBCFDerivative a b)
  · apply contDiffOn_zero.mpr
    apply continuousOn_clm_apply.mpr
    intro v
    have ha' := ha.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have h₁ := continuousOn_joint_bcf hSK (fun z => fderiv ℝ a z v.1)
      (ha'.clm_apply continuousOn_const)
    have h₂ := (continuousOn_joint_bcf hSK b hb).clm_apply (g := fun _ : Z × E => v.2)
      continuousOn_const
    simpa only [jointBCFDerivative_apply,Pi.add_apply] using! h₁.add h₂
  · intro p hp
    exact hasFDerivWithinAt_joint_bcf hU hSK a b ha p hp (hsp p.1 hp.1 p.2 hp.2)
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointWithinLinear ===
section
noncomputable section
open Set
open scoped ContDiff BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {Z E F H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local instance withinFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance withinFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance withinSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance withinSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem joint_linear_bcf_contDiff_one_within {U : Set Z} {S K : Set E}
    (hU : IsOpen U) (hSK : S ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (hjet : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) S x)
    (u : Z → H) (hu : ContDiffOn ℝ 1 u U) :
    ContDiffOn ℝ 1 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ S) ∧
      ∀ p ∈ U ×ˢ S, HasFDerivWithinAt
        (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2)
        (jointJetDerivative L₀ L₁ u p) (U ×ˢ S) p := by
  have ha := L₀.contDiff.comp_contDiffOn hu
  refine ⟨joint_bcf_contDiff_one_within hU hSK _ _ ha
    (L₁.continuous.comp_continuousOn hu.continuousOn)
    (fun z hz x hx => hjet (u z) x hx),?_⟩
  intro p hp
  have he : fderiv ℝ (fun z => L₀ (u z)) p.1 = L₀.comp (fderiv ℝ u p.1) :=
    (L₀.hasFDerivAt.comp p.1
      (((hu p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv
  have hd := hasFDerivWithinAt_joint_bcf hU hSK
    (fun z => L₀ (u z)) (fun z => L₁ (u z)) ha p hp (hjet (u p.1) p.2 hp.2)
  simpa only [jointBCFDerivative,he,jointJetDerivative] using hd
theorem joint_linear_bcf_contDiff_two_within {U : Set Z} {S K : Set E}
    (hU : IsOpen U) (hSK : S ⊆ K)
    (L₀ : H →L[ℝ] (K →ᵇ F)) (L₁ : H →L[ℝ] (K →ᵇ (E →L[ℝ] F)))
    (L₂ : H →L[ℝ] (K →ᵇ (E →L[ℝ] E →L[ℝ] F)))
    (hjet₀ : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₀ v)) (boundedZeroExtension (L₁ v) x) S x)
    (hjet₁ : ∀ v : H, ∀ x ∈ S, HasFDerivWithinAt
      (boundedZeroExtension (L₁ v)) (boundedZeroExtension (L₂ v) x) S x)
    (u : Z → H) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (L₀ (u p.1)) p.2) (U ×ˢ S) := by
  have hu₁ : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  apply OAI.Analysis.PDE.Dirichlet.contDiffOn_succ_of_derivative_field 1
    (G := jointJetDerivative L₀ L₁ u)
  · apply contDiffOn_clm_apply.mpr
    intro w
    have hparam : ContDiffOn ℝ 1 (fun z => fderiv ℝ u z w.1) U :=
      (hu.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
    have hA := (joint_linear_bcf_contDiff_one_within hU hSK L₀ L₁ hjet₀
      (fun z => fderiv ℝ u z w.1) hparam).1
    have hB := (joint_linear_bcf_contDiff_one_within hU hSK L₁ L₂ hjet₁ u hu₁).1
    have hsum : ContDiffOn ℝ 1 (fun p : Z × E =>
        boundedZeroExtension (L₀ (fderiv ℝ u p.1 w.1)) p.2 +
        boundedZeroExtension (L₁ (u p.1)) p.2 w.2) (U ×ˢ S) :=
      hA.add (hB.clm_apply contDiffOn_const)
    simpa only [Nat.cast_one,jointJetDerivative_apply] using! hsum
  · exact (joint_linear_bcf_contDiff_one_within hU hSK L₀ L₁ hjet₀ u hu₁).2
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointClosed ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance closedJointFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedJointFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedJointSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedJointSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedJointGroup : NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
local instance closedJointSpace : NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance
omit [Nontrivial E] in
theorem contDiffOn_joint_value_closed (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 2 (fun p : Z × E => boundedZeroExtension (C2Holder.value (u p.1)) p.2)
      (U ×ˢ {x | r x ≤ 0}) := by
  exact joint_linear_bcf_contDiff_two_within hU (Subset.rfl)
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v x hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).1)
    (fun v x hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).2) u hu
omit [Nontrivial E] in
theorem hasFDerivWithinAt_joint_value_closed (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 1 u U)
    (p : Z × E) (hp : p ∈ U ×ˢ {x | r x ≤ 0}) :
    HasFDerivWithinAt (fun q : Z × E => boundedZeroExtension (C2Holder.value (u q.1)) q.2)
      (jointJetDerivative (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
        (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α)) u p)
      (U ×ˢ {x | r x ≤ 0}) p :=
  (joint_linear_bcf_contDiff_one_within hU Subset.rfl
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α))
    (C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := α))
    (fun v _ hx => (OAI.Analysis.PDE.Dirichlet.c2Holder_closed_derivative_fields hr hreg v hx).1) u hu).2 p hp
omit [Nontrivial E] in
theorem contDiffOn_joint_value_parameterDirections_closed
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z) :
    ContDiffOn ℝ 2 (fun p : Z × E =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) p.2)
      (U ×ˢ {x | r x ≤ 0}) :=
  C2Holder.contDiffOn_joint_value_closed hU hr hreg (parameterDirections u ws)
    ((contDiffOn_parameterDirections hU u hu ws).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointClosedChart ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {Z E F X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set Z} {S : Set X} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
omit [Nontrivial E] in
theorem contDiffOn_joint_value_closed_chart
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U)
    (G : X → E) (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0}) :
    ContDiffOn ℝ 2 (fun p : Z × X => boundedZeroExtension (C2Holder.value (u p.1)) (G p.2))
      (U ×ˢ S) := by
  have hmap : ContDiffOn ℝ 2 (fun p : Z × X => (p.1,G p.2)) (U ×ˢ S) :=
    contDiffOn_fst.prodMk (hG.comp contDiffOn_snd (fun p hp => hp.2))
  exact (C2Holder.contDiffOn_joint_value_closed hU hr hreg u hu).comp hmap
    (fun p hp => ⟨hp.1,hGS hp.2⟩)
omit [Nontrivial E] in
theorem contDiffOn_joint_value_parameterDirections_closed_chart
    (hU : IsOpen U) (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ ∞ u U) (ws : List Z)
    (G : X → E) (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0}) :
    ContDiffOn ℝ 2 (fun p : Z × X =>
      boundedZeroExtension (C2Holder.value (parameterDirections u ws p.1)) (G p.2)) (U ×ˢ S) :=
  C2Holder.contDiffOn_joint_value_closed_chart hU hr hreg (parameterDirections u ws)
    ((contDiffOn_parameterDirections hU u hu ws).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) G hG hGS
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.BoundaryExtraction ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T E X F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [Nontrivial E] in
theorem contDiffOn_mixed_closed_chart_parameter
    {S : Set Z} {W : Set (Z × T)} (hS : IsOpen S) (hW : IsOpen W)
    (hSW : ∀ z ∈ S, (z,(0:T)) ∈ W)
    {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (hU : ContDiffOn ℝ ∞ U W)
    {Q : Set X} (G : X → E) (hG : ContDiffOn ℝ 2 G Q)
    (hGQ : MapsTo G Q {x | r x ≤ 0})
    (f : Z × X → F) (A : T →L[ℝ] X)
    (he : ∀ z ∈ S, ∀ x (hx : x ∈ Q),
      (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((z,0)+s))
        ⟨G x,hGQ hx⟩) =ᶠ[𝓝 0] fun s ↦ f (z+s.1,x+A s.2))
    (N : ℕ) (v : Fin N → Z × T) :
    ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
      (fun s : Z × T ↦ f (p.1+s.1,p.2+A s.2)) 0 v) (S ×ˢ Q) := by
  have hd : ContDiffOn ℝ ∞ (fun z ↦ iteratedFDeriv ℝ N U (z,0) v) S :=
    (ParameterDeformation.contDiffOn_mixed_derivative hW hU N v).comp
      (contDiffOn_id.prodMk contDiffOn_const) hSW
  apply (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_joint_value_closed_chart hS hr hreg
    (fun z ↦ iteratedFDeriv ℝ N U (z,0) v) (hd.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) G hG hGQ).congr
  intro p hp
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hGQ hp.2)]
  exact (ParameterDeformation.value_mixed_parameter_eq_of_germ
    ((hU (p.1,0) (hSW p.1 hp.1)).contDiffAt (hW.mem_nhds (hSW p.1 hp.1)))
    ⟨G p.2,hGQ hp.2⟩ _ (he p.1 hp.1 p.2 hp.2) N v).symm
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.FamilyGerms ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
omit [NormedSpace ℝ Z] in
theorem mixed_translation_family_germs
    {Φ : T × E → E} {G : X → E} {Q : Set X} (hGQ : MapsTo G Q K)
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {p₀ : Z} {a : X} (A : T →L[ℝ] X)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun p : T × X ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      fun p ↦ G (p.2+A p.1)) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ a ∈ O ∧
        ∀ p ∈ S, ∀ x (hx : x ∈ Q ∩ O),
          (fun s : Z × T ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U ((p,0)+s)) ⟨G x,hGQ hx.1⟩)
            =ᶠ[𝓝 0] fun s ↦ f (p+s.1,G (x+A s.2)) := by
  rw [nhds_prod_eq] at hvalue
  obtain ⟨S₀,hS₀,V,hV,hSV⟩ := Filter.mem_prod_iff.mp hvalue
  obtain ⟨S,hSS₀,hS,hp₀⟩ := mem_nhds_iff.mp hS₀
  obtain ⟨O,hO,ha,hgerm⟩ := ParameterDeformation.exists_open_parameter_germ_slices hflow
  refine ⟨S,hS,hp₀,O,hO,ha,?_⟩
  intro p hp x hx
  have hnear : ∀ᶠ q in 𝓝 (p,(0:T)), ∀ y : K,
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U q) y = f (q.1,Φ (q.2,y)) := by
    rw [nhds_prod_eq]
    exact Filter.mem_prod_iff.mpr ⟨S,hS.mem_nhds hp,V,hV,
      fun q hq ↦ hSV ⟨hSS₀ hq.1,hq.2⟩⟩
  have ht : Tendsto (fun s : Z × T ↦ (p,0)+s) (𝓝 0) (𝓝 (p,(0:T))) := by
    have hc : Continuous (fun s : Z × T ↦ (p,0)+s) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : Z × T)
  have hf : ∀ᶠ s : Z × T in 𝓝 0, Φ (s.2,G x) = G (x+A s.2) :=
    (continuous_snd.tendsto (0 : Z × T)).eventually (hgerm x hx.2)
  filter_upwards [ht.eventually hnear,hf] with s hs hsflow
  have hv := hs ⟨G x,hGQ hx.1⟩
  simpa only [Prod.fst_add,Prod.snd_add,zero_add,hsflow] using hv
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.MixedRegularity ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
omit [Nontrivial E] in
theorem all_joint_mixed_tangent_orders
    {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {Φ : T × E → E} {G : X → E} {Q : Set X}
    (hG : ContDiffOn ℝ 2 G Q) (hGQ : MapsTo G Q {x | r x ≤ 0})
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {W : Set (Z × T)} (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    {p₀ : Z} {a : X} (hp₀ : (p₀,(0:T)) ∈ W) (A : T →L[ℝ] X)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x)))
    (hflow : (fun p : T × X ↦ Φ (p.1,G p.2)) =ᶠ[𝓝 (0,a)]
      fun p ↦ G (p.2+A p.1)) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ a ∈ O ∧
        ∀ (N : ℕ) (v : Fin N → Z × T), ContDiffOn ℝ 2
          (fun p : Z × X ↦ iteratedFDeriv ℝ N
            (fun s : Z × T ↦ f (p.1+s.1,G (p.2+A s.2))) 0 v) (S ×ˢ (Q ∩ O)) := by
  obtain ⟨S₀,hS₀,hpS₀,O,hO,ha,hgerm⟩ := ParameterDeformation.mixed_translation_family_germs hGQ A hvalue hflow
  let S : Set Z := S₀ ∩ (fun p : Z ↦ (p,(0:T))) ⁻¹' W
  have hS : IsOpen S := hS₀.inter (hW.preimage (continuous_id.prodMk continuous_const))
  refine ⟨S,hS,⟨hpS₀,hp₀⟩,O,hO,ha,?_⟩
  intro N v
  exact ParameterDeformation.contDiffOn_mixed_closed_chart_parameter hS hW (fun _ hp ↦ hp.2) hr hreg U hU
    G (hG.mono inter_subset_left) (fun _ hx ↦ hGQ hx.1)
    (fun p : Z × X ↦ f (p.1,G p.2)) A
    (fun p hp x hx ↦ hgerm p hp.1 x hx) N v
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.GeometricFamilies ===
section
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def HasJointGeometricSolutionFamiliesAt
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ) (f : Z × E → ℝ)
    (hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ) (p₀ : Z) : Prop :=
  ∀ D : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r,
    ∃ U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ W : Set (Z × T),
      IsOpen W ∧ (p₀,(0:T)) ∈ W ∧ ContDiffOn ℝ ∞ U W ∧
      ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,D.map (p.2,x))
variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] [Nontrivial E]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ} {f : Z × E → ℝ}
  {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ} {p₀ : Z}
omit [FiniteDimensional ℝ Z] in
theorem HasJointGeometricSolutionFamiliesAt.joint_contDiffAt_interior
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩD α p₀)
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    {a : E} (ha : r a < 0) : ContDiffAt ℝ ∞ f (p₀,a) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_interior_periodicDomainDeformation e b r hr hrp ha
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.joint_contDiffAt_of_interior_flow (hΩD ha)
    ((hU (p₀,0) hp).contDiffAt (hW.mem_nhds hp)) hvalue hD
theorem HasJointGeometricSolutionFamiliesAt.all_joint_mixed_chart_orders
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) e b r f hΩD α p₀)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun x ↦ P' (G x)) =ᶠ[𝓝 (0:X)] id)
    (ℓ : X →L[ℝ] ℝ) (c : ℝ)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = c+ℓ x)
    (A : T →L[ℝ] X) (hA : ∀ t, ℓ (A t) = 0)
    {Q : Set X} (hGQ : MapsTo G Q {x | r x ≤ 0}) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ O : Set X, IsOpen O ∧ (0:X) ∈ O ∧
        ∀ (N : ℕ) (v : Fin N → Z × T), ContDiffOn ℝ 2
          (fun p : Z × X ↦ iteratedFDeriv ℝ N
            (fun s : Z × T ↦ f (p.1+s.1,G (p.2+A s.2))) 0 v) (S ×ˢ (Q ∩ O)) := by
  obtain ⟨D,hD⟩ := ParameterDeformation.exists_boundary_periodicDomainDeformation j e b r hrp hG hP rfl
    hinv ℓ c hlevel A hA
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.all_joint_mixed_tangent_orders hr hreg (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).contDiffOn hGQ
    hW hU hp A hvalue hD
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.JointFamily ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Metric Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Topology
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}

local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
theorem PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (S.data z₀).defining
      (S.referenceValue z₀) hΩK α z₀ := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hρ : 0 < δ / 2 := half_pos hδ
  have hclosed : closedBall z₀ (δ / 2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨A⟩ := nonempty_packetSmoothCoefficients R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    (isCompact_closedBall z₀ (δ / 2)) (fun z hz => (hclosed hz).1.le)
  obtain ⟨J⟩ := OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts (by omega : 0 < n + 2) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
    (S.data z₀).compact (S.data z₀).defining_smooth (S.data z₀).defining_periodic
    (S.data z₀).bounded (S.data z₀).regular hΩK hα hα1.le
  intro D
  obtain ⟨F⟩ := nonempty_packetFlowFields A D (S.data z₀).compact
    (S.data z₀).defining_smooth.continuous (S.data z₀).defining_periodic
    (S.data z₀).bounded hα.le hα1.le (isOpen_ball (x := z₀) (ε := δ / 2))
  have hp₀ : (z₀,(0:T)) ∈ ball z₀ (δ/2) ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨mem_ball_self hρ,by simpa only [norm_zero,Set.mem_ofPred_eq] using D.radius_pos⟩
  have hrl : ∀ x, (S.data z₀).defining x ≤ 0 →
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 :=
    fun x hx => ((S.physical z₀ hz₀).closed x).mp hx
  obtain ⟨x,hx⟩ := paddedPhysicalDefining_nonempty (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le
  let : Nonempty {x | (S.data z₀).defining x ≤ 0} :=
    ⟨⟨x,((S.physical z₀ hz₀).closed x).mpr hx⟩⟩
  have hb := F.base_values (mem_ball_self hρ) (mem_closedBall_self hρ.le) hz₀.1.le hrl
  have hB : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
        fderiv ℝ (fderiv ℝ (S.data z₀).background) x := by
    intro x
    rw [(S.physical z₀ hz₀).background]
    exact (hb x).2.2.1
  have hF : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = (S.data z₀).density x := by
    intro x
    rw [(S.physical z₀ hz₀).density]
    exact (hb x).2.2.2
  obtain ⟨w,W,hW,hW₀,hWsub,hw,_,hsolve⟩ := (S.solution z₀).exists_positive_parameter_family
    F.analytic J hα hα1 (isOpen_ball.prod (isOpen_lt continuous_norm continuous_const)) hp₀
    (fun x => (hb x).1) (fun x => (hb x).2.1) hB hF
  let inc := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))).subtypeL
  refine ⟨fun p => inc (w p),W,hW,hW₀,inc.contDiff.comp_contDiffOn hw,?_⟩
  filter_upwards [hW.mem_nhds hW₀] with p hp
  intro x
  exact S.referenceValue_eq_of_packet_flow_branch hz₀ F J hα.le
    (hclosed (ball_subset_closedBall (hWsub hp).1))
    (ball_subset_closedBall (hWsub hp).1) (hWsub hp) (w p)
    (hsolve p hp).1 (hsolve p hp).2 x
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.Interior ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped Topology ContDiff
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}
variable (S : PaddedSolutionFamily (n+1) a
  (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
  (hh : 0 < h)
  (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
    (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
include hh hfreq
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_self
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z) (z,x) := by
  have hΩK : {y | (S.data z).defining y < 0} ⊆ {y | (S.data z).defining y ≤ 0} := by
    intro y hy
    exact show (S.data z).defining y ≤ 0 from (show (S.data z).defining y < 0 from hy).le
  have hc := S.hasJointGeometricSolutionFamiliesAt (T := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) hh hfreq hz
    (α := 1/2) (by norm_num) (by norm_num) hΩK
  exact hc.joint_contDiffAt_interior (S.data z).defining_smooth.continuous
    (S.data z).defining_periodic (((S.physical z hz).interior x).mpr hx)
theorem PaddedSolutionFamily.physicalValue_joint_contDiffAt_interior
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ S.physicalValue (z,x) := by
  let H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) := fun p =>
    (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) (OAI.Analysis.PDE.Green.energyComplexTime z) p.2)
  have hc : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_reverse_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ H (z,x) := contDiffAt_fst.prodMk hcomp
  have hHself : H (z,x) = (z,x) := by
    dsimp only [H]
    rw [paddedPhysicalTransport_self (n+1) a _ ha hz.1.le hx.le]
  have hs : ContDiffAt ℝ ∞ (S.referenceValue z) (H (z,x)) := by
    rw [hHself]
    exact S.referenceValue_joint_contDiffAt_self hh hfreq hz hx
  apply (hs.comp (z,x) hH).congr_of_eventuallyEq
  have hnear : ∀ᶠ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 (z,x),
      paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 < 0 :=
    (contDiffAt_paddedPhysicalDefining_joint (n+1) a ha (z,x) hz.1.le hx.le).continuousAt
      |>.eventually_lt continuousAt_const hx
  have hznear : ∀ᶠ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 (z,x), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    continuous_fst.continuousAt.preimage_mem_nhds (OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a |>.mem_nhds hz)
  filter_upwards [hnear,hznear] with p hp hpz
  exact (S.referenceValue_inverse ha hz.1.le hpz.1.le hp.le).symm
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior
    {z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)} (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z₀) (z,x) := by
  let y := paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  have hy : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    dsimp only [y]
    rwa [paddedPhysicalTransport_defining (n+1) a _ _ ha hz.1.le hx.le]
  have hc : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) =>
      (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2))
      (z,x) := contDiffAt_fst.prodMk hcomp
  exact (S.physicalValue_joint_contDiffAt_interior hh hfreq hz hy).comp (z,x) hH
theorem PaddedSolutionFamily.local_physical_interior_representative
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z,x) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  let O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) := {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
    paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 < 0}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hpn : ∀ᶠ q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 p, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hp.1)
    have hqn : ∀ᶠ q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 p,
        paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 < 0 :=
      (contDiffAt_paddedPhysicalDefining_joint (n+1) a ha p hp.1.1.le hp.2.le).continuousAt
        |>.eventually_lt continuousAt_const hp.2
    exact hpn.and hqn
  refine ⟨O,hO,⟨hz,hx⟩,S.physicalValue,?_,?_⟩
  · intro p hp
    exact (S.physicalValue_joint_contDiffAt_interior hh hfreq hp.1 hp.2).contDiffWithinAt
  · intro p hp hpz hpx
    rfl
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CalculusJointChartAlgebra ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
local instance jointChartMapGroup (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) := inferInstance
local instance jointChartMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) := inferInstance
variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public def composeChartCurvature (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) : V →L[ℝ] V →L[ℝ] X :=
  ((ContinuousLinearMap.compL ℝ V E X).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ V E X) A).comp K
@[simp] theorem composeChartCurvature_apply
    (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) (v w : V) :
    composeChartCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl
theorem contDiffOn_composeChartCurvature {S : Set Z} {q : ℕ∞ω}
    {A : Z → E →L[ℝ] X} {B : Z → E →L[ℝ] E →L[ℝ] X}
    {J : Z → V →L[ℝ] E} {K : Z → V →L[ℝ] V →L[ℝ] E}
    (hA : ContDiffOn ℝ q A S) (hB : ContDiffOn ℝ q B S)
    (hJ : ContDiffOn ℝ q J S) (hK : ContDiffOn ℝ q K S) :
    ContDiffOn ℝ q (fun z => composeChartCurvature (A z) (B z) (J z) (K z)) S := by
  have hl := (ContinuousLinearMap.compL ℝ V E X).flip.contDiff.comp_contDiffOn hJ
  have hr := hB.clm_comp hJ
  have hp := (ContinuousLinearMap.compL ℝ V E X).contDiff.comp_contDiffOn hA
  exact (hl.clm_comp hr).add (hp.clm_comp hK)
theorem contDiff_composeChartCurvature {q : ℕ∞ω}
    {A : Z → E →L[ℝ] X} {B : Z → E →L[ℝ] E →L[ℝ] X}
    {J : Z → V →L[ℝ] E} {K : Z → V →L[ℝ] V →L[ℝ] E}
    (hA : ContDiff ℝ q A) (hB : ContDiff ℝ q B)
    (hJ : ContDiff ℝ q J) (hK : ContDiff ℝ q K) :
    ContDiff ℝ q (fun z => composeChartCurvature (A z) (B z) (J z) (K z)) := by
  exact contDiffOn_univ.mp (contDiffOn_composeChartCurvature
    hA.contDiffOn hB.contDiffOn hJ.contDiffOn hK.contDiffOn)
theorem scalar_jets_of_chart_inverse
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id) :
    (fderiv ℝ (u ∘ G) x).comp (fderiv ℝ P (G x)) = fderiv ℝ u (G x) ∧
    ∀ v w : E,
      fderiv ℝ (fderiv ℝ (u ∘ G)) x
          (fderiv ℝ P (G x) v) (fderiv ℝ P (G x) w) +
        fderiv ℝ (u ∘ G) x (fderiv ℝ (fderiv ℝ P) (G x) v w) =
      fderiv ℝ (fderiv ℝ u) (G x) v w := by
  have hf : ContDiffAt ℝ 2 (u ∘ G) (P (G x)) := by
    rw [hPG]
    exact hu.comp x hG
  have he : (fun y => (u ∘ G) (P y)) =ᶠ[𝓝 (G x)] u := by
    filter_upwards [hGP] with y hy
    change u (G (P y)) = u y
    rw [hy]
    rfl
  constructor
  · have hd := fderiv_fun_comp (G x) (hf.differentiableAt (by norm_num))
      (hP.differentiableAt (by norm_num))
    rw [hPG] at hd
    exact hd.symm.trans he.fderiv_eq
  · intro v w
    have hdd := OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hP v w
    rw [hPG] at hdd
    exact hdd.symm.trans (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w)
      (he.fderiv.fderiv_eq))
theorem scalar_secondJet_chart_identity
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) (v w : V) :
    fderiv ℝ (fderiv ℝ (u ∘ G)) x
        (((fderiv ℝ P (G x)).comp J) v) (((fderiv ℝ P (G x)).comp J) w) +
      fderiv ℝ (u ∘ G) x
        (composeChartCurvature (fderiv ℝ P (G x))
          (fderiv ℝ (fderiv ℝ P) (G x)) J K v w) =
    fderiv ℝ (fderiv ℝ u) (G x) (J v) (J w) + fderiv ℝ u (G x) (K v w) := by
  obtain ⟨hfirst,hsecond⟩ := scalar_jets_of_chart_inverse hu hG hP hPG hGP
  simp only [composeChartCurvature_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [← add_assoc, hsecond]
  exact congrArg (fun t => fderiv ℝ (fderiv ℝ u) (G x) (J v) (J w) + t)
    (congrArg (fun L : E →L[ℝ] ℝ => L (K v w)) hfirst)
theorem chart_jacobian_surjective
    {G : X → E} {P : E → X} {x : X}
    (hG : DifferentiableAt ℝ G x) (hP : DifferentiableAt ℝ P (G x))
    (hPG : (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (J : V →L[ℝ] E) (hJ : Function.Surjective J) :
    Function.Surjective ((fderiv ℝ P (G x)).comp J) := by
  have he : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ X := by
    rw [← fderiv_comp x hP hG]
    simpa only [Function.comp_def, fderiv_id] using hPG.fderiv_eq (𝕜 := ℝ)
  intro y
  obtain ⟨v,hv⟩ := hJ (fderiv ℝ G x y)
  refine ⟨v,?_⟩
  change fderiv ℝ P (G x) (J v) = y
  rw [hv]
  exact congrArg (fun L : X →L[ℝ] X => L y) he
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CalculusJointChartFields ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public def jointChartJacobian (P : E → X) (G : X → E) (J : Z × E → V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] X :=
  (fderiv ℝ P (G q.2)).comp (J (q.1,G q.2))
public def jointChartCurvature (P : E → X) (G : X → E)
    (J : Z × E → V →L[ℝ] E) (K : Z × E → V →L[ℝ] V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] X :=
  composeChartCurvature (fderiv ℝ P (G q.2)) (fderiv ℝ (fderiv ℝ P) (G q.2))
    (J (q.1,G q.2)) (K (q.1,G q.2))
public def jointChartBackground (G : X → E) (Bg : Z × E → V →L[ℝ] V →L[ℝ] ℝ)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] ℝ := Bg (q.1,G q.2)
public def jointChartLoad (G : X → E) (load : Z × E → ℝ) (q : Z × X) : ℝ :=
  load (q.1,G q.2)
theorem contDiff_jointChartJacobian {P : E → X} {G : X → E}
    {J : Z × E → V →L[ℝ] E}
    (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (jointChartJacobian P G J) := by
  have hg : ContDiff ℝ ∞ (fun q : Z × X => G q.2) := hG.comp contDiff_snd
  have hA := (hP.fderiv_right (m := ∞) (by simp)).comp hg
  have hJ' := hJ.comp (contDiff_fst.prodMk hg)
  exact hA.clm_comp hJ'
theorem contDiff_jointChartCurvature {P : E → X} {G : X → E}
    {J : Z × E → V →L[ℝ] E} {K : Z × E → V →L[ℝ] V →L[ℝ] E}
    (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (jointChartCurvature P G J K) := by
  have hD := hP.fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ (fun q : Z × X => G q.2) := hG.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun q : Z × X => (q.1,G q.2)) := contDiff_fst.prodMk hg
  exact contDiff_composeChartCurvature (hD.comp hg) (hDD.comp hg)
    (hJ.comp hq) (hK.comp hq)
theorem contDiff_jointChartBackground {G : X → E}
    {Bg : Z × E → V →L[ℝ] V →L[ℝ] ℝ}
    (hG : ContDiff ℝ ∞ G) (hBg : ContDiff ℝ ∞ Bg) :
    ContDiff ℝ ∞ (jointChartBackground G Bg) :=
  hBg.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))
theorem contDiff_jointChartLoad {G : X → E} {load : Z × E → ℝ}
    (hG : ContDiff ℝ ∞ G) (hl : ContDiff ℝ ∞ load) :
    ContDiff ℝ ∞ (jointChartLoad G load) :=
  hl.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem jointChartJacobian_surjective {P : E → X} {G : X → E}
    (J : Z × E → V →L[ℝ] E) {q : Z × X}
    (hG : DifferentiableAt ℝ G q.2) (hP : DifferentiableAt ℝ P (G q.2))
    (hi : (fun y => P (G y)) =ᶠ[𝓝 q.2] id)
    (hJ : Function.Surjective (J (q.1,G q.2))) :
    Function.Surjective (jointChartJacobian P G J q) :=
  chart_jacobian_surjective hG hP hi _ hJ
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CalculusJointChartMatrix ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
variable {n : ℕ} {E X Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem mooreChartMatrix_change_chart
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id)
    (Bg : (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (CoordinateSpace n 4) →L[ℝ] E) (K : (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) :
    mooreChartMatrix Bg ((fderiv ℝ P (G x)).comp J)
      (composeChartCurvature (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x)) J K)
      (fderiv ℝ (u ∘ G) x) (fderiv ℝ (fderiv ℝ (u ∘ G)) x) =
    mooreChartMatrix Bg J K (fderiv ℝ u (G x)) (fderiv ℝ (fderiv ℝ u) (G x)) := by
  unfold mooreChartMatrix
  congr 1
  funext i j
  exact congrArg (fun t => Bg (coordinateVector i) (coordinateVector j) + t)
    (scalar_secondJet_chart_identity hu hG hP hPG hGP J K
      (coordinateVector i) (coordinateVector j))
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem mooreChartMatrix_jointChart
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (K : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)
    {u : E → ℝ} {G : X → E} {P : E → X} {q : Z × X}
    (hu : ContDiffAt ℝ 2 u (G q.2)) (hG : ContDiffAt ℝ 2 G q.2)
    (hP : ContDiffAt ℝ 2 P (G q.2)) (hPG : P (G q.2) = q.2)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G q.2)] id) :
    mooreChartMatrix (jointChartBackground G Bg q) (jointChartJacobian P G J q)
      (jointChartCurvature P G J K q) (fderiv ℝ (u ∘ G) q.2)
      (fderiv ℝ (fderiv ℝ (u ∘ G)) q.2) =
    mooreChartMatrix (Bg (q.1,G q.2)) (J (q.1,G q.2)) (K (q.1,G q.2))
      (fderiv ℝ u (G q.2)) (fderiv ℝ (fderiv ℝ u) (G q.2)) :=
  mooreChartMatrix_change_chart hu hG hP hPG hGP _ _ _
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.NormedSublevelExtension ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_regular_sublevel_normed
    {N : ℕ} (r : X → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : X → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : X → F, ContDiff ℝ N g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  let d := Module.finrank ℝ X
  have hd : 0 < d := Module.finrank_pos (R := ℝ) (M := X)
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have hr' : ContDiff ℝ ∞ (fun y => r (e y)) := hr.comp e.contDiff
  have hreg' : ∀ y, r (e y) = 0 → fderiv ℝ (fun y => r (e y)) y ≠ 0 := by
    intro y hy hz
    have he : fderiv ℝ (fun y => r (e y)) y =
        (fderiv ℝ r (e y)).comp e.toContinuousLinearMap :=
      ((hr.differentiable (by simp) (e y)).hasFDerivAt.comp y
        e.toContinuousLinearMap.hasFDerivAt).fderiv
    apply hreg (e y) hy
    ext v
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L (e.symm v)) hz
    rw [he] at hv
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,zero_apply] using hv
  have hf' : ContDiffOn ℝ N (fun y => f (e y)) {y | r (e y) ≤ 0} :=
    hf.comp e.contDiff.contDiffOn (fun y hy => hy)
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_regular_sublevel hd
    (fun y => r (e y)) hr' hreg' (fun y => f (e y)) hf'
  refine ⟨fun x => g (e.symm x),hg.comp e.symm.contDiff,?_⟩
  intro x hx
  have hh := hgf (e.symm x) (by simpa only [e.apply_symm_apply] using hx)
  simpa only [e.apply_symm_apply] using hh
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderJointExtension ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {Z E F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set Z} {r : E → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local instance extensionFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extensionFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extensionSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionJetGroup : NormedAddCommGroup (C2Holder (F := F) hΩK α) := inferInstance
local instance extensionJetSpace : NormedSpace ℝ (C2Holder (F := F) hΩK α) := inferInstance
theorem exists_joint_C2_extension_near_parameter
    (hU : IsOpen U) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : Z → C2Holder (F := F) hΩK α) (hu : ContDiffOn ℝ 2 u U)
    (z₀ : Z) (hz₀ : z₀ ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ∃ g : Z × E → F, ContDiff ℝ 2 g ∧
        ∀ z ∈ V, ∀ x, r x ≤ 0 → g (z,x) = boundedZeroExtension (C2Holder.value (u z)) x := by
  have huz : ContDiffAt ℝ 2 u z₀ := (hu z₀ hz₀).contDiffAt (hU.mem_nhds hz₀)
  obtain ⟨a,ha,haeq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {z₀}) isCompact_singleton (fun z hz => by
      have hzz : z = z₀ := mem_singleton_iff.mp hz
      subst z
      exact huz)
  obtain ⟨V,hV,hVopen,hzV⟩ := mem_nhds_iff.mp (haeq z₀ (mem_singleton z₀))
  let R : Z × E → ℝ := fun p => r p.2
  have hR : ContDiff ℝ ∞ R := hr.comp contDiff_snd
  have hRreg : ∀ p, R p = 0 → fderiv ℝ R p ≠ 0 := by
    intro p hp hz
    have hD : fderiv ℝ R p = (fderiv ℝ r p.2).comp (ContinuousLinearMap.snd ℝ Z E) :=
      ((hr.differentiable (by simp) p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ Z E).hasFDerivAt).fderiv
    apply hreg p.2 hp
    ext v
    have hv := congrArg (fun L : Z × E →L[ℝ] ℝ => L (0,v)) hz
    rw [hD] at hv
    change fderiv ℝ r p.2 v = 0 at hv
    exact hv
  have hS : (univ : Set Z) ×ˢ {x | r x ≤ 0} = {p | R p ≤ 0} := by
    ext p
    simp [R]
  have hj : ContDiffOn ℝ 2
      (fun p : Z × E => boundedZeroExtension (C2Holder.value (a p.1)) p.2) {p | R p ≤ 0} := by
    rw [← hS]
    exact C2Holder.contDiffOn_joint_value_closed isOpen_univ (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg a ha.contDiffOn
  obtain ⟨g,hg,hga⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_regular_sublevel_normed
    R hR hRreg (fun p : Z × E => boundedZeroExtension (C2Holder.value (a p.1)) p.2) hj
  refine ⟨V ∩ U,hVopen.inter hU,⟨hzV,hz₀⟩,inter_subset_right,g,hg,?_⟩
  intro z hz x hx
  have he : a z = u z := hV hz.1
  simpa only [he] using hga (z,x) hx
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.C2Extension ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Normed.Function.Holder
variable {Z T E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {r : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
theorem exists_joint_C2_extension_of_family
    (hr : ContDiff ℝ ∞ r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    {f : Z × E → ℝ} {U : Z × T → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α}
    {W : Set (Z × T)} (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W)
    {p₀ : Z} (hp₀ : (p₀,(0:T)) ∈ W)
    (hvalue : ∀ᶠ p in 𝓝 (p₀,(0:T)), ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U p) x = f (p.1,Φ (p.2,x))) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ g : Z × E → ℝ, ContDiff ℝ 2 g ∧
        ∀ p ∈ S, ∀ x, r x ≤ 0 → g (p,x) = f (p,x) := by
  have hc : Continuous (fun p : Z => (p,(0:T))) := continuous_id.prodMk continuous_const
  have hv : ∀ᶠ p in 𝓝 p₀, ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.C2Holder.value (U (p,0)) x = f (p,x) := by
    filter_upwards [(hc.tendsto p₀).eventually hvalue] with p hp
    intro x
    simpa only [hΦ] using hp x
  obtain ⟨S₀,hS₀,hS₀open,hpS₀⟩ := mem_nhds_iff.mp hv
  let S : Set Z := S₀ ∩ (fun p : Z => (p,(0:T))) ⁻¹' W
  have hS : IsOpen S := hS₀open.inter (hW.preimage hc)
  have hpS : p₀ ∈ S := ⟨hpS₀,hp₀⟩
  have hcurve : ContDiffOn ℝ 2 (fun p : Z => U (p,0)) S :=
    (hU.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => hp.2)
  obtain ⟨V,hV,hpV,hVS,g,hg,hge⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_joint_C2_extension_near_parameter hS hr hreg
      (fun p : Z => U (p,0)) hcurve p₀ hpS
  refine ⟨V,hV,hpV,g,hg,?_⟩
  intro p hp x hx
  rw [hge p hp x hx,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (x := x) _ hx]
  exact hS₀ (hVS hp).1 ⟨x,hx⟩
section Geometric
variable [CompleteSpace T] {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def stationaryDomainDeformation (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (r : E → ℝ) : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r where
  map := Prod.snd
  radius := 1
  radius_pos := zero_lt_one
  smooth := contDiff_snd
  at_zero := fun _ => rfl
  bijective := fun _ _ => Function.bijective_id
  inverse_smooth := by
    have he : (fun p : T × E => ParameterDeformation.inverseFamily Prod.snd p.1 p.2) = Prod.snd := by
      funext p
      exact Function.leftInverse_invFun Function.injective_id p.2
    rw [he]
    exact contDiff_snd.contDiffOn
  equivariant := fun _ _ _ => rfl
  open_domain := fun _ _ _ => Iff.rfl
  closed_domain := fun _ _ _ => Iff.rfl
omit [CompleteSpace T] [Fintype ι] in
theorem HasJointGeometricSolutionFamiliesAt.exists_joint_C2_extension
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : Z × E → ℝ} {p₀ : Z}
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) e b r f hΩK α p₀)
    (hr : ContDiff ℝ ∞ r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∃ S : Set Z, IsOpen S ∧ p₀ ∈ S ∧
      ∃ g : Z × E → ℝ, ContDiff ℝ 2 g ∧
        ∀ p ∈ S, ∀ x, r x ≤ 0 → g (p,x) = f (p,x) := by
  let D : ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r := ParameterDeformation.stationaryDomainDeformation e b r
  obtain ⟨U,W,hW,hp,hU,hvalue⟩ := hc D
  exact ParameterDeformation.exists_joint_C2_extension_of_family hr hreg D.at_zero hW hU hp hvalue
end Geometric
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NonlinearParameterJet ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet W) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet W) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
public def spatialGradientRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E W ℝ).flip i
public def spatialHessianRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E W (E →L[ℝ] ℝ)).flip i).comp
    ((ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) (E →L[ℝ] ℝ))
      (spatialGradientRestriction i))
@[simp] theorem spatialGradientRestriction_apply (i : E →L[ℝ] W)
    (a : W →L[ℝ] ℝ) (v : E) : spatialGradientRestriction i a v = a (i v) := rfl
@[simp] theorem spatialHessianRestriction_apply (i : E →L[ℝ] W)
    (A : W →L[ℝ] W →L[ℝ] ℝ) (v w : E) :
    spatialHessianRestriction i A v w = A (i v) (i w) := rfl
public def parameterJetProjection (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) :
    NonlinearJet W →L[ℝ] (Z × NonlinearJet E) :=
  let point : NonlinearJet W →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let gradient : NonlinearJet W →L[ℝ] (W →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let hessian : NonlinearJet W →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    ContinuousLinearMap.snd ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ)
  (p.comp point).prod (((q.comp point).prod
    ((spatialGradientRestriction i).comp gradient)).prod
      ((spatialHessianRestriction i).comp hessian))
@[simp] theorem parameterJetProjection_apply
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) (j : NonlinearJet W) :
    parameterJetProjection p q i j =
      (p j.1.1, ((q j.1.1, spatialGradientRestriction i j.1.2),
        spatialHessianRestriction i j.2)) := rfl
theorem parameterJetProjection_normal
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k) :
    parameterJetProjection p q i (0,ℓ.smulRight ℓ) = (0,(0,k.smulRight k)) := by
  have hg : spatialGradientRestriction i (0 : W →L[ℝ] ℝ) = 0 := map_zero _
  have hH : spatialHessianRestriction i (ℓ.smulRight ℓ) = k.smulRight k := by
    ext v w
    have hv : ℓ (i v) = k v := congrArg (fun L : E →L[ℝ] ℝ => L v) hk
    have hw : ℓ (i w) = k w := congrArg (fun L : E →L[ℝ] ℝ => L w) hk
    change ℓ (i v) * ℓ (i w) = k v * k w
    rw [hv,hw]
  simp only [parameterJetProjection_apply,Prod.fst_zero,Prod.snd_zero,map_zero,hg,hH]
  rfl
public def parameterResidual (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) : NonlinearJet W → ℝ :=
  F ∘ parameterJetProjection p q i
theorem contDiff_parameterResidual
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    {F : Z × NonlinearJet E → ℝ} {r : ℕ∞ω} (hF : ContDiff ℝ r F) :
    ContDiff ℝ r (parameterResidual p q i F) :=
  hF.comp (parameterJetProjection p q i).contDiff
theorem parameterResidual_normal_symbol
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (hF : DifferentiableAt ℝ F (parameterJetProjection p q i j)) :
    fderiv ℝ (parameterResidual p q i F) j (0,ℓ.smulRight ℓ) =
      fderiv ℝ F (parameterJetProjection p q i j) (0,(0,k.smulRight k)) := by
  have hd := (hF.hasFDerivAt.comp j (parameterJetProjection p q i).hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ parameterJetProjection p q i) j _ = _
  rw [hd,ContinuousLinearMap.comp_apply,parameterJetProjection_normal p q i ℓ k hk]
theorem parameterResidual_product_normal_symbol
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet (Z × E))
    (k : E →L[ℝ] ℝ)
    (hF : DifferentiableAt ℝ F
      (parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
        (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) j)) :
    fderiv ℝ (parameterResidual (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) F) j
      (0,(k.comp (ContinuousLinearMap.snd ℝ Z E)).smulRight
        (k.comp (ContinuousLinearMap.snd ℝ Z E))) =
    fderiv ℝ F (parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) j)
      (0,(0,k.smulRight k)) := by
  apply parameterResidual_normal_symbol _ _ _ F j _ k _ hF
  ext v
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NonlinearParameterJetActual ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet W) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet W) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
theorem parameterJetProjection_product_twoJet
    {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Z) (x : E) :
    parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E)
      (nonlinearTwoJet f (z,x)) = (z,nonlinearTwoJet (fun y => f (z,y)) x) := by
  have hD : fderiv ℝ (fun y => f (z,y)) x =
      (fderiv ℝ f (z,x)).comp (ContinuousLinearMap.inr ℝ Z E) :=
    ((hf.differentiable (by norm_num) (z,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right z x)).fderiv
  have hH (v w : E) : fderiv ℝ (fderiv ℝ (fun y => f (z,y))) x v w =
      fderiv ℝ (fderiv ℝ f) (z,x) (0,v) (0,w) := by
    have h := second_fderiv_comp_between (fun a : Z × E => f ((z,0)+a))
      (hf.comp (contDiff_const.add contDiff_id)) (ContinuousLinearMap.inr ℝ Z E) x v w
    rw [second_fderiv_translation] at h
    simpa only [Function.comp_def,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero] using h
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · change spatialGradientRestriction (ContinuousLinearMap.inr ℝ Z E)
          (fderiv ℝ f (z,x)) = fderiv ℝ (fun y => f (z,y)) x
        exact hD.symm
    · ext v w
      exact (hH v w).symm
theorem parameterResidual_product_twoJet
    (F : Z × NonlinearJet E → ℝ) {f : Z × E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : Z) (x : E) :
    parameterResidual (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) F
      (nonlinearTwoJet f (z,x)) = F (z,nonlinearTwoJet (fun y => f (z,y)) x) := by
  exact congrArg F (parameterJetProjection_product_twoJet hf z x)
theorem parameterResidual_normal_symbol_slice
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (hF : DifferentiableAt ℝ F (parameterJetProjection p q i j)) :
    fderiv ℝ (parameterResidual p q i F) j (0,ℓ.smulRight ℓ) =
      fderiv ℝ (fun a => F ((parameterJetProjection p q i j).1,a))
        (parameterJetProjection p q i j).2 (0,k.smulRight k) := by
  have hd := (hF.hasFDerivAt.comp (parameterJetProjection p q i j).2
    (hasFDerivAt_prodMk_right (parameterJetProjection p q i j).1
      (parameterJetProjection p q i j).2)).fderiv
  rw [parameterResidual_normal_symbol p q i F j ℓ k hk hF]
  exact (congrArg (fun A : NonlinearJet E →L[ℝ] ℝ => A (0,k.smulRight k)) hd).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NonlinearParameterJetReindex ===
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet W) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet W) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
public def reindexParameterProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] Z :=
  (ContinuousLinearMap.fst ℝ Z E).comp e.toContinuousLinearMap
public def reindexSpatialProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ Z E).comp e.toContinuousLinearMap
public def reindexSpatialInclusion (e : W ≃L[ℝ] Z × E) : E →L[ℝ] W :=
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Z E)
@[simp] theorem reindexParameterProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexParameterProjection e w = (e w).1 := rfl
@[simp] theorem reindexSpatialProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexSpatialProjection e w = (e w).2 := rfl
@[simp] theorem reindexSpatialInclusion_apply (e : W ≃L[ℝ] Z × E) (v : E) :
    e (reindexSpatialInclusion e v) = (0,v) := by
  exact e.apply_symm_apply (0,v)
theorem reindexSpatialProjection_comp_inclusion (e : W ≃L[ℝ] Z × E) :
    (reindexSpatialProjection e).comp (reindexSpatialInclusion e) =
      ContinuousLinearMap.id ℝ E := by
  ext v
  change (e (reindexSpatialInclusion e v)).2 = v
  rw [reindexSpatialInclusion_apply]
theorem reindexNormal_comp_inclusion (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) :
    (k.comp (reindexSpatialProjection e)).comp (reindexSpatialInclusion e) = k := by
  ext v
  change k ((e (reindexSpatialInclusion e v)).2) = k v
  rw [reindexSpatialInclusion_apply]
theorem parameterJetProjection_reindex_ambient
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
    parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E)
      (nonlinearTwoJet f (e w)) := by
  have hD : fderiv ℝ (fun y => f (e y)) w =
      (fderiv ℝ f (e w)).comp e.toContinuousLinearMap :=
    ((hf.differentiable (by norm_num) (e w)).hasFDerivAt.comp w
      e.toContinuousLinearMap.hasFDerivAt).fderiv
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · ext v
        change fderiv ℝ (fun y => f (e y)) w (reindexSpatialInclusion e v) =
          fderiv ℝ f (e w) (0,v)
        rw [hD,ContinuousLinearMap.comp_apply]
        change fderiv ℝ f (e w) (e (reindexSpatialInclusion e v)) = _
        rw [reindexSpatialInclusion_apply]
    · ext v v'
      change fderiv ℝ (fderiv ℝ (fun y => f (e y))) w
        (reindexSpatialInclusion e v) (reindexSpatialInclusion e v') =
          fderiv ℝ (fderiv ℝ f) (e w) (0,v) (0,v')
      have h := second_fderiv_comp_between f hf e.toContinuousLinearMap w
        (reindexSpatialInclusion e v) (reindexSpatialInclusion e v')
      simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,
        reindexSpatialInclusion_apply] using h
theorem parameterJetProjection_reindex_twoJet
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
        ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) := by
  rw [parameterJetProjection_reindex_ambient e hf]
  exact parameterJetProjection_product_twoJet hf (e w).1 (e w).2
theorem parameterResidual_reindex_twoJet
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F (nonlinearTwoJet (fun y => f (e y)) w) =
        F ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) :=
  congrArg F (parameterJetProjection_reindex_twoJet e hf w)
theorem parameterResidual_reindex_normal_symbol
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    (j : NonlinearJet W) (k : E →L[ℝ] ℝ)
    (hF : DifferentiableAt ℝ F (parameterJetProjection (reindexParameterProjection e)
      (reindexSpatialProjection e) (reindexSpatialInclusion e) j)) :
    fderiv ℝ (parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F) j
      (0,(k.comp (reindexSpatialProjection e)).smulRight
        (k.comp (reindexSpatialProjection e))) =
      fderiv ℝ (fun a => F ((reindexParameterProjection e) j.1.1,a))
        (parameterJetProjection (reindexParameterProjection e)
          (reindexSpatialProjection e) (reindexSpatialInclusion e) j).2
        (0,k.smulRight k) :=
  parameterResidual_normal_symbol_slice _ _ _ F j _ k
    (reindexNormal_comp_inclusion e k) hF
theorem nonlinearTwoJet_congr_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    nonlinearTwoJet f x = nonlinearTwoJet g x := by
  change ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x) =
    ((x,fderiv ℝ g x),fderiv ℝ (fderiv ℝ g) x)
  rw [h.fderiv_eq,(h.fderiv (𝕜 := ℝ)).fderiv_eq]
section Local
variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E]
theorem parameterJetProjection_reindex_twoJet_at
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (w : W)
    (hf : ContDiffAt ℝ 2 f (e w)) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
        ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) := by
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_near_point hf
  have heq : (fun y => g (e y)) =ᶠ[𝓝 w] (fun y => f (e y)) :=
    hgf.comp_tendsto (e.continuous.tendsto w)
  have hs : (fun y => g ((e w).1,y)) =ᶠ[𝓝 (e w).2]
      (fun y => f ((e w).1,y)) :=
    hgf.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [← nonlinearTwoJet_congr_germ heq,parameterJetProjection_reindex_twoJet e hg,
    nonlinearTwoJet_congr_germ hs]
theorem parameterResidual_reindex_twoJet_at
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} (w : W) (hf : ContDiffAt ℝ 2 f (e w)) :
    parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F (nonlinearTwoJet (fun y => f (e y)) w) =
        F ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) :=
  congrArg F (parameterJetProjection_reindex_twoJet_at e w hf)
theorem parameterResidual_reindex_equation_on
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} {S : Set (Z × E)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S)
    (heq : ∀ z x, (z,x) ∈ S → F (z,nonlinearTwoJet (fun y => f (z,y)) x) = 0) :
    ∀ w ∈ e ⁻¹' S, parameterResidual (reindexParameterProjection e)
      (reindexSpatialProjection e) (reindexSpatialInclusion e) F
        (nonlinearTwoJet (fun y => f (e y)) w) = 0 := by
  intro w hw
  rw [parameterResidual_reindex_twoJet_at e F w ((hf (e w) hw).contDiffAt (hS.mem_nhds hw))]
  exact heq (e w).1 (e w).2 hw
end Local
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.ClassicalJets ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem derivatives_eq_on_dense_closed_domain_at
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {f g : E → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x) (he : EqOn f g K) :
    ∀ x ∈ K, fderiv ℝ f x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩK hy)
  have hD : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx => (hlocal x hx).fderiv_eq
  have hH : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have hDlocal : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hD hy
    exact hDlocal.fderiv_eq
  have hfD : ContinuousOn (fderiv ℝ f) K := fun x hx =>
    ((hf x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hgD : ContinuousOn (fderiv ℝ g) K := fun x hx =>
    ((hg x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hfH : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K := fun x hx =>
    (((hf x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hgH : ContinuousOn (fderiv ℝ (fderiv ℝ g)) K := fun x hx =>
    (((hg x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hDK := hD.of_subset_closure hfD hgD hΩK hKΩ
  have hHK := hH.of_subset_closure hfH hgH hΩK hKΩ
  exact fun x hx => ⟨hDK hx,hHK hx⟩
theorem derivatives_eq_on_dense_closed_domain
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : EqOn f g K) :
    ∀ x ∈ K, fderiv ℝ f x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩK hy)
  have hD : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx => (hlocal x hx).fderiv_eq
  have hH : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have hDlocal : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hD hy
    exact hDlocal.fderiv_eq
  have hfD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hgD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hfH : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hfD.fderiv_right (by norm_num)
  have hgH : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hgD.fderiv_right (by norm_num)
  have hDK := hD.of_subset_closure hfD.continuous.continuousOn
    hgD.continuous.continuousOn hΩK hKΩ
  have hHK := hH.of_subset_closure hfH.continuous.continuousOn
    hgH.continuous.continuousOn hΩK hKΩ
  exact fun x hx => ⟨hDK hx,hHK hx⟩
variable {Z W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem parameterJetProjection_of_classical_family
    (e : W ≃L[ℝ] Z × E) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ} (hF : ∀ z ∈ S, ContDiff ℝ 2 (fun x => F (z,x)))
    {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (e.symm (z,x)) = F (z,x))
    (w : W) (hz : (e w).1 ∈ S) (hx : (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet g w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × E => g (e.symm p)) := hg.comp e.symm.contDiff
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hcomp : (fun y : W => g (e.symm (e y))) = g := by
    funext y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp] at hp
  have hslice : ContDiff ℝ 2 (fun x : E => g (e.symm ((e w).1,x))) :=
    hprod.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain hΩ hΩK hKΩ
    hslice (hF (e w).1 hz) (he (e w).1 hz) (e w).2 hx
  simpa only [nonlinearTwoJet,hD,hH] using hp
theorem parameterJetProjection_of_classical_family_at
    (e : W ≃L[ℝ] Z × E) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (e.symm (z,x)) = F (z,x))
    (w : W) (hz : (e w).1 ∈ S) (hx : (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet g w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × E => g (e.symm p)) := hg.comp e.symm.contDiff
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hcomp : (fun y : W => g (e.symm (e y))) = g := by
    funext y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp] at hp
  have hslice : ContDiff ℝ 2 (fun x : E => g (e.symm ((e w).1,x))) :=
    hprod.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain_at hΩ hΩK hKΩ
    (fun _ _ => hslice.contDiffAt) (hF (e w).1 hz) (he (e w).1 hz) (e w).2 hx
  simpa only [nonlinearTwoJet,hD,hH] using hp
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.ChartClassicalJets ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E X W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem derivatives_comp_eq_of_twoJet
    {f g : E → ℝ} {G : X → E} {x : X}
    (hf : ContDiffAt ℝ 2 f (G x)) (hg : ContDiffAt ℝ 2 g (G x))
    (hG : ContDiffAt ℝ 2 G x)
    (hD : fderiv ℝ f (G x) = fderiv ℝ g (G x))
    (hH : fderiv ℝ (fderiv ℝ f) (G x) = fderiv ℝ (fderiv ℝ g) (G x)) :
    fderiv ℝ (fun y => f (G y)) x = fderiv ℝ (fun y => g (G y)) x ∧
      fderiv ℝ (fderiv ℝ (fun y => f (G y))) x =
        fderiv ℝ (fderiv ℝ (fun y => g (G y))) x := by
  constructor
  · rw [fderiv_fun_comp x (hf.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num)),
      fderiv_fun_comp x (hg.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num)),hD]
  · ext v w
    rw [OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hG,OAI.Analysis.PDE.Elliptic.second_fderiv_comp hg hG,hD,hH]
theorem parameterJetProjection_of_classical_chart
    (e : W ≃L[ℝ] Z × X) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : Z × E → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (z,x) = F (z,x))
    {G : X → E} (hG : ContDiff ℝ 2 G)
    (w : W) (hz : (e w).1 ∈ S) (hx : G (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e)
      (nonlinearTwoJet (fun y => g ((e y).1,G (e y).2)) w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,G x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × X => g (p.1,G p.2)) :=
    hg.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hslice : ContDiff ℝ 2 (fun x : E => g ((e w).1,x)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain_at hΩ hΩK hKΩ
    (fun _ _ => hslice.contDiffAt) (hF (e w).1 hz) (he (e w).1 hz) (G (e w).2) hx
  obtain ⟨hD',hH'⟩ := derivatives_comp_eq_of_twoJet
    hslice.contDiffAt (hF (e w).1 hz _ hx) hG.contDiffAt hD hH
  simpa only [nonlinearTwoJet,hD',hH'] using hp
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NonlinearParameterMoore ===
section
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore


variable {n : ℕ} {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet W) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet W) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
public def parameterMooreResidual (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ))
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E) (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (load : Z × E → ℝ) (p : Z × NonlinearJet E) : ℝ :=
  mooreChartResidual (fun x => Bg (p.1,x)) (fun x => J (p.1,x))
    (fun x => T (p.1,x)) (fun x => load (p.1,x)) p.2
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem parameterMooreResidual_apply
    (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : Z × E → ℝ)
    (z : Z) (j : NonlinearJet E) :
    parameterMooreResidual Bg J T load (z,j) =
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
        (T (z,j.1.1)) j.1.2 j.2) - load (z,j.1.1) := rfl
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem parameterMooreResidual_twoJet
    (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : Z × E → ℝ)
    (f : Z × E → ℝ) (z : Z) (x : E) :
    parameterMooreResidual Bg J T load
      (z,nonlinearTwoJet (fun y => f (z,y)) x) =
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (z,x)) (J (z,x)) (T (z,x))
        (fderiv ℝ (fun y => f (z,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (z,y))) x)) - load (z,x) := rfl
theorem contDiff_parameterMooreResidual {k : ℕ∞ω}
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (hBg : ContDiff ℝ k Bg) (hJ : ContDiff ℝ k J)
    (hT : ContDiff ℝ k T) (hl : ContDiff ℝ k load) :
    ContDiff ℝ k (parameterMooreResidual Bg J T load) := by
  let M : Z × NonlinearJet E →
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p a b =>
    Bg (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b) +
      (p.2.2 (J (p.1,p.2.1.1) (coordinateVector a))
        (J (p.1,p.2.1.1) (coordinateVector b)) +
      p.2.1.2 (T (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b)))
  have hx : ContDiff ℝ k (fun p : Z × NonlinearJet E => (p.1,p.2.1.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst.fst
  have hM : ContDiff ℝ k M := by
    apply contDiff_pi.mpr
    intro a
    apply contDiff_pi.mpr
    intro b
    have hb := hBg.comp hx
    have hj := hJ.comp hx
    have ht := hT.comp hx
    exact ((hb.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_snd.snd.clm_apply (hj.clm_apply contDiff_const)).clm_apply
        (hj.clm_apply contDiff_const)).add
        (contDiff_snd.fst.snd.clm_apply
          ((ht.clm_apply contDiff_const).clm_apply contDiff_const)))
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDet n k).comp
    ((hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hM)).sub (hl.comp hx)
theorem contDiffAt_parameterMooreResidual {k : ℕ∞ω}
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (p : Z × NonlinearJet E)
    (hBg : ContDiffAt ℝ k Bg (p.1,p.2.1.1))
    (hJ : ContDiffAt ℝ k J (p.1,p.2.1.1))
    (hT : ContDiffAt ℝ k T (p.1,p.2.1.1))
    (hl : ContDiffAt ℝ k load (p.1,p.2.1.1)) :
    ContDiffAt ℝ k (parameterMooreResidual Bg J T load) p := by
  let M : Z × NonlinearJet E →
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p a b =>
    Bg (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b) +
      (p.2.2 (J (p.1,p.2.1.1) (coordinateVector a))
        (J (p.1,p.2.1.1) (coordinateVector b)) +
      p.2.1.2 (T (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b)))
  have hx : ContDiffAt ℝ k (fun p : Z × NonlinearJet E => (p.1,p.2.1.1)) p :=
    (contDiff_fst.prodMk contDiff_snd.fst.fst).contDiffAt
  have hM : ContDiffAt ℝ k M p := by
    apply contDiffAt_pi.mpr
    intro a
    apply contDiffAt_pi.mpr
    intro b
    have hb := hBg.comp p hx
    have hj := hJ.comp p hx
    have ht := hT.comp p hx
    exact ((hb.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
      (((contDiff_snd.snd.contDiffAt.clm_apply (hj.clm_apply contDiffAt_const)).clm_apply
        (hj.clm_apply contDiffAt_const)).add
        (contDiff_snd.fst.snd.contDiffAt.clm_apply
          ((ht.clm_apply contDiffAt_const).clm_apply contDiffAt_const)))
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDet n k).contDiffAt.comp p
    ((hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.contDiffAt.comp p hM)).sub (hl.comp p hx)
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem parameterMooreResidual_slice_normal_symbol
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (z : Z) (j : NonlinearJet E) (k : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j) :
    fderiv ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j
        (0,k.smulRight k) =
      OAI.LinearAlgebra.Moore.mooreDifferential n (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
        (T (z,j.1.1)) j.1.2 j.2)
        (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun a b =>
          k (J (z,j.1.1) (coordinateVector a)) *
          k (J (z,j.1.1) (coordinateVector b)))) := by
  exact mooreChartResidual_normal_symbol (n := n) (E := E)
    (Bg := fun x => Bg (z,x)) (J := fun x => J (z,x))
    (T := fun x => T (z,x)) (load := fun x => load (z,x)) j k hd
omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem parameterMooreResidual_slice_normal_pos
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (z : Z) (j : NonlinearJet E) (k : E →L[ℝ] ℝ) (hk : k ≠ 0)
    (hJ : Function.Surjective (J (z,j.1.1)))
    (hA : (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
      (T (z,j.1.1)) j.1.2 j.2)).PosDef)
    (hd : DifferentiableAt ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j) :
    0 < fderiv ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j
      (0,k.smulRight k) := by
  exact mooreChartResidual_normal_pos (n := n) (E := E)
    (Bg := fun x => Bg (z,x)) (J := fun x => J (z,x))
    (T := fun x => T (z,x)) (load := fun x => load (z,x)) j k hk hJ hA hd
theorem parameterMooreResidual_lift_normal_pos
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (j : NonlinearJet W) (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ)
    (hℓ : ℓ.comp i = k) (hk : k ≠ 0)
    (hJ : Function.Surjective (J (p j.1.1,q j.1.1)))
    (hA : (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix
      (Bg (p j.1.1,q j.1.1)) (J (p j.1.1,q j.1.1))
      (T (p j.1.1,q j.1.1))
      (spatialGradientRestriction i j.1.2) (spatialHessianRestriction i j.2))).PosDef)
    (hd : DifferentiableAt ℝ (parameterMooreResidual Bg J T load)
      (parameterJetProjection p q i j)) :
    0 < fderiv ℝ (parameterResidual p q i (parameterMooreResidual Bg J T load))
      j (0,ℓ.smulRight ℓ) := by
  rw [parameterResidual_normal_symbol_slice p q i _ j ℓ k hℓ hd]
  have hds := hd.comp (parameterJetProjection p q i j).2
    ((differentiableAt_const (parameterJetProjection p q i j).1).prodMk differentiableAt_id)
  simp only [parameterJetProjection_apply] at hds ⊢
  exact parameterMooreResidual_slice_normal_pos (n := n) (E := E)
    (Bg := Bg) (J := J) (T := T) (load := load) (p j.1.1)
    ((q j.1.1,spatialGradientRestriction i j.1.2),spatialHessianRestriction i j.2)
    k hk hJ hA hds
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ParameterTangentReindex ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
public def reindexTangentEquiv (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) :
    (k.comp (reindexSpatialProjection e)).ker ≃L[ℝ] Z × k.ker where
  toFun u := ((e u).1,⟨(e u).2,u.property⟩)
  invFun u := ⟨e.symm (u.1,(u.2:E)),by
    change k ((e (e.symm (u.1,(u.2:E)))).2) = 0
    rw [e.apply_symm_apply]
    exact u.2.property⟩
  left_inv u := by
    apply Subtype.ext
    exact e.symm_apply_apply u
  right_inv u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (e.apply_symm_apply (u.1,(u.2:E)))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (e.apply_symm_apply (u.1,(u.2:E)))
  map_add' u v := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_add e (u:W) (v:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_add e (u:W) (v:W))
  map_smul' a u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_smul e a (u:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_smul e a (u:W))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
@[simp] theorem reindexTangentEquiv_fst
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    (reindexTangentEquiv e k v).1 = (e v).1 := rfl
@[simp] theorem reindexTangentEquiv_snd
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    ((reindexTangentEquiv e k v).2:E) = (e v).2 := rfl
theorem reindexTangentEquiv_translation
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) (w : W)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    e (w+(v:W)) = ((e w).1+(reindexTangentEquiv e k v).1,
      (e w).2+((reindexTangentEquiv e k v).2:E)) := by
  exact map_add e w (v:W)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ParameterTangentJetReindex ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {Z E W F A B : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
theorem iteratedFDeriv_linearEquiv_apply
    (L : A ≃L[ℝ] B) (f : B → F) (x : A) (N : ℕ) (v : Fin N → A) :
    iteratedFDeriv ℝ N (f ∘ L) x v =
      iteratedFDeriv ℝ N f (L x) (fun j => L (v j)) := by
  have h := L.iteratedFDerivWithin_comp_right f (s := univ)
    uniqueDiffOn_univ (x := x) (mem_univ _) N
  have hv := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin N => A) F => T v) h
  simpa only [preimage_univ,iteratedFDerivWithin_univ,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearEquiv.coe_coe] using hv
theorem iteratedFDeriv_reindex_tangent
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) (f : Z × E → F)
    (w : W) (N : ℕ) (v : Fin N → (k.comp (reindexSpatialProjection e)).ker) :
    iteratedFDeriv ℝ N (fun t : (k.comp (reindexSpatialProjection e)).ker =>
      f (e (w+(t:W)))) 0 v =
    iteratedFDeriv ℝ N (fun t : Z × k.ker =>
      f ((e w).1+t.1,(e w).2+(t.2:E))) 0 (fun j => reindexTangentEquiv e k (v j)) := by
  have he : (fun t : (k.comp (reindexSpatialProjection e)).ker => f (e (w+(t:W)))) =
      (fun t : Z × k.ker => f ((e w).1+t.1,(e w).2+(t.2:E))) ∘ reindexTangentEquiv e k := by
    funext t
    rw [reindexTangentEquiv_translation e k w t]
    rfl
  rw [he,iteratedFDeriv_linearEquiv_apply,map_zero]
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem tangent_translation_germ_of_eqOn
    (ℓ : W →L[ℝ] ℝ) {O : Set W} (hO : IsOpen O)
    {f g : W → F} (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ O))
    {w : W} (hw : w ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
    (fun t : ℓ.ker => g (w+(t:W))) =ᶠ[𝓝 0] fun t : ℓ.ker => f (w+(t:W)) := by
  have hc : Continuous (fun t : ℓ.ker => w+(t:W)) := by fun_prop
  have hn : O ∈ 𝓝 (w+((0:ℓ.ker):W)) := by simpa using hO.mem_nhds hw.2
  filter_upwards [hc.continuousAt.tendsto.eventually hn] with t ht
  apply he ⟨?_,ht⟩
  have hz : ℓ (t:W) = 0 := t.property
  simpa only [Set.mem_ofPred_eq,map_add,hz,add_zero] using hw.1
theorem contDiffOn_tangent_jets_of_mixed_reindex
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    {O : Set W} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → F} {g : W → F}
    (he : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E => iteratedFDeriv ℝ N
        (fun t : Z × k.ker => f (p.1+t.1,p.2+(t.2:E))) 0 v) S) :
    ∀ (N : ℕ) (v : Fin N → (k.comp (reindexSpatialProjection e)).ker),
      ContDiffOn ℝ 2 (fun w => iteratedFDeriv ℝ N
        (fun t : (k.comp (reindexSpatialProjection e)).ker => g (w+(t:W))) 0 v)
        ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
  intro N v
  apply ((hmixed N (fun j => reindexTangentEquiv e k (v j))).comp
    e.contDiff.contDiffOn hmaps).congr
  intro w hw
  have hgerm := tangent_translation_germ_of_eqOn (k.comp (reindexSpatialProjection e)) hO he hw
  have hjet := congrArg (fun T : ContinuousMultilinearMap ℝ
    (fun _ : Fin N => (k.comp (reindexSpatialProjection e)).ker) F => T v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)
  exact hjet.trans (iteratedFDeriv_reindex_tangent e k f w N v)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Parameter.HalfspaceSmooth ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
theorem contDiffOn_infty_parameter_halfspace_of_mixed_tangents
    (p : (EuclideanSpace ℝ (Fin m)) →L[ℝ] Z) (q : (EuclideanSpace ℝ (Fin m)) →L[ℝ] E) (i : E →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      F (parameterJetProjection p q i (nonlinearTwoJet f x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ (fun a => F (p x,a))
        (parameterJetProjection p q i (nonlinearTwoJet f x)).2
        (0,k.smulRight k) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  apply contDiffOn_infty_halfspace_of_mixed_tangents
    (parameterResidual p q i F) (contDiff_parameterResidual p q i hF)
    ℓ ν hν hO hf hi ht
  · intro x hx
    exact he x hx
  · intro x hx
    have hdiff : DifferentiableAt ℝ F
        (parameterJetProjection p q i (nonlinearTwoJet f x)) :=
      hF.differentiable (by simp) _
    rw [parameterResidual_normal_symbol_slice p q i F (nonlinearTwoJet f x) ℓ k hk hdiff]
    exact hell x hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.BoundarySmooth ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
theorem contDiffOn_infty_joint_extension
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (he : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      F (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
        (reindexSpatialInclusion e) (nonlinearTwoJet g x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      fderiv ℝ (fun a ↦ F ((e x).1,a))
        (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
          (reindexSpatialInclusion e) (nonlinearTwoJet g x)).2
        (0,k.smulRight k) ≠ 0) :
    ContDiffOn ℝ ∞ g ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
  exact contDiffOn_infty_parameter_halfspace_of_mixed_tangents
    (reindexParameterProjection e) (reindexSpatialProjection e) (reindexSpatialInclusion e)
    F hF (k.comp (reindexSpatialProjection e)) k (reindexNormal_comp_inclusion e k)
    ν hν hO hg hi
    (contDiffOn_tangent_jets_of_mixed_reindex e k hO hext hmaps hmixed) he hell
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.SmoothExtension ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem exists_smooth_extension_halfpatch
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {O : Set E} (hO : IsOpen O) {x₀ : E} (hx₀ : x₀ ∈ O) (hxℓ : ℓ x₀ = 0)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O)) :
    ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f ({x | 0 ≤ ℓ x} ∩ V) := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  have hm : MapsTo (fun z : E ↦ x₀+z) (ball 0 ε ∩ {x | 0 ≤ ℓ x})
      ({x | 0 ≤ ℓ x} ∩ O) := by
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq,map_add,hxℓ,zero_add] using hz.2
    · apply hball
      simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz.1
  have hft : ContDiffOn ℝ ∞ (fun z : E ↦ f (x₀+z))
      (ball 0 ε ∩ {x | 0 ≤ ℓ x}) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn hm
  obtain ⟨g,hg,hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_smooth_extension_of_halfball ℓ ν hν
    (fun z : E ↦ f (x₀+z)) ε hε hft
  refine ⟨ball x₀ (ε/4),isOpen_ball,mem_ball_self (by positivity),?_,
    fun x ↦ g (x-x₀),hg.comp (contDiff_id.sub contDiff_const),?_⟩
  · exact (ball_subset_ball (by linarith)).trans hball
  · intro x hx
    have hxt : x-x₀ ∈ ball 0 (ε/4) ∩ {x | 0 ≤ ℓ x} := by
      constructor
      · simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hx.2
      · simpa only [Set.mem_ofPred_eq,map_sub,hxℓ,sub_zero] using hx.1
    simpa only [← add_sub_assoc,add_sub_cancel_left] using hgeq hxt
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.Halfpatch ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
theorem exists_smooth_joint_halfpatch_representative
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (he : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      F (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
        (reindexSpatialInclusion e) (nonlinearTwoJet g x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      fderiv ℝ (fun a ↦ F ((e x).1,a))
        (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
          (reindexSpatialInclusion e) (nonlinearTwoJet g x)).2
        (0,k.smulRight k) ≠ 0)
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  have hginfty := contDiffOn_infty_joint_extension e k F hF ν hν hO hg hext hmaps hi hmixed he hell
  obtain ⟨V,hV,hxV,hVO,u,hu,hug⟩ := exists_smooth_extension_halfpatch
    (k.comp (reindexSpatialProjection e)) ν hν hO hx₀ hxk g hginfty
  refine ⟨V,hV,hxV,hVO,u,hu,?_⟩
  intro x hx
  exact (hug hx).trans (hext ⟨hx.1,hVO hx.2⟩)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.MooreHalfpatch ===
section
noncomputable section
open Set
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore


variable {m n : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (NonlinearJet E) := inferInstance
local instance : NormedAddCommGroup (Z × NonlinearJet E) := inferInstance
local instance : NormedSpace ℝ (Z × NonlinearJet E) := inferInstance
theorem exists_smooth_joint_moore_halfpatch
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) (load : Z × E → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (honto : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      Function.Surjective (J (e x)))
    (hpositive : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
        (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
        (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x)))).PosDef)
    (heq : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
        (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
        (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x))) = load (e x))
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  have hF := contDiff_parameterMooreResidual hBg hJ hT hload
  have hk : k ≠ 0 := by
    intro hk
    have hbad : (0:ℝ) = 1 := by
      simpa only [hk,ContinuousLinearMap.zero_comp,zero_apply] using hν
    exact zero_ne_one hbad
  apply exists_smooth_joint_halfpatch_representative e k
    (parameterMooreResidual Bg J T load) hF ν hν hO hg hext hmaps hi hmixed
    ?_ ?_ hx₀ hxk
  · intro x hx
    change OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
      (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
      (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x))) - load (e x) = 0
    exact sub_eq_zero.mpr (heq x hx)
  · intro x hx
    apply ne_of_gt
    apply parameterMooreResidual_slice_normal_pos _ _ k hk
    · exact honto x hx
    · exact hpositive x hx
    · exact (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.ClassicalHalfpatch ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore


variable {m n : ℕ} {Z E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem exists_smooth_joint_classical_halfpatch
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × X) (k : X →L[ℝ] ℝ)
    (Bg : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × X → (CoordinateSpace n 4) →L[ℝ] X)
    (T : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] X) (load : Z × X → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {S : Set Z} {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : Z × E → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (z,x) = F (z,x))
    (G : X → E) (hG : ContDiff ℝ ∞ G)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {Q : Set (Z × X)}
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) Q)
    (hQ : ∀ p ∈ Q, p.1 ∈ S ∧ G p.2 ∈ K)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x →
      ContDiffAt ℝ ∞ (fun y : (EuclideanSpace ℝ (Fin m)) => F ((e y).1,G (e y).2)) x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ F (p.1+t.1,G (p.2+(t.2:X)))) 0 v) Q)
    (honto : ∀ p ∈ Q, Function.Surjective (J p))
    (hpositive : ∀ p ∈ Q,
      (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg p) (J p) (T p)
        (fderiv ℝ (fun y => F (p.1,G y)) p.2)
        (fderiv ℝ (fderiv ℝ (fun y => F (p.1,G y))) p.2))).PosDef)
    (heq : ∀ p ∈ Q,
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg p) (J p) (T p)
        (fderiv ℝ (fun y => F (p.1,G y)) p.2)
        (fderiv ℝ (fderiv ℝ (fun y => F (p.1,G y))) p.2)) = load p)
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (fun y => F ((e y).1,G (e y).2))
          ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  let g' : (EuclideanSpace ℝ (Fin m)) → ℝ := fun y => g ((e y).1,G (e y).2)
  have hg' : ContDiff ℝ 2 g' :=
    hg.comp ((contDiff_fst.prodMk ((hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp contDiff_snd)).comp e.contDiff)
  have he' : EqOn g' ((fun p : Z × X => F (p.1,G p.2)) ∘ e)
      ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
    intro x hx
    obtain ⟨hz,hxK⟩ := hQ (e x) (hmaps hx)
    exact he (e x).1 hz (G (e x).2) hxK
  have hj (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O)) :
      spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g' x) =
        fderiv ℝ (fun y => F ((e x).1,G y)) (e x).2 ∧
      spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g') x) =
        fderiv ℝ (fderiv ℝ (fun y => F ((e x).1,G y))) (e x).2 := by
    obtain ⟨hz,hxK⟩ := hQ (e x) (hmaps hx)
    have hh := parameterJetProjection_of_classical_chart e hΩ hΩK hKΩ hF hg he
      (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) x hz hxK
    exact ⟨congrArg (fun a : Z × NonlinearJet X => a.2.1.2) hh,
      congrArg (fun a : Z × NonlinearJet X => a.2.2) hh⟩
  apply exists_smooth_joint_moore_halfpatch e k Bg J T load hBg hJ hT hload ν hν
    hO hg' he' hmaps ?_ hmixed ?_ ?_ ?_ hx₀ hxk
  · intro x hx hpos
    apply (hi x hx hpos).congr_of_eventuallyEq
    have hposopen : IsOpen {y : (EuclideanSpace ℝ (Fin m)) | 0 < (k.comp (reindexSpatialProjection e)) y} :=
      isOpen_lt continuous_const (k.comp (reindexSpatialProjection e)).continuous
    filter_upwards [hO.mem_nhds hx,hposopen.mem_nhds hpos] with y hy hyp
    exact he' ⟨hyp.le,hy⟩
  · exact fun x hx => honto (e x) (hmaps hx)
  · intro x hx
    rw [(hj x hx).1,(hj x hx).2]
    exact hpositive (e x) (hmaps hx)
  · intro x hx
    rw [(hj x hx).1,(hj x hx).2]
    exact heq (e x) (hmaps hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.GeometricHalfpatch ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore


variable {n : ℕ} {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_joint_geometric_halfpatch
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ)
    (f : Z × E → ℝ) {S₀ : Set Z} (hS₀ : IsOpen S₀) {p₀ : Z} (hp₀ : p₀ ∈ S₀)
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩK α p₀)
    (hinterior : ∀ p ∈ S₀, ∀ x, r x < 0 → ContDiffAt ℝ ∞ f (p,x))
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (hinv : (fun x => P' (G x)) =ᶠ[𝓝 (0:X)] id)
    (k : X →L[ℝ] ℝ) (ν : X) (hν : k ν = 1) {c : ℝ} (hcpos : 0 < c)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = -c * k x)
    (ht : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := k.ker) e b r f hΩK α p₀)
    (hf : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun y => f (p,y)) x)
    (Bg : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × X → (CoordinateSpace n 4) →L[ℝ] X)
    (T : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] X) (load : Z × X → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (honto : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x → Function.Surjective (J (p,x)))
    (hpositive : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x →
      (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,G y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,G y))) x))).PosDef)
    (heq : ∀ p ∈ S₀, ∀ x ∈ ball (0:X) 1, 0 ≤ k x →
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,G y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,G y))) x)) = load (p,x)) :
    ∃ O : Set (Z × X), IsOpen O ∧ (p₀,(0:X)) ∈ O ∧
      ∃ u : Z × X → ℝ, ContDiff ℝ ∞ u ∧
        ∀ p ∈ O, 0 ≤ k p.2 → u p = f (p.1,G p.2) := by
  have hGQ : MapsTo G ({x | 0 ≤ k x} ∩ ball (0:X) 1) {x | r x ≤ 0} := by
    intro x hx
    change r (G x) ≤ 0
    rw [hlevel x hx.2]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hx.1
  obtain ⟨S₁,hS₁,hp₁,O₁,hO₁,h0₁,hmix⟩ :=
    ht.all_joint_mixed_chart_orders (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hrp hreg j G P' hG hP hinv
      ((-c) • k) 0 (by
        intro x hx
        simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel x hx)
      k.ker.subtypeL (by
        intro v
        change (-c) * k (v:X) = 0
        exact mul_eq_zero_of_right _ (show k (v:X) = 0 from v.property)) hGQ
  obtain ⟨S₂,hS₂,hp₂,g,hg,hge⟩ := hc.exists_joint_C2_extension hr hreg
  let S : Set Z := (S₀ ∩ S₁) ∩ S₂
  have hS : IsOpen S := (hS₀.inter hS₁).inter hS₂
  have hpS : p₀ ∈ S := ⟨⟨hp₀,hp₁⟩,hp₂⟩
  let Q : Set (Z × X) := S ×ˢ (({x | 0 ≤ k x} ∩ ball (0:X) 1) ∩ O₁)
  let d := Module.finrank ℝ (Z × X)
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Z × X :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let O : Set (EuclideanSpace ℝ (Fin d)) := L ⁻¹' (S ×ˢ (ball (0:X) 1 ∩ O₁))
  have hO : IsOpen O := (hS.prod (isOpen_ball.inter hO₁)).preimage L.continuous
  have hpO : L.symm (p₀,0) ∈ O := by
    change (L (L.symm (p₀,(0:X)))).1 ∈ S ∧
      (L (L.symm (p₀,(0:X)))).2 ∈ ball (0:X) 1 ∩ O₁
    rw [L.apply_symm_apply]
    exact ⟨hpS,⟨mem_ball_self zero_lt_one,h0₁⟩⟩
  have hnormal : (k.comp (reindexSpatialProjection L)) (L.symm (0,ν)) = 1 := by
    change k (L (L.symm (0,ν))).2 = 1
    simpa only [L.apply_symm_apply] using hν
  have hzero : (k.comp (reindexSpatialProjection L)) (L.symm (p₀,0)) = 0 := by
    change k (L (L.symm (p₀,0))).2 = 0
    simp only [L.apply_symm_apply,map_zero]
  have hmaps : MapsTo L ({x | 0 ≤ (k.comp (reindexSpatialProjection L)) x} ∩ O) Q := by
    intro x hx
    exact ⟨hx.2.1,⟨⟨hx.1,hx.2.2.1⟩,hx.2.2.2⟩⟩
  have hQ : ∀ p ∈ Q, p.1 ∈ S ∧ G p.2 ∈ {x | r x ≤ 0} := by
    intro p hp
    exact ⟨hp.1,hGQ hp.2.1⟩
  have hinner : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection L)) x →
      ContDiffAt ℝ ∞ (fun y => f ((L y).1,G (L y).2)) x := by
    intro x hx hpos
    have hneg : r (G (L x).2) < 0 := by
      rw [hlevel _ hx.2.1]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcpos) hpos
    exact (hinterior (L x).1 hx.1.1.1 _ hneg).comp x
      ((contDiff_fst.prodMk (hG.comp contDiff_snd)).comp L.contDiff).contDiffAt
  have hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × X => iteratedFDeriv ℝ N
        (fun t : Z × k.ker => f (p.1+t.1,G (p.2+(t.2:X)))) 0 v) Q := by
    intro N v
    exact (hmix N v).mono (fun p hp => ⟨hp.1.1.2,hp.2⟩)
  obtain ⟨O',hO',hpO',hO'O,u,hu,hue⟩ := exists_smooth_joint_classical_halfpatch L k
    Bg J T load hBg hJ hT hload (L.symm (0,ν)) hnormal
    (isOpen_lt hr.continuous continuous_const) hΩK hclosure
    (fun p hp x hx => hf p hp.1.1 x hx) hg
    (fun p hp x hx => hge p hp.2 x hx) G hG hO hmaps hQ hinner hmixed
    (fun p hp => honto p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1)
    (fun p hp => hpositive p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1)
    (fun p hp => heq p.1 hp.1.1.1 p.2 hp.2.1.2 hp.2.1.1) hpO hzero
  refine ⟨L.symm ⁻¹' O',hO'.preimage L.symm.continuous,hpO',
    fun p => u (L.symm p),hu.comp L.symm.contDiff,?_⟩
  intro p hp hkp
  have hkh : 0 ≤ (k.comp (reindexSpatialProjection L)) (L.symm p) := by
    change 0 ≤ k (L (L.symm p)).2
    simpa only [L.apply_symm_apply] using hkp
  simpa only [L.apply_symm_apply] using hue ⟨hkh,hp⟩
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Joint.PhysicalChart ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore


variable {n : ℕ} {Z E X P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_smooth_joint_physical_chart
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (r : E → ℝ)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (α : ℝ)
    (f : Z × E → ℝ) {S₀ : Set Z} (hS₀ : IsOpen S₀) {p₀ : Z} (hp₀ : p₀ ∈ S₀)
    (hc : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := E) e b r f hΩK α p₀)
    (hinterior : ∀ p ∈ S₀, ∀ x, r x < 0 → ContDiffAt ℝ ∞ f (p,x))
    (j : X ≃ₗᵢ[ℝ] E) (G : X → E) (P' : E → X)
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (k : X →L[ℝ] ℝ) (ν : X) (hν : k ν = 1) {c : ℝ} (hcpos : 0 < c)
    (hlevel : ∀ x ∈ ball (0:X) 1, r (G x) = -c * k x)
    (hPG : ∀ x ∈ ball (0:X) 1, (fun y => P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ball (0:X) 1, (fun y => G (P' y)) =ᶠ[𝓝 (G x)] id)
    (ht : ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := k.ker) e b r f hΩK α p₀)
    (hf : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun y => f (p,y)) x)
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) (load : Z × E → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (honto : ∀ p ∈ S₀, ∀ x, r x ≤ 0 → Function.Surjective (J (p,x)))
    (hpositive : ∀ p ∈ S₀, ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,y))) x))).PosDef)
    (heq : ∀ p ∈ S₀, ∀ x, r x ≤ 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (p,x)) (J (p,x)) (T (p,x))
        (fderiv ℝ (fun y => f (p,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (p,y))) x)) = load (p,x))
    {a : E} (hPa : P' a = 0) {V₀ : Set E} (hV₀ : IsOpen V₀) (haV₀ : a ∈ V₀)
    (hGPinV : ∀ x ∈ V₀, G (P' x) = x) (hPV : MapsTo P' V₀ (ball 0 1)) :
    ∃ O : Set (Z × E), IsOpen O ∧ (p₀,a) ∈ O ∧
      ∃ u : Z × E → ℝ, ContDiff ℝ ∞ u ∧
        ∀ p ∈ O, r p.2 ≤ 0 → u p = f p := by
  have hside (x : X) (hx : x ∈ ball (0:X) 1) (hk : 0 ≤ k x) : r (G x) ≤ 0 := by
    rw [hlevel x hx]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hk
  have hmatrix (p : Z) (hp : p ∈ S₀) (x : X) (hx : x ∈ ball (0:X) 1) (hk : 0 ≤ k x) :=
    mooreChartMatrix_jointChart Bg J T (q := (p,x))
      (hf p hp (G x) (hside x hx hk)) (hG.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hP.contDiffAt.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hPG x hx).eq_of_nhds (hGP x hx)
  dsimp only [Function.comp_def] at hmatrix
  obtain ⟨O,hO,hpO,u,hu,hue⟩ := ParameterDeformation.exists_smooth_joint_geometric_halfpatch e b r hr hrp hreg
    hclosure hΩK α f hS₀ hp₀ hc hinterior j G P' hG hP
    (hPG 0 (mem_ball_self zero_lt_one)) k ν hν hcpos hlevel ht hf
    (jointChartBackground G Bg) (jointChartJacobian P' G J)
    (jointChartCurvature P' G J T) (jointChartLoad G load)
    (contDiff_jointChartBackground hG hBg) (contDiff_jointChartJacobian hP hG hJ)
    (contDiff_jointChartCurvature hP hG hJ hT) (contDiff_jointChartLoad hG hload)
    (fun p hp x hx hk => jointChartJacobian_surjective J
      (hG.differentiable (by simp) x) (hP.differentiable (by simp) (G x))
      (hPG x hx) (honto p hp (G x) (hside x hx hk)))
    (fun p hp x hx hk => by
      rw [hmatrix p hp x hx hk]
      exact hpositive p hp (G x) (hside x hx hk))
    (fun p hp x hx hk => by
      rw [hmatrix p hp x hx hk]
      exact heq p hp (G x) (hside x hx hk))
  let H : Z × E → Z × X := fun p => (p.1,P' p.2)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (hP.comp contDiff_snd)
  refine ⟨(H ⁻¹' O) ∩ (univ ×ˢ V₀),(hO.preimage hH.continuous).inter (isOpen_univ.prod hV₀),
    ⟨?_,⟨mem_univ _,haV₀⟩⟩,fun p => u (H p),hu.comp hH,?_⟩
  · change (p₀,P' a) ∈ O
    simpa only [hPa] using hpO
  · intro p hp hpr
    have he : r p.2 = -c * k (P' p.2) := by
      exact (congrArg r (hGPinV p.2 hp.2.2)).symm.trans
        (hlevel (P' p.2) (hPV hp.2.2))
    have hk : 0 ≤ k (P' p.2) := by nlinarith
    exact (hue (H p) hp.1 hk).trans (congrArg (fun x => f (p.1,x)) (hGPinV p.2 hp.2.2))
end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.JointBoundaryChart ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_joint_boundary_chart (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E)
    (hra : r a = 0) (hreg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G : (EuclideanSpace ℝ (Fin m)) → E) (P : E → (EuclideanSpace ℝ (Fin m))),
      0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = a ∧ P a = 0 ∧
      (∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1,
        (fun y => P (G y)) =ᶠ[𝓝 x] id ∧
        (fun y => G (P y)) =ᶠ[𝓝 (G x)] id ∧ r (G x) = -c * x k) ∧
      ∃ V : Set E, IsOpen V ∧ a ∈ V ∧
        (∀ y ∈ V, G (P y) = y) ∧ MapsTo P V (ball (0 : (EuclideanSpace ℝ (Fin m))) 1) := by
  obtain ⟨c,G₀,P₀,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_physical_smooth_coordinate_chart j k hr a hreg
  have hG3 : ContDiff ℝ 3 G₀ := hG₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hP3 : ContDiff ℝ 3 P₀ := hP₀.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hzero : (0 : E) ∈ closedBall 0 2 := by simp
  obtain ⟨hPa,R,hR,V,hV,haV,hRV,hGPV,hPV⟩ :=
    exists_inverse_chart_neighborhood hP3 hG3 hGzero (hchart 0 hzero).1
      (δ := 1) zero_lt_one
  let G : (EuclideanSpace ℝ (Fin m)) → E := fun x => G₀ (j x)
  let P : E → (EuclideanSpace ℝ (Fin m)) := fun y => j.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp j.contDiff
  have hP : ContDiff ℝ ∞ P := j.symm.contDiff.comp hP₀
  refine ⟨c,G,P,hc,hG,hP,?_,?_,?_,V,hV,haV,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · simp only [P,hPa,map_zero]
  · intro x hx
    have hx' : j x ∈ closedBall (0 : E) 2 := by
      have hnorm : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
      simpa only [mem_closedBall,dist_zero_right,j.norm_map] using
        (show ‖x‖ ≤ (2 : ℝ) by linarith)
    obtain ⟨hleft,hlevel⟩ := hchart (j x) hx'
    have hright := chart_local_left_inverse
      (hP₀.differentiable (by simp) (G₀ (j x))) hG3 hleft
    refine ⟨?_,?_,?_⟩
    · have hh := hleft.comp_tendsto (j.continuous.tendsto x)
      filter_upwards [hh] with y hy
      change j.symm (P₀ (G₀ (j y))) = y
      change P₀ (G₀ (j y)) = j y at hy
      rw [hy,j.symm_apply_apply]
    · filter_upwards [hright] with y hy
      change G₀ (j (j.symm (P₀ y))) = y
      rw [j.apply_symm_apply]
      exact hy
    · simpa only [G,hra,sub_zero,j.symm_apply_apply] using hlevel
  · intro y hy
    change G₀ (j (j.symm (P₀ y))) = y
    rw [j.apply_symm_apply]
    exact hGPV y hy
  · intro y hy
    have hp := hPV hy
    simpa only [P,mem_ball,dist_zero_right,j.symm.norm_map] using hp
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.Boundary ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}
theorem PaddedSolutionFamily.referenceValue_local_boundary
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ = 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiff ℝ ∞ g ∧
        ∀ p ∈ O, paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2 ≤ 0 →
          g p = S.referenceValue z₀ p := by
  let D := S.data z₀
  have hDphysical : PaddedPhysicalDataAt a z₀
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam) D :=
    S.physical z₀ hz₀
  have hDx : D.defining x₀ = 0 := (hDphysical.defining_eq hx₀.le).trans hx₀
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  let ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hC : closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (closedBall_subset_ball (show ρ < δ by dsimp [ρ]; linarith)).trans hδsub
  obtain ⟨A⟩ := nonempty_packetSmoothCoefficients R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    (isCompact_closedBall z₀ ρ) (fun z hz => (hC hz).1.le)
  let j : (EuclideanSpace ℝ (Fin ((n+2)*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots (n+2)).symm
  let k : Fin ((n+2)*4) := ⟨0,by omega⟩
  obtain ⟨c,G,P,hc,hG,hP,hG0,hP0,hchart,V,hV,hxV,hGPV,hPV⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_joint_boundary_chart j k D.defining_smooth x₀ hDx (D.regular x₀ hDx)
  let hΩK : {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) | D.defining x < 0} ⊆ {x | D.defining x ≤ 0} :=
    fun x hx => show D.defining x ≤ 0 from le_of_lt hx
  have hbase : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
      (S.referenceValue z₀) hΩK (1/2) z₀ :=
    S.hasJointGeometricSolutionFamiliesAt hh hfreq hz₀ (by norm_num) (by norm_num) hΩK
  have htangent : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt
      (T := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin ((n+2)*4))) →L[ℝ] ℝ).ker) (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
      (S.referenceValue z₀) hΩK (1/2) z₀ :=
    S.hasJointGeometricSolutionFamiliesAt hh hfreq hz₀ (by norm_num) (by norm_num) hΩK
  obtain ⟨O,hO,hxO,g,hg,hge⟩ := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.exists_smooth_joint_physical_chart (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
    D.defining_smooth D.defining_periodic D.regular D.closed_subset_closure hΩK (1/2)
    (S.referenceValue z₀) isOpen_ball (mem_ball_self hρ) hbase
    (fun z hz x hx => S.referenceValue_joint_contDiffAt_interior hh hfreq hz₀
      (hC (ball_subset_closedBall hz)) ((hDphysical.interior x).mp hx))
    j G P hG hP (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp)
    hc (fun x hx => (hchart x hx).2.2) (fun x hx => (hchart x hx).1)
    (fun x hx => (hchart x hx).2.1) htangent
    (fun z hz x hx => (S.referenceValue_slice_smooth ha hz₀.1.le z
      ((hDphysical.closed x).mp hx)).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    A.background A.jacobian A.curvature A.source
    A.background_smooth A.jacobian_smooth A.curvature_smooth A.source_smooth
    (fun z hz x hx => A.jacobian_surjective hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)).1.le ((hDphysical.closed x).mp hx))
    (fun z hz x hx => A.referenceValue_positive S hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)) ((hDphysical.closed x).mp hx))
    (fun z hz x hx => A.referenceValue_equation S hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)) ((hDphysical.closed x).mp hx))
    hP0 hV hxV hGPV hPV
  exact ⟨O,hO,hxO,g,hg,fun p hp hx => hge p hp ((hDphysical.closed p.2).mpr hx)⟩
theorem PaddedSolutionFamily.local_physical_boundary_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ = 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  obtain ⟨O,hO,hxO,g,hg,hge⟩ := S.referenceValue_local_boundary hh hfreq hz₀ hx₀
  exact S.local_physical_representative ha hz₀ hx₀.le hO hxO hg.contDiffOn
    (fun p hp _ hx => hge p hp hx)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Rough.Packet.LocalSmooth ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}
theorem PaddedSolutionFamily.local_smooth_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ ≤ 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  rcases hx₀.lt_or_eq with hx | hx
  · exact S.local_physical_interior_representative hh hfreq hz₀ hx
  · exact S.local_physical_boundary_representative hh hfreq hz₀ hx
theorem PaddedSolutionFamily.exists_joint_smooth_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ,
      ContDiffOn ℝ ∞ u (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => u (z,x))) ∧
      ∀ p, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
        paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  exact S.smooth_representative_on_annulus ha
    (fun p hp hx => S.local_smooth_representative hh hfreq hp hx)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorPacketParameters ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology
theorem sector_frequency_positive {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    {h : ℝ} (hh : 0 < h) (k : Fin (n+2) → ℤ)
    (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) :
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k) := by
  rw [OAI.Analysis.PDE.Concentration.gaussianFrequencyK_smul hh.le] at hk
  exact (mul_pos_iff_of_pos_left hh).mp hk
theorem sector_frequency_quantized {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (k : Fin (n+2) → ℤ) (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (j : Fin (n+2)) :
    inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
      (OAI.Analysis.PDE.Concentration.realGaussianVelocity (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
        (k j : ℝ)*(2*Real.pi)/100 := by
  rw [OAI.Analysis.PDE.Concentration.packet_frequency_parameters _ hk]
  simpa only [Equiv.symm_apply_apply] using
    OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency_quantized R k (finSuccEquiv (n+1) j)
public def packetParameterOne : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := EuclideanSpace.single (0,1) 1
theorem energyComplexTime_packetParameterOne : OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne = 1 := by
  simp [OAI.Analysis.PDE.Green.energyComplexTime,packetParameterOne]
theorem packetParameterOne_mem_annulus {a : ℝ} (ha : a ≤ 1/4) :
    packetParameterOne ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
  change a < ‖OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne‖ < 4
  rw [energyComplexTime_packetParameterOne,norm_one]
  constructor <;> linarith
theorem nonempty_sector_packet_family {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)) (h L : ℝ)
    (hh : 0 < h) (hL : 1 ≤ L) (hsmall : h*L ≤ 1/4)
    (s : Finset (Fin (n+2) → ℤ)) (φ : Space (n+2) → ℂ)
    (hpos : ∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (f : UnitAddTorus (Fin (n+2)) → ℂ) :
    let κ := fun j : s => OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R j.val)
    let v := fun j : s => OAI.Analysis.PDE.Concentration.realGaussianVelocity (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R j.val)
    let c := fun j : s => φ (h • periodicFrequency j.val)*UnitAddTorus.mFourierCoeff f j.val
    let P := OAI.Analysis.PDE.Concentration.packetSupNorm κ (fun j => (c j).re) (fun j => (c j).im) v
    let ha : 0 < h*L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
    Nonempty (PaddedSolutionFamily (n+1) (h*L)
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R.toContinuousLinearEquiv))
      (packetPaddedBackground n (h*L) ha (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))
      (packetPaddedSource R.toContinuousLinearEquiv h (h*L) ha κ
        (fun j => P⁻¹*(c j).re) (fun j => P⁻¹*(c j).im) v (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))) := by
  dsimp only
  apply nonempty_packetSolutionFamily R.toContinuousLinearEquiv h (h*L) hh
    (mul_pos hh (lt_of_lt_of_le zero_lt_one hL)) _ _ _ _ _ _
    (OAI.Analysis.PDE.Concentration.largeBackground_pos (n+1) hh) packetParameterOne (packetParameterOne_mem_annulus hsmall)
  intro j i
  refine ⟨j.val i,?_⟩
  exact sector_frequency_quantized R j.val
    (sector_frequency_positive R hh j.val (hpos j.val j.property)) i
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorSolutionAdapter ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology
theorem nonempty_sector_solution_of_physical {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)) (h L : ℝ)
    (hh : 0 < h)
    (s : Finset (Fin (n+2) → ℤ)) (φ : Space (n+2) → ℂ)
    (hpos : ∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (f : UnitAddTorus (Fin (n+2)) → ℂ)
    (hsolve : ∀ (κ cR cI : s → ℝ) (v : s → Fin (n+1) → ℝ),
      (∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100) →
      Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R.toContinuousLinearEquiv h (h*L) κ cR cI v
        (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))) :
    Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f) := by
  dsimp only [OAI.Analysis.PDE.Concentration.SectorPolynomialSolution]
  apply hsolve
  intro j i
  refine ⟨j.val i,?_⟩
  exact sector_frequency_quantized R j.val
    (sector_frequency_positive R hh j.val (hpos j.val j.property)) i
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PositivePacketSolvability ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology
theorem nonempty_physicalPacketSolution
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (hsmall : a ≤ 1/4)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) :
    Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam) := by
  obtain ⟨S⟩ := nonempty_packetSolutionFamily R h a hh ha κ cR cI v hfreq lam hlam
    packetParameterOne (packetParameterOne_mem_annulus hsmall)
  apply S.nonempty_physicalPacketSolution_of_local_smooth R h a hh ha κ cR cI v
    hfreq lam hlam
  intro p hp hx
  exact S.local_smooth_representative hh hfreq hp hx
theorem positive_packet_solvability (n : ℕ) : PositivePacketSolvability n := by
  intro R h L hh hL hsmall s φ hpos f
  apply nonempty_sector_solution_of_physical R h L hh s φ hpos f
  intro κ cR cI v hfreq
  exact nonempty_physicalPacketSolution R.toContinuousLinearEquiv h (h*L) hh
    (mul_pos hh (lt_of_lt_of_le zero_lt_one hL)) hsmall κ cR cI v hfreq
    (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h) (OAI.Analysis.PDE.Concentration.largeBackground_pos (n+1) hh)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Main ===
section
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem logarithmic_refinement : LogarithmicRefinement :=
  WavePackets.logarithmicRefinement_of_packet_solvability WavePackets.positive_packet_solvability
theorem euclidean_local_smoothing : EuclideanLocalSmoothing :=
  euclideanLocalSmoothing_of_logarithmicRefinement logarithmic_refinement
theorem logarithmic_sobolev : LogarithmicSobolev :=
  logarithmicSobolev_of_logarithmicRefinement logarithmic_refinement
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.TimeReversal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem angular_real_even_multiplier_conj {n : ℕ}
    (m : Space n → ℝ) (hm : ∀ ξ, m (-ξ) = m ξ) (f : Space n → ℂ) (x : Space n) :
    angularInverse (fun ξ => m ξ • angularFourier (fun y => conj (f y)) ξ) x =
      conj (angularInverse (fun ξ => m ξ • angularFourier f ξ) x) := by
  let g : Space n → ℂ := fun ξ => m ξ • angularFourier f ξ
  have he : (fun ξ => m ξ • angularFourier (fun y => conj (f y)) ξ) =
      (fun ξ => conj (g (-ξ))) := by
    funext ξ
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_conj]
    simp only [g, hm, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [he, OAI.Analysis.Fourier.BochnerRiesz.angularInverse_conj, OAI.Analysis.Fourier.BochnerRiesz.angularInverse_neg, neg_neg]
theorem besselPotential_conj {n : ℕ} (s : ℝ) (f : Space n → ℂ) (x : Space n) :
    besselPotential s (fun y => conj (f y)) x = conj (besselPotential s f x) := by
  apply angular_real_even_multiplier_conj
  intro ξ
  simp only [norm_neg]
theorem logBesselPotential_conj {n : ℕ} (s B : ℝ) (f : Space n → ℂ) (x : Space n) :
    logBesselPotential s B (fun y => conj (f y)) x =
      conj (logBesselPotential s B f x) := by
  apply angular_real_even_multiplier_conj
  intro ξ
  simp only [norm_neg]
theorem eLpNorm_besselPotential_schwartzConj {n : ℕ}
    (s : ℝ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (besselPotential s (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f)) p volume =
      eLpNorm (besselPotential s f) p volume := by
  have he : besselPotential s (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) =
      (fun x => conj (besselPotential s f x)) := funext (besselPotential_conj s f)
  rw [he]
  exact eLpNorm_conj (besselPotential s f) p volume
theorem eLpNorm_logBesselPotential_schwartzConj {n : ℕ}
    (s B : ℝ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (logBesselPotential s B (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f)) p volume =
      eLpNorm (logBesselPotential s B f) p volume := by
  have he : logBesselPotential s B (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) =
      (fun x => conj (logBesselPotential s B f x)) := funext (logBesselPotential_conj s B f)
  rw [he]
  exact eLpNorm_conj (logBesselPotential s B f) p volume
theorem eLpNorm_halfWave_schwartzConj {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun z : Space n × ℝ => halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1)
      p (observationMeasure n) =
    eLpNorm (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
      p (observationMeasure n) := by
  have he : (fun z : Space n × ℝ => halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) =
      (fun z => conj (halfWaveIntegral (-z.2) f z.1)) := by
    funext z
    exact OAI.Analysis.Fourier.BochnerRiesz.halfWaveIntegral_conj f z.2 z.1
  rw [he]
  exact eLpNorm_conj (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
    p (observationMeasure n)
theorem frequencyHalfWave_conj {n : ℕ} (φ f : Space n → ℂ) (h t : ℝ) (x : Space n) :
    frequencyHalfWave (fun ξ => conj (φ (-ξ))) h t (fun y => conj (f y)) x =
      conj (frequencyHalfWave φ h (-t) f x) := by
  let g : Space n → ℂ := fun ξ => Complex.exp (-Complex.I * ((-t) * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ
  have he : (fun ξ => Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      conj (φ (-(h • ξ))) * angularFourier (fun y => conj (f y)) ξ) =
      (fun ξ => conj (g (-ξ))) := by
    funext ξ
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_conj]
    simp [g, ← Complex.exp_conj, smul_neg]
  rw [frequencyHalfWave, he, OAI.Analysis.Fourier.BochnerRiesz.angularInverse_conj,
    OAI.Analysis.Fourier.BochnerRiesz.angularInverse_neg, neg_neg]
  rfl
theorem eLpNorm_frequencyHalfWave_schwartzConj {n : ℕ} (φ : Space n → ℂ)
    (h : ℝ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun z : Space n × ℝ => frequencyHalfWave (fun ξ => conj (φ (-ξ)))
      h z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) p (observationMeasure n) =
    eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1)
      p (observationMeasure n) := by
  have he : (fun z : Space n × ℝ => frequencyHalfWave (fun ξ => conj (φ (-ξ)))
      h z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) =
      (fun z => conj (frequencyHalfWave φ h (-z.2) f z.1)) := by
    funext z
    exact frequencyHalfWave_conj φ f h z.2 z.1
  rw [he]
  exact eLpNorm_conj (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1)
    p (observationMeasure n)
theorem logarithmicRefinement_negative (hlog : LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) (φ : Space n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume := by
  let ψ : Space n → ℂ := fun ξ => conj (φ (-ξ))
  have hd : ContDiff ℝ ∞ ψ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hφ.comp contDiff_neg)
  have hcn : HasCompactSupport (fun ξ : Space n => φ (-ξ)) := by
    simpa only [neg_one_smul] using hc.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  have hcs : HasCompactSupport ψ := hcn.comp_left (map_zero (starRingEnd ℂ))
  have hzs : (0 : Space n) ∉ tsupport ψ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have H := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (show Filter.Tendsto (fun ξ : Space n => -ξ) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using continuous_neg.tendsto (0 : Space n))
    filter_upwards [H] with ξ hξ
    change φ (-ξ) = 0 at hξ
    change conj (φ (-ξ)) = 0
    rw [hξ, map_zero]
  obtain ⟨C, hC, hb⟩ := hlog n hn ψ hd hcs hzs
  refine ⟨C, hC, fun h hh h1 f => ?_⟩
  obtain ⟨hm, hbnd⟩ := hb h hh h1 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f)
  have hm_meas : AEStronglyMeasurable (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1) (observationMeasure n) := by
    have he : (fun z : Space n × ℝ => frequencyHalfWave φ h (-z.2) f z.1) =
        (fun z => conj (frequencyHalfWave (fun ξ => conj (φ (-ξ))) h z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1)) := by
      funext z; change _ = conj (frequencyHalfWave (fun ξ => conj (φ (-ξ))) h z.2 (fun y => conj (f y)) z.1); rw [frequencyHalfWave_conj, Complex.conj_conj]
    rw [he]
    exact Complex.continuous_conj.comp_aestronglyMeasurable hm.1
  have hm2 : eLpNorm (fun z : Space n × ℝ => frequencyHalfWave (fun ξ => conj (φ (-ξ))) h z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) < ⊤ := hm.2
  rw [eLpNorm_frequencyHalfWave_schwartzConj] at hm2
  change eLpNorm (fun z : Space n × ℝ => frequencyHalfWave
    (fun ξ => conj (φ (-ξ))) h z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) _ _ ≤ _ at hbnd
  rw [eLpNorm_frequencyHalfWave_schwartzConj, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_schwartzConj] at hbnd
  exact ⟨⟨hm_meas, hm2⟩, hbnd⟩
theorem euclideanLocalSmoothing_negative (hls : EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {p ε : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε ∨ (p = 2 ∧ ε = 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C * eLpNorm (besselPotential (smoothingOrder n p + ε) f)
        (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := hls n hn p ε hp hε
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨hJ, hW, hbound⟩ := hb (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f)
  have hJ_meas : AEStronglyMeasurable (besselPotential (smoothingOrder n p + ε) f) volume := by
    have he : besselPotential (smoothingOrder n p + ε) f = fun x => conj (besselPotential (smoothingOrder n p + ε) (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) x) := by
      funext x; change _ = conj (besselPotential (smoothingOrder n p + ε) (fun y => conj (f y)) x); rw [besselPotential_conj, Complex.conj_conj]
    rw [he]; exact Complex.continuous_conj.comp_aestronglyMeasurable hJ.1
  have hW_meas : AEStronglyMeasurable (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1) (observationMeasure n) := by
    have he : (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1) = fun z => conj (halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) := by
      funext z; rw [show ⇑(OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) = fun y => conj (f y) from rfl, OAI.Analysis.Fourier.BochnerRiesz.halfWaveIntegral_conj, Complex.conj_conj]
    rw [he]; exact Complex.continuous_conj.comp_aestronglyMeasurable hW.1
  have hJ2 := hJ.2; have hW2 := hW.2
  rw [eLpNorm_besselPotential_schwartzConj] at hJ2
  rw [eLpNorm_halfWave_schwartzConj] at hW2
  rw [eLpNorm_halfWave_schwartzConj, eLpNorm_besselPotential_schwartzConj] at hbound
  exact ⟨⟨hJ_meas, hJ2⟩, ⟨hW_meas, hW2⟩, hbound⟩
theorem logarithmicSobolev_negative (hlog : LogarithmicSobolev)
    {n : ℕ} (hn : 2 ≤ n) {p B : ℝ} (hp : 2 < p) (hB : 2 * n + 6 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (logBesselPotential (smoothingOrder n p) B f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C * eLpNorm (logBesselPotential (smoothingOrder n p) B f)
        (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := hlog n hn p B hp hB
  refine ⟨C, hC, fun f => ?_⟩
  obtain ⟨hJ, hW, hbound⟩ := hb (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f)
  have hJ_meas : AEStronglyMeasurable (logBesselPotential (smoothingOrder n p) B f) volume := by
    have he : logBesselPotential (smoothingOrder n p) B f = fun x => conj (logBesselPotential (smoothingOrder n p) B (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) x) := by
      funext x; change _ = conj (logBesselPotential (smoothingOrder n p) B (fun y => conj (f y)) x); rw [logBesselPotential_conj, Complex.conj_conj]
    rw [he]; exact Complex.continuous_conj.comp_aestronglyMeasurable hJ.1
  have hW_meas : AEStronglyMeasurable (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1) (observationMeasure n) := by
    have he : (fun z : Space n × ℝ => halfWaveIntegral (-z.2) f z.1) = fun z => conj (halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) z.1) := by
      funext z; rw [show ⇑(OAI.Analysis.Fourier.BochnerRiesz.schwartzConj f) = fun y => conj (f y) from rfl, OAI.Analysis.Fourier.BochnerRiesz.halfWaveIntegral_conj, Complex.conj_conj]
    rw [he]; exact Complex.continuous_conj.comp_aestronglyMeasurable hW.1
  have hJ2 := hJ.2; have hW2 := hW.2
  rw [eLpNorm_logBesselPotential_schwartzConj] at hJ2
  rw [eLpNorm_halfWave_schwartzConj] at hW2
  rw [eLpNorm_halfWave_schwartzConj, eLpNorm_logBesselPotential_schwartzConj] at hbound
  exact ⟨⟨hJ_meas, hJ2⟩, ⟨hW_meas, hW2⟩, hbound⟩
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.TruncationMoments ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem norm_le_threshold_mul_rpow {x t a : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (ha : 1 ≤ a) :
    x ≤ t ^ (1 - a) * x ^ a := by
  have hx : 0 < x := ht.trans_le htx
  have hm := Real.rpow_le_rpow_of_nonpos ht htx (by linarith : 1 - a ≤ 0)
  calc
    x = x ^ (1 - a) * x ^ a := by
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)
theorem rpow_le_threshold_mul_rpow {x t a s : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (ha : 0 < a) (has : a ≤ s) :
    x ^ s ≤ t ^ (s - a) * x ^ a := by
  by_cases hx0 : x = 0
  · subst x
    rw [Real.zero_rpow (by linarith : s ≠ 0), Real.zero_rpow ha.ne', mul_zero]
  · have hx : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc
      x ^ s = x ^ (s - a) * x ^ a := by
        rw [← Real.rpow_add hx, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.le hxt (sub_nonneg.mpr has)) (Real.rpow_nonneg hx.le _)
theorem lintegral_amplitudeHigh_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a : ℝ} (ht : 0 < t) (ha : 1 ≤ a) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) ≤
      ENNReal.ofReal (t ^ (1 - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : t < ‖f x‖
  · have H := ENNReal.ofReal_le_ofReal (norm_le_threshold_mul_rpow ht hx.le ha)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ a), ofReal_norm] at H
    simpa [amplitudeHigh, hx] using H
  · simp [amplitudeHigh, hx]
theorem lintegral_amplitudeLow_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a s : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (has : a ≤ s) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ s ∂μ) ≤
      ENNReal.ofReal (t ^ (s - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : ‖f x‖ ≤ t
  · have H := ENNReal.ofReal_le_ofReal (rpow_le_threshold_mul_rpow (norm_nonneg (f x)) hx ha has)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ s),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm] at H
    simpa [amplitudeLow, hx] using H
  · simp [amplitudeLow, hx, show 0 < s by linarith]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.TruncationL1 ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_enorm_le_measure_add_one
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {a : ℝ} (ha : 1 ≤ a)
    (hfn : (∫⁻ x, ‖f x‖ₑ ^ a ∂μ) ≤ 1) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ μ univ + 1 := by
  have hhigh : (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) ≤ 1 := by
    have H := lintegral_amplitudeHigh_le_moment μ hf (by norm_num : (0 : ℝ) < 1) ha
    simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using H.trans (by
      simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using hfn)
  have hlow : (∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ) ≤ μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ by
        simpa only [ENNReal.ofReal_one] using enorm_amplitudeLow_le f (by norm_num : (0 : ℝ) ≤ 1) x
      _ = _ := by simp
  calc
    _ ≤ ∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ + ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_mono fun x ↦ by
        conv_lhs => rw [← amplitudeHigh_add_low f 1]
        exact enorm_add_le _ _
    _ = (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) +
        ∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_add_left (hf.indicator (measurableSet_lt measurable_const hf.norm)).enorm _
    _ ≤ 1 + μ univ := add_le_add hhigh hlow
    _ = _ := add_comm _ _
theorem norm_sphericalExtension_le_of_normalized_moment
    {n : ℕ} {g : Space n → ℂ} (hg : Measurable g) {a : ℝ} (ha : 1 ≤ a)
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 := by
  have H := (enorm_sphericalExtension_le g x).trans
    (lintegral_enorm_le_measure_add_one (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg ha hgn)
  have ht : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ + 1 ≠ (⊤ : ℝ≥0∞) := by finiteness
  have Hr := ENNReal.toReal_mono ht H
  simpa [ENNReal.toReal_add (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)] using Hr
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.MixedPowers ===
section
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def mixedThreshold (a t : ℝ) : ℝ := t ^ (-1 / (a - 1))
theorem mixedThreshold_pos {a t : ℝ} (ht : 0 < t) : 0 < mixedThreshold a t :=
  Real.rpow_pos_of_pos ht _
theorem mixedThreshold_power {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    mixedThreshold a t ^ (1 - a) = t := by
  rw [mixedThreshold, ← Real.rpow_mul ht.le]
  have hne : a - 1 ≠ 0 := by linarith
  have he : (-1 / (a - 1)) * (1 - a) = 1 := by
    field_simp
    ring
  rw [he, Real.rpow_one]
theorem mixedThreshold_ratio {a s t : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 < t) :
    ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s =
      ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  rw [mixedThreshold_power ha ht, ENNReal.ofReal_rpow_of_nonneg ht.le hs,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht s),
    mixedThreshold, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
  congr 2
  have hne : a - 1 ≠ 0 := by linarith
  field_simp
  ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeakMixed ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphericalExtension_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ f ω + g ω) x = OAI.Analysis.Fourier.Restriction.sphericalExtension f x + OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_add]
  exact integral_add (spherical_integrand_integrable hf x) (spherical_integrand_integrable hg x)
theorem sphericalExtension_weak_mixed_parameter {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    volume {x | 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      (C ^ s * ENNReal.ofReal (τ ^ (s - a))) / ENNReal.ofReal (τ ^ (1 - a)) ^ s := by
  have hs : 0 < s := by linarith
  have hL : 0 < τ ^ (1 - a) := Real.rpow_pos_of_pos hτ _
  have hhi := integrable_amplitudeHigh hgm hgi τ
  have hlo := integrable_amplitudeLow hgm hgi τ
  have hlowMeas : AEStronglyMeasurable (amplitudeLow g τ) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := hlo.aestronglyMeasurable
  have hlowLp : MemLp (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    MemLp.of_enorm_bound hlowMeas ENNReal.ofReal_ne_top
      (Filter.Eventually.of_forall (enorm_amplitudeLow_le g hτ.le))
  have hhighBound (x : Space n) : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ ≤ τ ^ (1 - a) := by
    have H : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ₑ ≤ ENNReal.ofReal (τ ^ (1 - a)) := by
      calc
        _ ≤ ∫⁻ ω, ‖amplitudeHigh g τ ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := enorm_sphericalExtension_le _ _
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
          lintegral_amplitudeHigh_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ ha.le
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * 1 := by gcongr
        _ = _ := mul_one _
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).mp (by simpa only [ofReal_norm] using H)
  have hlowMoment : (∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (τ ^ (s - a)) := by
    calc
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        lintegral_amplitudeLow_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ.le (by linarith) has
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * 1 := by gcongr
      _ = _ := mul_one _
  have hELow : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ)) volume :=
    (continuous_sphericalExtension hlo).aestronglyMeasurable
  have hELowMoment : (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) ≤
      C ^ s * ENNReal.ofReal (τ ^ (s - a)) := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hELow]
    calc
      _ ≤ (C * eLpNorm (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) ^ s :=
        ENNReal.rpow_le_rpow (hdiag _ hlowLp) hs.le
      _ = C ^ s * ∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hlowMeas]
      _ ≤ _ := mul_le_mul le_rfl hlowMoment zero_le zero_le
  calc
    _ ≤ volume {x | τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖} := by
      apply measure_mono
      intro x hx
      have he := sphericalExtension_add hhi hlo x
      rw [amplitudeHigh_add_low] at he
      have hn : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤
          ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ + ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ := by
        rw [he]
        exact norm_add_le _ _
      have hh := hhighBound x
      change τ ^ (1 - a) < _
      change 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ at hx
      linarith
    _ ≤ (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) /
        ENNReal.ofReal (τ ^ (1 - a)) ^ s :=
      measure_norm_gt_le_moment volume (continuous_sphericalExtension hlo).measurable hs hL
    _ ≤ _ := by gcongr
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeakMixedPower ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphericalExtension_weak_mixed {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    volume {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      C ^ s * ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  calc
    _ = volume {x | 2 * mixedThreshold a t ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
      rw [mixedThreshold_power ha ht]
    _ ≤ (C ^ s * ENNReal.ofReal (mixedThreshold a t ^ (s - a))) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s :=
      sphericalExtension_weak_mixed_parameter ha has hdiag hgm hgi hgn
        (mixedThreshold_pos ht)
    _ = C ^ s * (ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s) := by
      simp only [div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [mixedThreshold_ratio ha (by linarith : 0 ≤ s) ht]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeakStrong ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_power_le_of_weak_and_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    {L b q : ℝ} (hL : 0 ≤ L) (hub : ∀ x, u x ≤ L)
    (hb : 0 < b) (hqb : q < b) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, μ {x | t < u x} ≤ A * ENNReal.ofReal (t ^ (-q))) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ b ∂μ) ≤
      A * ENNReal.ofReal (b * (L ^ (b - q) / (b - q))) := by
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) :=
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake μ hu hun hb
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio L).indicator
        (fun t ↦ (A * ENNReal.ofReal b) * ENNReal.ofReal t ^ (b - q - 1)) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases htL : t < L
      · rw [Set.indicator_of_mem (show t ∈ Iio L from htL)]
        calc
          _ ≤ (A * ENNReal.ofReal (t ^ (-q))) * ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) := by
            gcongr
            exact hweak t ht
          _ = _ := by
            rw [← ENNReal.ofReal_rpow_of_pos ht]
            have he : ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1) =
                ENNReal.ofReal t ^ (b - q - 1) := by
              rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
              congr 1
              ring
            calc
              _ = (A * ENNReal.ofReal b) *
                  (ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1)) := by ring
              _ = _ := by rw [he]
      · have hempty : {x | t < u x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hx ↦ htL (hx.trans_le (hub x))
        rw [Set.indicator_of_notMem (show t ∉ Iio L from htL), hempty,
          measure_empty, zero_mul, zero_mul]
    _ = (A * ENNReal.ofReal b) *
        ENNReal.ofReal (L ^ (b - q) / (b - q)) := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have he : Iio L ∩ Ioi (0 : ℝ) = Ioo 0 L := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
        tauto
      have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal t ^ (b - q - 1)) := by fun_prop
      rw [he, lintegral_const_mul _ hm,
        OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo hL (by linarith : -1 < b - q - 1)]
      simp only [sub_add_cancel]
    _ = _ := by
      rw [mul_assoc, ← ENNReal.ofReal_mul hb.le]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.MixedNormalized ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_of_half_moment_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℂ} (hu : Measurable u) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ) ≤ C) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ 2 * C ^ (1 / p) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (‖u x‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) μ ^ p ≤ (2 : ℝ≥0∞) ^ p * C := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable]
    calc
      _ = ∫⁻ x, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ := by
        apply lintegral_congr
        intro x
        have hx : ENNReal.ofReal ‖u x‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u x‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ :=
        lintegral_const_mul _ hm
      _ ≤ _ := by gcongr
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
public def mixedExtensionConstant (n : ℕ) (a s b : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (C ^ s * ENNReal.ofReal
    (b * (((OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1) ^ (b - a * (s - 1) / (a - 1)) /
      (b - a * (s - 1) / (a - 1))))) ^ (1 / b)
theorem mixedExtensionConstant_ne_top {n : ℕ} {a s b : ℝ} {C : ℝ≥0∞}
    (hs : 0 ≤ s) (hb : 0 < b) (hC : C ≠ ⊤) :
    mixedExtensionConstant n a s b C ≠ ⊤ := by
  unfold mixedExtensionConstant
  apply ENNReal.mul_ne_top (by norm_num)
  apply ne_of_lt
  apply ENNReal.rpow_lt_top_of_nonneg (le_of_lt (one_div_pos.mpr hb))
  exact ENNReal.mul_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hs hC))
    ENNReal.ofReal_ne_top
theorem sphericalExtension_mixed_normalized {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C := by
  have hEm := (continuous_sphericalExtension hgi).measurable
  have H := lintegral_power_le_of_weak_and_bounded volume
    (hEm.norm.div_const 2) (fun x ↦ div_nonneg (norm_nonneg _) (by norm_num))
    (show 0 ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 by positivity)
    (fun x ↦ by
      have hx := norm_sphericalExtension_le_of_normalized_moment hgm ha.le hgn x
      have hn := norm_nonneg (OAI.Analysis.Fourier.Restriction.sphericalExtension g x)
      linarith) hb hab (A := C ^ s) (fun t ht ↦ by
      have he : {x | t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ / 2} =
          {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro hx <;> linarith
      rw [he]
      exact sphericalExtension_weak_mixed ha has hdiag hgm hgi hgn ht)
  exact eLpNorm_le_of_half_moment_bound volume hEm hb H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Mixed ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphericalExtension_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension f x = OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [hω]
theorem sphericalExtension_mixed_of_measurable {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g)
    (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hap : 0 < a := by linarith
  have hpa : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.le
  by_cases hzero : eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
  · have hz := (eLpNorm_eq_zero_iff hgm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hap).ne').mp hzero
    have he : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (fun _ ↦ 0) := by
      funext x
      rw [sphericalExtension_congr_ae hz x]
      simp [OAI.Analysis.Fourier.Restriction.sphericalExtension]
    simp [he, hzero]
  let N := eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
  have hNt : N ≠ ⊤ := hga.eLpNorm_ne_top
  have hNz : N ≠ 0 := hzero
  have hNp : 0 < N.toReal := ENNReal.toReal_pos hNz hNt
  let c : ℂ := (N.toReal : ℂ)⁻¹
  have hNnorm : ‖(N.toReal : ℂ)‖ₑ = N := by
    rw [← ofReal_norm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp] using
      ENNReal.ofReal_toReal hNt
  have hcnorm : ‖c‖ₑ = N⁻¹ := by
    change ‖(N.toReal : ℂ)⁻¹‖ₑ = N⁻¹
    rw [enorm_inv, hNnorm]
    exact_mod_cast hNp.ne'
  let g' : Space n → ℂ := c • g
  have hgm' : Measurable g' := hgm.const_smul c
  have hgi' : Integrable g' (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := (MemLp.integrable hpa hga).const_mul c
  have hgnorm : eLpNorm g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 1 := by
    rw [show g' = c • g from rfl, eLpNorm_const_smul, hcnorm]
    exact ENNReal.inv_mul_cancel hNz hNt
  have hgmoment : (∫⁻ ω, ‖g' ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1 := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hap hgm'.aestronglyMeasurable, hgnorm,
      ENNReal.one_rpow]
  have H := sphericalExtension_mixed_normalized ha has hb hab hdiag hgm' hgi' hgmoment
  have hrestore : g = (N.toReal : ℂ) • g' := by
    funext ω
    change g ω = (N.toReal : ℂ) * ((N.toReal : ℂ)⁻¹ * g ω)
    rw [← mul_assoc, mul_inv_cancel₀ (show (N.toReal : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hErestore : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (N.toReal : ℂ) • OAI.Analysis.Fourier.Restriction.sphericalExtension g' := by
    funext x
    calc
      _ = OAI.Analysis.Fourier.Restriction.sphericalExtension ((N.toReal : ℂ) • g') x := congrArg (fun f ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension f x) hrestore
      _ = _ := sphericalExtension_const_mul (N.toReal : ℂ) g' x
  rw [hErestore, eLpNorm_const_smul, hNnorm]
  calc
    _ ≤ N * mixedExtensionConstant n a s b C := by gcongr
    _ = _ := mul_comm _ _
theorem sphericalExtension_mixed {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let g' := hga.aestronglyMeasurable.mk g
  have heq : g =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g' := hga.aestronglyMeasurable.ae_eq_mk
  have hgm' : Measurable g' := hga.aestronglyMeasurable.measurable_mk
  have hga' : MemLp g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    exact hga.ae_eq heq
  have H := sphericalExtension_mixed_of_measurable ha has hb hab hdiag hgm' hga'
  have hE : OAI.Analysis.Fourier.Restriction.sphericalExtension g = OAI.Analysis.Fourier.Restriction.sphericalExtension g' := funext (sphericalExtension_congr_ae heq)
  rwa [← hE, ← eLpNorm_congr_ae heq] at H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.MixedRange ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem one_lt_toReal_of_one_lt {a : ℝ≥0∞} (ha : 1 < a) (hat : a ≠ ⊤) :
    1 < a.toReal := by
  have H := (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) hat).mpr ha
  simpa only [ENNReal.toReal_one] using H
theorem conjugateExponent_pos {a : ℝ≥0∞} (ha : 1 < a) :
    0 < OAI.Analysis.Fourier.Restriction.conjugateExponent a := by
  by_cases hat : a = ⊤
  · simp [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat]
  · have har := one_lt_toReal_of_one_lt ha hat
    simp only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte]
    exact div_pos (by linarith) (by linarith)
theorem finiteMeasure_embedding_power_nonneg {a : ℝ≥0∞} {s : ℝ}
    (hs : 0 < s) (hsa : ENNReal.ofReal s ≤ a) :
    0 ≤ 1 / s - 1 / a.toReal := by
  by_cases hat : a = ⊤
  · simp only [hat, ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  · have H := ENNReal.toReal_mono hat hsa
    rw [ENNReal.toReal_ofReal hs.le] at H
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hs H)
theorem sphericalExtension_mixed_diagonal {n : ℕ} {a : ℝ≥0∞} {s b : ℝ}
    (ha : 1 < a) (hs : 1 < s) (hsb : s < b)
    (hab : OAI.Analysis.Fourier.Restriction.conjugateExponent a * (s - 1) < b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Space n → ℂ, MemLp g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
        B * eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hsp : 0 < s := by linarith
  have hbp : 0 < b := by linarith
  by_cases has : a ≤ ENNReal.ofReal s
  · have hat : a ≠ ⊤ := ne_of_lt (has.trans_lt ENNReal.ofReal_lt_top)
    have har := one_lt_toReal_of_one_lt ha hat
    have hars : a.toReal ≤ s := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top has
    have hrange : a.toReal * (s - 1) / (a.toReal - 1) < b := by
      simpa only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte, div_mul_eq_mul_div] using hab
    refine ⟨mixedExtensionConstant n a.toReal s b C,
      mixedExtensionConstant_ne_top hsp.le hbp hC, ?_⟩
    intro g hg
    have H := sphericalExtension_mixed har hars hbp hrange hdiag
      (g := g) (by simpa only [ENNReal.ofReal_toReal hat] using hg)
    simpa only [ENNReal.ofReal_toReal hat] using H
  · have hsa : ENNReal.ofReal s ≤ a := le_of_lt (lt_of_not_ge has)
    let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ) ^ (1 / s - 1 / a.toReal)
    have hMt : M ≠ ⊤ := ne_of_lt (ENNReal.rpow_lt_top_of_nonneg
      (finiteMeasure_embedding_power_nonneg hsp hsa) (measure_ne_top _ _))
    refine ⟨mixedExtensionConstant n s s b C * M,
      ENNReal.mul_ne_top (mixedExtensionConstant_ne_top hsp.le hbp hC) hMt, ?_⟩
    intro g hg
    have hrange : s * (s - 1) / (s - 1) < b := by
      rwa [mul_div_cancel_right₀ _ (by linarith : s - 1 ≠ 0)]
    have H := sphericalExtension_mixed hs le_rfl hbp hrange hdiag (hg.mono_exponent hsa)
    have Hembed : eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsa hg.aestronglyMeasurable
    calc
      _ ≤ mixedExtensionConstant n s s b C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := H
      _ ≤ mixedExtensionConstant n s s b C * (eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M) := by gcongr
      _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Diagonal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_strict_diagonal_exponent {c q b : ℝ}
    (hq : 0 < q) (hcb : c < b) (hline : (c - 1) * q < b) :
    ∃ s : ℝ, c < s ∧ s < b ∧ q * (s - 1) < b := by
  have hc : c < min b (1 + b / q) := by
    apply lt_min hcb
    have H := (lt_div_iff₀ hq).mpr hline
    linarith
  obtain ⟨s, hcs, hs⟩ := exists_between hc
  refine ⟨s, hcs, hs.trans_le (min_le_left _ _), ?_⟩
  have H : s - 1 < b / q := by
    have H' := hs.trans_le (min_le_right _ _)
    linarith
  simpa only [mul_comm] using (lt_div_iff₀ hq).mp H
theorem criticalExponent_sub_one {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n - 1 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  field_simp
  ring
theorem sphericalRestriction_of_diagonal
    (hdiag : ∀ n : ℕ, 2 ≤ n → ∀ s : ℝ, OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ,
        MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
        eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  intro n hn a ha b hb hab
  obtain ⟨s, hs, hsb, has⟩ := exists_strict_diagonal_exponent
    (conjugateExponent_pos ha) hb (by rwa [criticalExponent_sub_one hn])
  have hs1 : 1 < s := by
    have H := (OAI.MeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs
    linarith
  obtain ⟨C, hC, hCs⟩ := hdiag n hn s hs
  obtain ⟨B, hBt, hB⟩ := sphericalExtension_mixed_diagonal ha hs1 hsb has
    ENNReal.ofReal_ne_top hCs
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := hB g hg
  have hbound : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hBt]
    exact ENNReal.ofReal_le_ofReal (by simp)
  constructor
  · have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
      memLp_one_iff_integrable.mp (hg.mono_exponent ha.le)
    exact ⟨(continuous_sphericalExtension hgi).aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hBt) hg.2)⟩
  · exact H.trans (by gcongr)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.DualNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_of_integrable_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {A : ℝ≥0∞}
    (hbound : ∀ g : Space n → ℂ, Integrable g →
      MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  classical
  let u (j : ℕ) : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator f
  have hu (j : ℕ) : AEStronglyMeasurable (u j) volume :=
    hf.indicator measurableSet_ball
  have hum (j : ℕ) : MemLp (u j) (ENNReal.ofReal p) volume := by
    have htop := memLp_top_of_bound (hu j) M (Eventually.of_forall (fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ)
      · simpa [u, hx] using hM x
      · have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
        simpa [u, hx] using hM0))
    exact htop.mono_exponent_of_measure_support_ne_top
      (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [u, hx])
      (measure_ball_lt_top.ne) le_top
  have hub (j : ℕ) : eLpNorm (u j) (ENNReal.ofReal p) volume ≤ A := by
    apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_integral_mul_bound volume hp (hum j)
    intro g hg
    let v : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator g
    have hv : MemLp v (ENNReal.ofReal (p / (p - 1))) volume :=
      hg.indicator measurableSet_ball
    have hv1 : Integrable v := by
      apply memLp_one_iff_integrable.mp
      apply hv.mono_exponent_of_measure_support_ne_top
        (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [v, hx])
        (measure_ball_lt_top.ne)
      have hq : 1 ≤ p / (p - 1) := by
        apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
        linarith
      exact_mod_cast ENNReal.ofReal_le_ofReal hq
    have he : (fun x ↦ g x * u j x) = fun x ↦ v x * f x := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) <;> simp [u, v, hx]
    rw [he]
    exact (hbound v hv1 hv).trans
      (mul_le_mul le_rfl (eLpNorm_mono (fun x => by by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) <;> simp [v, hx])) zero_le zero_le)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise volume hu hf ?_ (by linarith) hub
  intro x
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop J] with j hj
  have hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hJ.trans_le (Nat.cast_le.mpr hj)
  simp [u, hx]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Extension ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphericalExtension_bound_of_restriction {n : ℕ} {p : ℝ} (hp : 1 < p)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hrestriction : ∀ f : Space n → ℂ, Integrable f →
      MemLp f (ENNReal.ofReal (p / (p - 1))) volume →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume)
    {g : Space n → ℂ} (hg : MemLp g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    MemLp (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ∧
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
        C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hgp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp.le
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_one_iff_integrable.mp (hg.mono_exponent hgp)
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have H : eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal p) volume ≤
      C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_le_of_integrable_pairing hp hEg (norm_sphericalExtension_le g)
    intro f hfi hfp
    have hfs : Integrable (fun x ↦ star (f x)) := by
      exact memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hfi).star
    have hfsp : MemLp (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume := hfp.star
    have hr := hrestriction (fun x ↦ star (f x)) hfs hfsp
    have hrm : MemLp (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
        (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
      ⟨(continuous_angularFourier hfs).aestronglyMeasurable, hr.trans_lt (ENNReal.mul_lt_top hCt.lt_top hfsp.2)⟩
    rw [integral_sphericalExtension_pairing hfi hgi]
    have hpq : p.HolderConjugate (p / (p - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
    calc
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
        OAI.Analysis.Fourier.BochnerRiesz.enorm_integral_mul_le_eLpNorm (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg.aestronglyMeasurable
          hrm.star.aestronglyMeasurable hpq
      _ = eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)))
            (ENNReal.ofReal (p / (p - 1))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        rw [show (fun ω ↦ star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω)) =
          star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x))) from rfl, eLpNorm_star]
      _ ≤ eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
          (C * eLpNorm (fun x ↦ star (f x)) (ENNReal.ofReal (p / (p - 1))) volume) := by
        exact mul_le_mul le_rfl hr zero_le zero_le
      _ = (C * eLpNorm g (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) *
          eLpNorm f (ENNReal.ofReal (p / (p - 1))) volume := by
        rw [show (fun x ↦ star (f x)) = star f from rfl, eLpNorm_star]
        simp only [mul_left_comm, mul_assoc]
  exact ⟨⟨hEg, H.trans_lt (ENNReal.mul_lt_top hCt.lt_top hg.2)⟩, H⟩
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BoundedInput ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_le_bound_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℂ} (hg : AEStronglyMeasurable g μ)
    {E : Set X} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A * μ E ^ (1 / p) := by
  have hmono : eLpNorm g (ENNReal.ofReal p) μ ≤
      eLpNorm (E.indicator (fun _ ↦ (A : ℂ))) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ E
    · simpa [hx, Complex.norm_real, abs_of_nonneg hA] using hbound x
    · simp [hx, hsupport x hx]
  calc
    _ ≤ _ := hmono
    _ = ENNReal.ofReal A * μ E ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
      have hlint : ∫⁻ x, ‖E.indicator (fun _ => (A : ℂ)) x‖ₑ ^ p ∂μ = ENNReal.ofReal A ^ p * μ E := by
        have heq : (fun x => ‖E.indicator (fun _ => (A : ℂ)) x‖ₑ ^ p) = E.indicator (fun _ => ENNReal.ofReal A ^ p) := by
          funext x; by_cases hx : x ∈ E <;> simp [hx, ← ofReal_norm, Complex.norm_real, abs_of_nonneg hA, ENNReal.zero_rpow_of_pos hp]
        rw [heq, lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
      rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
theorem sphericalExtension_bounded_input {n : ℕ} {s b : ℝ}
    (hs : 1 < s) (hsb : s ≤ b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hg : AEStronglyMeasurable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {E : Set (Space n)} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      C ^ (s / b) * ENNReal.ofReal A *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n E) ^ ((b - s + 1) / b) := by
  have hs0 : 0 < s := by linarith
  have hb : 0 < b := hs0.trans_le hsb
  have hgs : MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (memLp_top_of_bound hg A (Filter.Eventually.of_forall hbound)).mono_exponent le_top
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply memLp_one_iff_integrable.mp
    exact (memLp_top_of_bound hg A (Filter.Eventually.of_forall hbound)).mono_exponent le_top
  have h1 := eLpNorm_le_bound_mul_measure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg hE hA hbound hsupport (p := 1) (by norm_num)
  simp only [ENNReal.ofReal_one, one_div_one, ENNReal.rpow_one] at h1
  have hsn := eLpNorm_le_bound_mul_measure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg hE hA hbound hsupport hs0
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂volume, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ≤
      ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E := by
    filter_upwards [] with x
    exact (enorm_sphericalExtension_le g x).trans (by
      rwa [← eLpNorm_one_eq_lintegral_enorm])
  have H := eLpNorm_le_of_enorm_bound volume hEg hs0 hsb hpoint
  calc
    _ ≤ _ := H
    _ ≤ (ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E) ^ ((b - s) / b) *
        (C * (ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ (1 / s))) ^ (s / b) := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply ENNReal.rpow_le_rpow _ (div_nonneg hs0.le hb.le)
      exact (hdiag g hgs).trans (mul_le_mul le_rfl hsn zero_le zero_le)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le),
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs0.le hb.le),
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs0.le hb.le),
        ← ENNReal.rpow_mul]
      have hsplit : (b - s) / b + s / b = 1 := by field_simp ; ring
      have hmass : (b - s) / b + (1 / s) * (s / b) = (b - s + 1) / b := by
        field_simp
      calc
        _ = C ^ (s / b) *
            (ENNReal.ofReal A ^ ((b - s) / b) * ENNReal.ofReal A ^ (s / b)) *
            (OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ ((b - s) / b) * OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ ((1 / s) * (s / b))) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le)
              (div_nonneg hs0.le hb.le), hsplit, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le)
              (mul_nonneg (one_div_nonneg.mpr hs0.le) (div_nonneg hs0.le hb.le)), hmass]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Bumps ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def smallBallBump {n : ℕ} : Space n → ℂ :=
  (ball 0 (1 / 4)).indicator (fun _ ↦ 1)
public def separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)
public def finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ z ∈ E, a z * Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ))
theorem smallBallBump_translate {n : ℕ} (z x : Space n) :
    smallBallBump (x - z) = (ball z (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) x := by
  have he : x - z ∈ ball (0 : Space n) (1 / 4) ↔ x ∈ ball z (1 / 4) := by
    simp only [mem_ball, dist_eq_norm, sub_zero]
  unfold smallBallBump
  by_cases hx : x ∈ ball z (1 / 4)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (he.mp h)), indicator_of_notMem hx]
theorem measurable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Measurable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  exact measurable_const.indicator measurableSet_ball
theorem integrable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Integrable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  have H : IntegrableOn (fun _ : Space n ↦ (1 : ℂ)) (ball z (1 / 4)) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_ball).mpr H
theorem measurable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Measurable (separatedBumpSum E a) := by
  apply Finset.measurable_sum
  intro z hz
  exact (measurable_smallBallBump_translate z).const_mul (a z)
theorem integrable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Integrable (separatedBumpSum E a) := by
  apply integrable_finsetSum
  intro z hz
  exact (integrable_smallBallBump_translate z).const_mul (a z)
theorem separatedBumpSum_eq_zero {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (x : Space n) (hx : ∀ z ∈ E, x ∉ ball z (1 / 4)) :
    separatedBumpSum E a x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [smallBallBump_translate, indicator_of_notMem (hx z hz), mul_zero]
theorem separatedBumpSum_norm_le_one {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (x : Space n) :
    ‖separatedBumpSum E a x‖ ≤ 1 := by
  by_cases hx : ∃ z ∈ E, x ∈ ball z (1 / 4)
  · obtain ⟨z, hz, hxz⟩ := hx
    have he : separatedBumpSum E a x = a z := by
      unfold separatedBumpSum
      rw [Finset.sum_eq_single z]
      · rw [smallBallBump_translate, indicator_of_mem hxz, mul_one]
      · intro w hw hwz
        have hxw : x ∉ ball w (1 / 4) := by
          intro hxw
          have H := dist_triangle w x z
          have hwx : dist w x < 1 / 4 := by simpa only [mem_ball, dist_comm] using hxw
          have hxz' : dist x z < 1 / 4 := hxz
          have HS := hsep w hw z hz hwz
          linarith
        rw [smallBallBump_translate, indicator_of_notMem hxw, mul_zero]
      · exact fun h ↦ (h hz).elim
    rw [he]
    exact ha z hz
  · have hz : ∀ z ∈ E, x ∉ ball z (1 / 4) := by simpa only [not_exists, not_and] using hx
    rw [separatedBumpSum_eq_zero E a x hz, norm_zero]
    norm_num
theorem angularFourier_separatedBumpSum {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a) ξ =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (smallBallBump : Space n → ℂ) ξ * finitePhaseSum E a ξ := by
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)) ξ = _
  rw [angularFourier_sum E _
    (fun z _ ↦ (integrable_smallBallBump_translate z).const_mul (a z))]
  simp_rw [angularFourier_const_mul, angularFourier_translate]
  rw [finitePhaseSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring
theorem continuous_finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (finitePhaseSum E a) := by
  unfold finitePhaseSum
  fun_prop
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BumpBounds ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem volume_finite_ball_union_le {n : ℕ} (E : Finset (Space n)) (r : ℝ) :
    volume (⋃ z ∈ E, ball z r) ≤ (E.card : ℝ≥0∞) * volume (ball (0 : Space n) r) := by
  have he (z : Space n) : volume (ball z r) = volume (ball (0 : Space n) r) := by
    have h := measure_preimage_add (volume : Measure (Space n)) z (ball z r)
    have hs : (fun x ↦ z + x) ⁻¹' ball z r = ball 0 r := by
      ext x
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [hs] at h
    exact h.symm
  calc
    _ ≤ ∑ z ∈ E, volume (ball z r) := measure_biUnion_finset_le E _
    _ = _ := by simp only [he, Finset.sum_const, nsmul_eq_mul]
theorem eLpNorm_separatedBumpSum_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) :
    eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume ≤
      ((E.card : ℝ≥0∞) * volume (ball (0 : Space n) (1 / 4))) ^ (1 / p) := by
  have H := eLpNorm_le_bound_mul_measure volume
    (measurable_separatedBumpSum E a).aestronglyMeasurable
    (E.measurableSet_biUnion (fun _ _ ↦ measurableSet_ball)) (by norm_num : (0 : ℝ) ≤ 1)
    (separatedBumpSum_norm_le_one E a hsep ha)
    (E := ⋃ z ∈ E, ball z (1 / 4))
    (by
      intro x hx
      apply separatedBumpSum_eq_zero
      simpa only [mem_iUnion, not_exists, not_and] using hx) hp
  simp only [ENNReal.ofReal_one, one_mul] at H
  exact H.trans (ENNReal.rpow_le_rpow (volume_finite_ball_union_le E _) (by positivity))
theorem eLpNorm_finitePhaseSum_le_bumps {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (p : ℝ≥0∞) :
    ENNReal.ofReal (volume.real (ball (0 : Space n) (1 / 4)) / 2) *
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let c := volume.real (ball (0 : Space n) (1 / 4)) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have H : eLpNorm ((c : ℂ) • finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_ae
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ξ hξ
    have Hlow := small_ball_fourier_lower (n := n) (r := 1 / 4) le_rfl (le_of_eq hξ)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      angularFourier_separatedBumpSum, norm_mul]
    exact mul_le_mul_of_nonneg_right Hlow (norm_nonneg _)
  simpa only [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc] using H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Coloring ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_relation_coloring {X : Type*} (R : X → X → Prop) [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) (hirr : ∀ x, ¬ R x x) (k : ℕ) (hk : 0 < k)
    (S : Finset X)
    (hdeg : ∀ x ∈ S, (S.filter (R x)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
  | @insert x S hx ih =>
      have hdegS : ∀ y ∈ S, (S.filter (R y)).card < k := by
        intro y hy
        exact (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_insert x S))).trans_lt (hdeg y (Finset.mem_insert_of_mem hy))
      obtain ⟨c, hc⟩ := ih hdegS
      let used : Finset (Fin k) := (S.filter (R x)).image c
      have hu : used.card < k := (Finset.card_image_le).trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x S))).trans_lt
          (hdeg x (Finset.mem_insert_self x S)))
      have hex : ∃ a : Fin k, a ∉ used := by
        by_contra! h
        have he : used = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        simp [he] at hu
      obtain ⟨a, ha⟩ := hex
      refine ⟨Function.update c x a, ?_⟩
      intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        have hzx : z ≠ x := by intro he; subst z; exact hirr x hyz
        have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
        have hcz : c z ∈ used := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hyz⟩, rfl⟩
        simpa [Function.update_apply, hzx] using (ne_of_mem_of_not_mem hcz ha).symm
      · by_cases hzx : z = x
        · subst z
          have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hcy : c y ∈ used := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hsymm hyz⟩, rfl⟩
          simpa [Function.update_apply, hyx] using (ne_of_mem_of_not_mem hcy ha)
        · have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
          simpa [Function.update_apply, hyx, hzx] using hc y hyS z hzS hyz
theorem finite_metric_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) (r : ℝ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ dist x y < r)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → r ≤ dist x y := by
  classical
  obtain ⟨c, hc⟩ := finite_relation_coloring
    (fun x y ↦ y ≠ x ∧ dist x y < r)
    (by intro x y h; exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩)
    (by intro x h; exact h.1 rfl) k hk S hdeg
  refine ⟨c, ?_⟩
  intro x hx y hy hxy he
  by_contra h
  exact hc x hx y hy ⟨hxy.symm, lt_of_not_ge h⟩ he
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FiniteNet ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_separated_cover {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r := by
  classical
  let separated (T : Finset X) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y
  let candidates := S.powerset.filter separated
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hsep : separated T := (Finset.mem_filter.mp hT).2
  refine ⟨T, hsub, hsep, ?_⟩
  intro x hx
  by_contra! hfar
  have hxT : x ∉ T := by
    intro h
    have H := hfar x h
    exact hr.not_ge (by simpa using H)
  have hins : separated (insert x T) := by
    intro y hy z hz hyz
    by_cases hyx : y = x
    · subst y
      exact hfar z ((Finset.mem_insert.mp hz).resolve_left hyz.symm)
    · by_cases hzx : z = x
      · subst z
        simpa [dist_comm] using hfar y (Finset.mem_of_mem_insert_of_ne hy hyx)
      · exact hsep y (Finset.mem_of_mem_insert_of_ne hy hyx)
          z (Finset.mem_of_mem_insert_of_ne hz hzx) hyz
  have hinc : insert x T ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), hins⟩
  have H := hmax (insert x T) hinc
  rw [Finset.card_insert_of_notMem hxT] at H
  omega
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Counting ===
section
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem card_mul_le_of_disjoint_subsets {ι X : Type*} [DecidableEq X]
    (S : Finset ι) (F : Finset X) (B : ι → Finset X) (m : ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ S, B i ⊆ F) (hcard : ∀ i ∈ S, m ≤ (B i).card) :
    S.card * m ≤ F.card := by
  calc
    S.card * m = ∑ i ∈ S, m := by simp
    _ ≤ ∑ i ∈ S, (B i).card := Finset.sum_le_sum hcard
    _ = (S.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ F.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact hsub i hi hx)
theorem separated_local_card_bound {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (x : X) (m : ℕ)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card) :
    (S.filter (fun z ↦ dist x z < R)).card * m ≤
      (E.filter (fun y ↦ dist x y < 2 * R)).card := by
  classical
  apply card_mul_le_of_disjoint_subsets
    (S.filter (fun z ↦ dist x z < R))
    (E.filter (fun y ↦ dist x y < 2 * R))
    (fun z ↦ E.filter (fun y ↦ dist z y < ρ)) m
  · intro z hz w hw hzw
    apply Finset.disjoint_left.mpr
    intro y hyz hyw
    have hzS := (Finset.mem_filter.mp hz).1
    have hwS := (Finset.mem_filter.mp hw).1
    have hzy := (Finset.mem_filter.mp hyz).2
    have hwy := (Finset.mem_filter.mp hyw).2
    have htri := dist_triangle z y w
    rw [dist_comm y w] at htri
    have hdist := hsep z hzS w hwS hzw
    linarith
  · intro z hz y hy
    have hxz := (Finset.mem_filter.mp hz).2
    obtain ⟨hyE, hzy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hyE, ?_⟩
    have htri := dist_triangle x z y
    linarith
  · intro z hz
    exact hlower z (Finset.mem_filter.mp hz).1
theorem separated_density_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card)
    (hupper : ∀ z ∈ S, (E.filter (fun y ↦ dist z y < 2 * R)).card < k * m) :
    ∃ c : X → Fin k, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → c z = c w → R ≤ dist z w := by
  apply finite_metric_coloring S R k hk
  intro z hz
  have H := (separated_local_card_bound S E hρR z m hsep hlower).trans_lt (hupper z hz)
  have Hcard : (S.filter (fun w ↦ dist z w < R)).card < k :=
    (Nat.mul_lt_mul_right hm).mp H
  apply lt_of_le_of_lt (Finset.card_le_card ?_) Hcard
  intro w hw
  obtain ⟨hwS, hneq, hdist⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwS, hdist⟩
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.DensityLayers ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_density_layer {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr0 : 0 < r 0) (x : X) (hx : x ∈ E) :
    ∃ j < N,
      K ^ j ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
      (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ (j + 1) := by
  classical
  let P (k : ℕ) : Prop := 0 < k ∧ k ≤ N ∧
    (E.filter (fun y ↦ dist x y < 2 * r k)).card ≤ K ^ k
  have hex : ∃ k, P k := ⟨N, hN, le_rfl, (Finset.card_filter_le _ _).trans hcard⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkpos : 0 < k := hk.1
  have hkle : k ≤ N := hk.2.1
  have hnext : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · by_cases hkone : k = 1
    · have hcount : 0 < (E.filter (fun y ↦ dist x y < 2 * r 0)).card := by
        apply Finset.card_pos.mpr
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hr0)⟩⟩
      convert Nat.succ_le_of_lt hcount using 1 <;> simp [hkone]
    · have hnot : ¬ P (k - 1) := Nat.find_min hex (by omega)
      have hkminus : 0 < k - 1 := by omega
      have hkminusN : k - 1 ≤ N := by omega
      have hlarge : K ^ (k - 1) < (E.filter (fun y ↦ dist x y < 2 * r (k - 1))).card := by
        by_contra! h
        exact hnot ⟨hkminus, hkminusN, h⟩
      exact hlarge.le
  · simpa only [hnext] using hk.2.2
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Cover ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hstep : ∀ j < N, 2 * r j ≤ r (j + 1)) :
    ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * r j := by
  classical
  let A (j : Fin N) : Finset X := E.filter (fun x ↦
    K ^ (j : ℕ) ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
    (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ ((j : ℕ) + 1))
  have hex (j : Fin N) : ∃ T : Finset X, ∃ c : X → Fin (K + 1),
      T ⊆ E ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → c z = c w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ A j, ∃ y ∈ T, dist x y < 4 * r j := by
    obtain ⟨T, hTA, hsep, hcover⟩ := finite_separated_cover (A j)
      (show 0 < 4 * r j from mul_pos (by norm_num) (hr j))
    have hTE : T ⊆ E := hTA.trans (Finset.filter_subset _ _)
    have hsmall : ∀ z ∈ T, K ^ (j : ℕ) ≤
        (E.filter (fun y ↦ dist z y < 2 * r j)).card := by
      intro z hz
      exact (Finset.mem_filter.mp (hTA hz)).2.1
    have hlarge : ∀ z ∈ T, (E.filter (fun y ↦ dist z y < 2 * r (j + 1))).card <
        (K + 1) * K ^ (j : ℕ) := by
      intro z hz
      have H := (Finset.mem_filter.mp (hTA hz)).2.2
      have hpow : 0 < K ^ (j : ℕ) := pow_pos hK _
      rw [pow_succ] at H
      nlinarith
    obtain ⟨c, hc⟩ := separated_density_coloring T E (hstep j j.isLt)
      (K ^ (j : ℕ)) (K + 1) (pow_pos hK _) (by omega)
      (by intro z hz w hw hzw; simpa only [show 2 * (2 * r j) = 4 * r j by ring] using hsep z hz w hw hzw)
      hsmall hlarge
    exact ⟨T, c, hTE, hc, hcover⟩
  choose T c hTE hc hcover using hex
  refine ⟨T, c, hTE, hc, ?_⟩
  intro x hx
  obtain ⟨j, hj, hlo, hhi⟩ := exists_density_layer E K N hN hcard r (hr 0) x hx
  let j' : Fin N := ⟨j, hj⟩
  have hxA : x ∈ A j' := Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩
  obtain ⟨y, hy, hxy⟩ := hcover j' x hxA
  exact ⟨j', y, hy, hxy⟩
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Scales ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def sparseScale (M D j : ℕ) : ℝ :=
  (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ j)
theorem sparseScale_succ (M D j : ℕ) :
    sparseScale M D (j + 1) = sparseScale M D j ^ (3 * D + 1) := by
  simp only [sparseScale, pow_succ, pow_mul]
theorem sparseScale_base_le (M D j : ℕ) :
    4 * ((M : ℝ) + 1) ≤ sparseScale M D j := by
  apply le_self_pow₀
  · have h := Nat.cast_nonneg (α := ℝ) M
    linarith
  · exact (pow_pos (by omega : 0 < 3 * D + 1) j).ne'
theorem sparseScale_ge_four (M D j : ℕ) : 4 ≤ sparseScale M D j :=
  (by have h := Nat.cast_nonneg (α := ℝ) M; linarith : 4 ≤ 4 * ((M : ℝ) + 1)).trans
    (sparseScale_base_le M D j)
theorem sparseScale_step (M D j : ℕ) (hD : 0 < D) :
    2 * sparseScale M D j ≤ sparseScale M D (j + 1) := by
  rw [sparseScale_succ]
  have hfour := sparseScale_ge_four M D j
  have hsq : 2 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  exact hsq.trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem sparseScale_separation (M D j : ℕ) :
    (4 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hfour := sparseScale_ge_four M D j
  have hM : (M : ℝ) ≤ sparseScale M D j := by
    have hb := sparseScale_base_le M D j
    have h0 := Nat.cast_nonneg (α := ℝ) M
    linarith
  have hsq : 4 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = sparseScale M D (j + 1) := (sparseScale_succ M D j).symm
theorem sparseScale_mono (M D : ℕ) : Monotone (sparseScale M D) := by
  intro i j hij
  apply pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith)
  exact pow_le_pow_right₀ (by omega : 1 ≤ 3 * D + 1) hij
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Branching ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_sparse_branching (M N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    ∃ K : ℕ, 0 < K ∧ M ≤ K ^ N ∧
      ((K + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ (1 / (N : ℝ)) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := (M : ℝ) ^ (1 / (N : ℝ))
  have ha : 1 ≤ a := Real.one_le_rpow hMr (one_div_nonneg.mpr hNr.le)
  have ha0 : 0 ≤ a := by linarith
  let K := Nat.floor a + 1
  have haK : a ≤ (K : ℝ) := by
    exact le_of_lt (by simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a)
  have haN : a ^ N = (M : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0,
      one_div_mul_cancel (ne_of_gt hNr), Real.rpow_one]
  have hpower : (M : ℝ) ≤ (K : ℝ) ^ N := by
    rw [← haN]
    exact pow_le_pow_left₀ ha0 haK N
  have hMK : M ≤ K ^ N := by exact_mod_cast hpower
  refine ⟨K, by omega, hMK, ?_⟩
  have hfloor := Nat.floor_le ha0
  simp only [K, Nat.cast_add, Nat.cast_one]
  change (Nat.floor a : ℝ) + 1 + 1 ≤ 3 * a
  linarith
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.QuantitativeCover ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_sparse_cover_quantitative {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (4 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * sparseScale M D j) ∧
      ∀ j : Fin N, 4 * sparseScale M D j ≤
        4 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, hcover, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation M D j).trans (hsep j z hz w hw hzw hc)
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BallCover ===
section
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparseScale_separation_five (M D j : ℕ) (hM : 1 ≤ M) :
    (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hbase := sparseScale_base_le M D j
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlarge : 8 ≤ sparseScale M D j := by linarith
  have hsmall : (M : ℝ) ≤ sparseScale M D j := by linarith
  have hsq : 5 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := (sparseScale_succ M D j).symm
theorem unit_ball_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x, (∃ e ∈ E, dist x e < 1) →
        ∃ j : Fin N, ∃ y ∈ T j, dist x y < 5 * sparseScale M D j) ∧
      ∀ j : Fin N, 5 * sparseScale M D j ≤
        5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, ?_, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation_five M D j hM).trans (hsep j z hz w hw hzw hc)
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨j, y, hy, hey⟩ := hcover e he
    refine ⟨j, y, hy, ?_⟩
    have hr := sparseScale_ge_four M D j
    have htri := dist_triangle x e y
    linarith
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.CoverPowers ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_cover_growth_bound {M α : ℝ} (hM : 1 ≤ M) (hα : 0 ≤ α)
    (N k : ℕ) :
    (3 * N * M ^ (1 / (N : ℝ))) * (5 * (4 * (M + 1)) ^ k) ^ α ≤
      (3 * N * (5 * (8 : ℝ) ^ k) ^ α) * M ^ (1 / (N : ℝ) + k * α) := by
  have hM0 : 0 < M := by linarith
  have hbase : 4 * (M + 1) ≤ 8 * M := by linarith
  calc
    _ ≤ (3 * N * M ^ (1 / (N : ℝ))) * (5 * (8 * M) ^ k) ^ α := by
      gcongr
    _ = (3 * N * M ^ (1 / (N : ℝ))) *
        ((5 * (8 : ℝ) ^ k) ^ α * M ^ ((k : ℝ) * α)) := by
      rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (pow_nonneg hM0.le k),
        ← Real.rpow_natCast_mul hM0.le]
    _ = _ := by
      rw [Real.rpow_add hM0]
      ring
theorem exists_sparse_cover_loss {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
      1 / (N : ℝ) + (((3 * D + 1) ^ N : ℕ) : ℝ) * α < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hN
  have hNnat : 0 < N := by exact_mod_cast hN0
  have hhalf : 1 / (N : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hN0).mpr
    have H := (div_lt_iff₀ hε).mp hN
    nlinarith
  let k : ℝ := (((3 * D + 1) ^ N : ℕ) : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast pow_pos (by omega : 0 < 3 * D + 1) N
  refine ⟨N, hNnat, ε / (4 * k), div_pos hε (by positivity), ?_⟩
  change 1 / (N : ℝ) + k * (ε / (4 * k)) < ε
  have he : k * (ε / (4 * k)) = ε / 4 := by field_simp
  rw [he]
  linarith
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FiniteCover ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem fourier_bound_of_finite_cover {n : ℕ} {ι : Type*}
    (I : Finset ι) (U : ι → Set (Space n)) (hUm : ∀ i, MeasurableSet (U i))
    (B : ι → ℝ≥0∞) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (hlocal : ∀ i ∈ I, ∀ g : Space n → ℂ, Measurable g → Integrable g →
      (∀ x, x ∉ U i → g x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B i * eLpNorm g p volume)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i ∈ I, x ∉ U i) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ i ∈ I, B i) * eLpNorm f p volume := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have he : f = (fun _ ↦ 0) := funext fun x ↦ hfs x (by simp)
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun _ : Space n ↦ (0 : ℂ)) = (fun _ ↦ 0) := by
      funext ξ
      simp [OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
    rw [he, hF]
    simp
  | @insert i I hi ih =>
    let g := (U i).indicator f
    let h := (U i)ᶜ.indicator f
    have hgm : Measurable g := hf.indicator (hUm i)
    have hhm : Measurable h := hf.indicator (hUm i).compl
    have hgi : Integrable g := hfi.indicator (hUm i)
    have hhi : Integrable h := hfi.indicator (hUm i).compl
    have hgsub : eLpNorm g p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [g, hx]
    have hhsub : eLpNorm h p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ U i <;> simp [h, hx]
    have hgs : ∀ x, x ∉ U i → g x = 0 := by
      intro x hx
      simp [g, hx]
    have hhs : ∀ x, (∀ j ∈ I, x ∉ U j) → h x = 0 := by
      intro x hx
      by_cases hxi : x ∈ U i
      · simp [h, hxi]
      · have hz : f x = 0 := hfs x (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hxi
          · exact hx j hj)
        simp [h, hz]
    have Hg := hlocal i (Finset.mem_insert_self _ _) g hgm hgi hgs
    have Hh := ih (fun j hj ↦ hlocal j (Finset.mem_insert_of_mem hj)) hhm hhi hhs
    have hsum : f = (fun x ↦ g x + h x) := by
      funext x
      by_cases hx : x ∈ U i <;> simp [g, h, hx]
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = (fun ξ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier h ξ) := by
      funext ξ
      rw [hsum]
      exact angularFourier_add hgi hhi ξ
    rw [hF, Finset.sum_insert hi]
    calc
      _ ≤ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) + eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier h) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := eLpNorm_add_le (continuous_angularFourier hgi).aestronglyMeasurable (continuous_angularFourier hhi).aestronglyMeasurable hq
      _ ≤ B i * eLpNorm g p volume + (∑ j ∈ I, B j) * eLpNorm h p volume := add_le_add Hg Hh
      _ ≤ B i * eLpNorm f p volume + (∑ j ∈ I, B j) * eLpNorm f p volume := by gcongr
      _ = _ := (add_mul _ _ _).symm
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Assembly ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def SparseFourierBound (n : ℕ) (p : ℝ≥0∞) (α : ℝ) (D : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ T : Finset (Space n),
    (∀ z ∈ T, ∀ w ∈ T, z ≠ w → R ^ D * (T.card : ℝ) ^ D ≤ dist z w) →
    ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ z ∈ T, x ∉ ball z R) → f x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal (R ^ α) * eLpNorm f p volume
theorem sparseFourierBound_unit_ball_cover {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 ≤ α) {D : ℕ} (hD : 0 < D) {C : ℝ≥0∞}
    (hSparse : SparseFourierBound n p α D C)
    (E : Finset (Space n)) (M N : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M) (hN : 0 < N)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)) ^ α)) *
          eLpNorm f p volume := by
  classical
  obtain ⟨K, T, c, hcount, hTE, hsep, hcover, hR⟩ :=
    unit_ball_sparse_cover E M N D hM hcard hN hD
  let S (i : Fin N × Fin (K + 1)) := (T i.1).filter (fun z ↦ c i.1 z = i.2)
  let R (j : Fin N) := 5 * sparseScale M D j
  let Rmax : ℝ := 5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N)
  let U (i : Fin N × Fin (K + 1)) := ⋃ z ∈ S i, ball z (R i.1)
  have hUm : ∀ i, MeasurableSet (U i) := by
    intro i
    exact (isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
  have hRi (j : Fin N) : 1 ≤ R j := by
    have H := sparseScale_ge_four M D j
    dsimp [R]
    linarith
  have hSi (i : Fin N × Fin (K + 1)) : (S i).card ≤ M :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (hTE i.1)).trans hcard)
  have hSsep (i : Fin N × Fin (K + 1)) : ∀ z ∈ S i, ∀ w ∈ S i,
      z ≠ w → (R i.1) ^ D * ((S i).card : ℝ) ^ D ≤ dist z w := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp hz
    have hw' := Finset.mem_filter.mp hw
    have H := hsep i.1 z hz'.1 w hw'.1 hzw (hz'.2.trans hw'.2.symm)
    apply le_trans _ H
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans zero_le_one (hRi i.1)) D)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSi i) D
  have H := fourier_bound_of_finite_cover Finset.univ U hUm
    (fun i ↦ C * ENNReal.ofReal ((R i.1) ^ α)) hp (fun i _ g hgm hgi hgs ↦ by
      apply hSparse (R i.1) (hRi i.1) (S i) (hSsep i) g hgm hgi
      intro x hx
      apply hgs x
      simp only [U, mem_iUnion, not_exists]
      exact hx) hf hfi (fun x hx ↦ by
        apply hfs x
        intro e he hxe
        obtain ⟨j, y, hy, hxy⟩ := hcover x ⟨e, he, hxe⟩
        apply hx (j, c j y) (Finset.mem_univ _)
        change x ∈ ⋃ z ∈ S (j, c j y), ball z (R j)
        exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hy, rfl⟩, hxy⟩⟩)
  have hsum : (∑ i : Fin N × Fin (K + 1), C * ENNReal.ofReal ((R i.1) ^ α)) ≤
      ((N * (K + 1) : ℕ) : ℝ≥0∞) * (C * ENNReal.ofReal (Rmax ^ α)) := by
    calc
      _ ≤ ∑ _i : Fin N × Fin (K + 1), C * ENNReal.ofReal (Rmax ^ α) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul le_rfl _ zero_le zero_le
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow (le_trans zero_le_one (hRi i.1)) (hR i.1) hα
      _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]
  have hcountE : ((N * (K + 1) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcount
  exact H.trans (mul_le_mul (hsum.trans (mul_le_mul hcountE le_rfl zero_le zero_le)) le_rfl zero_le zero_le)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.UnitBallLoss ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem unit_ball_small_loss_of_sparse {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ SparseFourierBound n p α D C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f p volume := by
  obtain ⟨N, hN, α, hα, hgap⟩ := exists_sparse_cover_loss hε D
  obtain ⟨C, hCt, hC⟩ := hSparse α hα
  let k : ℕ := (3 * D + 1) ^ N
  let A : ℝ := 3 * N * (5 * (8 : ℝ) ^ k) ^ α
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top, ?_⟩
  intro E M hM hcard f hf hfi hfs
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by linarith
  have HG := sparse_cover_growth_bound hMR hα.le N k
  have HP : (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hMR hgap.le
  calc
    _ ≤ ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (C * ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume :=
      sparseFourierBound_unit_ball_cover hp hα.le hD hC E M N hM hcard hN hf hfi hfs
    _ = (C * ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
        (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α)) * eLpNorm f p volume := by
      have he : ENNReal.ofReal ((3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
          (5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) =
          ENNReal.ofReal (3 * N * (M : ℝ) ^ (1 / (N : ℝ))) *
            ENNReal.ofReal ((5 * (4 * ((M : ℝ) + 1)) ^ k) ^ α) :=
        ENNReal.ofReal_mul (by positivity)
      rw [he]
      ring
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ (1 / (N : ℝ) + (k : ℝ) * α))) *
        eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal HG
    _ ≤ (C * ENNReal.ofReal (A * (M : ℝ) ^ ε)) * eLpNorm f p volume := by
      apply mul_le_mul _ le_rfl zero_le zero_le
      apply mul_le_mul le_rfl _ zero_le zero_le
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HP hA)
    _ = _ := by
      rw [ENNReal.ofReal_mul hA]
      ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BoundedPhases ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem bounded_phases_of_unit_ball_loss {n : ℕ} {p ε : ℝ} (hp : 0 < p)
    (_ : 0 < ε) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hbound : ∀ E : Finset (Space n), ∀ M : ℕ, 1 ≤ M → E.card ≤ M →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
        (∀ x, (∀ e ∈ E, x ∉ ball e 1) → f x = 0) →
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
            A * ENNReal.ofReal ((M : ℝ) ^ ε) * eLpNorm f (ENNReal.ofReal p) volume) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) →
      ∀ a : Space n → ℂ, (∀ z ∈ E, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          B * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
  let V := volume (ball (0 : Space n) (1 / 4))
  let c := ENNReal.ofReal (V.toReal / 2)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVp : 0 < V := measure_ball_pos volume _ (by norm_num)
  have hcp : 0 < c := ENNReal.ofReal_pos.mpr (by
    exact div_pos (ENNReal.toReal_pos hVp.ne' hVt) (by norm_num))
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c⁻¹ * A * V ^ (1 / p), ?_, ?_⟩
  · apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hcp.ne') hAt)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  intro E hsep a ha
  by_cases he : E.Nonempty
  · have hM : 1 ≤ E.card := he.card_pos
    have HM : 0 < (E.card : ℝ) := by exact_mod_cast he.card_pos
    have H := hbound E E.card hM le_rfl (separatedBumpSum E a)
      (measurable_separatedBumpSum E a) (integrable_separatedBumpSum E a) (by
        intro x hx
        apply separatedBumpSum_eq_zero
        intro z hz hxz
        exact hx z hz (ball_subset_ball (by norm_num) hxz))
    have HL := eLpNorm_finitePhaseSum_le_bumps E a (ENNReal.ofReal p)
    have HN := eLpNorm_separatedBumpSum_le hp E a hsep ha
    have HP : ENNReal.ofReal ((E.card : ℝ) ^ ε) *
        ((E.card : ℝ≥0∞) * V) ^ (1 / p) =
        V ^ (1 / p) * ENNReal.ofReal ((E.card : ℝ) ^ (ε + 1 / p)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hcN : (E.card : ℝ≥0∞) = ENNReal.ofReal (E.card : ℝ) := by simp
      rw [hcN, ENNReal.ofReal_rpow_of_pos HM,
        Real.rpow_add HM, ENNReal.ofReal_mul (by positivity)]
      ring
    calc
      _ = c⁻¹ * (c * eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcp.ne' hct, one_mul]
      _ ≤ c⁻¹ * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
        gcongr
        exact HL
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume) := by gcongr
      _ ≤ c⁻¹ * (A * ENNReal.ofReal ((E.card : ℝ) ^ ε) *
          ((E.card : ℝ≥0∞) * V) ^ (1 / p)) := by gcongr
      _ = _ := by rw [mul_assoc A, HP]; ring
  · have he0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    subst E
    have hP : finitePhaseSum (∅ : Finset (Space n)) a = 0 := by
      funext x
      simp [finitePhaseSum]
    rw [hP, eLpNorm_zero]
    exact zero_le
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Lattice ===
section
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem integerVector_dist_ge_one {n : ℕ} {k l : Fin n → ℤ} (hkl : k ≠ l) :
    1 ≤ dist (OAI.Analysis.Fourier.WavePackets.integerVector k) (OAI.Analysis.Fourier.WavePackets.integerVector l) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  have hdiff : (1 : ℝ) ≤ |(k i : ℝ) - (l i : ℝ)| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have H : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast (show k i + 1 ≤ l i by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast (show l i + 1 ≤ k i by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have H := PiLp.norm_apply_le (OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l) i
  change |(k i : ℝ) - (l i : ℝ)| ≤ ‖OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l‖ at H
  exact hdiff.trans (by simpa only [dist_eq_norm] using H)
theorem integerVector_image_separated {n : ℕ} (E : Finset (Fin n → ℤ)) :
    ∀ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector, ∀ w ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      z ≠ w → 1 ≤ dist z w := by
  classical
  intro z hz w hw hzw
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
  exact integerVector_dist_ge_one (fun h ↦ hzw (congrArg OAI.Analysis.Fourier.WavePackets.integerVector h))
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LatticeBound ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def latticePhaseSum {n : ℕ} (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ k ∈ E, a k * Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))
theorem finitePhaseSum_integerVector {n : ℕ} (E : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    finitePhaseSum (E.image OAI.Analysis.Fourier.WavePackets.integerVector)
      (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0)) = latticePhaseSum E a := by
  classical
  funext ξ
  unfold finitePhaseSum latticePhaseSum
  rw [Finset.sum_image]
  · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
  · intro i hi j hj hij
    exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
theorem latticePhaseSum_bound_of_separated {n : ℕ} {p : ℝ≥0∞} {q : ℝ} {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) → ∀ a : Space n → ℂ,
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  classical
  have H := hbound (E.image OAI.Analysis.Fourier.WavePackets.integerVector) (integerVector_image_separated E)
    (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0))
  rw [finitePhaseSum_integerVector] at H
  have he : (∑ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      ‖Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0) z‖ ^ q) =
      ∑ k ∈ E, ‖a k‖ ^ q := by
    rw [Finset.sum_image]
    · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
    · intro i hi j hj hij
      exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
  rwa [he] at H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BandPowers ===
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem pow_mul_rpow_band {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ k) ^ t = (b ^ (1 + t)) ^ k := by
  calc
    _ = (b ^ k) ^ (1 + t) := by rw [Real.rpow_add (pow_pos hb k), Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_natCast_mul hb.le,
        show (k : ℝ) * (1 + t) = (1 + t) * k by ring,
        Real.rpow_mul_natCast hb.le]
theorem high_band_weight {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ (k + 1) * (b ^ k) ^ t = b * (b ^ (1 + t)) ^ k := by
  rw [pow_succ]
  calc
    _ = b * (b ^ k * (b ^ k) ^ t) := by ring
    _ = _ := by rw [pow_mul_rpow_band hb]
theorem low_band_weight {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ (k + 1)) ^ t = b ^ t * (b ^ (1 + t)) ^ k := by
  rw [pow_succ, Real.mul_rpow (pow_nonneg hb.le k) hb.le]
  calc
    _ = b ^ t * (b ^ k * (b ^ k) ^ t) := by ring
    _ = _ := by rw [pow_mul_rpow_band hb]
theorem sum_mul_ofReal_geometric_le (A : ℝ≥0∞) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, A * ENNReal.ofReal (r ^ k)) ≤
      A * ENNReal.ofReal ((1 - r)⁻¹) := by
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg hr0 k)]
  apply mul_le_mul le_rfl _ zero_le zero_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [zero_add] using OAI.Analysis.Fourier.BochnerRiesz.sum_geometric_shift_le hr0 hr1 0 N
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.DyadicAmplitude ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem dyadic_high_monotone : Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) hij
theorem dyadic_low_antitone : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
theorem amplitudeBand_dyadic_decomposition {X : Type*} (f : X → ℂ) (N : ℕ) (x : X) :
    amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x =
      (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
      ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x := by
  rw [sum_amplitudeBand_high f _ dyadic_high_monotone,
    sum_amplitudeBand_low f _ dyadic_low_antitone,
    amplitudeBand_eq_high_sub_high f (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) N)]
  simp only [pow_zero]
  ring
theorem angularFourier_amplitudeBand_dyadic {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) (N : ℕ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ =
      (∑ k ∈ Finset.range N, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ξ) +
      ∑ k ∈ Finset.range N, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  have he : amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) =
      fun x ↦ (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
        ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x :=
    funext (amplitudeBand_dyadic_decomposition f N)
  rw [he, angularFourier_add]
  · rw [angularFourier_sum, angularFourier_sum]
    · intro k hk
      exact integrable_amplitudeBand hf hfi _ _
    · intro k hk
      exact integrable_amplitudeBand hf hfi _ _
  · exact integrable_finsetSum _ (fun k hk ↦ integrable_amplitudeBand hf hfi _ _)
  · exact integrable_finsetSum _ (fun k hk ↦ integrable_amplitudeBand hf hfi _ _)
theorem eLpNorm_amplitudeBand_dyadic_le {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {q : ℝ≥0∞} (hq : 1 ≤ q) (N : ℕ) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ k ∈ Finset.range N, eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) +
      ∑ k ∈ Finset.range N, eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have he := funext (angularFourier_amplitudeBand_dyadic hf hfi N)
  rw [he]
  apply (eLpNorm_add_le
    (continuous_finset_sum _ fun k _ => continuous_angularFourier (integrable_amplitudeBand hf hfi _ _)).aestronglyMeasurable
    (continuous_finset_sum _ fun k _ => continuous_angularFourier (integrable_amplitudeBand hf hfi _ _)).aestronglyMeasurable hq).trans
  have hs (T : ℕ → Space n → ℂ) (hT : ∀ k ∈ Finset.range N, AEStronglyMeasurable (T k) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
      eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, T k x) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ∑ k ∈ Finset.range N, eLpNorm (T k) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have heT : (∑ k ∈ Finset.range N, T k) = (fun x ↦ ∑ k ∈ Finset.range N, T k x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [← heT]
    exact eLpNorm_sum_le hT hq
  exact add_le_add
    (hs _ fun k _ => (continuous_angularFourier (integrable_amplitudeBand hf hfi _ _)).aestronglyMeasurable)
    (hs _ fun k _ => (continuous_angularFourier (integrable_amplitudeBand hf hfi _ _)).aestronglyMeasurable)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FiniteMoments ===
section
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_card_norm_gt_le {X : Type*} (E : Finset X) (a : X → ℂ)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    ((E.filter (fun z ↦ l < ‖a z‖)).card : ℝ) ≤ l ^ (-q) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  have H : (S.card : ℝ) * l ^ q ≤ 1 := by
    calc
      _ = ∑ z ∈ S, l ^ q := by simp
      _ ≤ ∑ z ∈ S, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum
        intro z hz
        exact Real.rpow_le_rpow hl.le (Finset.mem_filter.mp hz).2.le hq.le
      _ ≤ ∑ z ∈ E, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z hz hzs
        positivity
      _ ≤ 1 := hsum
  have HH := (le_div_iff₀ (Real.rpow_pos_of_pos hl q)).mpr H
  simpa only [one_div, Real.rpow_neg hl.le] using HH
theorem finite_norm_le_one_of_sum_rpow_le_one {X : Type*} (E : Finset X) (a : X → ℂ)
    {q : ℝ} (hq : 0 < q) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {z : X} (hz : z ∈ E) : ‖a z‖ ≤ 1 := by
  have H : ‖a z‖ ^ q ≤ 1 :=
    (Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz).trans hsum
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hq).mp
    (by simpa only [Real.one_rpow] using H)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.PhaseBands ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finitePhaseSum_const_mul {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (c : ℂ) :
    finitePhaseSum E (fun z ↦ c * a z) = c • finitePhaseSum E a := by
  funext ξ
  simp only [finitePhaseSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem finitePhaseSum_band_filter {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (l u : ℝ) :
    finitePhaseSum E (amplitudeBand a l u) =
      finitePhaseSum (E.filter (fun z ↦ l < ‖a z‖)) (amplitudeBand a l u) := by
  classical
  funext ξ
  unfold finitePhaseSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hzs
  have hz' : ‖a z‖ ≤ l := by
    exact le_of_not_gt (fun h ↦ hzs (Finset.mem_filter.mpr ⟨hz, h⟩))
  rw [amplitudeBand_eq_zero_of_le a l u hz', zero_mul]
theorem finitePhaseSum_band_bound {n : ℕ} (E : Finset (Space n))
    {p : ℝ≥0∞} {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) → eLpNorm (finitePhaseSum S a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    eLpNorm (finitePhaseSum E (amplitudeBand a l u)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal (u * l ^ (-q * s)) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  let b : Space n → ℂ := fun z ↦ (u : ℂ)⁻¹ * amplitudeBand a l u z
  have hb : ∀ z ∈ S, ‖b z‖ ≤ 1 := by
    intro z hz
    change ‖(u : ℂ)⁻¹ * amplitudeBand a l u z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc
      _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (norm_amplitudeBand_le_upper a l hu.le z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hu.ne'
  have H := hres S (Finset.filter_subset _ _) b hb
  have hc := finite_card_norm_gt_le E a hq hl hsum
  have hpow : (S.card : ℝ) ^ s ≤ l ^ (-q * s) := by
    calc
      _ ≤ (l ^ (-q)) ^ s := Real.rpow_le_rpow (by positivity) hc hs
      _ = _ := (Real.rpow_mul hl.le _ _).symm
  have he : amplitudeBand a l u = (fun z ↦ (u : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [← mul_assoc, mul_inv_cancel₀ (show (u : ℂ) ≠ 0 by exact_mod_cast hu.ne'), one_mul]
  rw [finitePhaseSum_band_filter, he, finitePhaseSum_const_mul, eLpNorm_const_smul]
  have hnorm : ‖(u : ℂ)‖ₑ = ENNReal.ofReal u := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  rw [hnorm]
  calc
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal ((S.card : ℝ) ^ s)) := by gcongr
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal (l ^ (-q * s))) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hu.le]; ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.PhaseInterpolation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finitePhaseSum_congr_on {n : ℕ} (E : Finset (Space n))
    {a b : Space n → ℂ} (hab : ∀ z ∈ E, a z = b z) :
    finitePhaseSum E a = finitePhaseSum E b := by
  funext ξ
  exact Finset.sum_congr rfl (fun z hz ↦ by rw [hab z hz])
theorem finitePhaseSum_sum {n : ℕ} {ι : Type*} (E : Finset (Space n))
    (I : Finset ι) (a : ι → Space n → ℂ) :
    finitePhaseSum E (fun z ↦ ∑ i ∈ I, a i z) =
      fun ξ ↦ ∑ i ∈ I, finitePhaseSum E (a i) ξ := by
  funext ξ
  simp only [finitePhaseSum, Finset.sum_mul]
  exact Finset.sum_comm
theorem finitePhaseSum_low_decomposition {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (N : ℕ) :
    finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) =
      fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  rw [← finitePhaseSum_sum]
  apply finitePhaseSum_congr_on
  intro z hz
  rw [amplitudeBand_dyadic_decomposition]
  have H : (∑ k ∈ Finset.range N, amplitudeBand a ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) z) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact amplitudeBand_eq_zero_of_le a _ _ ((ha z hz).trans (one_le_pow₀ (by norm_num)))
  rw [H, zero_add]
theorem finitePhaseSum_normalized_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have ha : ∀ z ∈ E, ‖a z‖ ≤ 1 :=
    fun z hz ↦ finite_norm_le_one_of_sum_rpow_le_one E a hq hsum hz
  let ρ : ℝ := (1 / 2 : ℝ) ^ (1 + -q * s)
  have hρ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have Hk (k : ℕ) :
      eLpNorm (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) * ENNReal.ofReal (ρ ^ k) := by
    have H := finitePhaseSum_band_bound E hq hs hres a hsum
      (l := (1 / 2 : ℝ) ^ (k + 1)) (u := (1 / 2 : ℝ) ^ k) (by positivity) (by positivity)
    have he : (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1)) ^ (-q * s) =
        (1 / 2 : ℝ) ^ (-q * s) * ρ ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      rw [show (1 / 2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) ^ (-q * s) *
          (1 / 2 : ℝ) ^ (-q * s)) =
        (1 / 2 : ℝ) ^ (-q * s) * ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ (-q * s)) by ring]
      rw [pow_mul_rpow_band (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [he, ENNReal.ofReal_mul (by positivity)] at H
    simpa only [mul_assoc] using H
  have hlim : ∀ ξ, Tendsto (fun N : ℕ ↦
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (finitePhaseSum E a ξ)) := by
    intro ξ
    exact tendsto_finsetSum E (fun z hz ↦ (tendsto_amplitudeBand a z).mul tendsto_const_nhds)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (continuous_finitePhaseSum E _).aestronglyMeasurable)
    (continuous_finitePhaseSum E a).aestronglyMeasurable hlim hp0
  intro N
  rw [finitePhaseSum_low_decomposition E a ha N]
  have hsumNorm : eLpNorm (fun ξ ↦ ∑ k ∈ Finset.range N,
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ k ∈ Finset.range N, eLpNorm
        (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have he : (fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ) =
        ∑ k ∈ Finset.range N,
          finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) := by
      funext ξ
      simp only [Finset.sum_apply]
    rw [he]
    exact eLpNorm_sum_le (fun k _ => (continuous_finitePhaseSum _ _).aestronglyMeasurable) hpE
  exact hsumNorm.trans ((Finset.sum_le_sum (fun k _ ↦ Hk k)).trans
    (sum_mul_ofReal_geometric_le _ (by dsimp [ρ]; positivity) hρ N))
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.PhaseStrong ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def phaseInterpolationConstant (q s : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹)
theorem phaseInterpolationConstant_ne_top {q s : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    phaseInterpolationConstant q s C ≠ ⊤ := by
  unfold phaseInterpolationConstant
  finiteness
theorem finitePhaseSum_strong_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s)) (a : Space n → ℂ) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      phaseInterpolationConstant q s C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)) := by
  let S : ℝ := ∑ z ∈ E, ‖a z‖ ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS : S = 0
  · have ha : ∀ z ∈ E, a z = 0 := by
      intro z hz
      have H : ‖a z‖ ^ q ≤ 0 := by
        calc
          _ ≤ S := Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz
          _ = 0 := hS
      have Hzero : ‖a z‖ ^ q = 0 := le_antisymm H (Real.rpow_nonneg (norm_nonneg _) _)
      have hn : ‖a z‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp Hzero
      exact norm_eq_zero.mp hn
    have hP : finitePhaseSum E a = 0 := by
      funext ξ
      apply Finset.sum_eq_zero
      intro z hz
      rw [ha z hz, zero_mul]
    rw [hP, eLpNorm_zero]
    exact zero_le
  have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  let N := S ^ (1 / q)
  have hNp : 0 < N := Real.rpow_pos_of_pos hSp _
  have hNq : N ^ q = S := by
    dsimp [N]
    rw [← Real.rpow_mul hSp.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  let b : Space n → ℂ := fun z ↦ ((N⁻¹ : ℝ) : ℂ) * a z
  have hsum : (∑ z ∈ E, ‖b z‖ ^ q) ≤ 1 := by
    have he (z : Space n) : ‖b z‖ ^ q = (N ^ q)⁻¹ * ‖a z‖ ^ q := by
      dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp),
        Real.mul_rpow (inv_nonneg.mpr hNp.le) (norm_nonneg _), Real.inv_rpow hNp.le]
    simp_rw [he]
    rw [← Finset.mul_sum, hNq]
    change S⁻¹ * S ≤ 1
    rw [inv_mul_cancel₀ hS]
  have H := finitePhaseSum_normalized_bound E hp hq hs hqs hres b hsum
  have he : a = (fun z ↦ (N : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hPeq : finitePhaseSum E a = (N : ℂ) • finitePhaseSum E b := by
    conv_lhs => rw [he]
    exact finitePhaseSum_const_mul E b (N : ℂ)
  rw [hPeq, eLpNorm_const_smul]
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp]
  rw [hn]
  calc
    _ ≤ ENNReal.ofReal N * phaseInterpolationConstant q s C := by
      gcongr
      exact H
    _ = _ := mul_comm _ _
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.DiscreteEpsilon ===
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_bound_implies_lattice_bound {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := hq0.trans hqp
  have hgap : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  let ε : ℝ := (1 / q - 1 / p) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : 0 ≤ ε + 1 / p := by positivity
  have hqs : q * (ε + 1 / p) < 1 := by
    have H : ε + 1 / p < 1 / q := by dsimp [ε]; linarith
    have H' := mul_lt_mul_of_pos_left H hq0
    simpa only [mul_one_div_cancel hq0.ne'] using H'
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨A, hAt, hA⟩ := unit_ball_small_loss_of_sparse hpE hD hSparse hε
  obtain ⟨B, hBt, hB⟩ := bounded_phases_of_unit_ball_loss hp0 hε hAt hA
  refine ⟨phaseInterpolationConstant q (ε + 1 / p) B,
    phaseInterpolationConstant_ne_top hBt, ?_⟩
  apply latticePhaseSum_bound_of_separated
  intro E hsep a
  apply finitePhaseSum_strong_bound E hp hq0 hs hqs _ a
  intro S hSE b hb
  exact hB S (fun z hz w hw hzw ↦ hsep z (hSE hz) w (hSE hw) hzw) b hb
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LatticeExponent ===
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lattice_bound_lower_output {n : ℕ} {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p)) *
        ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hp : 0 < p := hq.trans_le hqp
  have hm : AEStronglyMeasurable (latticePhaseSum E a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [← finitePhaseSum_integerVector]
    exact (continuous_finitePhaseSum _ _).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp) hm
  have H' : eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by
    simpa only [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le] using H
  calc
    _ ≤ _ := H'
    _ ≤ (C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q))) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by gcongr; exact hbound E a
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Schur ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem schur_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {k : X × X → ℝ≥0∞} (hk : Measurable k)
    {a : X → ℝ} (ha : Measurable a) (han : ∀ x, 0 ≤ a x)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, k (x, z) ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, k (x, z) ∂μ) ≤ A) :
    (∫⁻ w, ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
  have hsq (x : X) : ENNReal.ofReal (a x) ^ (2 : ℝ) = ENNReal.ofReal ((a x) ^ 2) := by
    simp only [ENNReal.rpow_two, pow_two, ENNReal.ofReal_mul (han x)]
  have hm1 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w) := by
    fun_prop
  have hm2 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
    fun_prop
  have H1 : (∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod _ hm1.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro x
    change (∫⁻ z, ENNReal.ofReal (a x) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkr : Measurable (fun z ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkr]
    calc
      _ ≤ ENNReal.ofReal (a x) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hrow x) zero_le zero_le
      _ = _ := mul_comm _ _
  have H2 : (∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod_symm _ hm2.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro z
    change (∫⁻ x, ENNReal.ofReal (a z) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkc : Measurable (fun x ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkc]
    calc
      _ ≤ ENNReal.ofReal (a z) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hcol z) zero_le zero_le
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) ∂μ.prod μ := by
      apply lintegral_mono
      intro w
      have H : ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ)) := by
        rw [hsq, hsq, ← ENNReal.ofReal_mul (han _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a w.1 - a w.2)]
      calc
        _ ≤ (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ))) * k w :=
          mul_le_mul H le_rfl zero_le zero_le
        _ = _ := by ring
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) +
          ∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) := by
      have hm12 : Measurable (fun w : X × X ↦
          ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
        fun_prop
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (A * (∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) +
          A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) := by gcongr
    _ = _ := by
      rw [mul_add, ← add_mul]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
theorem schur_complex_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : Measurable f)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, ‖K (x, z)‖ₑ ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, ‖K (x, z)‖ₑ ∂μ) ≤ A) :
    ‖∫ w, f w.1 * star (f w.2) * K w ∂μ.prod μ‖ₑ ≤
      A * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have H := schur_quadratic_bound μ hK.enorm hf.norm (fun x ↦ norm_nonneg _) hrow hcol
  simp only [ofReal_norm] at H
  calc
    _ ≤ ∫⁻ w, ‖f w.1 * star (f w.2) * K w‖ₑ ∂μ.prod μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ‖f w.1‖ₑ * ‖f w.2‖ₑ * ‖K w‖ₑ ∂μ.prod μ := by
      apply lintegral_congr
      intro w
      simp
    _ ≤ _ := H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.IntegralKernel ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def integralKernel {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, K (y, x) * f x ∂μ
theorem integralKernel_congr_ae {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    integralKernel μ K f = integralKernel μ K g := by
  funext y
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
theorem measurable_integralKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    Measurable (integralKernel μ K f) := by
  rw [integralKernel_congr_ae μ K hf.ae_eq_mk]
  have hm : StronglyMeasurable (fun z : Y × X ↦ K z * hf.mk f z.2) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable
theorem integrable_kernel_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    Integrable (fun x ↦ K (y, x) * f x) μ := by
  have hKm : Measurable (fun x ↦ K (y, x)) := by fun_prop
  apply (hf.norm.const_mul M).mono' (hKm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound (y, x)) (norm_nonneg _)
theorem integralKernel_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (y : Y) :
    integralKernel μ K (fun x ↦ f x + g x) y =
      integralKernel μ K f y + integralKernel μ K g y := by
  simp only [integralKernel, mul_add]
  exact integral_add (integrable_kernel_mul μ hK hbound hf y)
    (integrable_kernel_mul μ hK hbound hg y)
theorem lintegral_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hm : AEMeasurable (fun z : Y × X ↦ ‖K z‖ₑ * ‖f z.2‖ₑ) (ν.prod μ) :=
    hK.enorm.aemeasurable.mul hf.comp_snd.enorm
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂μ ∂ν := by
      apply lintegral_mono
      intro y
      simpa only [integralKernel, enorm_mul] using
        (enorm_integral_le_lintegral_enorm (fun x ↦ K (y, x) * f x) (μ := μ))
    _ = ∫⁻ x, ∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν ∂μ := lintegral_lintegral_swap hm
    _ ≤ ∫⁻ x, A * ‖f x‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν) ≤ A * ‖f x‖ₑ
      have hKm : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
      rw [lintegral_mul_const _ hKm]
      exact mul_le_mul (hcol x) le_rfl zero_le zero_le
    _ = _ := lintegral_const_mul'' _ hf.enorm
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Average ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_average_rpow_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, F (x, y) ∂ν) (ENNReal.ofReal p) μ ^ p ≤
      ∫⁻ y, eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p) μ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, F (x, y) ∂ν) μ :=
    hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0 hm]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      have hx : Measurable (fun y ↦ F (x, y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have H := OAI.Analysis.Fourier.WavePackets.lintegral_rpow_le_mass_mul
        (ν := ν) hx.enorm hp
      have HH := ENNReal.rpow_le_rpow
        (enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ F (x, y))) hp0.le
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using HH.trans H
    _ = ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ^ p ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const p).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0
        (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Cell ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem measurableSet_unitCell (n : ℕ) : MeasurableSet (OAI.Analysis.Fourier.WavePackets.unitCell n) := by
  exact ZSpan.fundamentalDomain_measurableSet _
theorem volume_unitCell (n : ℕ) : volume (OAI.Analysis.Fourier.WavePackets.unitCell n) = 1 := by
  have H := OAI.Analysis.Fourier.WavePackets.lintegral_torus_eq_unitCell (n := n) (fun _ ↦ (1 : ℝ≥0∞))
  simpa only [lintegral_one, Measure.restrict_apply_univ, measure_univ] using H.symm
public instance unitCell_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Space n)).restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCell]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LatticeAverage ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ)) (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
    latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) ξ
theorem measurable_latticeAverage_integrand {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (fun z : Space n × Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
        latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1) := by
  unfold latticePhaseSum
  fun_prop
theorem measurable_latticeAverage {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Measurable f) : Measurable (latticeAverage E f) :=
  (measurable_latticeAverage_integrand E hf).stronglyMeasurable.integral_prod_right'.measurable
theorem eLpNorm_latticeAverage_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) {f : Space n → ℂ} (hf : Measurable f) :
    eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  let F : Space n × Space n → ℂ := fun z ↦
    Complex.exp (-Complex.I * ((inner ℝ z.2 z.1 : ℝ) : ℂ)) *
      latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + z.2)) z.1
  have hFm : Measurable F := measurable_latticeAverage_integrand E hf
  have Havg := eLpNorm_average_rpow_le (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (volume.restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) hFm hq
  have Hslice (y : Space n) :
      eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
    have he : eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
        eLpNorm (latticePhaseSum E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)))
          (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [] with ξ
      simp [F, Complex.norm_exp]
    rw [he]
    have H := ENNReal.rpow_le_rpow (hbound E (fun k ↦ f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))) hq0.le
    have hs0 : 0 ≤ ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ ^ q := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul hs0, one_div_mul_cancel hq0.ne', Real.rpow_one] at H
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at H
    have heq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ q := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq0.le, ofReal_norm]
    simpa only [heq] using H
  have Hmass : (∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q) ≤ ∫⁻ x, ‖f x‖ₑ ^ q := by
    rw [MeasureTheory.lintegral_finsetSum _ (fun k _ ↦ by fun_prop)]
    rw [OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ ^ q)]
    exact ENNReal.sum_le_tsum E
  have Hpow : eLpNorm (latticeAverage E f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q ≤
      C ^ q * eLpNorm f (ENNReal.ofReal q) volume ^ q := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq0 hf.aestronglyMeasurable]
    calc
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          eLpNorm (fun ξ ↦ F (ξ, y)) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ q := Havg
      _ ≤ ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n, C ^ q *
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := lintegral_mono Hslice
      _ = C ^ q * ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ∑ k ∈ E, ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ ^ q := by
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul le_rfl Hmass zero_le zero_le
  have H := ENNReal.rpow_le_rpow Hpow (one_div_nonneg.mpr hq0.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] using H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.CellSeries ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem summable_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Summable (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) := by
  have H : (∑' k : Fin n → ℤ, ‖∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ) ≤ ∫⁻ x, ‖f x‖ₑ := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ := by
        exact ENNReal.tsum_le_tsum (fun k ↦ enorm_integral_le_lintegral_enorm _)
      _ = _ := (OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ)).symm
  exact (tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_of_lt (H.trans_lt hf.hasFiniteIntegral))).of_norm
theorem hasSum_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    HasSum (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) (∫ x, f x) := by
  rw [OAI.Analysis.Fourier.WavePackets.integral_eq_tsum_unitCell hf]
  exact (summable_unitCell_integrals hf).hasSum
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LatticeBoxes ===
section
open OAI.Analysis.Fourier.Wave
open Filter
open scoped BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def latticeBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))
theorem latticeBox_monotone (n : ℕ) : Monotone (latticeBox n) := by
  intro M N hMN k hk
  have hMN' : (M : ℤ) ≤ N := by exact_mod_cast hMN
  simp only [latticeBox, Finset.mem_Icc] at hk ⊢
  exact ⟨fun i ↦ (neg_le_neg hMN').trans (hk.1 i), fun i ↦ (hk.2 i).trans hMN'⟩
theorem exists_mem_latticeBox {n : ℕ} (k : Fin n → ℤ) : ∃ N, k ∈ latticeBox n N := by
  classical
  let N := Finset.univ.sup (fun i : Fin n ↦ (k i).natAbs)
  have hi (i : Fin n) : |k i| ≤ (N : ℤ) := by
    have H : (k i).natAbs ≤ N := Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast H
  refine ⟨N, ?_⟩
  simp only [latticeBox, Finset.mem_Icc]
  exact ⟨fun i ↦ (abs_le.mp (hi i)).1, fun i ↦ (abs_le.mp (hi i)).2⟩
theorem tendsto_latticeBox (n : ℕ) : Tendsto (latticeBox n) atTop atTop :=
  (latticeBox_monotone n).tendsto_atTop_finset exists_mem_latticeBox
theorem tendsto_unitCell_integral_boxes {n : ℕ} {f : Space n → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun N ↦ ∑ k ∈ latticeBox n N,
      ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))
      atTop (𝓝 (∫ x, f x)) :=
  (hasSum_unitCell_integrals hf).comp (tendsto_latticeBox n)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LatticeLimit ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem latticeAverage_eq_sum_cell_integrals {n : ℕ} (E : Finset (Fin n → ℤ))
    {f : Space n → ℂ} (hf : Integrable f) (ξ : Space n) :
    latticeAverage E f ξ = ∑ k ∈ E, ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
  unfold latticeAverage latticePhaseSum
  simp_rw [Finset.mul_sum]
  have he (k : Fin n → ℤ) (y : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ y ξ : ℝ) : ℂ)) *
        (f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) *
          Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k + y) ξ : ℝ) : ℂ)) *
        f (OAI.Analysis.Fourier.WavePackets.integerVector k + y) := by
    simp only [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [he]
  apply integral_finsetSum
  intro k hk
  exact ((measurePreserving_add_left volume (OAI.Analysis.Fourier.WavePackets.integerVector k)).integrable_comp_of_integrable
    (angularFourier_integrand_integrable hf ξ)).integrableOn
theorem tendsto_latticeAverage {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Tendsto (fun N ↦ latticeAverage (latticeBox n N) f ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  have H := tendsto_unitCell_integral_boxes (angularFourier_integrand_integrable hf ξ)
  simpa only [← latticeAverage_eq_sum_cell_integrals _ hf ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier] using H
theorem restriction_of_lattice_bound_measurable {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (measurable_latticeAverage (latticeBox n N) hfm).aestronglyMeasurable)
    (continuous_angularFourier hfi).aestronglyMeasurable
    (tendsto_latticeAverage hfi) (by linarith)
  intro N
  exact eLpNorm_latticeAverage_le hq hbound _ hfm
theorem restriction_of_lattice_bound {n : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    {f : Space n → ℂ} (hfi : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * eLpNorm f (ENNReal.ofReal q) volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have heq : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have H := restriction_of_lattice_bound_measurable hq hbound
    hfi.aestronglyMeasurable.measurable_mk (hfi.congr heq)
  have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g := funext (angularFourier_congr_ae heq)
  rwa [← hF, ← eLpNorm_congr_ae heq] at H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.EpsilonRemoval ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_bound_implies_restriction {n : ℕ} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q < p) {D : ℕ} (hD : 0 < D)
    (hSparse : ∀ α > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal p) α D C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hCt, hC⟩ := sparse_bound_implies_lattice_bound hq hqp hD hSparse
  have hexp : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq0 hqp.le)
  refine ⟨C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hCt
      (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _))
  · intro f hf
    exact restriction_of_lattice_bound hq
      (lattice_bound_lower_output hq0 hqp.le hC) hf
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.GramKernel ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def gramKernel {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (w : X × X) : ℂ :=
  ∫ y, K (y, w.1) * star (K (y, w.2)) ∂ν
theorem gramKernel_swap {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (x z : X) :
    gramKernel ν K (z, x) = star (gramKernel ν K (x, z)) := by
  unfold gramKernel
  change _ = (starRingEnd ℂ) (∫ y, K (y, x) * star (K (y, z)) ∂ν)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp [mul_comm]
theorem measurable_gramKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {K : Y × X → ℂ} (hK : Measurable K) :
    Measurable (gramKernel ν K) := by
  have hm : StronglyMeasurable (fun z : (X × X) × Y ↦
      K (z.2, z.1.1) * star (K (z.2, z.1.2))) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable
theorem integralKernel_mul_star {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (K : Y × X → ℂ) (f : X → ℂ) (y : Y) :
    integralKernel μ K f y * star (integralKernel μ K f y) =
      ∫ w : X × X, (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ := by
  unfold integralKernel
  change (∫ x, K (y, x) * f x ∂μ) *
    (starRingEnd ℂ) (∫ x, K (y, x) * f x ∂μ) = _
  rw [← integral_conj]
  exact (integral_prod_mul _ _).symm
theorem integrable_gram_integrand
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun z : Y × (X × X) ↦
      (K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2))
      (ν.prod (μ.prod μ)) := by
  have hdom : Integrable (fun z : Y × (X × X) ↦ M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖))
      (ν.prod (μ.prod μ)) :=
    (integrable_const (M ^ 2 : ℝ)).mul_prod (hf.norm.mul_prod hf.norm)
  have hF1 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.1) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_fst.comp_snd
  have hF2 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.2) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_snd.comp_snd
  have hK1 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.1)) := by fun_prop
  have hK2 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.2)) := by fun_prop
  apply hdom.mono' ((hK1.aestronglyMeasurable.mul hF1).mul (hK2.aestronglyMeasurable.mul hF2).star)
  filter_upwards [] with z
  change ‖(K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2)‖ ≤
    M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖)
  simp only [norm_mul, norm_star]
  calc
    _ ≤ (M * ‖f z.2.1‖) * (M * ‖f z.2.2‖) := by gcongr <;> apply hbound
    _ = _ := by ring
theorem integralKernel_gram_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ y, integralKernel μ K f y * star (integralKernel μ K f y) ∂ν) =
      ∫ w : X × X, f w.1 * star (f w.2) * gramKernel ν K w ∂μ.prod μ := by
  calc
    _ = ∫ y, (∫ w : X × X,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact integralKernel_mul_star μ K f y
    _ = ∫ w : X × X, (∫ y,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂ν) ∂μ.prod μ :=
      integral_integral_swap (integrable_gram_integrand μ ν hK hM hbound hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [gramKernel, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [star_mul]
      ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.KernelL2 ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem norm_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    ‖integralKernel μ K f y‖ ≤ M * ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖K (y, x) * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := by
      apply integral_mono (integrable_kernel_mul μ hK hbound hf y).norm (hf.norm.const_mul M)
      intro x
      change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _
theorem lintegral_sq_eq_enorm_integral_mul_star
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {u : Y → ℂ} (hu : MemLp u 2 ν) :
    (∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν) = ‖∫ y, u y * star (u y) ∂ν‖ₑ := by
  have hi : Integrable (fun y ↦ ‖u y‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hu.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he (y : Y) : u y * star (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    change u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ)
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (u y)
  simp_rw [he]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun y ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun y ↦ sq_nonneg _))]
  apply lintegral_congr
  intro y
  simp only [ENNReal.rpow_two, pow_two, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
theorem lintegral_sq_integralKernel_le_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hT : MemLp (integralKernel μ K f) 2 ν :=
    MemLp.of_bound (measurable_integralKernel μ hK hf.aestronglyMeasurable).aestronglyMeasurable
      (M * ∫ x, ‖f x‖ ∂μ) (Filter.Eventually.of_forall (norm_integralKernel_le μ hK hbound hf))
  rw [lintegral_sq_eq_enorm_integral_mul_star ν hT,
    integralKernel_gram_identity μ ν hK hM hbound hf]
  apply schur_complex_quadratic_bound μ (measurable_gramKernel ν hK) hfm hgram
  intro z
  have he (x : X) : ‖gramKernel ν K (x, z)‖ₑ = ‖gramKernel ν K (z, x)‖ₑ := by
    rw [gramKernel_swap ν K z x]
    simp
  simp_rw [he]
  exact hgram z
theorem lintegral_sq_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hf.congr hfg
  rw [integralKernel_congr_ae μ K hfg]
  have H := lintegral_sq_integralKernel_le_of_measurable μ ν hK hM hbound hgram
    hf.aestronglyMeasurable.measurable_mk hg
  have he : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  rwa [he] at H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.KernelLp ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {A B : ℝ≥0∞}
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A)
    (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (integralKernel μ K f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  apply eLpNorm_operator_le_of_L1_L2 μ ν (integralKernel μ K)
    (fun g hg ↦ measurable_integralKernel μ hK hg.aestronglyMeasurable)
    (fun g h hg hh y ↦ integralKernel_add μ hK hbound hg hh y)
    (fun g hg ↦ lintegral_integralKernel_le μ ν hK hg.aestronglyMeasurable hcol)
    (fun g hg _ ↦ lintegral_sq_integralKernel_le μ ν hK hM hbound hgram hg) hfm hf hp hp2
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.GramMass ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_gramKernel_le_of_row_column
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K) {A B : ℝ≥0∞}
    (hrow : ∀ y, (∫⁻ z, ‖K (y, z)‖ₑ ∂μ) ≤ B)
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) (x : X) :
    (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B * A := by
  have hm : Measurable (fun w : X × Y ↦ ‖K (w.2, x)‖ₑ * ‖K (w.2, w.1)‖ₑ) := by
    fun_prop
  have hx : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
  calc
    _ ≤ ∫⁻ z, ∫⁻ y, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂ν ∂μ := by
      apply lintegral_mono
      intro z
      simpa only [gramKernel, ← ofReal_norm, norm_mul, norm_star,
        ENNReal.ofReal_mul (norm_nonneg _)] using
        enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ K (y, x) * star (K (y, z)))
    _ = ∫⁻ y, ∫⁻ z, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂μ ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ‖K (y, x)‖ₑ * B ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (hrow y)
    _ = B * ∫⁻ y, ‖K (y, x)‖ₑ ∂ν := by
      simp_rw [mul_comm _ B]
      exact lintegral_const_mul B hx
    _ ≤ B * A := mul_le_mul' le_rfl (hcol x)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BumpDecay ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem translatedFrequencyBump_product_decay {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (Space n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v w x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump g R w) ω) x‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_product_decay hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let If : ℝ := ∫ y : Space n, ‖f y‖ * (1 + ‖y‖) ^ a
  let Ig : ℝ := ∫ y : Space n, ‖g y‖ * (1 + ‖y‖) ^ a
  have hIf : 0 ≤ If := by dsimp [If]; positivity
  have hIg : 0 ≤ Ig := by dsimp [Ig]; positivity
  refine ⟨C * If * Ig, by positivity, ?_⟩
  intro R hR v w x
  have hR0 : 0 < R := by linarith
  obtain ⟨hfi, hf⟩ := translatedFrequencyBump_weight_bound f hR ha v
  obtain ⟨hgi, hg⟩ := translatedFrequencyBump_weight_bound g hR ha w
  have H := HC _ _ (integrable_translatedFrequencyBump f.integrable hR0 v)
    (integrable_translatedFrequencyBump g.integrable hR0 w) hfi hgi x
  apply H.trans
  have hIfR : 0 ≤ ∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a := by positivity
  have hIgR : 0 ≤ ∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a := by positivity
  simp only [neg_div]
  change C * (∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a) *
      (∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) ≤ _
  calc
    _ ≤ C * ((R ^ n * R ^ a) * If) * ((R ^ n * R ^ a) * Ig) * (1 + ‖x‖) ^ (-a) := by
      gcongr
    _ = _ := by dsimp [a]; ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Kernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z ω ξ : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω
theorem localizedFourierKernel_eq {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    localizedFourierKernel u R z ω ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
        ((R ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ)) := by
  rw [localizedFourierKernel, angularFourier_translatedFrequencyBump u hR]
  simp only [Complex.real_smul, mul_assoc]
theorem continuous_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Space n) :
    Continuous (fun p : Space n × Space n ↦ localizedFourierKernel u R z p.1 p.2) := by
  simp_rw [localizedFourierKernel_eq u hR]
  have hF := continuous_angularFourier u.integrable
  fun_prop
theorem norm_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ = R ^ n * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ))‖ := by
  rw [localizedFourierKernel_eq u hR]
  simp [Complex.norm_exp, abs_of_pos hR]
theorem star_fourier_translatedFrequencyBump {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (ξ ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω) =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω := by
  rw [angularFourier_translatedFrequencyBump u hR]
  simp only [star_smul, star_trivial, hu]
theorem localizedFourierKernel_gram {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (z w ξ η : Space n) :
    (∫ ω, localizedFourierKernel u R z ω ξ *
      star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) (w - z) := by
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [localizedFourierKernel, localizedFourierKernel, star_mul,
    star_fourier_translatedFrequencyBump u hu hR]
  have hstar : star (Complex.exp (-Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) := by
    simp [← Complex.exp_conj]
  rw [hstar]
  change _ = Complex.exp (Complex.I * ((inner ℝ (w - z) ω : ℝ) : ℂ)) * _
  rw [inner_sub_left, Complex.ofReal_sub]
  have hexp : Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((inner ℝ w ω : ℝ) : ℂ) - ((inner ℝ z ω : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) *
      (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) := by ring
    _ = _ := by rw [hexp]
theorem localizedFourierKernel_gram_decay {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z w ξ η : Space n,
      ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
        (1 + dist z w) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, H⟩ := translatedFrequencyBump_product_decay hn u u
  refine ⟨C, hC, ?_⟩
  intro R hR z w ξ η
  rw [localizedFourierKernel_gram u hu (by linarith)]
  simpa only [dist_eq_norm, norm_sub_rev] using H R hR ξ η (w - z)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Decay ===
section
open _root_.MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem separated_decay_bound {a P D R N d : ℝ}
    (ha : 0 < a) (hP : P ≤ D * a) (hD : 1 ≤ D * a)
    (hR : 1 ≤ R) (hN : 1 ≤ N) (hsep : R ^ D * N ^ D ≤ d) :
    R ^ P * (1 + d) ^ (-a) ≤ N⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hN0 : 0 < N := by linarith
  have hd : 0 < d := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hN0 _)) hsep
  have hden : R ^ P * N ≤ (1 + d) ^ a := by
    calc
      _ ≤ R ^ (D * a) * N ^ (D * a) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hR hP
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hD
        · exact hN0.le
        · positivity
      _ = (R ^ D * N ^ D) ^ a := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
          ← Real.rpow_mul hN0.le]
      _ ≤ (1 + d) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + d)]
  rw [← div_eq_mul_inv, ← one_div N,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) a) hN0, one_mul]
  exact hden
theorem sparse_dimension_decay {n : ℕ} (hn : 2 ≤ n) {R N d : ℝ}
    (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hsep : R ^ ((16 : ℝ) * n) * N ^ ((16 : ℝ) * n) ≤ d) :
    (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
      (1 + d) ^ (-((n : ℝ) - 1) / 2) ≤ N⁻¹ := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hR0 : 0 < R := by linarith
  have hsq : (R ^ n * R ^ a) ^ 2 = R ^ (2 * ((n : ℝ) + a)) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_add hR0, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hR0.le]
    congr 1
    ring
  simp only [neg_div]
  change (R ^ n * R ^ a) ^ 2 * (1 + d) ^ (-a) ≤ _
  rw [hsq]
  apply separated_decay_bound ha (D := 16 * n) _ _ hR hN hsep
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Neighborhood ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem packetCap_subset_nearby_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {x : Space n} (hx : |‖x‖ - 1| ≤ δ) :
    OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x) ⊆ ball x (2 * δ) := by
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hx0.ne']
  have hdist : dist u x = |‖x‖ - 1| := by
    rw [dist_eq_norm]
    nth_rw 1 [hxu]
    rw [show u - ‖x‖ • u = (1 - ‖x‖) • u by simp [sub_smul], norm_smul, hu,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
  intro ω hω
  rw [mem_ball]
  have hcap : dist ω u ≤ δ / 32 := by simpa only [dist_eq_norm] using hω.2
  calc
    dist ω x ≤ dist ω u + dist u x := dist_triangle _ _ _
    _ ≤ δ / 32 + δ := add_le_add hcap (by simpa only [hdist] using hx)
    _ < 2 * δ := by linarith
theorem sphere_neighborhood_mass_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ x : Space n,
      |‖x‖ - 1| ≤ δ → ENNReal.ofReal (c * δ ^ (n - 1)) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x (2 * δ)) := by
  obtain ⟨c, C, hc, hC, H⟩ := packetCap_real_comparable hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf x hx
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have HL := (H δ (‖x‖⁻¹ • x) hδ (by linarith) hu).1
  calc
    _ ≤ ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x))) :=
      ENNReal.ofReal_le_ofReal HL
    _ = OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := measure_mono (packetCap_subset_nearby_ball hδ hδhalf hx)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.SphereMass ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphere_ball_mass_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Space n,
      OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
  obtain ⟨c, A, hc, hA, H⟩ := packetCap_real_comparable hn
  let m := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let C := (A + m + 1) * 64 ^ (n - 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ x
  have hcoeff : A ≤ A + m + 1 := by linarith
  have hfull : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ = ENNReal.ofReal m := by
    dsimp [m]
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hsmall : 64 * ρ ≤ 1
  · by_cases hex : ∃ v : Space n, ‖v‖ = 1 ∧ dist v x < ρ
    · obtain ⟨v, hv, hvx⟩ := hex
      have hsub : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := by
        apply measure_mono_ae
        filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
        intro hωx
        refine ⟨hω, ?_⟩
        have ht := dist_triangle ω x v
        have hωx' : dist ω x < ρ := hωx
        rw [dist_comm x v] at ht
        rw [← dist_eq_norm]
        linarith
      have hcap := (H (64 * ρ) v (by positivity) hsmall hv).2
      calc
        _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v) := hsub
        _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap (64 * ρ) v)) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (A * (64 * ρ) ^ (n - 1)) := ENNReal.ofReal_le_ofReal hcap
        _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [C]
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    · have hzero : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) = 0 := by
        have hle : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n ∅ := by
          apply measure_mono_ae
          filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
          intro hmem
          exact False.elim (hex ⟨ω, hω, hmem⟩)
        simpa only [measure_empty, nonpos_iff_eq_zero] using hle
      rw [hzero]
      exact bot_le
  · have hone : 1 ≤ (64 * ρ) ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal m := hfull
      _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        rw [mul_assoc, ← mul_pow]
        calc
          m ≤ A + m + 1 := by linarith
          _ ≤ (A + m + 1) * (64 * ρ) ^ (n - 1) := le_mul_of_one_le_right (by positivity) hone
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.KernelMass ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localizedFourierKernel_eq_zero {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (h : R⁻¹ ≤ dist ω ξ) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hu, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm]
  have H := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_inv_cancel₀ hR.ne'] at H
  linarith
theorem enorm_localizedFourierKernel_le_indicator {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω := by
  by_cases h : ω ∈ ball ξ R⁻¹
  · rw [indicator_of_mem h, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_localizedFourierKernel u hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu (R • (ω - ξ))) (pow_nonneg hR.le n)
  · rw [indicator_of_notMem h, localizedFourierKernel_eq_zero u hs hR z ω ξ (by
      simpa only [mem_ball, not_lt] using h)]
    simp
theorem lintegral_localizedFourierKernel_le_ball {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (μ : Measure (Space n)) {R : ℝ} (hR : 0 < R) (z ξ : Space n) :
    (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂μ) ≤
      ENNReal.ofReal (R ^ n) * μ (ball ξ R⁻¹) := by
  calc
    _ ≤ ∫⁻ ω, (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω ∂μ :=
      lintegral_mono (enorm_localizedFourierKernel_le_indicator u hu hs hR z · ξ)
    _ = _ := by rw [lintegral_indicator measurableSet_ball]; simp
theorem localizedFourierKernel_column {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := sphere_ball_mass_upper hn
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  have hp : R ^ n = R ^ (n - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : R ^ n * (C * (R⁻¹) ^ (n - 1)) = C * R := by
    rw [hp, inv_pow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (R ^ n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ R⁻¹) :=
      lintegral_localizedFourierKernel_le_ball u hu hs _ hR z ξ
    _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal (C * (R⁻¹) ^ (n - 1)) :=
      mul_le_mul' le_rfl (HC R⁻¹ (inv_pos.mpr hR) ξ)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), he]
theorem localizedFourierKernel_row {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) :
    (∫⁻ ξ, ‖localizedFourierKernel u R z ω ξ‖ₑ) ≤ volume (ball (0 : Space n) 1) := by
  have hpoint (ξ : Space n) : ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := by
    have H := enorm_localizedFourierKernel_le_indicator u hu hs hR z ω ξ
    by_cases h : ξ ∈ ball ω R⁻¹
    · have h' : ω ∈ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_mem h, indicator_of_mem h'] using H
    · have h' : ω ∉ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_notMem h, indicator_of_notMem h'] using H
  calc
    _ ≤ ∫⁻ ξ, (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := lintegral_mono hpoint
    _ = ENNReal.ofReal (R ^ n) * volume (ball ω R⁻¹) := by
      rw [lintegral_indicator measurableSet_ball]; simp
    _ = volume (ball (0 : Space n) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (inv_pos.mpr hR)]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le n), ← mul_pow,
        mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Index ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) : ℂ :=
  localizedFourierKernel u R (z p.2.1) p.1 p.2.2
theorem measurable_indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Fin N → Space n) :
    Measurable (indexedLocalizedKernel u R z) := by
  have hz : Measurable z := measurable_of_finite z
  have hF := (continuous_angularFourier u.integrable).measurable
  unfold indexedLocalizedKernel
  simp_rw [localizedFourierKernel_eq u hR]
  fun_prop
theorem norm_indexedLocalizedKernel_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) :
    ‖indexedLocalizedKernel u R z p‖ ≤ R ^ n := by
  rw [indexedLocalizedKernel, norm_localizedFourierKernel u hR]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hu _) (pow_nonneg hR.le n)
theorem finite_diagonal_sum_le {N : ℕ} (i : Fin N) (f : Fin N → ℝ≥0∞)
    {A D : ℝ≥0∞} (hi : f i ≤ A) (hj : ∀ j, j ≠ i → f j ≤ D) :
    ∑ j, f j ≤ A + (N : ℝ≥0∞) * D := by
  have H (j : Fin N) : f j ≤ (if j = i then A else 0) + D := by
    by_cases h : j = i
    · subst j
      simpa only [if_pos] using hi.trans (le_add_right le_rfl)
    · simpa only [if_neg h, zero_add] using hj j h
  calc
    _ ≤ ∑ j, ((if j = i then A else 0) + D) := Finset.sum_le_sum (fun j _ ↦ H j)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
theorem localizedFourierKernel_diagonal_gram_bound {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ η, ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R z ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ₑ) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := localizedFourierKernel_column hn u hu hs
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  exact lintegral_gramKernel_le_of_row_column volume (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (continuous_localizedFourierKernel u hR z).measurable
    (localizedFourierKernel_row u hu hs hR z) (HC R hR z) ξ
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Gram ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem indexedLocalizedKernel_gram_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), SFinite ν → ν ≤ volume → ∀ x : Fin N × Space n,
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤
        volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) +
          ENNReal.ofReal B * ν univ := by
  obtain ⟨A, hA, HA⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨B, hB, HB⟩ := localizedFourierKernel_gram_decay (by omega : 1 ≤ n) u hr
  refine ⟨A, B, hA, hB, ?_⟩
  intro N R hR z hsep ν hνfinite hν x
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.1.isLt)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt x.1.isLt)
  have hNm : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let K := indexedLocalizedKernel u R z
  have hK : Measurable K := measurable_indexedLocalizedKernel u hR0 z
  have hG : Measurable (fun y : Fin N × Space n ↦ ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, y)‖ₑ) := by
    have := measurable_gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hK
    fun_prop
  rw [lintegral_prod _ hG.aemeasurable, lintegral_count, tsum_fintype]
  have hdiag : (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (x.1, η))‖ₑ ∂ν) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) := by
    have hrow (ω : Space n) : (∫⁻ η, ‖localizedFourierKernel u R (z x.1) ω η‖ₑ ∂ν) ≤
        volume (ball (0 : Space n) 1) :=
      (lintegral_mono' hν le_rfl).trans (localizedFourierKernel_row u hu hs hR0 (z x.1) ω)
    exact lintegral_gramKernel_le_of_row_column ν (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
      (K := fun p : Space n × Space n ↦ localizedFourierKernel u R (z x.1) p.1 p.2)
      (continuous_localizedFourierKernel u hR0 (z x.1)).measurable hrow (HA R hR0 (z x.1)) x.2
  have hoff (j : Fin N) (hj : j ≠ x.1) :
      (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) ≤
      ENNReal.ofReal (B / N) * ν univ := by
    calc
      _ ≤ ∫⁻ _η : Space n, ENNReal.ofReal (B / N) ∂ν := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have H := HB R hR (z x.1) (z j) x.2 η
        have hsep' : R ^ ((16 : ℝ) * n) * (N : ℝ) ^ ((16 : ℝ) * n) ≤ dist (z x.1) (z j) := by
          rw [show (16 : ℝ) * n = ((16 * n : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast, Real.rpow_natCast]
          exact hsep x.1 j (Ne.symm hj)
        have Hd := sparse_dimension_decay hn hR hNm hsep'
        change ‖∫ ω, localizedFourierKernel u R (z x.1) ω x.2 *
          star (localizedFourierKernel u R (z j) ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤ B / N
        apply H.trans
        calc
          _ = B * ((R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
            (1 + dist (z x.1) (z j)) ^ (-((n : ℝ) - 1) / 2)) := by ring
          _ ≤ B * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left Hd hB
          _ = _ := by rw [div_eq_mul_inv]
      _ = _ := lintegral_const _
  have Hsum := finite_diagonal_sum_le x.1
    (fun j ↦ ∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) hdiag hoff
  apply Hsum.trans
  have hscale : (N : ℝ≥0∞) * ENNReal.ofReal (B / N) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  rw [← mul_assoc, hscale]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Operator ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_integralKernel_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), IsFiniteMeasure ν → ν ≤ volume → ν univ ≤ V →
      ∀ f : Fin N × Space n → ℂ, Measurable f → Integrable f (Measure.count.prod ν) →
      eLpNorm (integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal R ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (Measure.count.prod ν) := by
  obtain ⟨a, ha, Ha⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨b, d, hb, hd, Hb⟩ := indexedLocalizedKernel_gram_bound hn u hu hr hs
  let E := volume (ball (0 : Space n) 1) * ENNReal.ofReal b + ENNReal.ofReal d * V
  let Q := ENNReal.ofReal a * ENNReal.ofReal (p / (p - 1)) + E * ENNReal.ofReal (p / (2 - p))
  let C := 2 * Q ^ (1 / p)
  have hE : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have hQ : Q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top⟩
  refine ⟨C, ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ), ?_⟩
  intro N R hR z hsep ν hνfinite hν hνV f hfm hfi
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hRE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hR
  have hcol (x : Fin N × Space n) :
      (∫⁻ ω, ‖indexedLocalizedKernel u R z (ω, x)‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal a * ENNReal.ofReal R := by
    simpa only [indexedLocalizedKernel, ENNReal.ofReal_mul ha.le] using Ha R hR0 (z x.1) x.2
  have hgram (x : Fin N × Space n) :
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤ E * ENNReal.ofReal R := by
    apply (Hb N R hR z hsep ν inferInstance hν x).trans
    rw [ENNReal.ofReal_mul hb.le]
    dsimp [E]
    rw [add_mul, mul_assoc]
    apply add_le_add le_rfl
    calc
      _ ≤ ENNReal.ofReal d * V := mul_le_mul' le_rfl hνV
      _ ≤ (ENNReal.ofReal d * V) * ENNReal.ofReal R := by
        simpa only [mul_one] using mul_le_mul' (le_rfl : ENNReal.ofReal d * V ≤ _) hRE
  have H := eLpNorm_integralKernel_le (Measure.count.prod ν) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (measurable_indexedLocalizedKernel u hR0 z) (pow_nonneg hR0.le n)
    (norm_indexedLocalizedKernel_le u hu hR0 z) hcol hgram hfm hfi hp hp2
  have he : (ENNReal.ofReal a * ENNReal.ofReal R) * ENNReal.ofReal (p / (p - 1)) +
      (E * ENNReal.ofReal R) * ENNReal.ofReal (p / (2 - p)) = Q * ENNReal.ofReal R := by
    dsimp [Q]
    ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
  simpa only [C, mul_assoc] using H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FiniteLp ===
section
open _root_.MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem eLpNorm_finite_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {N : ℕ} {f : Fin N × X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) =
      (∑ i : Fin N, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
  have hi (i : Fin N) : eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖f (i, x)‖ₑ ^ p ∂μ := by
    have hfi : Measurable (fun x ↦ f (i, x)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop), lintegral_count, tsum_fintype]
theorem eLpNorm_finite_family_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {N : ℕ} {f : Fin N × X → ℂ}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) (b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    (h : ∀ i, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ≤ D * b i) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) ≤
      D * (∑ i, b i ^ p) ^ (1 / p) := by
  rw [eLpNorm_finite_prod μ hf hp]
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Reconstruction ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_mul_schwartz {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * u x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (ω - ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have H := angularFourier_mul_angularInverse hf (integrable_angularFourier_schwartz u) ω
  simp only [angularInverse_angularFourier_schwartz] at H
  rw [H]
  congr 1
  have he := integral_sub_left_eq_self
    (fun ξ : Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ)) volume ω
  simpa only [sub_sub_cancel] using he.symm
theorem localizedFourierKernel_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) {R : ℝ} (hR : 0 < R)
    (z ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  let v := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR.ne') u
  have hv (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier v ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • ξ) := by
    change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ u (R⁻¹ • x)) ξ = _
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate u (inv_pos.mpr hR)]
    simp only [inv_inv, inv_pow]
  have H := angularFourier_translate (fun x ↦ f x * v x) z ω
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω = _ at H
  rw [H, angularFourier_mul_schwartz hf v]
  simp_rw [hv, localizedFourierKernel_eq u hR, Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.BallAverage ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_ball_add {n : ℕ} (F : Space n → ℝ≥0∞) (ω : Space n) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, F (ω + v)) = ∫⁻ ξ in ball ω ρ, F ξ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_add_left_eq_self ((ball ω ρ).indicator F) ω]
  apply lintegral_congr
  intro v
  have he : ω + v ∈ ball ω ρ ↔ v ∈ ball (0 : Space n) ρ := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hv : v ∈ ball (0 : Space n) ρ
  · simp only [indicator_of_mem hv, indicator_of_mem (he.mpr hv)]
  · simp only [indicator_of_notMem hv, indicator_of_notMem (mt he.mp hv)]
theorem sphere_ball_average_identity {n : ℕ} {F : Space n → ℝ≥0∞}
    (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ξ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ ρ) := by
  have hm : Measurable (fun z : Space n × Space n ↦ F (z.2 + z.1)) := by fun_prop
  let G : Space n × Space n → ℝ≥0∞ := fun z ↦ (ball z.1 ρ).indicator F z.2
  have hG : Measurable G := by
    have hset : MeasurableSet {z : Space n × Space n | z.2 ∈ ball z.1 ρ} := by
      change MeasurableSet {z : Space n × Space n | dist z.2 z.1 < ρ}
      exact (isOpen_lt (show Continuous (fun z : Space n × Space n ↦ dist z.2 z.1) by fun_prop)
        continuous_const).measurableSet
    exact (hF.comp measurable_snd).indicator hset
  calc
    _ = ∫⁻ ω, ∫⁻ v in ball (0 : Space n) ρ, F (ω + v) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := (volume : Measure (Space n)).restrict (ball 0 ρ))
        (ν := OAI.Analysis.Fourier.Restriction.sphereMeasure n) hm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ ξ, G (ω, ξ) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      rw [lintegral_ball_add, ← lintegral_indicator measurableSet_ball]
    _ = ∫⁻ ξ, ∫⁻ ω, G (ω, ξ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (ν := (volume : Measure (Space n))) hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro ξ
      have he : (fun ω ↦ G (ω, ξ)) = (ball ξ ρ).indicator (fun _ ↦ F ξ) := by
        funext ω
        dsimp [G]
        have hh : ξ ∈ ball ω ρ ↔ ω ∈ ball ξ ρ := by simp only [mem_ball, dist_comm]
        by_cases hw : ω ∈ ball ξ ρ
        · simp only [indicator_of_mem hw, indicator_of_mem (hh.mpr hw)]
        · simp only [indicator_of_notMem hw, indicator_of_notMem (mt hh.mp hw)]
      rw [he, lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Thickening ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def sphericalAnnulus {n : ℕ} (δ : ℝ) : Set (Space n) := {x | |‖x‖ - 1| ≤ δ}
theorem measurableSet_sphericalAnnulus {n : ℕ} (δ : ℝ) : MeasurableSet (sphericalAnnulus (n := n) δ) := by
  exact (isClosed_le (show Continuous (fun x : Space n ↦ |‖x‖ - 1|) by fun_prop)
    continuous_const).measurableSet
theorem sphere_thickening_energy {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℝ≥0∞,
      Measurable F → ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, F ξ) ≤
        ∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  obtain ⟨c, hc, Hc⟩ := sphere_neighborhood_mass_lower hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF
  rw [sphere_ball_average_identity hF]
  calc
    _ = ∫⁻ ξ in sphericalAnnulus δ, F ξ * ENNReal.ofReal (c * δ ^ (n - 1)) := by
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      exact mul_comm _ _
    _ ≤ ∫⁻ ξ in sphericalAnnulus δ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ (2 * δ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_sphericalAnnulus δ)] with ξ hξ
      exact mul_le_mul' le_rfl (Hc δ hδ hδhalf ξ hξ)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ThinNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphere_thickening_norm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ (F : Space n → ℂ), Measurable F → ∀ p : ℝ, 0 < p → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_energy hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF p hp B hB
  have H := HC δ hδ hδhalf (fun ξ ↦ ‖F ξ‖ₑ ^ p) (hF.enorm.pow_const p)
  have Hup : (∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      B ^ p * volume (ball (0 : Space n) (2 * δ)) := by
    calc
      _ ≤ ∫⁻ _v in ball (0 : Space n) (2 * δ), B ^ p := by
        apply lintegral_mono
        intro v
        change (∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B ^ p
        have hm : AEStronglyMeasurable (fun ω ↦ F (ω + v)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
          (hF.comp (measurable_id.add_const v)).aestronglyMeasurable
        rw [OAI.Analysis.Fourier.BochnerRiesz.lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow (hB v) hp.le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hA0 : ENNReal.ofReal (c * δ ^ (n - 1)) ≠ 0 := by positivity
  have HI : (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p) ≤
      ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p := by
    calc
      _ = (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (B ^ p * volume (ball (0 : Space n) (2 * δ))) := mul_le_mul' le_rfl (H.trans Hup)
      _ = _ := by ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow HI (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ThinScale ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem inverse_ofReal_positive {a : ℝ} (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ := by
  have H := ENNReal.ofReal_rpow_of_pos ha (p := -1)
  simpa only [ENNReal.rpow_neg_one, Real.rpow_neg_one] using H
theorem thin_annulus_scale {n : ℕ} (hn : 1 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ)) =
      (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) * ENNReal.ofReal δ := by
  rw [inverse_ofReal_positive (by positivity),
    Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * δ)]
  simp only [Space, finrank_euclideanSpace_fin]
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : (c * δ ^ (n - 1))⁻¹ * (2 * δ) ^ n = (2 ^ n / c) * δ := by
    rw [mul_pow, hp]
    field_simp
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by positivity)]
  ring
theorem thin_annulus_norm_of_translated_sphere_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℂ,
      Measurable F → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        A * ENNReal.ofReal δ ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_norm hn
  let A := (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) ^ (1 / p)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne)
  refine ⟨A, hA, ?_⟩
  intro δ hδ hδhalf F hF B hB
  have H := HC δ hδ hδhalf F hF p hp B hB
  rwa [thin_annulus_scale hn hc hδ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.ThinLocal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_thin_annulus (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (volume.restrict (sphericalAnnulus δ)) ≤
      C * ENNReal.ofReal δ ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  obtain ⟨A, hA, HA⟩ := thin_annulus_norm_of_translated_sphere_bound (by omega : 1 ≤ n) hp
  obtain ⟨B, hB, HB⟩ := localSmoothing_local_restriction_translated hls hn hε
  refine ⟨A * B, ENNReal.mul_ne_top hA hB, ?_⟩
  intro R hR f hfm hfi hfs δ hδ hδhalf
  have H := HA δ hδ hδhalf (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (continuous_angularFourier hfi).measurable
    (B * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (HB R hR f hfm hfi hfs)
  convert H using 1 ; ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Annulus ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_annulus_width {R : ℝ} (hR : 1 ≤ R) :
    0 < (2 * R)⁻¹ ∧ (2 * R)⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 2 * R)).mpr
    nlinarith
theorem sphericalAnnulus_subset_closedBall {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1) :
    sphericalAnnulus (n := n) δ ⊆ closedBall 0 2 := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right]
  change |‖ξ‖ - 1| ≤ δ at hξ
  have H := (abs_le.mp hξ).2
  linarith
theorem localizedFourierKernel_zero_off_annulus {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (hω : ‖ω‖ = 1)
    (hξ : ξ ∉ sphericalAnnulus ((2 * R)⁻¹)) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hs, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hd : |‖ξ‖ - 1| ≤ ‖ω - ξ‖ := by
    simpa only [hω, norm_sub_rev] using abs_norm_sub_norm_le ξ ω
  have hx : (2 * R)⁻¹ < |‖ξ‖ - 1| := by
    simpa only [sphericalAnnulus, Set.mem_ofPred_eq, not_le] using hξ
  have he : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have H := mul_lt_mul_of_pos_left (hx.trans_le hd) hR
  rw [he] at H
  linarith
theorem localizedFourierKernel_annulus_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ in sphericalAnnulus ((2 * R)⁻¹),
          localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [localizedFourierKernel_reconstruction hf u hR z ω]
  congr 1
  rw [← integral_indicator (measurableSet_sphericalAnnulus _)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ : ξ ∈ sphericalAnnulus ((2 * R)⁻¹)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, localizedFourierKernel_zero_off_annulus u hs hR z ω ξ hω hξ,
      zero_mul]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FiniteFourier ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem measurable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) :
    Measurable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) := by
  exact measurable_from_prod_countable_right (fun i ↦ (continuous_angularFourier (hg i)).measurable)
theorem integrable_finite_fourier {n N : ℕ} (g : Fin N → Space n → ℂ)
    (hg : ∀ i, Integrable (g i)) (ν : Measure (Space n)) [IsFiniteMeasure ν] :
    Integrable (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2) (Measure.count.prod ν) := by
  let M : ℝ := ∑ i, ∫ x, ‖g i x‖
  apply (integrable_const M).mono' (measurable_finite_fourier g hg).aestronglyMeasurable
  filter_upwards [] with p
  exact (norm_angularFourier_le_integral_norm (g p.1) p.2).trans
    (Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, ‖g i x‖)
      (fun i _ ↦ integral_nonneg (fun x ↦ norm_nonneg (g i x))) (Finset.mem_univ p.1))
theorem integralKernel_finite_sum {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (ν : Measure (Space n)) [IsFiniteMeasure ν]
    {f : Fin N × Space n → ℂ} (hf : Integrable f (Measure.count.prod ν)) (ω : Space n) :
    integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f ω =
      ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * f (i, ξ) ∂ν := by
  have hi := integrable_kernel_mul (Measure.count.prod ν)
    (measurable_indexedLocalizedKernel u hR z) (norm_indexedLocalizedKernel_le u hu hR z) hf ω
  rw [integralKernel, integral_prod _ hi]
  simp only [integral_count, indexedLocalizedKernel]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Partition ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_balls_disjoint {n N : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (z : Fin N → Space n)
    (hsep : ∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) :
    Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) := by
  intro i j hij
  have hN : 2 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ 16 * n := by omega
  have hpowR : R ≤ R ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR hD
  have hpowN : (N : ℝ) ≤ (N : ℝ) ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hD
  have hdist : 2 * R ≤ dist (z i) (z j) := by
    apply le_trans _ (hsep i j hij)
    nlinarith [mul_le_mul hpowR hpowN (by linarith : (0 : ℝ) ≤ N) (by positivity : 0 ≤ R ^ (16 * n))]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have H := dist_triangle (z i) x (z j)
  have hxi' : dist (z i) x < R := by simpa only [mem_ball, dist_comm] using hxi
  have hxj' : dist x (z j) < R := hxj
  linarith
theorem sum_ball_indicators_eq {n N : ℕ} (z : Fin N → Space n) (R : ℝ)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    (f : Space n → ℂ) (hs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) (x : Space n) :
    ∑ i, (ball (z i) R).indicator f x = f x := by
  classical
  by_cases hex : ∃ i, x ∈ ball (z i) R
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi f
    · intro j hj hji
      exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi) f
    · simp
  · have hh : ∀ i, x ∉ ball (z i) R := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), Finset.sum_const_zero, hs x hh]
theorem sum_indicator_enorm_rpow_le {X : Type*} {N : ℕ} (s : Fin N → Set X)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) (f : X → ℂ)
    {p : ℝ} (hp : 0 < p) (x : X) :
    ∑ i, ‖(s i).indicator f x‖ₑ ^ p ≤ ‖f x‖ₑ ^ p := by
  classical
  by_cases hex : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj hji
      rw [indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi), enorm_zero,
        ENNReal.zero_rpow_of_pos hp]
    · simp
  · have hh : ∀ i, x ∉ s i := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), enorm_zero, ENNReal.zero_rpow_of_pos hp,
      Finset.sum_const_zero]
    exact bot_le
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.SmoothInverse ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem exists_schwartz_angularInverse_pair {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ u : SchwartzMap (Space n) ℂ, (u : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ ∧
      ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = χ ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_, ?_⟩
  · funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  · intro ξ
    have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    conv_lhs => rw [← he]
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
    change (𝓕 (𝓕⁻ g) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    change χ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = χ ξ
    rw [he]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeightedPhase ===
section
open _root_.MeasureTheory Set Filter
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem weighted_small_phase_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w θ : X → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x) (hθ : Measurable θ)
    (hsmall : ∀ x, w x ≠ 0 → |θ x| ≤ 1 / 4) :
    (∫ x, w x ∂μ) / 2 ≤ ‖∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ‖ := by
  have hm : AEStronglyMeasurable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    exact (((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  have hi : Integrable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    apply hw.mono' hm
    filter_upwards [] with x
    simp [Complex.norm_exp, abs_of_nonneg (hw0 x)]
  have hl (x : X) : (1 / 2 : ℝ) * w x ≤
      (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re := by
    by_cases hx : w x = 0
    · simp [hx]
    · have hb := abs_le.mp (hsmall x hx)
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ x)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (θ x) := by nlinarith
      have he : (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re =
          Real.cos (θ x) * w x := by simp [Complex.mul_re, Complex.exp_re]
      rw [he]
      exact mul_le_mul_of_nonneg_right hcos (hw0 x)
  calc
    _ = ∫ x, (1 / 2 : ℝ) * w x ∂μ := by rw [integral_const_mul]; ring
    _ ≤ ∫ x, (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re ∂μ :=
      integral_mono (hw.const_mul _) hi.re hl
    _ = (∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Cutoff ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_cutoff_exists (n : ℕ) :
    ∃ u : SchwartzMap (Space n) ℂ, ∃ c : ℝ, 0 < c ∧
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) ∧
      (∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) ∧
      (∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) ∧
      (∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let χ : Space n → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχs : Function.support χ = Function.support b := by
    ext ξ
    simp only [Function.mem_support, χ, ne_eq, Complex.ofReal_eq_zero]
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχs]
    exact b.hasCompactSupport
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hbp : 0 < ∫ ξ, b ξ := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg' hbi).mpr
    rw [b.support_eq]
    exact measure_ball_pos volume _ (by norm_num [b])
  obtain ⟨u, hu, hFu⟩ := exists_schwartz_angularInverse_pair hχ hχc
  let N : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨u, N * (∫ ξ, b ξ) / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hphase : ∀ ξ, b ξ ≠ 0 → |inner ℝ x ξ| ≤ 1 / 4 := by
      intro ξ hξ
      have hb : ‖ξ‖ < 1 / 8 := by
        have : ξ ∈ Function.support b := hξ
        rw [b.support_eq] at this
        simpa only [b, mem_ball, dist_zero_right] using this
      calc
        _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 1 / 4 := by linarith
    have H := weighted_small_phase_lower hbi b.nonneg'
      (show Measurable (fun ξ : Space n ↦ inner ℝ x ξ) by fun_prop) hphase
    have hxU := congrFun hu x
    rw [hxU, OAI.Analysis.Fourier.LocalSmoothing.angularInverse, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    change N * (∫ ξ, b ξ) / 2 ≤ N * ‖∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * (b ξ : ℂ)‖
    nlinarith
  · intro ξ
    rw [hFu]
    simp only [χ, Complex.star_def, Complex.conj_ofReal]
  · intro ξ
    rw [hFu]
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one (x := ξ)
  · intro ξ hξ
    rw [hFu]
    have hb : b ξ = 0 := b.zero_of_le_dist (by simpa only [b, dist_zero_right] using hξ)
    simp only [χ, hb, Complex.ofReal_zero]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Pieces ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ) (R : ℝ)
    (z : Space n) (f : Space n → ℂ) : Space n → ℂ :=
  (ball 0 R).indicator (fun x ↦ f (x + z) / u (R⁻¹ • x))
theorem measurable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (sparsePiece u R z f) := by
  apply Measurable.indicator _ measurableSet_ball
  exact (hf.comp (measurable_id.add_const z)).div (u.continuous.measurable.comp (by fun_prop))
theorem sparsePiece_support {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) (f : Space n → ℂ) (x : Space n) (hx : R < ‖x‖) :
    sparsePiece u R z f x = 0 := by
  exact indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using hx.le) _
theorem norm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖sparsePiece u R z f x‖ ≤ c⁻¹ * ‖(ball 0 R).indicator (fun x ↦ f (x + z)) x‖ := by
  by_cases hx : x ∈ ball (0 : Space n) R
  · have hx' : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hunit : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by linarith)
    have hux := hu _ hunit
    have hpos : 0 < ‖u (R⁻¹ • x)‖ := hc.trans_le hux
    rw [sparsePiece, indicator_of_mem hx, indicator_of_mem hx, norm_div, div_eq_mul_inv, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hux) (norm_nonneg _)
  · rw [sparsePiece, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, mul_zero]
theorem sparsePiece_recover {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    sparsePiece u R z f (x - z) * u (R⁻¹ • (x - z)) = (ball z R).indicator f x := by
  by_cases hx : x ∈ ball z R
  · have hx' : x - z ∈ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    have hunit : ‖R⁻¹ • (x - z)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      apply (inv_mul_le_iff₀ hR).mpr
      have hxnorm : ‖x - z‖ < R := by simpa only [mem_ball, dist_zero_right] using hx'
      simpa only [mul_one] using hxnorm.le
    have hne : u (R⁻¹ • (x - z)) ≠ 0 := norm_pos_iff.mp (hc.trans_le (hu _ hunit))
    rw [sparsePiece, indicator_of_mem hx', indicator_of_mem hx, sub_add_cancel,
      div_mul_cancel₀ _ hne]
  · have hx' : x - z ∉ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    rw [sparsePiece, indicator_of_notMem hx', indicator_of_notMem hx, zero_mul]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.PieceNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (sparsePiece u R z f) := by
  have ht : Integrable (fun x ↦ f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  have hi : Integrable ((ball (0 : Space n) R).indicator (fun x ↦ f (x + z))) :=
    ht.indicator measurableSet_ball
  apply (hi.norm.const_mul c⁻¹).mono' (measurable_sparsePiece u R z hfm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_sparsePiece_le u hc hR hu z f)
theorem sparsePiece_indicator_translate {n : ℕ} (R : ℝ) (z : Space n)
    (f : Space n → ℂ) (x : Space n) :
    (ball (0 : Space n) R).indicator (fun y ↦ f (y + z)) x =
      (ball z R).indicator f (x + z) := by
  have he : x ∈ ball (0 : Space n) R ↔ x + z ∈ ball z R := by
    simp only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  by_cases hx : x ∈ ball (0 : Space n) R
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (he.mpr h))]
theorem eLpNorm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (sparsePiece u R z f) p volume ≤
      ENNReal.ofReal c⁻¹ * eLpNorm ((ball z R).indicator f) p volume := by
  let g := (ball (0 : Space n) R).indicator (fun x ↦ f (x + z))
  have hg : Measurable g := (hf.comp (measurable_id.add_const z)).indicator measurableSet_ball
  have H : eLpNorm (sparsePiece u R z f) p volume ≤ eLpNorm ((c⁻¹ : ℂ) • g) p volume := by
    apply eLpNorm_mono_ae
    filter_upwards [] with x
    simpa only [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, g] using norm_sparsePiece_le u hc hR hu z f x
  have he : eLpNorm g p volume = eLpNorm ((ball z R).indicator f) p volume := by
    have htranslate : g = ((ball z R).indicator f) ∘ (fun x ↦ x + z) := by
      funext x
      exact sparsePiece_indicator_translate R z f x
    rw [htranslate]
    exact eLpNorm_comp_measurePreserving (hf.indicator measurableSet_ball).aestronglyMeasurable (measurePreserving_add_right volume z)
  rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, he] at H
  exact H
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.PartitionNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem finite_rpow_bound {N : ℕ} (a b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (h : ∀ i, a i ≤ D * b i) :
    (∑ i, a i ^ p) ^ (1 / p) ≤ D * (∑ i, b i ^ p) ^ (1 / p) := by
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
theorem disjoint_indicator_Lp_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} (s : Fin N → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  have hi (i : Fin N) : eLpNorm ((s i).indicator f) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖(s i).indicator f x‖ₑ ^ p ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [← MeasureTheory.lintegral_finsetSum _ (fun i _ ↦ (hf.indicator (hs i)).enorm.pow_const p),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact lintegral_mono (sum_indicator_enorm_rpow_le s hd f hp)
theorem sparsePiece_Lp_sum_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (∑ i, eLpNorm (sparsePiece u R (z i) f) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
      ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal p) volume := by
  apply (finite_rpow_bound _ _ (ENNReal.ofReal c⁻¹) hp
    (fun i ↦ eLpNorm_sparsePiece_le u hc hR hu (z i) hf _)).trans
  exact mul_le_mul' le_rfl (disjoint_indicator_Lp_sum_le volume (fun i ↦ ball (z i) R)
    (fun _ ↦ measurableSet_ball) hd hf hp)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Identity ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sparse_annulus_measure_le {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    volume (sphericalAnnulus (n := n) ((2 * R)⁻¹)) ≤ volume (closedBall (0 : Space n) 2) := by
  exact measure_mono (sphericalAnnulus_subset_closedBall (by have := (sparse_annulus_width hR).2; linarith))
theorem sparse_annulus_finite {n : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    IsFiniteMeasure (volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (sparse_annulus_measure_le hR).trans_lt (measure_closedBall_lt_top)
theorem sparse_fourier_identity {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (hF : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hFs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (z : Fin N → Space n)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0)
    (ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      integralKernel (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹))))
        (indexedLocalizedKernel u R z)
        (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2) ω := by
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hg (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hrecover (i : Fin N) : (fun x ↦ g i (x - z i) * u (R⁻¹ • (x - z i))) = (ball (z i) R).indicator f := by
    funext x
    exact sparsePiece_recover u hc hR0 hu (z i) f x
  calc
    _ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i, (ball (z i) R).indicator f x) ω := by
      congr 1
      funext x
      exact (sum_ball_indicators_eq z R hd f hfs x).symm
    _ = ∑ i, OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (z i) R).indicator f) ω :=
      angularFourier_sum Finset.univ _ (fun i _ ↦ hfi.indicator measurableSet_ball) ω
    _ = ∑ i, (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hrecover i]
      exact localizedFourierKernel_annulus_reconstruction (hg i) u hFs hR0 (z i) ω hω
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∑ i, ∫ ξ, localizedFourierKernel u R (z i) ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g i) ξ ∂ν := by
      rw [Finset.smul_sum]
    _ = _ := by
      congr 1
      exact (integralKernel_finite_sum u hF hR0 z ν (integrable_finite_fourier g hg ν) ω).symm
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Input ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparse_input_norm (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : SchwartzMap (Space n) ℂ) (c : ℝ), 0 < c →
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) → ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      eLpNorm (fun p : Fin N × Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (sparsePiece u R (z p.1) f) p.2)
        (ENNReal.ofReal (restrictionInputExponent n))
        (Measure.count.prod (volume.restrict (sphericalAnnulus ((2 * R)⁻¹)))) ≤
      C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) *
        ENNReal.ofReal (R ^ ε) * ENNReal.ofReal c⁻¹ *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨C, hC, HC⟩ := localSmoothing_thin_annulus hls hn hε
  refine ⟨C, hC, ?_⟩
  intro u c hc hu N R hR z hd f hfm hfi
  let g (i : Fin N) := sparsePiece u R (z i) f
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  have hR0 : 0 < R := by linarith
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hgm (i : Fin N) : Measurable (g i) := measurable_sparsePiece u R (z i) hfm
  have H := eLpNorm_finite_family_bound ν (measurable_finite_fourier g hgi) hp
    (fun i ↦ eLpNorm (g i) (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε))
    (fun i ↦ HC R hR (g i) (hgm i) (hgi i) (sparsePiece_support u R (z i) f)
      ((2 * R)⁻¹) (sparse_annulus_width hR).1 (sparse_annulus_width hR).2)
  apply H.trans
  calc
    _ ≤ (C * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε)) *
        (ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) :=
      mul_le_mul' le_rfl (sparsePiece_Lp_sum_le u hc hR0 hu z hd hfm hp)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.FromLocal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparse_restriction_indexed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ f : Space n → ℂ, Measurable f → Integrable f →
      (∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  obtain ⟨u, c, hc, hu, hr, hF, hFs⟩ := sparse_cutoff_exists n
  obtain ⟨hp, hp2⟩ := restrictionInputExponent_bounds hn
  let V := volume (closedBall (0 : Space n) 2)
  have hV : V ≠ ⊤ := (measure_closedBall_lt_top).ne
  obtain ⟨A, hA, HA⟩ := sparse_integralKernel_bound hn u hF hr hFs hp hp2 hV
  obtain ⟨B, hB, HB⟩ := localSmoothing_sparse_input_norm hls hn hε
  let t : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  let C := ENNReal.ofReal t * A * B * ENNReal.ofReal c⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) hB) ENNReal.ofReal_ne_top, ?_⟩
  intro N R hR z hsep f hfm hfi hfs
  let ν := volume.restrict (sphericalAnnulus (n := n) ((2 * R)⁻¹))
  have : IsFiniteMeasure ν := sparse_annulus_finite hR
  let g (i : Fin N) := sparsePiece u R (z i) f
  let G : Fin N × Space n → ℂ := fun p ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (g p.1) p.2
  let T := integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) G
  have hR0 : 0 < R := by linarith
  have hgi (i : Fin N) : Integrable (g i) := integrable_sparsePiece u hc hR0 hu (z i) hfm hfi
  have hGm : Measurable G := measurable_finite_fourier g hgi
  have hGi : Integrable G (Measure.count.prod ν) := integrable_finite_fourier g hgi ν
  have hd := sparse_balls_disjoint hn hR z hsep
  have Hop := HA N R hR z hsep ν inferInstance Measure.restrict_le_self
    (by simpa only [ν, Measure.restrict_apply_univ] using sparse_annulus_measure_le (n := n) hR) G hGm hGi
  have Hin := HB u c hc hu N R hR z hd f hfm hfi
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] fun ω ↦ t • T ω := by
    filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact sparse_fourier_identity u hc hR hu hF hFs z hd hfm hfi hfs ω hω
  have hscale : ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
      ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) ≤ 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul hR0.le, show R * (2 * R)⁻¹ = (1 / 2 : ℝ) by field_simp]
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 / restrictionInputExponent n)
  rw [eLpNorm_congr_ae heq]
  change eLpNorm (t • T) (ENNReal.ofReal (restrictionInputExponent n)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos ht]
  calc
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        eLpNorm G (ENNReal.ofReal (restrictionInputExponent n)) (Measure.count.prod ν)) :=
      mul_le_mul' le_rfl Hop
    _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
        (B * ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
          ENNReal.ofReal c⁻¹ * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl Hin)
    _ = (C * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume) *
        (ENNReal.ofReal R ^ (1 / restrictionInputExponent n) *
          ENNReal.ofReal ((2 * R)⁻¹) ^ (1 / restrictionInputExponent n)) := by dsimp [C]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul' le_rfl hscale
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Sparse.Bound ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem localSmoothing_sparseFourierBound (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      SparseFourierBound n (ENNReal.ofReal (restrictionInputExponent n)) ε (16 * n) C := by
  classical
  obtain ⟨C, hC, HC⟩ := localSmoothing_sparse_restriction_indexed hls hn hε
  refine ⟨C, hC, ?_⟩
  intro R hR T hsep f hfm hfi hfs
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let z : Fin T.card → Space n := fun i ↦ (e i).val
  refine HC T.card R hR z ?_ f hfm hfi ?_
  · intro i j hij
    apply hsep (z i) (e i).property (z j) (e j).property
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro x hx
    apply hfs x
    intro y hy
    have H := hx (T.equivFin ⟨y, hy⟩)
    simpa only [z, e, Equiv.symm_apply_apply] using H
theorem localSmoothing_global_restriction (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) (hqc : q < restrictionInputExponent n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Space n → ℂ, Integrable f →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * eLpNorm f (ENNReal.ofReal q) volume := by
  exact sparse_bound_implies_restriction hq hqc (by omega : 0 < 16 * n)
    (fun ε hε ↦ localSmoothing_sparseFourierBound hls hn hε)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.LocalSmoothing ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem restriction_dual_exponent {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s) :
    1 < s ∧ 1 ≤ s / (s - 1) ∧ s / (s - 1) < restrictionInputExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 < s := by have := (OAI.MeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs; linarith
  refine ⟨hs1, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < s - 1)).mpr
    linarith
  · unfold restrictionInputExponent
    apply (div_lt_div_iff₀ (by linarith : 0 < s - 1) (by linarith : 0 < (n : ℝ) + 1)).mpr
    have H : 2 * (n : ℝ) < s * ((n : ℝ) - 1) := by
      apply (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp
      exact hs
    nlinarith
theorem localSmoothing_sphericalRestrictionConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  apply sphericalRestriction_of_diagonal
  intro n hn s hs
  obtain ⟨hs1, hq1, hqc⟩ := restriction_dual_exponent hn hs
  obtain ⟨C, hC, HC⟩ := localSmoothing_global_restriction hls hn hq1 hqc
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := (sphericalExtension_bound_of_restriction hs1 hC (fun f hf _ ↦ HC f hf) hg).2
  apply H.trans
  apply mul_le_mul' _ le_rfl
  calc
    C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ ENNReal.ofReal (C.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
theorem localSmoothing_kakeyaMaximalConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture :=
  OAI.MeasureTheory.Kakeya.restriction_implies_kakeyaMaximal (localSmoothing_sphericalRestrictionConjecture hls)
theorem localSmoothing_kakeyaConjecture (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing) :
    OAI.MeasureTheory.Kakeya.KakeyaConjecture :=
  OAI.MeasureTheory.Kakeya.kakeyaMaximal_implies_kakeya (localSmoothing_kakeyaMaximalConjecture hls)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Main ===
section
open OAI.Analysis.Fourier
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem kakeya_maximal : KakeyaMaximalConjecture :=
  Restriction.localSmoothing_kakeyaMaximalConjecture LocalSmoothing.euclidean_local_smoothing
theorem kakeya : KakeyaConjecture :=
  kakeyaMaximal_implies_kakeya kakeya_maximal
end OAI.MeasureTheory.Kakeya
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m22 : Prop := OAI.Analysis.PDE.Green.energyComplexTime OAI.Analysis.Fourier.WavePackets.packetParameterOne = 1
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m22
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → OAI.LS_SM.m17 → OAI.LS_SM.m18 → OAI.LS_SM.m19 → OAI.LS_SM.m20 → OAI.LS_SM.m21 → OAI.LS_SM.m22 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
