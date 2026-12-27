import OMAReductions.R_mo_452181_R3_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see mo-452181.R3. -/


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal symmDiff

noncomputable section

namespace OAI.NatExt

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  (T : X → X) (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ)

private lemma standardBorel_of_compact_metrizable : StandardBorelSpace X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SecondCountableTopology X := inferInstance
  have : CompleteSpace X := inferInstance
  exact inferInstance

lemma measurable_iter (hT : Measurable T) (n : ℕ) : Measurable (T^[n]) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => rw [Function.iterate_succ']; exact hT.comp ih

private def stepKernel : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X) X := fun n =>
  let : StandardBorelSpace X := standardBorel_of_compact_metrizable (X := X)
  (condDistrib (id : X → X) T μ).comap (fun f => f ⟨n, by simp⟩) (measurable_pi_apply _)

private instance stepKernel_markov (n : ℕ) : IsMarkovKernel (stepKernel μ T n) := by
  unfold stepKernel
  have : StandardBorelSpace X := standardBorel_of_compact_metrizable (X := X)
  infer_instance

private def trajLaw : Measure (ℕ → X) :=
  Kernel.trajMeasure μ (stepKernel μ T)

private instance trajLaw_prob : IsProbabilityMeasure (trajLaw μ T) := by
  unfold trajLaw; infer_instance

private lemma condDistrib_step_eq (hmp : MeasurePreserving T μ μ) :
    let : StandardBorelSpace X := standardBorel_of_compact_metrizable (X := X)
    μ ⊗ₘ condDistrib (id : X → X) T μ = μ.map (fun y => (T y, y)) := by
  let : StandardBorelSpace X := standardBorel_of_compact_metrizable (X := X)
  have h : μ.map T ⊗ₘ condDistrib (id : X → X) T μ = μ.map (fun y => (T y, y)) :=
    compProd_map_condDistrib (μ := μ) (X := T) (Y := id) measurable_id.aemeasurable
  rwa [hmp.map_eq] at h

/-- Distribution of the first `k + 1` coordinates of `trajLaw` equals
`y ↦ (T^[k] y, T^[k - 1] y, ..., T^0 y)` pushed forward from `μ`. -/
private lemma trajLaw_map_frestrictLe (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ) (k : ℕ) :
    (trajLaw μ T).map (Preorder.frestrictLe k) =
      μ.map (fun y (i : Finset.Iic k) => T^[k - i.val] y) := by
  have hTm : Measurable T := hTcont.measurable
  induction k with
  | zero =>
    have h1 : (trajLaw μ T).map (Preorder.frestrictLe 0) =
        μ.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => X)).symm := by
      rw [trajLaw, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    refine h1.trans ?_
    apply congrArg (fun f : X → ∀ i : Finset.Iic 0, X => μ.map f)
    funext y i
    cases i with
    | mk v hv =>
      have : v = 0 := by simpa using hv
      subst this
      rfl
  | succ k ih =>
    let : StandardBorelSpace X := standardBorel_of_compact_metrizable (X := X)
    have hrec := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => X) (μ₀ := μ) (κ := stepKernel μ T) (a := k)
    change (trajLaw μ T).map (Preorder.frestrictLe k) ⊗ₘ stepKernel μ T k =
      (trajLaw μ T).map (fun x => (Preorder.frestrictLe k x, x (k + 1))) at hrec
    let glue : (∀ i : Finset.Iic k, X) × X → (∀ i : Finset.Iic (k + 1), X) :=
      fun p i => if h : i.val ≤ k then p.1 ⟨i.val, Finset.mem_Iic.mpr h⟩ else p.2
    have hglue_meas : Measurable glue := by
      refine measurable_pi_lambda _ fun i => ?_
      by_cases h : i.val ≤ k
      · simp only [glue, dif_pos h]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [glue, dif_neg h]
        exact measurable_snd
    have hglue_comp : (fun x : ℕ → X => glue (Preorder.frestrictLe k x, x (k + 1))) =
        Preorder.frestrictLe (k + 1) := by
      funext x i
      by_cases h : i.val ≤ k
      · simp only [glue, dif_pos h]; rfl
      · have heq : i.val = k + 1 := by
          have := Finset.mem_Iic.mp i.property; omega
        simp only [glue, dif_neg h]
        change x (k + 1) = x i.val
        rw [heq]
    have hstep_lhs : (trajLaw μ T).map (Preorder.frestrictLe (k + 1)) =
        ((trajLaw μ T).map (Preorder.frestrictLe k) ⊗ₘ stepKernel μ T k).map glue := by
      rw [hrec, Measure.map_map hglue_meas ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply _))]
      exact congrArg (fun f => (trajLaw μ T).map f) hglue_comp.symm
    rw [hstep_lhs, ih]
    let φ : X → ∀ i : Finset.Iic k, X := fun y i => T^[k - i.val] y
    have hφ_meas : Measurable φ := measurable_pi_lambda _ fun i => measurable_iter T hTm _
    let ψ : X → ∀ i : Finset.Iic (k + 1), X := fun y i => T^[k + 1 - i.val] y
    have hψ_meas : Measurable ψ := measurable_pi_lambda _ fun i => measurable_iter T hTm _
    ext s hs
    rw [Measure.map_apply hglue_meas hs, Measure.compProd_apply (hglue_meas hs),
      Measure.map_apply hψ_meas hs]
    rw [lintegral_map _ hφ_meas]
    · have heq_kern : ∀ y : X, stepKernel μ T k (φ y) {z | (φ y, z) ∈ glue ⁻¹' s} =
          condDistrib (id : X → X) T μ y {z | (y, z) ∈ (fun p : X × X => glue (φ p.1, p.2)) ⁻¹' s} := by
        intro y
        have hfk : (φ y) ⟨k, by simp⟩ = y := by simp [φ]
        change condDistrib (id : X → X) T μ ((φ y) ⟨k, by simp⟩) _ = _
        rw [hfk]
        rfl
      refine (lintegral_congr heq_kern).trans ?_
      have hgm : Measurable (fun p : X × X => glue (φ p.1, p.2)) :=
        hglue_meas.comp ((hφ_meas.comp measurable_fst).prodMk measurable_snd)
      have hcp : (μ ⊗ₘ condDistrib (id : X → X) T μ) ((fun p : X × X => glue (φ p.1, p.2)) ⁻¹' s) =
          ∫⁻ y, condDistrib (id : X → X) T μ y (Prod.mk y ⁻¹' ((fun p : X × X => glue (φ p.1, p.2)) ⁻¹' s)) ∂μ :=
        Measure.compProd_apply (hgm hs)
      change (∫⁻ y, condDistrib (id : X → X) T μ y (Prod.mk y ⁻¹' ((fun p : X × X => glue (φ p.1, p.2)) ⁻¹' s)) ∂μ) = _
      rw [← hcp, condDistrib_step_eq μ T hmp,
        Measure.map_apply (show Measurable (fun y : X => (T y, y)) from hTm.prodMk measurable_id) (hgm hs)]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      have hpair : glue (φ (T y), y) = ψ y := by
        funext i
        by_cases h : i.val ≤ k
        · simp only [glue, dif_pos h, φ, ψ]
          have : k + 1 - i.val = (k - i.val) + 1 := by omega
          rw [this, Function.iterate_succ_apply]
        · have heq : i.val = k + 1 := by
            have := Finset.mem_Iic.mp i.property; omega
          simp only [glue, dif_neg h, ψ, heq, Nat.sub_self, Function.iterate_zero, id_eq]
      change (glue (φ (T y), y) ∈ s) ↔ (ψ y ∈ s)
      rw [hpair]
    · exact Kernel.measurable_kernel_prodMk_left (hglue_meas hs)

private lemma trajLaw_map_coord (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ) (n : ℕ) :
    (trajLaw μ T).map (fun x => x n) = μ := by
  let evaln : (∀ i : Finset.Iic n, X) → X := fun f => f ⟨n, by simp⟩
  have hevaln : Measurable evaln := measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n)
  have h1 := congrArg (fun ρ => ρ.map evaln) (trajLaw_map_frestrictLe μ T hTcont hmp n)
  have hl : ((trajLaw μ T).map (Preorder.frestrictLe n)).map evaln =
      (trajLaw μ T).map (fun x => x n) :=
    Measure.map_map hevaln (Preorder.measurable_frestrictLe n)
  have hr : (μ.map (fun y (i : Finset.Iic n) => T^[n - i.val] y)).map evaln = μ := by
    rw [Measure.map_map hevaln (measurable_pi_lambda _ fun i => measurable_iter T hTcont.measurable _)]
    have h2 : (evaln ∘ fun y (i : Finset.Iic n) => T^[n - i.val] y) = id := by
      funext y; simp [evaln]
    rw [h2, Measure.map_id]
  exact hl.symm.trans (h1.trans hr)

private lemma trajLaw_pair_eq (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ) (n : ℕ) :
    (trajLaw μ T).map (fun x => (x n, x (n + 1))) = μ.map (fun y => (T y, y)) := by
  have h1 := congrArg (fun ρ => ρ.map (fun f : ∀ i : Finset.Iic (n + 1), X =>
      (f ⟨n, by simp⟩, f ⟨n + 1, by simp⟩)))
    (trajLaw_map_frestrictLe μ T hTcont hmp (n + 1))
  have hsel : Measurable (fun f : ∀ i : Finset.Iic (n + 1), X =>
      (f ⟨n, by simp⟩, f ⟨n + 1, by simp⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [Measure.map_map hsel (Preorder.measurable_frestrictLe (n + 1)),
    Measure.map_map hsel (measurable_pi_lambda _ fun i => measurable_iter T hTcont.measurable _)] at h1
  have h2 : (fun y => (T^[n + 1 - n] y, T^[n + 1 - (n + 1)] y)) = fun y => (T y, y) := by
    funext y; simp
  exact h1.trans (congrArg (fun f => μ.map f) h2)

private def shiftFun (x : ℕ → X) : ℕ → X := fun n => x (n + 1)

private lemma measurable_shiftFun : Measurable (shiftFun (X := X)) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)

private lemma trajLaw_shift_preserving (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ) :
    MeasurePreserving (shiftFun (X := X)) (trajLaw μ T) (trajLaw μ T) := by
  have hTm : Measurable T := hTcont.measurable
  refine ⟨measurable_shiftFun, ?_⟩
  let C : Set (Set (ℕ → X)) := ⋃ k : ℕ, (fun E => Preorder.frestrictLe k ⁻¹' E) ''
    {E : Set (∀ i : Finset.Iic k, X) | MeasurableSet E}
  have hgen : MeasurableSpace.generateFrom C = MeasurableSpace.pi := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s hs
      rw [Set.mem_iUnion] at hs
      obtain ⟨k, E, hE, rfl⟩ := hs
      exact Preorder.measurable_frestrictLe k hE
    · refine iSup_le fun n => ?_
      rintro s ⟨E, hE, rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      rw [Set.mem_iUnion]
      refine ⟨n, (fun f : ∀ i : Finset.Iic n, X => f ⟨n, by simp⟩) ⁻¹' E,
        measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n) hE, rfl⟩
  have hpi : IsPiSystem C := by
    rintro s₁ hs₁ s₂ hs₂ _
    rw [Set.mem_iUnion] at hs₁ hs₂
    obtain ⟨k₁, E₁, hE₁, rfl⟩ := hs₁
    obtain ⟨k₂, E₂, hE₂, rfl⟩ := hs₂
    let K := max k₁ k₂
    let r₁ : (∀ i : Finset.Iic K, X) → (∀ i : Finset.Iic k₁, X) :=
      fun f i => f ⟨i.val, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.property) (le_max_left _ _))⟩
    let r₂ : (∀ i : Finset.Iic K, X) → (∀ i : Finset.Iic k₂, X) :=
      fun f i => f ⟨i.val, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.property) (le_max_right _ _))⟩
    have hr₁ : Measurable r₁ := measurable_pi_lambda _ fun i : Finset.Iic k₁ =>
      measurable_pi_apply (⟨i.val, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.property) (le_max_left _ _))⟩ : Finset.Iic K)
    have hr₂ : Measurable r₂ := measurable_pi_lambda _ fun i : Finset.Iic k₂ =>
      measurable_pi_apply (⟨i.val, Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp i.property) (le_max_right _ _))⟩ : Finset.Iic K)
    rw [Set.mem_iUnion]
    exact ⟨K, r₁ ⁻¹' E₁ ∩ r₂ ⁻¹' E₂, (hr₁ hE₁).inter (hr₂ hE₂), rfl⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ => Set.univ) hgen.symm hpi
    (Set.iUnion_const Set.univ) (fun _ => Set.mem_iUnion.mpr ⟨0, Set.univ, show MeasurableSet (Set.univ : Set (∀ i : Finset.Iic 0, X)) from MeasurableSet.univ, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  intro s hs
  rw [Set.mem_iUnion] at hs
  obtain ⟨k, E, hE, rfl⟩ := hs
  change MeasurableSet E at hE
  rw [Measure.map_apply measurable_shiftFun (Preorder.measurable_frestrictLe k hE)]
  let drop0 : (∀ i : Finset.Iic (k + 1), X) → (∀ i : Finset.Iic k, X) :=
    fun f i => f ⟨i.val + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.property) 1)⟩
  have hdrop_meas : Measurable drop0 := measurable_pi_lambda _ fun i : Finset.Iic k =>
    measurable_pi_apply (⟨i.val + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.property) 1)⟩ : Finset.Iic (k + 1))
  have hlhs : trajLaw μ T (shiftFun ⁻¹' (Preorder.frestrictLe k ⁻¹' E)) =
      ((trajLaw μ T).map (Preorder.frestrictLe (k + 1))) (drop0 ⁻¹' E) := by
    rw [Measure.map_apply (Preorder.measurable_frestrictLe (k + 1)) (hdrop_meas hE)]
    rfl
  have hrhs : trajLaw μ T (Preorder.frestrictLe k ⁻¹' E) =
      ((trajLaw μ T).map (Preorder.frestrictLe k)) E := by
    rw [Measure.map_apply (Preorder.measurable_frestrictLe k) hE]
  rw [hlhs, hrhs, trajLaw_map_frestrictLe μ T hTcont hmp (k + 1),
    trajLaw_map_frestrictLe μ T hTcont hmp k,
    Measure.map_apply (measurable_pi_lambda _ fun _ => measurable_iter T hTm _) (hdrop_meas hE),
    Measure.map_apply (measurable_pi_lambda _ fun _ => measurable_iter T hTm _) hE]
  congr 1
  ext y
  simp only [Set.mem_preimage, drop0]
  have : ∀ i : Finset.Iic k, k + 1 - (i.val + 1) = k - i.val := fun i => by omega
  simp_rw [this]

private def invLimitSet : Set (ℕ → X) := {x | ∀ n : ℕ, T (x (n + 1)) = x n}

private lemma measurableSet_invLimitSet (hTcont : Continuous T) : MeasurableSet (invLimitSet T) := by
  have heq : invLimitSet T = ⋂ n : ℕ, {x : ℕ → X | T (x (n + 1)) = x n} := by
    ext x; simp [invLimitSet]
  rw [heq]
  exact MeasurableSet.iInter fun n =>
    measurableSet_eq_fun (hTcont.measurable.comp (measurable_pi_apply (n + 1))) (measurable_pi_apply n)

private lemma trajLaw_invLimitSet_compl (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ) :
    trajLaw μ T (invLimitSet T)ᶜ = 0 := by
  have hcompl : (invLimitSet T)ᶜ = ⋃ n : ℕ, {x : ℕ → X | T (x (n + 1)) ≠ x n} := by
    ext x; simp [invLimitSet]
  rw [hcompl]
  refine measure_iUnion_null fun n => ?_
  have hs : MeasurableSet {p : X × X | T p.2 ≠ p.1} :=
    (measurableSet_eq_fun (hTcont.measurable.comp measurable_snd) measurable_fst).compl
  have he : trajLaw μ T {x : ℕ → X | T (x (n + 1)) ≠ x n} =
      ((trajLaw μ T).map (fun x => (x n, x (n + 1)))) {p : X × X | T p.2 ≠ p.1} := by
    rw [Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hs]
    rfl
  rw [he, trajLaw_pair_eq μ T hTcont hmp n,
    Measure.map_apply (show Measurable (fun y : X => (T y, y)) from hTcont.measurable.prodMk measurable_id) hs]
  have hempty : (fun y : X => (T y, y)) ⁻¹' {p : X × X | T p.2 ≠ p.1} = ∅ := by
    ext y; simp
  rw [hempty, measure_empty]

theorem exists_invertible_mixing_extension (hTcont : Continuous T) (hmp : MeasurePreserving T μ μ)
    (hmix : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => (μ (A ∩ T^[n] ⁻¹' B)).toReal)
        atTop (𝓝 ((μ A).toReal * (μ B).toReal))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (S : Ω ≃ᵐ Ω) (π : Ω → X),
      MeasurePreserving S ν ν ∧ Measurable π ∧ (∀ x, π (S x) = T (π x)) ∧
      ν.map π = μ ∧
      (∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n : ℕ => ν (A ∩ (⇑S)^[n] ⁻¹' B)) atTop (𝓝 (ν A * ν B))) := by
  let Ω := {x : ℕ → X // x ∈ invLimitSet T}
  let mΩ : MeasurableSpace Ω := Subtype.instMeasurableSpace
  have hΩ_meas : MeasurableSet (invLimitSet T) := measurableSet_invLimitSet T hTcont
  have hEmb : MeasurableEmbedding (Subtype.val : Ω → ℕ → X) :=
    MeasurableEmbedding.subtype_coe hΩ_meas
  let ν : Measure Ω := (trajLaw μ T).comap Subtype.val
  have hν_apply : ∀ s : Set Ω, MeasurableSet s → ν s = trajLaw μ T (Subtype.val '' s) :=
    fun s hs => Measure.comap_apply Subtype.val Subtype.val_injective hEmb.measurableSet_image' _ hs
  have hν_univ : ν Set.univ = 1 := by
    rw [hν_apply _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    have h1 := measure_add_measure_compl hΩ_meas (μ := trajLaw μ T)
    rw [trajLaw_invLimitSet_compl μ T hTcont hmp, add_zero, measure_univ] at h1
    exact h1
  haveI hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  -- Define `S` (forward = prepend `T x₀`) and `S.symm` (backward = shift left)
  let fwd : Ω → Ω := fun x => ⟨fun n => match n with | 0 => T (x.1 0) | k + 1 => x.1 k, by
    intro n
    cases n with
    | zero => rfl
    | succ k => exact x.2 k⟩
  let bwd : Ω → Ω := fun x => ⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩
  have hfwd_meas : Measurable fwd := by
    refine Measurable.subtype_mk (measurable_pi_lambda _ fun n => ?_)
    cases n with
    | zero => exact hTcont.measurable.comp ((measurable_pi_apply 0).comp measurable_subtype_coe)
    | succ k => exact (measurable_pi_apply k).comp measurable_subtype_coe
  have hbwd_meas : Measurable bwd := by
    refine Measurable.subtype_mk (measurable_pi_lambda _ fun n : ℕ => ?_)
    exact (measurable_pi_apply (n + 1)).comp (measurable_subtype_coe : Measurable (Subtype.val : Ω → ℕ → X))
  let S : Ω ≃ᵐ Ω :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => Subtype.ext (by funext n; rfl)
      right_inv := fun x => Subtype.ext (by
        funext n
        cases n with
        | zero => exact x.2 0
        | succ k => rfl)
      measurable_toFun := hfwd_meas
      measurable_invFun := hbwd_meas }
  have hS_symm_mp : MeasurePreserving S.symm ν ν := by
    refine ⟨S.symm.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply S.symm.measurable hs,
      hν_apply _ (S.symm.measurable hs), hν_apply _ hs]
    have himg : Subtype.val '' (S.symm ⁻¹' s) =
        shiftFun ⁻¹' (Subtype.val '' s) ∩ invLimitSet T := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hys, rfl⟩
        exact ⟨⟨⟨shiftFun y, fun n => hy (n + 1)⟩, hys, rfl⟩, hy⟩
      · rintro ⟨⟨⟨z, hz⟩, hzs, hzx⟩, hx⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have : S.symm ⟨x, hx⟩ = ⟨z, hz⟩ := Subtype.ext hzx.symm
        change S.symm ⟨x, hx⟩ ∈ s
        rwa [this]
    rw [himg]
    have hnull : trajLaw μ T ((shiftFun ⁻¹' (Subtype.val '' s)) \ invLimitSet T) = 0 :=
      measure_mono_null (Set.diff_subset_compl _ _) (trajLaw_invLimitSet_compl μ T hTcont hmp)
    have heq_m : trajLaw μ T (shiftFun ⁻¹' (Subtype.val '' s) ∩ invLimitSet T) =
        trajLaw μ T (shiftFun ⁻¹' (Subtype.val '' s)) := by
      have h1 := measure_inter_add_diff (shiftFun ⁻¹' (Subtype.val '' s)) hΩ_meas (μ := trajLaw μ T)
      rw [hnull, add_zero] at h1
      exact h1
    rw [heq_m]
    exact (trajLaw_shift_preserving μ T hTcont hmp).measure_preimage
      (hEmb.measurableSet_image.mpr hs).nullMeasurableSet
  have hS_mp : MeasurePreserving S ν ν := by
    refine ⟨S.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply S.measurable hs]
    have hpre : S ⁻¹' s = S.symm ⁻¹' (S.symm ⁻¹' s) → True := fun _ => trivial
    have := hS_symm_mp.measure_preimage (S.measurable hs).nullMeasurableSet
    rw [show S.symm ⁻¹' (S ⁻¹' s) = s by ext x; simp] at this
    exact this.symm
  -- Coordinate projections `π_k x = x.1 k`
  let πk (k : ℕ) : Ω → X := fun x => x.1 k
  have hπk_meas (k : ℕ) : Measurable (πk k) := (measurable_pi_apply k).comp measurable_subtype_coe
  have hπk_law (k : ℕ) : ν.map (πk k) = μ := by
    ext E hE
    rw [Measure.map_apply (hπk_meas k) hE, hν_apply _ (hπk_meas k hE)]
    have himg : Subtype.val '' (πk k ⁻¹' E) = ((fun x : ℕ → X => x k) ⁻¹' E) ∩ invLimitSet T := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hye, rfl⟩; exact ⟨hye, hy⟩
      · rintro ⟨hxe, hx⟩; exact ⟨⟨x, hx⟩, hxe, rfl⟩
    rw [himg]
    have hnull : trajLaw μ T (((fun x : ℕ → X => x k) ⁻¹' E) \ invLimitSet T) = 0 :=
      measure_mono_null (Set.diff_subset_compl _ _) (trajLaw_invLimitSet_compl μ T hTcont hmp)
    have h1 := measure_inter_add_diff ((fun x : ℕ → X => x k) ⁻¹' E) hΩ_meas (μ := trajLaw μ T)
    rw [hnull, add_zero] at h1
    rw [h1, ← Measure.map_apply (measurable_pi_apply k) hE, trajLaw_map_coord μ T hTcont hmp k]
  have hπ_comm : ∀ x : Ω, πk 0 (S x) = T (πk 0 x) := fun _ => rfl
  have hπ_iter : ∀ (n : ℕ) (x : Ω), πk 0 ((⇑S)^[n] x) = T^[n] (πk 0 x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hπ_comm, ih]
  have hπ_lift : ∀ {j k : ℕ}, j ≤ k → ∀ x : Ω, πk j x = T^[k - j] (πk k x) := by
    intro j k hjk x
    have hgen : ∀ d : ℕ, x.1 j = T^[d] (x.1 (j + d)) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Function.iterate_succ_apply, show j + (d + 1) = (j + d) + 1 by omega, x.2 (j + d), ih]
    have hk : j + (k - j) = k := by omega
    simpa only [πk, hk] using hgen (k - j)
  -- Coordinate action of S^[n] on πk k₂
  have hS_coord : ∀ (k₂ n : ℕ), k₂ ≤ n → ∀ x : Ω, πk k₂ ((⇑S)^[n] x) = T^[n - k₂] (πk 0 x) := by
    intro k₂ n hkn x
    have hstep : ∀ (a b : ℕ) (y : Ω), πk (a + 1) ((⇑S)^[b + 1] y) = πk a ((⇑S)^[b] y) := by
      intro a b y
      rw [Function.iterate_succ_apply']
      rfl
    have hdown : ∀ (j m : ℕ) (y : Ω), πk j ((⇑S)^[j + m] y) = πk 0 ((⇑S)^[m] y) := by
      intro j
      induction j with
      | zero => intro m y; simp
      | succ j ih =>
        intro m y
        rw [show j + 1 + m = (j + m) + 1 by omega, hstep, ih]
    have hn : k₂ + (n - k₂) = n := by omega
    simpa only [hn] using (hdown k₂ (n - k₂) x).trans (hπ_iter (n - k₂) x)
  -- Mixing on ENNReal from Real mixing
  have hmixE : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
    intro A B hA hB
    have hr := hmix hA hB
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    have h1 : ∀ n, ENNReal.ofReal ((μ (A ∩ T^[n] ⁻¹' B)).toReal) = μ (A ∩ T^[n] ⁻¹' B) :=
      fun n => ENNReal.ofReal_toReal (measure_ne_top μ _)
    have h2 : ENNReal.ofReal ((μ A).toReal * (μ B).toReal) = μ A * μ B := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)]
    simpa only [Function.comp_def, h1, h2] using hc
  -- Cylinder approximation of every measurable set in Ω
  have happrox : ∀ A : Set Ω, MeasurableSet A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (k : ℕ) (E : Set X), MeasurableSet E ∧ ν (A ∆ (πk k ⁻¹' E)) < ε := by
    let P : Set Ω → Prop := fun A => MeasurableSet A ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (k : ℕ) (E : Set X), MeasurableSet E ∧ ν (A ∆ (πk k ⁻¹' E)) < ε
    let m (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (πk k) inferInstance
    have hm_mono : Monotone m := by
      intro j k hjk s ⟨E, hE, hs⟩
      refine ⟨T^[k - j] ⁻¹' E, hTcont.measurable.iterate _ hE, ?_⟩
      ext x
      rw [← hs]
      simp only [Set.mem_preimage, hπ_lift hjk x]
    have hm_le : (⨆ k, m k) ≤ mΩ := by
      refine iSup_le fun k => ?_
      rintro s ⟨E, hE, rfl⟩
      exact hπk_meas k hE
    have hm_eq : (⨆ k, m k) = mΩ := by
      apply le_antisymm hm_le
      change MeasurableSpace.comap Subtype.val (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → X => x k) inferInstance) ≤ ⨆ k, m k
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun k => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup m k
    let mP : MeasurableSpace Ω :=
      { MeasurableSet' := P
        measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε => ⟨0, ∅, MeasurableSet.empty, by simpa using hε⟩⟩
        measurableSet_compl := fun s hs => ⟨hs.1.compl, fun ε hε => by
          obtain ⟨k, E, hE, hlt⟩ := hs.2 ε hε
          refine ⟨k, Eᶜ, hE.compl, ?_⟩
          have hsym : sᶜ ∆ (πk k ⁻¹' Eᶜ) = s ∆ (πk k ⁻¹' E) := by
            ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_preimage]; tauto
          exact hsym.symm ▸ hlt⟩
        measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion fun i => (hf i).1, fun ε hε => by
          let ε' : ℝ≥0∞ := min ε 1
          have hε'pos : 0 < ε' := lt_min hε (by norm_num)
          have hε'ne : ε' ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
          let U (N : ℕ) : Set Ω := ⋃ i : Fin N, f i.val
          have hU_eq : (⋃ N : ℕ, U N) = ⋃ i : ℕ, f i := by
            ext x; simp only [U, Set.mem_iUnion]
            constructor
            · rintro ⟨N, i, hi⟩; exact ⟨i.val, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i + 1, ⟨i, Nat.lt_succ_self i⟩, hi⟩
          have hU_mono : Monotone U := by
            intro a b hab x hx
            simp only [U, Set.mem_iUnion] at hx ⊢
            obtain ⟨i, hi⟩ := hx
            exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hab⟩, hi⟩
          have hU_sub (N : ℕ) : U N ⊆ ⋃ i, f i := by
            intro x hx
            rw [← hU_eq]
            exact Set.mem_iUnion.mpr ⟨N, hx⟩
          have hU_meas (N : ℕ) : MeasurableSet (U N) :=
            MeasurableSet.iUnion fun i => (hf i.val).1
          have hlim : Tendsto (fun N => ν (U N)) atTop (𝓝 (ν (⋃ i, f i))) := by
            rw [← hU_eq]
            exact tendsto_measure_iUnion_atTop hU_mono
          let δ : ℝ≥0∞ := ε' / 2
          have hδ : 0 < δ := ENNReal.div_pos hε'pos.ne' (by norm_num)
          have hδne : δ ≠ ⊤ := ENNReal.div_ne_top hε'ne (by norm_num)
          have hexN : ∃ N : ℕ, ν ((⋃ i, f i) \ U N) < δ := by
            by_cases h0 : ν (⋃ i, f i) = 0
            · refine ⟨0, ?_⟩
              calc ν ((⋃ i, f i) \ U 0) ≤ ν (⋃ i, f i) := measure_mono Set.diff_subset
                _ = 0 := h0
                _ < δ := hδ
            · rw [ENNReal.tendsto_nhds (measure_ne_top ν _)] at hlim
              obtain ⟨N, hN⟩ := (hlim (δ / 2) (ENNReal.div_pos hδ.ne' (by norm_num))).exists
              refine ⟨N, ?_⟩
              have hdiff : ν ((⋃ i, f i) \ U N) = ν (⋃ i, f i) - ν (U N) :=
                measure_diff (hU_sub N) (hU_meas N).nullMeasurableSet (measure_ne_top ν _)
              rw [hdiff]
              have hsub_le : ν (⋃ i, f i) - ν (U N) ≤ δ / 2 := tsub_le_iff_right.mpr (by
                have h1 := tsub_le_iff_right.mp hN.1
                rwa [add_comm] at h1)
              exact lt_of_le_of_lt hsub_le (ENNReal.half_lt_self hδ.ne' hδne)
          obtain ⟨N, hN⟩ := hexN
          let η : ℝ≥0∞ := δ / (N + 1)
          have hη : 0 < η := ENNReal.div_pos hδ.ne' (by simp)
          have hηne : η ≠ ⊤ := ENNReal.div_ne_top hδne (by simp)
          have hch : ∀ i : Fin N, ∃ (k : ℕ) (E : Set X), MeasurableSet E ∧ ν (f i.val ∆ (πk k ⁻¹' E)) < η :=
            fun i => (hf i.val).2 η hη
          choose ks Es hEs hlt using hch
          let K : ℕ := Finset.univ.sup ks
          let Eall : Set X := ⋃ i : Fin N, T^[K - ks i] ⁻¹' Es i
          have hEall : MeasurableSet Eall :=
            MeasurableSet.iUnion fun i => hTcont.measurable.iterate _ (hEs i)
          refine ⟨K, Eall, hEall, ?_⟩
          have hcyl_eq : πk K ⁻¹' Eall = ⋃ i : Fin N, πk (ks i) ⁻¹' Es i := by
            ext x
            simp only [Eall, Set.mem_preimage, Set.mem_iUnion]
            refine exists_congr fun i => ?_
            rw [hπ_lift (Finset.le_sup (f := ks) (Finset.mem_univ i)) x]
          have hsub1 : (⋃ i, f i) ∆ (πk K ⁻¹' Eall) ⊆ ((⋃ i, f i) \ U N) ∪ (U N ∆ (πk K ⁻¹' Eall)) := by
            intro x hx
            by_cases hU : x ∈ U N
            · right
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨hU, h2⟩
              · exact Or.inr ⟨h1, fun h => h2 (hU_sub N h)⟩
            · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, hU⟩
              · exact Or.inr (Or.inr ⟨h1, hU⟩)
          have hsub2 : U N ∆ (πk K ⁻¹' Eall) ⊆ ⋃ i : Fin N, (f i.val ∆ (πk (ks i) ⁻¹' Es i)) := by
            rw [hcyl_eq]
            intro x hx
            simp only [U, Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
            rcases hx with ⟨⟨i, hi⟩, hno⟩ | ⟨⟨i, hi⟩, hno⟩
            · exact ⟨i, Or.inl ⟨hi, fun h => hno ⟨i, h⟩⟩⟩
            · exact ⟨i, Or.inr ⟨hi, fun h => hno ⟨i, h⟩⟩⟩
          have hsum_le : ν (U N ∆ (πk K ⁻¹' Eall)) < δ := by
            calc ν (U N ∆ (πk K ⁻¹' Eall))
                ≤ ν (⋃ i : Fin N, (f i.val ∆ (πk (ks i) ⁻¹' Es i))) := measure_mono hsub2
              _ ≤ ∑ i : Fin N, ν (f i.val ∆ (πk (ks i) ⁻¹' Es i)) := measure_iUnion_fintype_le _ _
              _ ≤ ∑ _i : Fin N, η := Finset.sum_le_sum fun i _ => (hlt i).le
              _ = (N : ℝ≥0∞) * η := by simp
              _ < ((N : ℝ≥0∞) + 1) * η := by
                  have hltN : (N : ℝ≥0∞) < (N : ℝ≥0∞) + 1 := by
                    exact_mod_cast Nat.lt_succ_self N
                  exact (ENNReal.mul_lt_mul_iff_left hη.ne' hηne).mpr hltN
              _ = δ := ENNReal.mul_div_cancel (by simp) (by simp)
          calc ν ((⋃ i, f i) ∆ (πk K ⁻¹' Eall))
              ≤ ν ((⋃ i, f i) \ U N) + ν (U N ∆ (πk K ⁻¹' Eall)) :=
                (measure_mono hsub1).trans (measure_union_le _ _)
            _ < δ + δ := ENNReal.add_lt_add hN hsum_le
            _ = ε' := by
                dsimp [δ]
                rw [← two_mul]
                exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
            _ ≤ ε := min_le_left _ _ ⟩ }
    have hleP : (⨆ k, m k) ≤ mP := by
      refine iSup_le fun k => ?_
      rintro s ⟨E, hE, hs⟩
      refine ⟨hs ▸ hπk_meas k hE, fun ε hε => ⟨k, E, hE, ?_⟩⟩
      rw [← hs, symmDiff_self, Set.bot_eq_empty, measure_empty]
      exact hε
    intro A hA
    exact (hleP A (hm_eq.symm ▸ hA)).2
  -- Wait: finish using cylinder mixing + triangle inequality
  have hmix_cyl : ∀ (k₁ k₂ : ℕ) (E₁ E₂ : Set X), MeasurableSet E₁ → MeasurableSet E₂ →
      Tendsto (fun n : ℕ => ν ((πk k₁ ⁻¹' E₁) ∩ (⇑S)^[n] ⁻¹' (πk k₂ ⁻¹' E₂)))
        atTop (𝓝 (ν (πk k₁ ⁻¹' E₁) * ν (πk k₂ ⁻¹' E₂))) := by
    intro k₁ k₂ E₁ E₂ hE₁ hE₂
    have hm1 : ν (πk k₁ ⁻¹' E₁) = μ E₁ := by
      rw [← Measure.map_apply (hπk_meas k₁) hE₁, hπk_law k₁]
    have hm2 : ν (πk k₂ ⁻¹' E₂) = μ E₂ := by
      rw [← Measure.map_apply (hπk_meas k₂) hE₂, hπk_law k₂]
    rw [hm1, hm2]
    have hshift : Tendsto (fun n : ℕ => n + k₁ - k₂) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + k₂, fun n hn => by omega⟩
    refine ((hmixE hE₁ hE₂).comp hshift).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k₂] with n hn
    change μ (E₁ ∩ T^[n + k₁ - k₂] ⁻¹' E₂) = ν ((πk k₁ ⁻¹' E₁) ∩ (⇑S)^[n] ⁻¹' (πk k₂ ⁻¹' E₂))
    have hset : (πk k₁ ⁻¹' E₁) ∩ (⇑S)^[n] ⁻¹' (πk k₂ ⁻¹' E₂) =
        πk k₁ ⁻¹' (E₁ ∩ T^[n + k₁ - k₂] ⁻¹' E₂) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, hS_coord k₂ n hn x,
        hπ_lift (Nat.zero_le k₁) x, Nat.sub_zero]
      rw [← Function.iterate_add_apply, show n - k₂ + k₁ = n + k₁ - k₂ by omega]
    rw [hset, ← Measure.map_apply (hπk_meas k₁) (hE₁.inter (hTcont.measurable.iterate _ hE₂)),
      hπk_law k₁]
  refine ⟨Ω, mΩ, ν, hν_prob, S, πk 0, hS_mp, hπk_meas 0, hπ_comm, hπk_law 0, ?_⟩
  intro A B hA hB
  rw [ENNReal.tendsto_nhds (ENNReal.mul_ne_top (measure_ne_top ν A) (measure_ne_top ν B))]
  intro ε hε
  let δ : ℝ≥0∞ := ε / 5
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨k₁, E₁, hE₁, hlt₁⟩ := happrox A hA δ hδ
  obtain ⟨k₂, E₂, hE₂, hlt₂⟩ := happrox B hB δ hδ
  let A' := πk k₁ ⁻¹' E₁
  let B' := πk k₂ ⁻¹' E₂
  have hA' : MeasurableSet A' := hπk_meas k₁ hE₁
  have hB' : MeasurableSet B' := hπk_meas k₂ hE₂
  have hcyl := hmix_cyl k₁ k₂ E₁ E₂ hE₁ hE₂
  rw [ENNReal.tendsto_nhds (ENNReal.mul_ne_top (measure_ne_top ν A') (measure_ne_top ν B'))] at hcyl
  filter_upwards [hcyl δ hδ] with n hn
  have hsymm_diff_bound : ∀ s t : Set Ω,
      ν s ≤ ν t + ν (s ∆ t) ∧ ν t ≤ ν s + ν (s ∆ t) := fun s t =>
    ⟨calc ν s ≤ ν (t ∪ (s ∆ t)) := measure_mono (fun x hx => by
            by_cases ht : x ∈ t
            · exact Or.inl ht
            · exact Or.inr (Or.inl ⟨hx, ht⟩))
          _ ≤ ν t + ν (s ∆ t) := measure_union_le _ _,
     calc ν t ≤ ν (s ∪ (s ∆ t)) := measure_mono (fun x hx => by
            by_cases hs : x ∈ s
            · exact Or.inl hs
            · exact Or.inr (Or.inr ⟨hx, hs⟩))
          _ ≤ ν s + ν (s ∆ t) := measure_union_le _ _⟩
  have hsymm_inter : ν ((A ∩ (⇑S)^[n] ⁻¹' B) ∆ (A' ∩ (⇑S)^[n] ⁻¹' B')) ≤ 2 * δ := by
    have hsub : (A ∩ (⇑S)^[n] ⁻¹' B) ∆ (A' ∩ (⇑S)^[n] ⁻¹' B') ⊆
        (A ∆ A') ∪ ((⇑S)^[n] ⁻¹' (B ∆ B')) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
      tauto
    have hmpn : ν ((⇑S)^[n] ⁻¹' (B ∆ B')) = ν (B ∆ B') :=
      (hS_mp.iterate n).measure_preimage (hB.symmDiff hB').nullMeasurableSet
    calc ν ((A ∩ (⇑S)^[n] ⁻¹' B) ∆ (A' ∩ (⇑S)^[n] ⁻¹' B'))
        ≤ ν ((A ∆ A') ∪ ((⇑S)^[n] ⁻¹' (B ∆ B'))) := measure_mono hsub
      _ ≤ ν (A ∆ A') + ν ((⇑S)^[n] ⁻¹' (B ∆ B')) := measure_union_le _ _
      _ = ν (A ∆ A') + ν (B ∆ B') := by rw [hmpn]
      _ ≤ δ + δ := add_le_add hlt₁.le hlt₂.le
      _ = 2 * δ := (two_mul δ).symm
  have h5δ : 5 * δ = ε := by
    dsimp [δ]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hprod_bound : ν A * ν B ≤ ν A' * ν B' + 2 * δ ∧ ν A' * ν B' ≤ ν A * ν B + 2 * δ := by
    constructor
    · calc ν A * ν B
          ≤ (ν A' + δ) * ν B := mul_le_mul_left ((hsymm_diff_bound A A').1.trans (add_le_add_right hlt₁.le _)) _
        _ = ν A' * ν B + δ * ν B := add_mul _ _ _
        _ ≤ ν A' * (ν B' + δ) + δ * 1 := add_le_add
              (mul_le_mul_right ((hsymm_diff_bound B B').1.trans (add_le_add_right hlt₂.le _)) _)
              (mul_le_mul_right prob_le_one _)
        _ = ν A' * ν B' + ν A' * δ + δ := by rw [mul_add, mul_one]
        _ ≤ ν A' * ν B' + 1 * δ + δ := add_le_add_left (add_le_add_right (mul_le_mul_left prob_le_one _) _) _
        _ = ν A' * ν B' + 2 * δ := by rw [one_mul, add_assoc, ← two_mul]
    · calc ν A' * ν B'
          ≤ (ν A + δ) * ν B' := mul_le_mul_left ((hsymm_diff_bound A A').2.trans (add_le_add_right hlt₁.le _)) _
        _ = ν A * ν B' + δ * ν B' := add_mul _ _ _
        _ ≤ ν A * (ν B + δ) + δ * 1 := add_le_add
              (mul_le_mul_right ((hsymm_diff_bound B B').2.trans (add_le_add_right hlt₂.le _)) _)
              (mul_le_mul_right prob_le_one _)
        _ = ν A * ν B + ν A * δ + δ := by rw [mul_add, mul_one]
        _ ≤ ν A * ν B + 1 * δ + δ := add_le_add_left (add_le_add_right (mul_le_mul_left prob_le_one _) _) _
        _ = ν A * ν B + 2 * δ := by rw [one_mul, add_assoc, ← two_mul]
  have h1 := hsymm_diff_bound (A ∩ (⇑S)^[n] ⁻¹' B) (A' ∩ (⇑S)^[n] ⁻¹' B')
  rw [Set.mem_Icc]
  constructor
  · calc ν A * ν B - ε
        = ν A * ν B - 5 * δ := by rw [h5δ]
      _ ≤ ν (A ∩ (⇑S)^[n] ⁻¹' B) := by
          have : ν A * ν B ≤ ν (A ∩ (⇑S)^[n] ⁻¹' B) + 5 * δ := by
            calc ν A * ν B ≤ ν A' * ν B' + 2 * δ := hprod_bound.1
              _ ≤ (ν (A' ∩ (⇑S)^[n] ⁻¹' B') + δ) + 2 * δ :=
                  add_le_add_left (tsub_le_iff_right.mp hn.1) _
              _ ≤ (ν (A ∩ (⇑S)^[n] ⁻¹' B) + 2 * δ + δ) + 2 * δ :=
                  add_le_add_left (add_le_add_left (h1.2.trans (add_le_add_right hsymm_inter _)) _) _
              _ = ν (A ∩ (⇑S)^[n] ⁻¹' B) + 5 * δ := by ring
          exact tsub_le_iff_right.mpr this
  · calc ν (A ∩ (⇑S)^[n] ⁻¹' B)
        ≤ ν (A' ∩ (⇑S)^[n] ⁻¹' B') + 2 * δ := h1.1.trans (add_le_add_right hsymm_inter _)
      _ ≤ (ν A' * ν B' + δ) + 2 * δ := add_le_add_left hn.2 _
      _ ≤ (ν A * ν B + 2 * δ + δ) + 2 * δ := add_le_add_left (add_le_add_left hprod_bound.2 _) _
      _ = ν A * ν B + 5 * δ := by ring
      _ = ν A * ν B + ε := by rw [h5δ]

end

end OAI.NatExt

end

open MeasureTheory Filter Topology
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_452181_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ hmain
  intro X _ _ _ _ _ μ _ T hTcont hmp hmix A B C hA hB hC
  haveI : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨Ω, _, ν, _, S, π, hS_mp, hπ_meas, hπ_comm, hπ_law, hS_mix⟩ :=
    OAI.NatExt.exists_invertible_mixing_extension μ T hTcont hmp hmix
  have hmixOAI : OAI.Rokhlin.IsMixing ν S := by
    intro U V hU hV
    rw [tendsto_iff_eventually]
    intro p hp
    have hpos : ∀ᶠ n : ℕ in atTop, p (ν (U ∩ OAI.Rokhlin.timeMap S (n : ℤ) ⁻¹' V)) := by
      have h1 := (hS_mix U V hU hV).eventually hp
      filter_upwards [h1] with n hn
      simpa only [OAI.Rokhlin.timeMap_nat] using hn
    have hneg : ∀ᶠ n : ℕ in atTop, p (ν (U ∩ OAI.Rokhlin.timeMap S (-(n : ℤ)) ⁻¹' V)) := by
      have hmix' := hS_mix V U hV hU
      rw [mul_comm] at hmix'
      have h1 := hmix'.eventually hp
      filter_upwards [h1] with n hn
      have hmpn : MeasurePreserving ((⇑S)^[n]) ν ν := hS_mp.iterate n
      have hinv : ∀ (k : ℕ) (y : Ω), (⇑S.symm)^[k] ((⇑S)^[k] y) = y := by
        intro k
        induction k with
        | zero => intro y; rfl
        | succ m ih =>
          intro y
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', S.symm_apply_apply, ih]
      have hset : ((⇑S)^[n]) ⁻¹' (U ∩ OAI.Rokhlin.timeMap S (-(n : ℤ)) ⁻¹' V) =
          V ∩ ((⇑S)^[n]) ⁻¹' U := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, OAI.Rokhlin.timeMap_neg_nat, hinv, and_comm]
      have hmeas : ν (U ∩ OAI.Rokhlin.timeMap S (-(n : ℤ)) ⁻¹' V) = ν (V ∩ ((⇑S)^[n]) ⁻¹' U) := by
        rw [← hset]
        exact (hmpn.measure_preimage (hU.inter ((OAI.Rokhlin.timeMap_measurable S (-(n : ℤ))) hV)).nullMeasurableSet).symm
      simpa only [hmeas] using hn
    rw [eventually_atTop] at hpos hneg
    obtain ⟨N1, hN1⟩ := hpos
    obtain ⟨N2, hN2⟩ := hneg
    rw [eventually_comap, eventually_atTop]
    refine ⟨max N1 N2, fun m hm z hz => ?_⟩
    subst hz
    by_cases hzn : 0 ≤ z
    · rw [(Int.natAbs_of_nonneg hzn).symm]
      exact hN1 z.natAbs (le_trans (le_max_left _ _) hm)
    · have : z = -(z.natAbs : ℤ) := by
        have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hzn)
        omega
      rw [this]
      exact hN2 z.natAbs (le_trans (le_max_right _ _) hm)
  have h3 := hmain Ω ν S hS_mp hmixOAI 3 (by norm_num)
  let As : Fin 3 → Set Ω := ![π ⁻¹' A, π ⁻¹' B, π ⁻¹' C]
  have hAs : ∀ i : Fin 3, MeasurableSet (As i) := by
    intro i; fin_cases i <;> exact hπ_meas (by assumption)
  have hlim := h3 As hAs
  have hprod : (∏ i : Fin 3, ν (As i)) = μ A * μ B * μ C := by
    rw [Fin.prod_univ_three]
    have hA' : ν (π ⁻¹' A) = μ A := by rw [← Measure.map_apply hπ_meas hA, hπ_law]
    have hB' : ν (π ⁻¹' B) = μ B := by rw [← Measure.map_apply hπ_meas hB, hπ_law]
    have hC' : ν (π ⁻¹' C) = μ C := by rw [← Measure.map_apply hπ_meas hC, hπ_law]
    simp [As, hA', hB', hC', mul_assoc]
  rw [hprod] at hlim
  have hπ_iter : ∀ (n : ℕ) (x : Ω), π ((⇑S)^[n] x) = T^[n] (π x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hπ_comm, ih]
  have htriple : ∀ (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l),
      μ (A ∩ T^[k] ⁻¹' B ∩ T^[k + l] ⁻¹' C) =
      ν (⋂ i : Fin 3, OAI.Rokhlin.timeMap S (OAI.Rokhlin.layoutTime ![⟨k, by omega⟩, ⟨l, by omega⟩] i : ℤ) ⁻¹' As i) := by
    intro k l hk hl
    have ht0 : OAI.Rokhlin.layoutTime (![⟨k, by omega⟩, ⟨l, by omega⟩] : Fin 2 → ℕ+) (0 : Fin 3) = 0 := by
      simp [OAI.Rokhlin.layoutTime]
    have ht1 : OAI.Rokhlin.layoutTime (![⟨k, by omega⟩, ⟨l, by omega⟩] : Fin 2 → ℕ+) (1 : Fin 3) = k := by
      simp [OAI.Rokhlin.layoutTime]
    have ht2 : OAI.Rokhlin.layoutTime (![⟨k, by omega⟩, ⟨l, by omega⟩] : Fin 2 → ℕ+) (2 : Fin 3) = k + l := by
      simp [OAI.Rokhlin.layoutTime, Fin.sum_univ_two]
    have hset : (⋂ i : Fin 3, OAI.Rokhlin.timeMap S (OAI.Rokhlin.layoutTime (![⟨k, by omega⟩, ⟨l, by omega⟩] : Fin 2 → ℕ+) i : ℤ) ⁻¹' As i) =
        π ⁻¹' (A ∩ T^[k] ⁻¹' B ∩ T^[k + l] ⁻¹' C) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, OAI.Rokhlin.timeMap_nat, As, and_assoc]
      exact ⟨fun h => ⟨by simpa [ht0] using h 0, by simpa [ht1, hπ_iter] using h 1, by simpa [ht2, hπ_iter] using h 2⟩,
        fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> simpa [ht0, ht1, ht2, hπ_iter]⟩
    rw [hset, ← Measure.map_apply hπ_meas ((hA.inter (OAI.NatExt.measurable_iter T hTcont.measurable k hB)).inter (OAI.NatExt.measurable_iter T hTcont.measurable (k + l) hC)), hπ_law]
  have hlim_real : ∀ (shift : ℕ),
      Tendsto (fun p : ℕ × ℕ => (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2 + shift] ⁻¹' C)).toReal)
        atTop (𝓝 ((μ A * μ B * μ C).toReal)) := by
    intro shift
    let toGaps : ℕ × ℕ → (Fin 2 → ℕ+) := fun p =>
      ![⟨max p.1 1, by omega⟩, ⟨max (p.2 + shift) 1, by omega⟩]
    have htg : Tendsto toGaps atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      rw [eventually_atTop]
      refine ⟨((b 0 : ℕ), (b 1 : ℕ)), fun p hp i => ?_⟩
      fin_cases i
      · change (b 0 : ℕ) ≤ max p.1 1
        exact le_trans hp.1 (le_max_left _ _)
      · change (b 1 : ℕ) ≤ max (p.2 + shift) 1
        exact le_trans (le_trans hp.2 (Nat.le_add_right _ _)) (le_max_left _ _)
    have hcomp := (ENNReal.continuousAt_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B)) (measure_ne_top μ C))).tendsto.comp (hlim.comp htg)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1, 1)] with p hp
    have hp1 : max p.1 1 = p.1 := max_eq_left hp.1
    have hp2 : max (p.2 + shift) 1 = p.2 + shift := max_eq_left (le_trans hp.2 (Nat.le_add_right _ _))
    dsimp [Function.comp_def, toGaps]
    simp_rw [hp1, hp2]
    rw [← htriple p.1 (p.2 + shift) hp.1 (le_trans hp.2 (Nat.le_add_right _ _)), add_assoc]
  have h0 := hlim_real 0
  have h1 := hlim_real 1
  have hsub := h0.sub h1
  simpa only [sub_self, add_zero, OMA.S_mo_452181.pseudoThreeMixingIncrement] using hsub
