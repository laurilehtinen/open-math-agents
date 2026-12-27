import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactPlanTestDensity ===
section
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma compact_plan_density_of_test_bound
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) [CompactSpace S] (P : ProbabilityMeasure S)
    {c : ℝ} (hc : 0 < c)
    (htest : ∀ f : Z →ᵇ ℝ,
      c * (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    ∃ q : Z → ℝ≥0∞, Measurable q ∧ compactMeasureBarycenter P = σ.withDensity q ∧
      (∫⁻ z, q z^2 ∂σ) ≤ ENNReal.ofReal (c⁻¹^2) := by
  have hI (f : Z →ᵇ ℝ) : Integrable
      (fun v : S => compactMeasureTestOperator S f v) (P : Measure S) := by
    apply (integrable_const ‖compactMeasureTestOperator S f‖).mono'
      ((measurable_finiteMeasure_integral f).comp measurable_subtype_coe).aestronglyMeasurable
    exact Eventually.of_forall (fun v => (compactMeasureTestOperator S f).norm_coe_le_norm v)
  let F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v : S, compactMeasureTestOperator S f v ∂(P : Measure S)
      map_add' := by
        intro f g
        simp only [map_add,ContinuousMap.add_apply]
        exact integral_add (hI f) (hI g)
      map_smul' := by
        intro r f
        simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
        exact integral_const_mul r _ }
  have hF (f : Z →ᵇ ℝ) : F f ≤ c⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    have hb := mul_le_mul_of_nonneg_left (htest f) (inv_nonneg.mpr hc.le)
    change (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤ _
    simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hb
  obtain ⟨g,hg,hrep⟩ := exists_L2_pairing_of_boundedContinuous_bound σ F
    (inv_nonneg.mpr hc.le) hF
  obtain ⟨hg0,hbar⟩ := compactMeasureBarycenter_eq_withDensity σ hS P g (fun f => (hrep f).symm)
  refine ⟨fun z => ENNReal.ofReal (g z), (Lp.stronglyMeasurable g).measurable.ennreal_ofReal,
    hbar,?_⟩
  rw [L2_ofReal_energy_eq σ g hg0]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg g) hg 2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MeasurePlanWeakDuality ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_lower_of_barycenter
    {A Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) {S : Set (FiniteMeasure Z)}
    (P : ProbabilityMeasure S) (hsupp : ∀ᵐ v ∂(P : Measure S), v.val ∈ range K)
    {q : Z → ℝ≥0∞} (hq : Measurable q)
    (hbar : compactMeasureBarycenter P = σ.withDensity q)
    {c : ℝ≥0} (hc : 0 < c) (he : (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹) :
    (c : ℝ≥0∞) ≤ measureFamilyModulus A Z σ K := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  have hpay : (1 : ℝ≥0∞) ≤ ∫⁻ z, q z * h z ∂σ := by
    have hp : (1 : ℝ≥0∞) ≤ ∫⁻ v : S, (∫⁻ z, h z ∂(v.val : Measure Z)) ∂(P : Measure S) := by
      calc
        (1 : ℝ≥0∞) = ∫⁻ _v : S, 1 ∂(P : Measure S) := by simp
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [hsupp] with v hv
          obtain ⟨a,haeq⟩ := hv
          simpa only [← haeq] using ha a
    rw [← compactMeasureBarycenter_lintegral P hh,hbar,
      lintegral_withDensity_eq_lintegral_mul _ hq hh] at hp
    exact hp
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj hq.aemeasurable hh.aemeasurable
  have hroot : (1 : ℝ≥0∞) ≤ (∫⁻ z, q z^2 ∂σ)^(1/2 : ℝ) *
      (∫⁻ z, h z^2 ∂σ)^(1/2 : ℝ) := by
    exact hpay.trans (by simpa only [Pi.mul_apply,ENNReal.rpow_two] using hcs)
  have hsqrt (x : ℝ≥0∞) : (x^(1/2 : ℝ))^2 = x := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have hsquare := pow_le_pow_left' hroot 2
  simp only [one_pow,mul_pow,hsqrt] at hsquare
  have hbound : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ * ∫⁻ z, h z^2 ∂σ :=
    hsquare.trans (mul_le_mul_left he _)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  calc
    (c : ℝ≥0∞) = c*1 := (mul_one _).symm
    _ ≤ c * ((c : ℝ≥0∞)⁻¹ * ∫⁻ z, h z^2 ∂σ) := mul_le_mul_right hbound _
    _ = _ := by rw [← mul_assoc,ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top,one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ClosedProbabilitySupport ===
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma isClosed_probability_supported_closed
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {F : Set X} (hF : IsClosed F) :
    IsClosed {P : ProbabilityMeasure X | ∀ᵐ x ∂(P : Measure X), x ∈ F} := by
  have hsc : UpperSemicontinuous (fun P : ProbabilityMeasure X => (P : Measure X) F) :=
    upperSemicontinuous_iff_limsup_le.mpr (fun P =>
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hF)
  have he : {P : ProbabilityMeasure X | ∀ᵐ x ∂(P : Measure X), x ∈ F} =
      {P : ProbabilityMeasure X | (1 : ℝ≥0∞) ≤ (P : Measure X) F} := by
    ext P
    change (∀ᵐ x ∂(P : Measure X), x ∈ F) ↔ (1 : ℝ≥0∞) ≤ (P : Measure X) F
    constructor
    · intro h
      have heq : F =ᵐ[(P : Measure X)] univ := h.mono (fun x hx => propext ⟨fun _ => trivial, fun _ => hx⟩)
      rw [measure_congr heq,measure_univ]
    · intro h
      have hm : (P : Measure X) F = 1 := le_antisymm ((measure_mono (subset_univ F)).trans_eq measure_univ) h
      have hc : (P : Measure X) Fᶜ = 0 := by
        rw [measure_compl hF.measurableSet (measure_ne_top _ _),hm,measure_univ,tsub_self]
      apply ae_iff.mpr
      change (P : Measure X) Fᶜ = 0
      exact hc
  rw [he]
  exact hsc.isClosed_preimage 1
lemma probability_supported_closed_of_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hlim : Tendsto P atTop (𝓝 Q)) {F : Set X} (hF : IsClosed F)
    (hsupp : ∀ᶠ n in atTop, ∀ᵐ x ∂(P n : Measure X), x ∈ F) :
    ∀ᵐ x ∂(Q : Measure X), x ∈ F :=
  (isClosed_probability_supported_closed hF).mem_of_tendsto hlim hsupp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactProbabilityBorel ===
section
open Set Function Filter MeasureTheory TopologicalSpace Topology
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
namespace CircleDomainRigidity
lemma compact_probability_borel
    (Z : Type*) [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] : BorelSpace (ProbabilityMeasure Z) := by
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let : SeparableSpace (Z →ᵇ ℝ≥0) :=
    (ContinuousMap.isometryEquivBoundedOfCompact Z ℝ≥0).surjective.denseRange.separableSpace
      (ContinuousMap.isometryEquivBoundedOfCompact Z ℝ≥0).continuous
  obtain ⟨b, hb⟩ := exists_dense_seq (Z →ᵇ ℝ≥0)
  let e : ProbabilityMeasure Z → (ℕ → ℝ≥0) :=
    fun μ n => μ.toFiniteMeasure.testAgainstNN (b n)
  have hec : Continuous e := continuous_pi (fun n =>
    ProbabilityMeasure.continuous_testAgainstNN_eval (b n))
  have hei : Injective e := by
    intro μ ν heq
    apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding Z).injective
    apply FiniteMeasure.injective_toWeakDualBCNN
    apply DFunLike.ext
    intro f
    change μ.toFiniteMeasure.testAgainstNN f = ν.toFiniteMeasure.testAgainstNN f
    exact hb.induction_on f
      (isClosed_eq μ.toFiniteMeasure.testAgainstNN_lipschitz.continuous
        ν.toFiniteMeasure.testAgainstNN_lipschitz.continuous)
      (fun n => congrFun heq n)
  have he : IsClosedEmbedding e := hec.isClosedEmbedding hei
  have hem : Measurable e := by
    apply measurable_pi_iff.mpr
    intro n
    exact (Measure.measurable_lintegral ((ENNReal.continuous_coe.comp (b n).continuous).measurable)).ennreal_toNNReal.comp
      measurable_subtype_coe
  have hlo : (inferInstance : MeasurableSpace (ProbabilityMeasure Z)) ≤ borel (ProbabilityMeasure Z) := by
    have h : @Measurable (ProbabilityMeasure Z) (Measure Z)
        (borel (ProbabilityMeasure Z)) inferInstance (fun μ => (μ : Measure Z)) := by
      let : MeasurableSpace (ProbabilityMeasure Z) := borel (ProbabilityMeasure Z)
      let : BorelSpace (ProbabilityMeasure Z) := ⟨rfl⟩
      exact measurable_measure_of_continuous_probability continuous_id
    exact h.comap_le
  have hup : borel (ProbabilityMeasure Z) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure Z)) := by
    rw [he.isEmbedding.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
    exact hem.comap_le
  exact ⟨le_antisymm hlo hup⟩
lemma compact_probability_polish
    (Z : Type*) [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] : PolishSpace (ProbabilityMeasure Z) := by
  let : MetricSpace (ProbabilityMeasure Z) := TopologicalSpace.metrizableSpaceMetric _
  infer_instance
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CompleteEmbeddingGDelta ===
section
open Set Function Filter Topology TopologicalSpace
noncomputable section
namespace CircleDomainRigidity
lemma isGDelta_range_embedding
    {A B : Type*} [TopologicalSpace A] [IsCompletelyMetrizableSpace A]
    [TopologicalSpace B] [MetrizableSpace B] {f : A → B} (hf : IsEmbedding f) :
    IsGδ (range f) := by
  let := upgradeIsCompletelyMetrizable A
  let : MetricSpace B := metrizableSpaceMetric B
  let U : ℕ → Set B := fun n => ⋃₀ {V : Set B | IsOpen V ∧
    ∀ a b : A, f a ∈ V → f b ∈ V → dist a b < 1 / (n + 1 : ℝ)}
  have hU : ∀ n, IsOpen (U n) := fun n => isOpen_sUnion fun V hV => hV.1
  have hsub : ∀ n, range f ⊆ U n := by
    intro n y hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨V, hVo, hV⟩ := hf.isInducing.isOpen_iff.mp
      (Metric.isOpen_ball (x := x) (ε := (1 / (n + 1 : ℝ)) / 2))
    refine mem_sUnion.mpr ⟨V, ⟨hVo, ?_⟩, ?_⟩
    · intro a b ha hb
      have ha' : dist a x < (1 / (n + 1 : ℝ)) / 2 := by
        have haa : a ∈ f ⁻¹' V := ha
        rw [hV] at haa
        exact haa
      have hb' : dist b x < (1 / (n + 1 : ℝ)) / 2 := by
        have hbb : b ∈ f ⁻¹' V := hb
        rw [hV] at hbb
        exact hbb
      linarith [dist_triangle_right a b x]
    · have hx : x ∈ Metric.ball x ((1 / (n + 1 : ℝ)) / 2) :=
        Metric.mem_ball_self (by positivity)
      rwa [← hV] at hx
  have heq : range f = closure (range f) ∩ ⋂ n, U n := by
    apply Subset.antisymm
    · exact fun y hy => ⟨subset_closure hy, mem_iInter.mpr (fun n => hsub n hy)⟩
    · intro y hy
      obtain ⟨ys, hys, hlim⟩ := mem_closure_iff_seq_limit.mp hy.1
      choose xs hxs using hys
      have hflim : Tendsto (fun n => f (xs n)) atTop (𝓝 y) := by
        simpa only [hxs] using hlim
      have hc : CauchySeq xs := Metric.cauchySeq_iff.mpr (by
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨V, hV, hyV⟩ := mem_sUnion.mp (mem_iInter.mp hy.2 n)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hflim (hV.1.mem_nhds hyV))
        exact ⟨N, fun i hi j hj => (hV.2 _ _ (hN i hi) (hN j hj)).trans hn⟩)
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨x, tendsto_nhds_unique (hf.continuous.tendsto x |>.comp hx) hflim⟩
  rw [heq]
  exact isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen hU)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactFiniteMeasureBorel ===
section
open Set Function Filter MeasureTheory TopologicalSpace Topology
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
namespace CircleDomainRigidity
lemma exists_finiteMeasure_countable_code
    (Z : Type*) [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] :
    ∃ e : FiniteMeasure Z → (ℕ → ℝ≥0), Continuous e ∧ Measurable e ∧ Injective e := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Z)
  have hfm : MeasurableEmbedding f := hf.continuous.measurableEmbedding hf.injective
  let X := ℕ → unitInterval
  let : SeparableSpace (X →ᵇ ℝ≥0) :=
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ≥0).surjective.denseRange.separableSpace
      (ContinuousMap.isometryEquivBoundedOfCompact X ℝ≥0).continuous
  obtain ⟨b,hb⟩ := exists_dense_seq (X →ᵇ ℝ≥0)
  let e : FiniteMeasure Z → (ℕ → ℝ≥0) :=
    fun v n => (v.map f).testAgainstNN (b n)
  have hec : Continuous e := continuous_pi (fun n =>
    (FiniteMeasure.continuous_testAgainstNN_eval (b n)).comp
      (FiniteMeasure.continuous_map hf.continuous))
  have hem : Measurable e := by
    apply measurable_pi_iff.mpr
    intro n
    have hm : Measurable (fun v : FiniteMeasure Z =>
        (v.map f : Measure X)) :=
      (Measure.measurable_map f hfm.measurable).comp measurable_subtype_coe
    exact (Measure.measurable_lintegral
      ((ENNReal.continuous_coe.comp (b n).continuous).measurable)).ennreal_toNNReal.comp hm
  refine ⟨e,hec,hem,?_⟩
  intro v w heq
  have hm : v.map f = w.map f := by
    apply FiniteMeasure.injective_toWeakDualBCNN
    apply DFunLike.ext
    intro g
    exact hb.induction_on g
      (isClosed_eq (v.map f).testAgainstNN_lipschitz.continuous
        (w.map f).testAgainstNN_lipschitz.continuous)
      (fun n => congrFun heq n)
  apply FiniteMeasure.toMeasure_injective
  exact hfm.map_injective (congrArg FiniteMeasure.toMeasure hm)
lemma compact_finiteMeasure_measurableSet
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : MeasurableSet S := by
  obtain ⟨e,hec,hem,hei⟩ := exists_finiteMeasure_countable_code Z
  have hclosed : IsClosed (e '' S) := (hS.image hec).isClosed
  convert hem hclosed.measurableSet using 1
  exact (preimage_image_eq S hei).symm
lemma compact_finiteMeasure_borel
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : BorelSpace S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨e,hec,hem,hei⟩ := exists_finiteMeasure_countable_code Z
  have he : IsClosedEmbedding (fun v : S => e v.val) :=
    (hec.comp continuous_subtype_val).isClosedEmbedding (hei.comp Subtype.val_injective)
  have hm : Measurable (fun v : S => e v.val) := hem.comp measurable_subtype_coe
  refine ⟨le_antisymm (compact_finiteMeasure_measurable_le_borel S) ?_⟩
  rw [he.isEmbedding.eq_induced,borel_comap,← BorelSpace.measurable_eq]
  exact hm.comap_le
lemma compact_finiteMeasure_polish
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : PolishSpace S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨e,hec,_,hei⟩ := exists_finiteMeasure_countable_code Z
  have he : IsClosedEmbedding (fun v : S => e v.val) :=
    (hec.comp continuous_subtype_val).isClosedEmbedding (hei.comp Subtype.val_injective)
  exact he.polishSpace
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.NestedCompactTestPlan ===
section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace CircleDomainRigidity
lemma exists_nested_compact_test_plan
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (T : ℕ → Set (FiniteMeasure Z)) (hT : ∀ n, IsCompact (T n))
    (hne : ∀ n, (T n).Nonempty) (hanti : Antitone T)
    (hz : (0 : FiniteMeasure Z) ∉ T 0) {c : ℝ} (hc : 0 < c)
    (hm : ∀ n, ENNReal.ofReal (c^2) < measureFamilyModulus (T n) Z σ (fun v => v.val)) :
    ∃ P : ProbabilityMeasure (T 0),
      (∀ᵐ v ∂(P : Measure (T 0)), v.val ∈ ⋂ n, T n) ∧
      ∀ f : Z →ᵇ ℝ,
        c * (∫ v : T 0, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure (T 0))) ≤
          ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
  classical
  let : CompactSpace (T 0) := isCompact_iff_compactSpace.mp (hT 0)
  let : BorelSpace (T 0) := compact_finiteMeasure_borel (hT 0)
  let : PolishSpace (T 0) := compact_finiteMeasure_polish (hT 0)
  let : PolishSpace (ProbabilityMeasure (T 0)) := compact_probability_polish (T 0)
  have hex (n : ℕ) : ∃ P : ProbabilityMeasure (T n), ∀ f : Z →ᵇ ℝ,
      c * (∫ v : T n, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure (T n))) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    let : CompactSpace (T n) := isCompact_iff_compactSpace.mp (hT n)
    exact exists_compact_measure_test_plan σ (hT n) (hne n)
      (fun h => hz (hanti (Nat.zero_le n) h)) c hc (hm n)
  choose P hP using hex
  let j (n : ℕ) : T n → T 0 := fun v => ⟨v.val,hanti (Nat.zero_le n) v.property⟩
  have hjm (n : ℕ) : Measurable (j n) := by
    exact (show Measurable (fun v : T n => v.val) from measurable_subtype_coe).subtype_mk
  let Q (n : ℕ) : ProbabilityMeasure (T 0) := (P n).map (hjm n).aemeasurable
  obtain ⟨L,ρ,hρ,hlim⟩ := SeqCompactSpace.tendsto_subseq Q
  refine ⟨L,?_,?_⟩
  · have hs (n : ℕ) : ∀ᵐ v ∂(L : Measure (T 0)), v.val ∈ T n := by
      have hF : IsClosed {v : T 0 | v.val ∈ T n} :=
        (hT n).isClosed.preimage continuous_subtype_val
      apply probability_supported_closed_of_tendsto hlim hF
      filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
      change ∀ᵐ v ∂(P (ρ k) : Measure (T (ρ k))).map (j (ρ k)), v.val ∈ T n
      apply (ae_map_iff (hjm (ρ k)).aemeasurable hF.measurableSet).mpr
      exact Eventually.of_forall (fun v => hanti hk v.property)
    filter_upwards [ae_all_iff.mpr hs] with v hv
    exact mem_iInter.mpr hv
  · intro f
    have ht : Tendsto (fun k => ∫ v : T 0, compactMeasureTestOperator (T 0) f v
        ∂(Q (ρ k) : Measure (T 0))) atTop
        (𝓝 (∫ v : T 0, compactMeasureTestOperator (T 0) f v ∂(L : Measure (T 0)))) :=
      (ProbabilityMeasure.continuous_integral_continuousMap
        (compactMeasureTestOperator (T 0) f)).continuousAt.tendsto.comp hlim
    apply le_of_tendsto (ht.const_mul c)
    apply Eventually.of_forall
    intro k
    change c * (∫ v : T 0, compactMeasureTestOperator (T 0) f v
      ∂(P (ρ k) : Measure (T (ρ k))).map (j (ρ k))) ≤ _
    rw [integral_map (hjm (ρ k)).aemeasurable
      (compactMeasureTestOperator (T 0) f).continuous.measurable.aestronglyMeasurable]
    exact hP (ρ k) f
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureContinuity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace CircleDomainRigidity
lemma compact_intersection_modulus_lower
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (T : ℕ → Set (FiniteMeasure Z)) (hT : ∀ n, IsCompact (T n))
    (hne : ∀ n, (T n).Nonempty) (hanti : Antitone T)
    (hz : (0 : FiniteMeasure Z) ∉ T 0) {c : ℝ≥0} (hc : 0 < c)
    (hm : ∀ n, (c : ℝ≥0∞) < measureFamilyModulus (T n) Z σ (fun v => v.val)) :
    (c : ℝ≥0∞) ≤ measureFamilyModulus (⋂ n, T n) Z σ (fun v => v.val) := by
  let : CompactSpace (T 0) := isCompact_iff_compactSpace.mp (hT 0)
  have hcr : (0 : ℝ) < c := hc
  have hsq : Real.sqrt (c : ℝ)^2 = c := Real.sq_sqrt c.coe_nonneg
  obtain ⟨P,hPs,hPt⟩ := exists_nested_compact_test_plan σ T hT hne hanti hz
    (Real.sqrt_pos.mpr hcr) (by simpa only [hsq,ENNReal.ofReal_coe_nnreal] using hm)
  obtain ⟨q,hq,hbar,he⟩ := compact_plan_density_of_test_bound σ (hT 0) P
    (Real.sqrt_pos.mpr hcr) hPt
  have he' : (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹ := by
    convert he using 1
    rw [inv_pow,hsq,ENNReal.ofReal_inv_of_pos hcr,ENNReal.ofReal_coe_nnreal]
  apply measureFamilyModulus_lower_of_barycenter σ (fun v : (⋂ n, T n) => v.val) P _ hq hbar hc he'
  filter_upwards [hPs] with v hv
  exact ⟨⟨v.val,hv⟩,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompactContinuousImageModulus ===
section
open Set Function Filter MeasureTheory TopologicalSpace Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_zero_of_isEmpty
    {A Z : Type*} [IsEmpty A] [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : measureFamilyModulus A Z σ K = 0 := by
  apply le_antisymm _ bot_le
  have h := measureFamilyModulus_le_admissible σ K
    (h := fun _ => 0) measurable_const (fun a => isEmptyElim a)
  change measureFamilyModulus A Z σ K ≤ 0
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),lintegral_zero] using h
lemma exists_compact_subfamily_of_continuous_image
    {X Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [Nonempty X]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {T : Set (FiniteMeasure Z)}
    (hT : IsCompact T) (hz : (0 : FiniteMeasure Z) ∉ T)
    (f : X → T) (hf : Continuous f) {c : ℝ≥0∞}
    (hc : c < measureFamilyModulus X Z σ (fun x => (f x).val)) :
    ∃ S : Set (FiniteMeasure Z), IsCompact S ∧ S ⊆ range (fun x => (f x).val) ∧
      c < measureFamilyModulus S Z σ (fun v => v.val) := by
  classical
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let : PolishSpace T := compact_finiteMeasure_polish hT
  let : MetricSpace T := metrizableSpaceMetric T
  obtain ⟨d,hcd,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hd0 : 0 < d := by
    have hp : (0 : ℝ≥0∞) < d := (show (0 : ℝ≥0∞) ≤ c from zero_le).trans_lt hcd
    exact_mod_cast hp
  have heq : measureFamilyModulus (univ : Set X) Z σ (fun x => (f x.val).val) =
      measureFamilyModulus X Z σ (fun x => (f x).val) := by
    apply measureFamilyModulus_eq_of_range_eq
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x,mem_univ x⟩,rfl⟩
  obtain ⟨C,F,_,hC,hanti,hmesh,hlarge⟩ := exists_modulus_finite_mesh σ
    (fun x => (f x).val) isClosed_univ (c := (d : ℝ≥0∞)) (heq.symm ▸ hd)
  have hne (n : ℕ) : (C n).Nonempty := by
    by_contra hn
    let : IsEmpty (C n) := ⟨fun x => hn ⟨x.val,x.property⟩⟩
    have hm := hlarge n
    rw [measureFamilyModulus_zero_of_isEmpty] at hm
    exact (not_lt_of_ge bot_le) hm
  let U (n : ℕ) : Set (FiniteMeasure Z) := Subtype.val '' closure (f '' C n)
  have hUc (n : ℕ) : IsCompact (U n) := isClosed_closure.isCompact.image continuous_subtype_val
  have hUn (n : ℕ) : (U n).Nonempty := by
    obtain ⟨x,hx⟩ := hne n
    exact ⟨(f x).val,⟨f x,subset_closure (mem_image_of_mem f hx),rfl⟩⟩
  have hUa : Antitone U := fun n m hnm => image_mono (closure_mono (image_mono (hanti hnm)))
  have hUz : (0 : FiniteMeasure Z) ∉ U 0 := by
    rintro ⟨w,_,hw⟩
    exact hz (hw ▸ w.property)
  have hUl (n : ℕ) : (d : ℝ≥0∞) < measureFamilyModulus (U n) Z σ (fun v => v.val) := by
    apply (hlarge n).trans_le
    apply measureFamilyModulus_mono_range
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨(f x.val).val,⟨f x.val,subset_closure (mem_image_of_mem f x.property),rfl⟩⟩,rfl⟩
  have hlow := compact_intersection_modulus_lower σ U hUc hUn hUa hUz hd0 hUl
  let S : Set (FiniteMeasure Z) := (fun x => (f x).val) '' (⋂ n, C n)
  have hSc : IsCompact S := (compact_iInter_of_finite_mesh C hC F hmesh).image
    (continuous_subtype_val.comp hf)
  have hIS : (⋂ n, U n) ⊆ S := by
    intro v hv
    obtain ⟨w,_,hwv⟩ := mem_iInter.mp hv 0
    have hw : w ∈ ⋂ n, closure (f '' C n) := by
      apply mem_iInter.mpr
      intro n
      obtain ⟨w',hw',he⟩ := mem_iInter.mp hv n
      have heq : w' = w := Subtype.ext (he.trans hwv.symm)
      exact heq ▸ hw'
    rw [← image_iInter_eq_iInter_closure_of_finite_mesh C hC hanti F hmesh f hf] at hw
    obtain ⟨x,hx,hfx⟩ := hw
    exact ⟨x,hx,(congrArg Subtype.val hfx).trans hwv⟩
  refine ⟨S,hSc,?_ ,hcd.trans_le (hlow.trans ?_)⟩
  · rintro v ⟨x,_,rfl⟩
    exact mem_range_self x
  · apply measureFamilyModulus_mono_range
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,hIS v.property⟩,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureQuadraticSum ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_quadratic_sum_density {Z ι : Type*} [MeasurableSpace Z] [Countable ι]
    (σ : Measure Z) (g : ι → Z → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∃ h : Z → ℝ≥0∞, Measurable h ∧ (∀ i z, g i z ≤ h z) ∧
      (∫⁻ z, h z ^ 2 ∂σ) = ∑' i, ∫⁻ z, g i z ^ 2 ∂σ := by
  let h : Z → ℝ≥0∞ := fun z => (∑' i, g i z ^ 2) ^ (1/2 : ℝ)
  have hh : Measurable h :=
    (Measurable.tsum (fun i => (hg i).pow_const 2)).pow_const (1/2 : ℝ)
  have hsq (z : Z) : h z ^ 2 = ∑' i, g i z ^ 2 := by
    dsimp only [h]
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  refine ⟨h,hh,?_,?_⟩
  · intro i z
    have he : (g i z ^ 2) ^ (1/2 : ℝ) = g i z := by
      rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
      norm_num
    rw [← he]
    exact ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun j => g j z ^ 2) i) (by norm_num)
  · simp_rw [hsq]
    exact lintegral_tsum (fun i => ((hg i).pow_const 2).aemeasurable)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FiniteMeasureTightControl ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_compact_finiteMeasure_control
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (T : Set (FiniteMeasure Z)) (h : Z → ℝ≥0∞), IsCompact T ∧ Measurable h ∧
      (∫⁻ z, h z ^ 2 ∂σ) < ε ∧
      ∀ v : FiniteMeasure Z, v ∉ T → 1 ≤ ∫⁻ z, h z ∂(v : Measure Z) := by
  classical
  obtain ⟨b,hb,hbsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (Option ℕ)
  obtain ⟨δ,hδ,hδsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (measure_ne_top σ univ) (hb none).ne'
  let c : ℝ≥0 := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hc2 : c ^ 2 ≤ δ := by
    have h1 : c ≤ 1 := min_le_right _ _
    have hδ' : c ≤ δ := min_le_left _ _
    calc
      c ^ 2 = c*c := pow_two c
      _ ≤ c := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ c from zero_le) h1
      _ ≤ δ := hδ'
  have hcsmall : (c : ℝ≥0∞)^2 * σ univ < b none := by
    exact (mul_le_mul_left (by exact_mod_cast hc2) _).trans_lt hδsmall
  let w (n : ℕ) : ℝ≥0 := n+1
  have hw (n : ℕ) : 0 < w n := by simp [w]
  have he (n : ℕ) : ∃ d : ℝ≥0, 0 < d ∧
      (d : ℝ≥0∞) * (w n : ℝ≥0∞)^2 < b (some n) := by
    exact ENNReal.exists_nnreal_pos_mul_lt (by simp) (hb (some n)).ne'
  choose d hd hdsmall using he
  have hK (n : ℕ) : ∃ K : Set Z, IsCompact K ∧ σ Kᶜ < d n := by
    obtain ⟨K,_,hK,hsmall⟩ := (MeasurableSet.univ : MeasurableSet (univ : Set Z)).exists_isCompact_sdiff_lt (μ := σ) (ε := (d n : ℝ≥0∞))
      (measure_ne_top σ univ) (by exact_mod_cast (hd n).ne')
    exact ⟨K,hK,by simpa only [← compl_eq_univ_sdiff] using hsmall⟩
  choose K hK hKsmall using hK
  let g : Option ℕ → Z → ℝ≥0∞
    | none => fun _ => c
    | some n => (K n)ᶜ.indicator (fun _ => w n)
  have hgm (i : Option ℕ) : Measurable (g i) := by
    cases i with
    | none => exact measurable_const
    | some n => exact measurable_const.indicator (hK n).measurableSet.compl
  have hge (i : Option ℕ) : (∫⁻ z, g i z ^ 2 ∂σ) < b i := by
    cases i with
    | none => simpa [g,lintegral_const] using hcsmall
    | some n =>
      have heq : (fun z => g (some n) z ^ 2) =
          (K n)ᶜ.indicator (fun _ => (w n : ℝ≥0∞)^2) := by
        funext z
        by_cases hz : z ∈ (K n)ᶜ <;> simp [g,hz]
      rw [heq,lintegral_indicator (hK n).measurableSet.compl]
      simp only [lintegral_const,Measure.restrict_apply_univ]
      exact (mul_le_mul_right (hKsmall n).le _).trans_lt
        (by simpa only [mul_comm] using hdsmall n)
  obtain ⟨h,hh,hdom,henergy⟩ := exists_quadratic_sum_density σ g hgm
  let T : Set (FiniteMeasure Z) :=
    {v | v.mass ≤ c⁻¹ ∧ ∀ n, v (K n)ᶜ ≤ (w n)⁻¹}
  have hu : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := by
    simpa [w,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
  have hTc : IsCompact T :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le c⁻¹ hu hK (Or.inl inferInstance)
  refine ⟨T,h,hTc,hh,?_,?_⟩
  · rw [henergy]
    exact (ENNReal.tsum_le_tsum (fun i => (hge i).le)).trans_lt hbsum
  · intro v hv
    by_contra hn
    have hi : (∫⁻ z, h z ∂(v : Measure Z)) < 1 := lt_of_not_ge hn
    have hm : v.mass ≤ c⁻¹ := by
      have hb₀ : (∫⁻ z, g none z ∂(v : Measure Z)) ≤ 1 :=
        (show (∫⁻ z, g none z ∂(v : Measure Z)) ≤ ∫⁻ z, h z ∂(v : Measure Z)
          from lintegral_mono (hdom none)).trans hi.le
      have hb : (c : ℝ≥0∞) * (v : Measure Z) univ ≤ 1 := by
        simpa only [g,lintegral_const] using hb₀
      rw [← FiniteMeasure.ennreal_mass] at hb
      have hb' : c * v.mass ≤ 1 := by exact_mod_cast hb
      have he : v.mass ≤ 1 / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb')
      simpa only [one_div] using he
    have ht (n : ℕ) : v (K n)ᶜ ≤ (w n)⁻¹ := by
      have hb := (lintegral_mono (hdom (some n)) (μ := (v : Measure Z))).trans hi.le
      change (∫⁻ z, (K n)ᶜ.indicator (fun _ => (w n : ℝ≥0∞)) z ∂(v : Measure Z)) ≤ 1 at hb
      rw [lintegral_indicator (hK n).measurableSet.compl,lintegral_const,
        Measure.restrict_apply_univ,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hb
      have hb' : w n * v (K n)ᶜ ≤ 1 := by exact_mod_cast hb
      have he : v (K n)ᶜ ≤ 1 / w n := (le_div_iff₀ (hw n)).mpr (by simpa only [mul_comm] using hb')
      simpa only [one_div] using he
    exact hv ⟨hm,ht⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilySubadditivity ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureFamilyModulus_sqrt_eq_iInf {A Z : Type*} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) :
    (measureFamilyModulus A Z σ K) ^ (1/2 : ℝ) =
      ⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
        (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)),
        (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
  change (ENNReal.orderIsoRpow (1/2) (by norm_num))
    (⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
      (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)), ∫⁻ z, h z^2 ∂σ) = _
  simp only [OrderIso.map_iInf,ENNReal.orderIsoRpow_apply]
lemma measureFamilyModulus_sqrt_subadditive {A Z : Type*} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) (S T : Set A)
    (hcover : S ∪ T = univ) :
    (measureFamilyModulus A Z σ K) ^ (1/2 : ℝ) ≤
      (measureFamilyModulus S Z σ (fun a => K a.val)) ^ (1/2 : ℝ) +
      (measureFamilyModulus T Z σ (fun a => K a.val)) ^ (1/2 : ℝ) := by
  rw [measureFamilyModulus_sqrt_eq_iInf σ (fun a : S => K a.val),
    measureFamilyModulus_sqrt_eq_iInf σ (fun a : T => K a.val)]
  simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  apply le_iInf
  intro g
  apply le_iInf
  intro hg
  apply le_iInf
  intro ga
  have hsum : ∀ a, 1 ≤ ∫⁻ z, h z+g z ∂(K a : Measure Z) := by
    intro a
    have he : a ∈ S ∪ T := hcover ▸ mem_univ a
    rcases he with has | hat
    · exact (ha ⟨a,has⟩).trans (lintegral_mono (fun _ => le_self_add))
    · exact (ga ⟨a,hat⟩).trans (lintegral_mono (fun _ => le_add_self))
  apply (ENNReal.rpow_le_rpow
    (measureFamilyModulus_le_admissible σ K (hh.add hg) hsum) (by norm_num)).trans
  simpa only [Pi.add_apply,ENNReal.rpow_two] using
    ENNReal.lintegral_Lp_add_le (μ := σ) hh.aemeasurable hg.aemeasurable (p := (2 : ℝ)) (by norm_num)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureFamilyCompactLocalization ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_compact_modulus_localization
    {A Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z)
    {c : ℝ≥0∞} (hc : c < measureFamilyModulus A Z σ K) :
    ∃ T : Set (FiniteMeasure Z), IsCompact T ∧
      c < measureFamilyModulus {a | K a ∈ T} Z σ (fun a => K a.val) := by
  have hr := ENNReal.rpow_lt_rpow hc (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨δ,hδ,hδlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr
  have he : (0 : ℝ≥0∞) < (δ : ℝ≥0∞)^2 := by positivity
  obtain ⟨T,h,hT,hh,henergy,hcontrol⟩ := exists_compact_finiteMeasure_control σ he
  refine ⟨T,hT,?_⟩
  let S : Set A := {a | K a ∈ T}
  have hbad : measureFamilyModulus (Sᶜ : Set A) Z σ (fun a => K a.val) < (δ : ℝ≥0∞)^2 := by
    exact (measureFamilyModulus_le_admissible σ (fun a : (Sᶜ : Set A) => K a.val) hh
      (fun a => hcontrol (K a.val) a.property)).trans_lt henergy
  have hbadroot : (measureFamilyModulus (Sᶜ : Set A) Z σ (fun a => K a.val)) ^ (1/2 : ℝ) ≤ δ := by
    have hb := ENNReal.rpow_le_rpow hbad.le (by norm_num : (0 : ℝ) ≤ 1/2)
    simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,
      show (2 : ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] using hb
  by_contra hn
  have hgood : measureFamilyModulus S Z σ (fun a => K a.val) ≤ c := le_of_not_gt hn
  have hsplit := measureFamilyModulus_sqrt_subadditive σ K S Sᶜ (union_compl_self S)
  have hbound : (measureFamilyModulus A Z σ K) ^ (1/2 : ℝ) ≤ c ^ (1/2 : ℝ) + δ :=
    hsplit.trans (add_le_add (ENNReal.rpow_le_rpow hgood (by norm_num)) hbadroot)
  exact (not_lt_of_ge hbound) hδlt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PositiveMassCompactLocalization ===
section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_compact_nonzero_modulus_localization
    {A Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z)
    (hK : ∀ a, K a ≠ 0) {c : ℝ≥0∞}
    (hc : c < measureFamilyModulus A Z σ K) :
    ∃ T : Set (FiniteMeasure Z), IsCompact T ∧ (0 : FiniteMeasure Z) ∉ T ∧
      c < measureFamilyModulus {a | K a ∈ T} Z σ (fun a => K a.val) := by
  obtain ⟨T,hT,hmod⟩ := exists_compact_modulus_localization σ K hc
  let B : Set A := {a | K a ∈ T}
  let S : ℕ → Set B := fun n => {a | 1/((n:ℝ)+1) ≤ ((K a.val).mass : ℝ)}
  have hm : Monotone S := by
    intro n m hnm a ha
    have hnm' : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    exact (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) hnm').trans ha
  have hu : ∀ a : B, ∃ n, a ∈ S n := by
    intro a
    have hmass : 0 < ((K a.val).mass : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff (K a.val)).mpr (hK a.val)))
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hmass)).exists
    exact ⟨n,hn.le⟩
  rw [measureFamilyModulus_iUnion σ (fun a : B => K a.val) S hm hu] at hmod
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp hmod
  let T' : Set (FiniteMeasure Z) := T ∩ {v | 1/((N:ℝ)+1) ≤ (v.mass : ℝ)}
  have hT' : IsCompact T' := hT.inter_right
    (isClosed_le continuous_const (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass))
  have hz : (0 : FiniteMeasure Z) ∉ T' := by
    intro h
    have hp : 0 < 1/((N:ℝ)+1) := by positivity
    have hn : 1/((N:ℝ)+1) ≤ 0 := by simpa using h.2
    exact (not_le_of_gt hp) hn
  refine ⟨T',hT',hz,?_⟩
  have heq : range (fun a : S N => K a.val.val) =
      range (fun a : {a | K a ∈ T'} => K a.val) := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val.val,a.val.property,a.property⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨⟨a.val,a.property.1⟩,a.property.2⟩,rfl⟩
  exact hN.trans_eq (measureFamilyModulus_eq_of_range_eq σ _ _ heq)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.BorelImageCompactModulus ===
section
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_compact_subfamily_of_borel_image
    {A Z : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z) (hKm : Measurable K)
    (hK : ∀ a, K a ≠ 0) {c : ℝ≥0∞}
    (hc : c < measureFamilyModulus A Z σ K) :
    ∃ S : Set (FiniteMeasure Z), IsCompact S ∧ S ⊆ range K ∧
      c < measureFamilyModulus S Z σ (fun v => v.val) := by
  classical
  obtain ⟨T,hT,hTz,hmod⟩ := exists_compact_nonzero_modulus_localization σ K hK hc
  let B : Set A := {a | K a ∈ T}
  have hBm : MeasurableSet B := hKm (compact_finiteMeasure_measurableSet hT)
  let : StandardBorelSpace B := hBm.standardBorel
  let := upgradeStandardBorel B
  let : BorelSpace T := compact_finiteMeasure_borel hT
  let : PolishSpace T := compact_finiteMeasure_polish hT
  let f : B → T := fun a => ⟨K a.val,a.property⟩
  have hfm : Measurable f := (hKm.comp measurable_subtype_coe).subtype_mk
  obtain ⟨t,hle,hfc,ht⟩ := hfm.exists_continuous
  have hbe : @BorelSpace B t inferInstance := by
    constructor
    rw [eq_borel_upgradeStandardBorel B,borel_eq_borel_of_le ht _ hle]
    infer_instance
  let : TopologicalSpace B := t
  let : PolishSpace B := ht
  let : BorelSpace B := hbe
  let := upgradeIsCompletelyMetrizable B
  cases isEmpty_or_nonempty B with
  | inl hB =>
    have hz := measureFamilyModulus_zero_of_isEmpty σ (fun a : B => K a.val)
    rw [hz] at hmod
    exact (not_lt_of_ge bot_le hmod).elim
  | inr hB =>
    obtain ⟨S,hS,hSf,hSc⟩ := exists_compact_subfamily_of_continuous_image σ hT hTz f hfc hmod
    refine ⟨S,hS,?_,hSc⟩
    rintro v hv
    obtain ⟨a,ha⟩ := hSf hv
    exact ⟨a.val,ha⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactMeasureDuality ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma compact_measure_image_duality
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    (c : ℝ≥0) (hc : 0 < c)
    (hmod : (c : ℝ≥0∞) < measureFamilyModulus S Z σ (fun v => v.val)) :
    ∃ (η : ProbabilityMeasure (FiniteMeasure Z)) (q : Z → ℝ≥0∞),
      Measurable q ∧ (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ S) ∧
      (∀ E, MeasurableSet E →
        (∫⁻ v, (v : Measure Z) E ∂(η : Measure (FiniteMeasure Z))) = σ.withDensity q E) ∧
      (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hcr : (0 : ℝ) < c := hc
  have hsqrt : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcr
  have hsq : (Real.sqrt (c : ℝ))^2 = c := Real.sq_sqrt c.coe_nonneg
  have hm : ENNReal.ofReal ((Real.sqrt (c : ℝ))^2) <
      measureFamilyModulus S Z σ (fun v => v.val) := by simpa only [hsq,ENNReal.ofReal_coe_nnreal] using hmod
  obtain ⟨P,q,hq,hbar,he⟩ :=
    exists_compact_measure_density_plan σ hS hne hz (Real.sqrt (c : ℝ)) hsqrt hm
  have hval : Measurable (fun v : S => v.val) := measurable_subtype_coe
  let η : ProbabilityMeasure (FiniteMeasure Z) := P.map hval.aemeasurable
  refine ⟨η,q,hq,?_,?_,?_⟩
  · change ∀ᵐ v ∂(P : Measure S).map (fun v : S => v.val), v ∈ S
    apply (ae_map_iff hval.aemeasurable (compact_finiteMeasure_measurableSet hS)).mpr
    exact Eventually.of_forall (fun v => v.property)
  · intro E hE
    change (∫⁻ v, (v : Measure Z) E ∂(P : Measure S).map (fun v : S => v.val)) = _
    have hev : Measurable (fun v : FiniteMeasure Z => (v : Measure Z) E) :=
      (Measure.measurable_coe hE).comp measurable_subtype_coe
    rw [lintegral_map hev hval]
    rw [← compactMeasureBarycenter_apply P hE,hbar]
  · refine he.trans_eq ?_
    rw [inv_pow,hsq,ENNReal.ofReal_inv_of_pos hcr,ENNReal.ofReal_coe_nnreal]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasureImageDualityProof ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma measureImageDuality
    (A Z : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    MeasureImageDuality A Z := by
  classical
  intro K hK σ hσ c hc hmod
  let : IsFiniteMeasure σ := hσ
  let : MeasurableSingletonClass (FiniteMeasure Z) :=
    ⟨fun v => compact_finiteMeasure_measurableSet isCompact_singleton⟩
  by_cases hz : (0 : FiniteMeasure Z) ∈ range K
  · let η : ProbabilityMeasure (FiniteMeasure Z) := ⟨Measure.dirac 0,inferInstance⟩
    refine ⟨η,fun _ => 0,measurable_const,?_,?_,?_⟩
    · change ∀ᵐ v ∂Measure.dirac (0 : FiniteMeasure Z), v ∈ range K
      filter_upwards [ae_eq_dirac (fun v : FiniteMeasure Z => v)] with v hv
      rw [hv]
      exact hz
    · intro E hE
      change (∫⁻ v : FiniteMeasure Z, (v : Measure Z) E ∂Measure.dirac 0) = σ.withDensity (fun _ => 0) E
      simp
    · simp
  · have hnonzero : ∀ a, K a ≠ 0 := by
      intro a ha
      exact hz ⟨a,ha⟩
    obtain ⟨S,hS,hSK,hSm⟩ := exists_compact_subfamily_of_borel_image σ K hK hnonzero hmod
    have hSn : S.Nonempty := by
      by_contra hn
      let : IsEmpty S := ⟨fun x => hn ⟨x.val,x.property⟩⟩
      rw [measureFamilyModulus_zero_of_isEmpty] at hSm
      exact (not_lt_of_ge bot_le) hSm
    have hSz : (0 : FiniteMeasure Z) ∉ S := fun h => hz (hSK h)
    obtain ⟨η,q,hq,hsupp,hbar,he⟩ := compact_measure_image_duality σ hS hSn hSz c hc hSm
    exact ⟨η,q,hq,hsupp.mono (fun v hv => hSK hv),hbar,he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.GDeltaPolish ===
section
open Set Function Topology
noncomputable section
namespace CircleDomainRigidity
lemma polishSpace_of_isGDelta {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {s : Set X} (hs : IsGδ s) : PolishSpace s := by
  obtain ⟨U, hU, rfl⟩ := hs.eq_iInter_nat
  let : ∀ n, PolishSpace (U n) := fun n => (hU n).polishSpace
  let e : (⋂ n, U n) → X × (∀ n, U n) :=
    fun x => (x.val, fun n => ⟨x.val, mem_iInter.mp x.property n⟩)
  have hec : Continuous e := by fun_prop
  have he : IsEmbedding e :=
    .of_comp hec continuous_fst (show IsEmbedding (Prod.fst ∘ e) from .subtypeVal)
  have hr : range e = {p : X × (∀ n, U n) | ∀ n, p.1 = (p.2 n).val} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact fun _ => rfl
    · intro hp
      refine ⟨⟨p.1, mem_iInter.mpr (fun n => ?_)⟩, ?_⟩
      · rw [hp n]
        exact (p.2 n).property
      · apply Prod.ext
        · rfl
        · funext n
          exact Subtype.ext (hp n)
  have hc : IsClosed (range e) := by
    rw [hr, ofPred_forall]
    exact isClosed_iInter (fun n => isClosed_eq continuous_fst
      ((continuous_apply n).comp continuous_snd |>.subtype_val))
  exact (show IsClosedEmbedding e from ⟨he, hc⟩).polishSpace
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ProbabilityMeasureEmbedding ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
lemma measurable_probability_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) :
    Measurable (fun μ : ProbabilityMeasure A => μ.map hf.aemeasurable) := by
  exact ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk
lemma probability_map_leftInverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {g : B → A} (hf : Measurable f) (hg : Measurable g) (h : LeftInverse g f) :
    LeftInverse (fun ν : ProbabilityMeasure B => ν.map hg.aemeasurable) (fun μ : ProbabilityMeasure A => μ.map hf.aemeasurable) := by
  intro μ
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure A).map f).map g = (μ : Measure A)
  rw [Measure.map_map hg hf]
  have he : g ∘ f = id := funext h
  rw [he, Measure.map_id]
lemma range_probability_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty A] {f : A → B} (hf : MeasurableEmbedding f) :
    range (fun μ : ProbabilityMeasure A => μ.map hf.measurable.aemeasurable) =
      {ν : ProbabilityMeasure B | (ν : Measure B) (range f)ᶜ = 0} := by
  ext ν
  constructor
  · rintro ⟨μ, rfl⟩
    change (μ : Measure A).map f (range f)ᶜ = 0
    rw [Measure.map_apply hf.measurable hf.measurableSet_range.compl]
    simp only [preimage_compl, preimage_range, compl_univ, measure_empty]
  · intro hν
    refine ⟨ν.map hf.measurable_invFun.aemeasurable, ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν : Measure B).map hf.invFun).map f = (ν : Measure B)
    rw [Measure.map_map hf.measurable hf.measurable_invFun]
    have ha : ∀ᵐ b ∂(ν : Measure B), b ∈ range f := by
      simpa only [mem_compl_iff, not_not] using measure_eq_zero_iff_ae_notMem.mp hν
    have he : (f ∘ hf.invFun) =ᵐ[(ν : Measure B)] id := by
      filter_upwards [ha] with b hb
      obtain ⟨a, rfl⟩ := hb
      change f (hf.invFun (f a)) = f a
      rw [hf.leftInverse_invFun a]
    rw [Measure.map_congr he, Measure.map_id]
lemma measurableEmbedding_probability_map {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [Nonempty A]
    {f : A → B} (hf : MeasurableEmbedding f) :
    MeasurableEmbedding (fun μ : ProbabilityMeasure A => μ.map hf.measurable.aemeasurable) := by
  apply MeasurableEmbedding.of_measurable_inverse (measurable_probability_map hf.measurable)
  · rw [range_probability_map hf]
    exact ((Measure.measurable_coe hf.measurableSet_range.compl).comp measurable_subtype_coe)
      (measurableSet_singleton 0)
  · exact measurable_probability_map hf.measurable_invFun
  · exact probability_map_leftInverse hf.measurable hf.measurable_invFun hf.leftInverse_invFun
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ProbabilityTopologicalEmbedding ===
section
open Set Function Filter MeasureTheory TopologicalSpace Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma isEmbedding_probability_map
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [MetrizableSpace B] [FirstCountableTopology (ProbabilityMeasure B)]
    {f : A → B} (hf : IsEmbedding f) (hfm : MeasurableEmbedding f) :
    IsEmbedding (fun μ : ProbabilityMeasure A => μ.map hfm.measurable.aemeasurable) := by
  let F : ProbabilityMeasure A → ProbabilityMeasure B := fun μ => μ.map hfm.measurable.aemeasurable
  have hFc : Continuous F := ProbabilityMeasure.continuous_map hf.continuous
  apply IsEmbedding.mk' F
  · intro μ ν h
    apply ProbabilityMeasure.toMeasure_injective
    exact hfm.map_injective (congrArg ProbabilityMeasure.toMeasure h)
  · intro μ
    apply le_antisymm
    · change Tendsto id (comap F (𝓝 (F μ))) (𝓝 μ)
      apply tendsto_of_forall_isOpen_le_liminf'
      intro U hU
      obtain ⟨V, hV, hVU⟩ := hf.isInducing.isOpen_iff.mp hU
      have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (show Tendsto F (comap F (𝓝 (F μ))) (𝓝 (F μ)) from tendsto_comap) hV
      simpa only [id_eq, F, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hf.continuous.measurable hV.measurableSet, hVU] using h
    · exact hFc.continuousAt.le_comap
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PublishedProbabilityTopology ===
section
open MeasureTheory
namespace CircleDomainRigidity
public def StandardBorelProbabilityLaws (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  StandardBorelSpace (ProbabilityMeasure Ω)
public def PolishProbabilityLaws (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] : Prop :=
  PolishSpace (ProbabilityMeasure Ω) ∧ BorelSpace (ProbabilityMeasure Ω)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SupportedProbabilityGDelta ===
section
open Set Function Filter MeasureTheory Topology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma isGDelta_probability_null_closed
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {C : Set X} (hC : IsClosed C) :
    IsGδ {μ : ProbabilityMeasure X | (μ : Measure X) C = 0} := by
  have hsc : UpperSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) C) :=
    upperSemicontinuous_iff_limsup_le.mpr (fun μ =>
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hC)
  have heq : {μ : ProbabilityMeasure X | (μ : Measure X) C = 0} =
      ⋂ n : ℕ, {μ : ProbabilityMeasure X |
        (μ : Measure X) C < ENNReal.ofReal (1 / (n + 1 : ℝ))} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      rw [h]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    · intro h
      apply le_antisymm _ zero_le
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ge_of_tendsto' ht (fun n => (h n).le)
  rw [heq]
  exact IsGδ.iInter_of_isOpen (fun n => hsc.isOpen_preimage _)
lemma isGDelta_supported_probabilities
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {S : Set X} (hS : IsGδ S) :
    IsGδ {μ : ProbabilityMeasure X | (μ : Measure X) Sᶜ = 0} := by
  obtain ⟨U, hU, rfl⟩ := hS.eq_iInter_nat
  have heq : {μ : ProbabilityMeasure X | (μ : Measure X) (⋂ n, U n)ᶜ = 0} =
      ⋂ n, {μ : ProbabilityMeasure X | (μ : Measure X) (U n)ᶜ = 0} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, compl_iInter, measure_iUnion_null_iff]
  rw [heq]
  exact IsGδ.iInter (fun n => isGDelta_probability_null_closed (hU n).isClosed_compl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PolishProbabilityProof ===
section
open Set Function Filter MeasureTheory TopologicalSpace Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma polishProbabilityLaws (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] : PolishProbabilityLaws X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨compact_probability_polish X, compact_probability_borel X⟩
  | inr hX =>
    let : MetricSpace X := metrizableSpaceMetric X
    obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
    have hfm : MeasurableEmbedding f := hf.continuous.measurableEmbedding hf.injective
    let : BorelSpace (ProbabilityMeasure (ℕ → unitInterval)) := compact_probability_borel _
    let : PolishSpace (ProbabilityMeasure (ℕ → unitInterval)) := compact_probability_polish _
    have hF : IsEmbedding (fun μ : ProbabilityMeasure X => μ.map hfm.measurable.aemeasurable) :=
      isEmbedding_probability_map hf hfm
    have hr : IsGδ (range (fun μ : ProbabilityMeasure X => μ.map hfm.measurable.aemeasurable)) := by
      rw [range_probability_map hfm]
      exact isGDelta_supported_probabilities (isGDelta_range_embedding hf)
    let : PolishSpace (range (fun μ : ProbabilityMeasure X => μ.map hfm.measurable.aemeasurable)) :=
      polishSpace_of_isGDelta hr
    have hp : PolishSpace (ProbabilityMeasure X) := hF.toHomeomorph.isClosedEmbedding.polishSpace
    refine ⟨hp, ?_⟩
    have hlo : (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤
        borel (ProbabilityMeasure X) := by
      have h : @Measurable (ProbabilityMeasure X) (Measure X)
          (borel (ProbabilityMeasure X)) inferInstance (fun μ => (μ : Measure X)) := by
        let : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
        let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
        exact measurable_measure_of_continuous_probability continuous_id
      exact h.comap_le
    have hup : borel (ProbabilityMeasure X) ≤
        (inferInstance : MeasurableSpace (ProbabilityMeasure X)) := by
      rw [hF.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
      exact (measurable_probability_map hfm.measurable).comap_le
    exact ⟨le_antisymm hlo hup⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FiniteMeasureCoordinates ===
section
open Set Function MeasureTheory MeasurableSpace
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable (Z : Type*) [MeasurableSpace Z] [CountablyGenerated Z]
public def measureCoordinateSet (s : Finset ℕ) : Set Z :=
  ⋂ n ∈ s, natGeneratingSequence Z n
lemma measurableSet_measureCoordinateSet (s : Finset ℕ) :
    MeasurableSet (measureCoordinateSet Z s) := by
  exact MeasurableSet.biInter s.finite_toSet.countable (fun n _ => measurableSet_natGeneratingSequence n)
lemma measureCoordinateSet_union (s t : Finset ℕ) :
    measureCoordinateSet Z (s ∪ t) = measureCoordinateSet Z s ∩ measureCoordinateSet Z t := by
  ext x
  simp only [measureCoordinateSet, mem_iInter, Finset.mem_union, mem_inter_iff]
  aesop
lemma measureCoordinateSet_generates :
    generateFrom (range (measureCoordinateSet Z)) = (inferInstance : MeasurableSpace Z) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact measurableSet_measureCoordinateSet Z s
  · apply (generateFrom_natGeneratingSequence Z).symm.le.trans
    apply generateFrom_mono
    rintro _ ⟨n, rfl⟩
    refine ⟨{n}, ?_⟩
    simp only [measureCoordinateSet, Finset.mem_singleton, iInter_iInter_eq_left]
public def finiteMeasureCoordinates (μ : FiniteMeasure Z) (s : Finset ℕ) : ℝ≥0∞ :=
  (μ : Measure Z) (measureCoordinateSet Z s)
lemma measurable_finiteMeasureCoordinates : Measurable (finiteMeasureCoordinates Z) := by
  apply measurable_pi_iff.mpr
  intro s
  exact (Measure.measurable_coe (measurableSet_measureCoordinateSet Z s)).comp
    measurable_subtype_coe
lemma injective_finiteMeasureCoordinates : Injective (finiteMeasureCoordinates Z) := by
  intro μ ν h
  apply FiniteMeasure.toMeasure_injective
  apply ext_of_generate_finite (range (measureCoordinateSet Z))
    (measureCoordinateSet_generates Z).symm
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, measureCoordinateSet_union Z s t⟩
  · rintro _ ⟨s, rfl⟩
    exact congrFun h s
  · have hh := congrFun h ∅
    simpa only [finiteMeasureCoordinates, measureCoordinateSet, Finset.notMem_empty,
      iInter_of_empty, iInter_univ] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableBaireBranch ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem exists_nullMeasurable_baire_branch {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : List ℕ → Set X)
    (hA : ∀ s, NullMeasurableSet (A s) μ)
    (hroot : A [] = univ) (hchild : ∀ s, A s ⊆ ⋃ k, A (k::s)) :
    ∃ b : X → (ℕ → ℕ), NullMeasurable b μ ∧
      ∀ x n, x ∈ A (PiNat.res (b x) n) := by
  classical
  let : MeasurableSpace (List ℕ) := ⊤
  have hAm (s : List ℕ) : @MeasurableSet (NullMeasurableSpace X μ) _ (A s) := hA s
  let p (s : List ℕ) (x : NullMeasurableSpace X μ) (k : ℕ) : Prop :=
    (x ∈ A s ∧ x ∈ A (k::s)) ∨ (x ∉ A s ∧ k = 0)
  have hp (s : List ℕ) (x : NullMeasurableSpace X μ) : ∃ k, p s x k := by
    by_cases hx : x ∈ A s
    · obtain ⟨k,hk⟩ := mem_iUnion.mp (hchild s hx)
      exact ⟨k,Or.inl ⟨hx,hk⟩⟩
    · exact ⟨0,Or.inr ⟨hx,rfl⟩⟩
  let next (s : List ℕ) (x : NullMeasurableSpace X μ) : ℕ := Nat.find (hp s x)
  have hnext (s : List ℕ) : Measurable (next s) := by
    apply measurable_find (hp s)
    intro k
    by_cases hk : k = 0
    · convert ((hAm s).inter (hAm (k::s))).union (hAm s).compl using 1
      ext x
      simp only [p,hk,and_true,mem_union,mem_ofPred_eq]
      rfl
    · convert (hAm s).inter (hAm (k::s)) using 1
      ext x
      simp only [p,hk,and_false,or_false,mem_ofPred_eq]
      rfl
  have hchosen (s : List ℕ) (x : NullMeasurableSpace X μ) (hx : x ∈ A s) :
      x ∈ A (next s x :: s) := by
    rcases Nat.find_spec (hp s x) with h | h
    · exact h.2
    · exact (h.1 hx).elim
  have hnextJoint : Measurable (fun q : List ℕ × NullMeasurableSpace X μ => next q.1 q.2) :=
    measurable_from_prod_countable_right hnext
  let state : ℕ → NullMeasurableSpace X μ → List ℕ :=
    Nat.rec (fun _ => []) (fun _ q x => next (q x) x :: q x)
  have hstate (n : ℕ) : Measurable (state n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun q : ℕ × List ℕ => q.1::q.2)).comp
        ((hnextJoint.comp (ih.prodMk measurable_id)).prodMk ih)
  have hinside (n : ℕ) (x : NullMeasurableSpace X μ) : x ∈ A (state n x) := by
    induction n with
    | zero => change x ∈ A []; rw [hroot]; trivial
    | succ n ih => exact hchosen (state n x) x ih
  let b (x : NullMeasurableSpace X μ) (n : ℕ) : ℕ := next (state n x) x
  have hb : Measurable b := measurable_pi_iff.mpr (fun n =>
    hnextJoint.comp ((hstate n).prodMk measurable_id))
  have hres (x : NullMeasurableSpace X μ) (n : ℕ) : PiNat.res (b x) n = state n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change b x n :: PiNat.res (b x) n = b x n :: state n x
      rw [ih]
  refine ⟨b,hb,?_⟩
  intro x n
  exact (congrArg (fun s : List ℕ => x ∈ A s)
    (hres (show NullMeasurableSpace X μ from x) n)).mpr
    (hinside n (show NullMeasurableSpace X μ from x))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BaireRightInverse ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem exists_nullMeasurable_baire_rightInverse {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : (ℕ → ℕ) → X) (hg : Continuous g) (hsurj : Surjective g) :
    ∃ b : X → (ℕ → ℕ), NullMeasurable b μ ∧ ∀ x, g (b x) = x := by
  let A : List ℕ → Set X := fun s => g '' baireWordCylinder s
  have hA (s : List ℕ) : NullMeasurableSet (A s) μ :=
    nullMeasurableSet_analytic_finite μ ((isOpen_baireWordCylinder s).analyticSet_image hg)
  have hroot : A [] = univ := by
    simp only [A,baireWordCylinder_nil,image_univ,hsurj.range_eq]
  have hchild (s : List ℕ) : A s ⊆ ⋃ k, A (k::s) := by
    dsimp only [A]
    rw [← image_iUnion,baireWordCylinder_children]
  obtain ⟨b,hb,hbranch⟩ := exists_nullMeasurable_baire_branch μ A hA hroot hchild
  refine ⟨b,hb,?_⟩
  intro x
  symm
  apply eq_of_prefix_closures hg
  intro n
  have hx := hbranch x n
  have he : baireWordCylinder (PiNat.res (b x) n) = PiNat.cylinder (b x) n := by
    rw [PiNat.cylinder_eq_res]
    ext c
    simp only [baireWordCylinder,PiNat.res_length,mem_ofPred_eq]
  change x ∈ g '' baireWordCylinder (PiNat.res (b x) n) at hx
  exact subset_closure (he ▸ hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.BaireRangeSection ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
theorem exists_nullMeasurable_baire_rangeSection {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : (ℕ → ℕ) → X) (hg : Continuous g) :
    ∃ b : X → (ℕ → ℕ), NullMeasurable b μ ∧ ∀ x ∈ range g, g (b x) = x := by
  let A : List ℕ → Set X := fun s => g '' baireWordCylinder s ∪ (range g)ᶜ
  have hr : NullMeasurableSet (range g) μ := nullMeasurableSet_baire_image_finite μ g hg
  have hA (s : List ℕ) : NullMeasurableSet (A s) μ :=
    (nullMeasurableSet_analytic_finite μ
      ((isOpen_baireWordCylinder s).analyticSet_image hg)).union hr.compl
  have hroot : A [] = univ := by
    simp only [A, baireWordCylinder_nil, image_univ, union_compl_self]
  have hchild (s : List ℕ) : A s ⊆ ⋃ k, A (k::s) := by
    rintro x (hx | hx)
    · have : x ∈ ⋃ k, g '' baireWordCylinder (k::s) := by
        rw [← image_iUnion, baireWordCylinder_children]
        exact hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp this
      exact mem_iUnion.mpr ⟨k, Or.inl hk⟩
    · exact mem_iUnion.mpr ⟨0, Or.inr hx⟩
  obtain ⟨b, hb, hbranch⟩ := exists_nullMeasurable_baire_branch μ A hA hroot hchild
  refine ⟨b, hb, ?_⟩
  intro x hx
  symm
  apply eq_of_prefix_closures hg
  intro n
  have hh := (hbranch x n).resolve_right (not_not.mpr hx)
  have he : baireWordCylinder (PiNat.res (b x) n) = PiNat.cylinder (b x) n := by
    rw [PiNat.cylinder_eq_res]
    ext c
    simp only [baireWordCylinder, PiNat.res_length, mem_ofPred_eq]
  exact subset_closure (he ▸ hh)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableRangeSection ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
theorem exists_nullMeasurable_rangeSection
    {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (K : A → Y) (hK : Measurable K) (μ : Measure Y) [IsFiniteMeasure μ] :
    ∃ s : Y → A, NullMeasurable s μ ∧ ∀ y ∈ range K, K (s y) = y := by
  let := upgradeStandardBorel A
  let graphMap : A → A × Y := fun a => (a, K a)
  have hg : AnalyticSet (range graphMap) := by
    simpa only [image_univ, graphMap, id_eq] using
      (MeasurableSet.univ.analyticSet_image (measurable_id.prodMk hK))
  rw [AnalyticSet] at hg
  obtain ⟨q, hq, hqr⟩ := hg.resolve_left (range_nonempty graphMap).ne_empty
  obtain ⟨b, hb, hbs⟩ := exists_nullMeasurable_baire_rangeSection μ
    (fun z => (q z).2) hq.snd
  refine ⟨fun y => (q (b y)).1, hq.fst.measurable.comp_nullMeasurable hb, ?_⟩
  intro y hy
  have hyr : y ∈ range (fun z => (q z).2) := by
    obtain ⟨a, rfl⟩ := hy
    have ha : graphMap a ∈ range q := hqr ▸ mem_range_self a
    obtain ⟨z, hz⟩ := ha
    exact ⟨z, congrArg Prod.snd hz⟩
  have hmem : q (b y) ∈ range graphMap := hqr.symm ▸ mem_range_self (b y)
  obtain ⟨a, ha⟩ := hmem
  have hfirst := congrArg Prod.fst ha
  have hsecond := congrArg Prod.snd ha
  change a = (q (b y)).1 at hfirst
  change K a = (q (b y)).2 at hsecond
  change K (q (b y)).1 = y
  rw [← hfirst, hsecond, hbs y hyr]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ProbabilityImageLifting ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
theorem exists_probability_lift_of_measurable_injection
    {A B Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (K : A → B) (hK : Measurable K) (e : B → Y) (he : Measurable e)
    (hinj : Injective e) (η : ProbabilityMeasure B)
    (hrange : ∀ᵐ v ∂(η : Measure B), v ∈ range K) :
    ∃ P : ProbabilityMeasure A, P.map hK.aemeasurable = η := by
  have : Nonempty A := by
    obtain ⟨v, a, ha⟩ := hrange.exists
    exact ⟨a⟩
  obtain ⟨s, hs, hsection⟩ := exists_nullMeasurable_rangeSection
    (e ∘ K) (he.comp hK) ((η : Measure B).map e)
  have ht : AEMeasurable (s ∘ e) (η : Measure B) := hs.aemeasurable.comp_measurable he
  refine ⟨η.map ht, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((η : Measure B).map (s ∘ e)).map K = (η : Measure B)
  rw [AEMeasurable.map_map_of_aemeasurable hK.aemeasurable ht]
  have hh : (K ∘ (s ∘ e)) =ᵐ[(η : Measure B)] id := by
    filter_upwards [hrange] with v hv
    apply hinj
    exact hsection (e v) (by obtain ⟨a, rfl⟩ := hv; exact mem_range_self a)
  rw [Measure.map_congr hh, Measure.map_id]
theorem measurePlanLifting (A Z : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    MeasurePlanLifting A Z := by
  intro K hK η hrange
  let : MetricSpace (Finset ℕ → ENNReal) := TopologicalSpace.metrizableSpaceMetric _
  exact exists_probability_lift_of_measurable_injection K hK (finiteMeasureCoordinates Z)
    (measurable_finiteMeasureCoordinates Z) (injective_finiteMeasureCoordinates Z) η hrange
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.StandardBorelEmbedding ===
section
open Set Function MeasureTheory Topology
noncomputable section
namespace CircleDomainRigidity
lemma standardBorel_of_measurableEmbedding
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    {f : A → B} (hf : MeasurableEmbedding f) : StandardBorelSpace A := by
  obtain ⟨t, htB, htP, hclosed, _⟩ := hf.measurableSet_range.isClopenable'
  let : TopologicalSpace B := t
  let : BorelSpace B := htB
  let : PolishSpace B := htP
  let ta : TopologicalSpace A := TopologicalSpace.induced f t
  let : TopologicalSpace A := ta
  have htop : IsClosedEmbedding f := ⟨⟨⟨rfl⟩, hf.injective⟩, hclosed⟩
  refine ⟨⟨ta, ?_, htop.polishSpace⟩⟩
  constructor
  change (inferInstance : MeasurableSpace A) = @borel A ta
  rw [borel_comap, ← BorelSpace.measurable_eq, hf.comap_eq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.StandardBorelProbabilityProof ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
lemma standardBorelProbabilityLaws (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    StandardBorelProbabilityLaws A := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA =>
    have : IsEmpty (ProbabilityMeasure A) := ⟨fun μ => by
      have hm : (μ : Measure A) univ = 1 := measure_univ
      have hu : (univ : Set A) = ∅ := Set.eq_empty_of_isEmpty _
      rw [hu, measure_empty] at hm
      exact zero_ne_one hm⟩
    change StandardBorelSpace (ProbabilityMeasure A)
    infer_instance
  | inr hA =>
    obtain ⟨f, hfm, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated A
    have hf : MeasurableEmbedding f := hfm.measurableEmbedding hfi
    let : BorelSpace (ProbabilityMeasure (ℕ → Bool)) := compact_probability_borel _
    let : PolishSpace (ProbabilityMeasure (ℕ → Bool)) := compact_probability_polish _
    exact standardBorel_of_measurableEmbedding (measurableEmbedding_probability_map hf)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.FiniteTraceMask ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open scoped Classical
 public def finiteTraceMask {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (x : X) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => min (finiteTraceMask cutoff I x t n) (if t ∈ I n then cutoff n x else 1)
 theorem finiteTraceMask_bounds {X : Type*} {cutoff : ℕ → X → ℝ}
    (hcutoff : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) (I : ℕ → Set ℝ) (x : X) (t : ℝ) (n : ℕ) :
    finiteTraceMask cutoff I x t n ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    simp only [finiteTraceMask,mem_Icc]
    constructor
    · apply le_min ih.1
      split_ifs
      · exact (hcutoff n x).1
      · exact zero_le_one
    · exact (min_le_left _ _).trans ih.2
 theorem finiteTraceMask_antitone {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (x : X) (t : ℝ) : Antitone (finiteTraceMask cutoff I x t) := by
  apply antitone_nat_of_succ_le
  intro n
  exact min_le_left _ _
 theorem finiteTraceMask_eq_one {X : Type*} {cutoff : ℕ → X → ℝ} {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {n : ℕ} (h : ∀ j < n, t ∈ I j → cutoff j x = 1) :
    finiteTraceMask cutoff I x t n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finiteTraceMask,ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    by_cases ht : t ∈ I n
    · rw [if_pos ht,h n (Nat.lt_succ_self n) ht,min_self]
    · rw [if_neg ht,min_self]
 theorem finiteTraceMask_le_active {X : Type*} {cutoff : ℕ → X → ℝ} {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {j n : ℕ} (hj : j < n) (ht : t ∈ I j) :
    finiteTraceMask cutoff I x t n ≤ cutoff j x := by
  have he : finiteTraceMask cutoff I x t (j+1) ≤ cutoff j x := by
    simpa only [finiteTraceMask,if_pos ht] using
      min_le_right (finiteTraceMask cutoff I x t j) (cutoff j x)
  exact ((finiteTraceMask_antitone cutoff I x t) hj).trans he
 theorem finiteTraceMask_zero_of_active {X : Type*} {cutoff : ℕ → X → ℝ}
    (hcutoff : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {j n : ℕ} (hj : j < n) (ht : t ∈ I j) (hz : cutoff j x = 0) :
    finiteTraceMask cutoff I x t n = 0 := by
  apply le_antisymm
  · simpa only [hz] using finiteTraceMask_le_active (cutoff := cutoff) (x := x) hj ht
  · exact (finiteTraceMask_bounds hcutoff I x t n).1
 theorem finiteTraceMask_variation {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (x y : X) (t : ℝ) (n : ℕ) :
    |finiteTraceMask cutoff I x t n-finiteTraceMask cutoff I y t n| ≤
      ∑ j ∈ Finset.range n, (I j).indicator (fun _ => |cutoff j x-cutoff j y|) t := by
  induction n with
  | zero => simp [finiteTraceMask]
  | succ n ih =>
    have hs : 0 ≤ ∑ j ∈ Finset.range n, (I j).indicator (fun _ => |cutoff j x-cutoff j y|) t :=
      Finset.sum_nonneg (fun j _ => indicator_nonneg (fun _ _ => abs_nonneg _) t)
    rw [finiteTraceMask,finiteTraceMask,Finset.sum_range_succ]
    have hh := abs_min_sub_min_le_max (finiteTraceMask cutoff I x t n)
      (if t ∈ I n then cutoff n x else 1) (finiteTraceMask cutoff I y t n)
      (if t ∈ I n then cutoff n y else 1)
    apply hh.trans
    apply max_le
    · apply ih.trans
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => abs_nonneg _) _)
    · by_cases ht : t ∈ I n
      · simp only [if_pos ht,indicator_of_mem ht]
        exact le_add_of_nonneg_left hs
      · simp only [if_neg ht,sub_self,abs_zero,indicator_of_notMem ht,add_zero]
        exact hs
 theorem finiteTraceMask_measurable {X : Type*} (cutoff : ℕ → X → ℝ) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (n : ℕ) :
    Measurable (fun t => finiteTraceMask cutoff I x t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.min (Measurable.ite (hI n) measurable_const measurable_const)
 public def infiniteTraceMask {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (x : X) (t : ℝ) : ℝ := ⨅ n, finiteTraceMask cutoff I x t n
 theorem finiteTraceMask_tendsto {X : Type*} {cutoff : ℕ → X → ℝ}
    (hcutoff : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) (I : ℕ → Set ℝ) (x : X) (t : ℝ) :
    Tendsto (finiteTraceMask cutoff I x t) atTop (𝓝 (infiniteTraceMask cutoff I x t)) := by
  apply tendsto_atTop_ciInf (finiteTraceMask_antitone cutoff I x t)
  exact ⟨0,fun _ ⟨n,hn⟩ => hn ▸ (finiteTraceMask_bounds hcutoff I x t n).1⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceCompression ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem null_outside_of_compressed_image_null
    {H : ℝ → ℝ} (hH : Continuous H) (hmono : Monotone H)
    {E S : Set ℝ} (hE : MeasurableSet E)
    (hd : ∀ᵐ x ∂volume, x ∉ E → HasDerivAt H 1 x)
    (hnull : volume (H '' S) = 0) : volume (S \ E) = 0 := by
  let N := toMeasurable volume (H '' S)
  let D := toMeasurable volume {x | x ∉ E ∧ ¬HasDerivAt H 1 x}
  have hN : volume N = 0 := by simpa only [N,measure_toMeasurable] using hnull
  have hD : volume D = 0 := by
    rw [show D = toMeasurable volume {x | x ∉ E ∧ ¬HasDerivAt H 1 x} from rfl,
      measure_toMeasurable]
    simpa only [not_forall,Classical.not_imp,exists_prop] using (ae_iff.mp hd)
  let T := (Eᶜ ∩ H ⁻¹' N) \ D
  have hT : MeasurableSet T :=
    (hE.compl.inter (hH.measurable (measurableSet_toMeasurable _ _))).diff
      (measurableSet_toMeasurable _ _)
  have hder (x : ℝ) (hx : x ∈ T) : HasDerivWithinAt H 1 T x := by
    apply HasDerivAt.hasDerivWithinAt
    by_contra hn
    exact hx.2 (subset_toMeasurable volume _ ⟨hx.1.1,hn⟩)
  have ht0 : volume T = 0 := by
    have he := lintegral_deriv_eq_volume_image_of_monotoneOn hT hder (hmono.monotoneOn T)
    have hi : H '' T ⊆ N := by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2
    have hz := measure_mono_null hi hN
    simpa only [ENNReal.ofReal_one,lintegral_const,one_mul,hz,Measure.restrict_apply_univ] using he
  apply measure_mono_null (t := T ∪ D) _ (measure_union_null ht0 hD)
  intro x hx
  by_cases hxD : x ∈ D
  · exact Or.inr hxD
  · exact Or.inl ⟨⟨hx.2,subset_toMeasurable volume _ (mem_image_of_mem H hx.1)⟩,hxD⟩
 public def traceCompression (E : Set ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, Eᶜ.indicator (fun _ => (1 : ℝ)) s
 theorem traceCompression_intervalIntegrable {E : Set ℝ} (hE : MeasurableSet E)
    (a b : ℝ) : IntervalIntegrable (Eᶜ.indicator (fun _ => (1 : ℝ))) volume a b :=
  intervalIntegrable_iff.mpr
    ((((locallyIntegrable_const (μ := (volume : Measure ℝ)) (1 : ℝ)).indicator hE.compl).integrableOn_isCompact
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
 theorem traceCompression_sub {E : Set ℝ} (hE : MeasurableSet E) (a x y : ℝ) :
    traceCompression E a y-traceCompression E a x =
      ∫ s in x..y, Eᶜ.indicator (fun _ => (1 : ℝ)) s := by
  exact intervalIntegral.integral_interval_sub_left
    (traceCompression_intervalIntegrable hE a y) (traceCompression_intervalIntegrable hE a x)
 theorem traceCompression_monotone {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    Monotone (traceCompression E a) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [traceCompression_sub hE]
  exact intervalIntegral.integral_nonneg_of_forall hxy
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
 theorem traceCompression_lipschitz {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    LipschitzWith 1 (traceCompression E a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← Real.norm_eq_abs,traceCompression_sub hE]
  simpa only [NNReal.coe_one,one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
      (f := Eᶜ.indicator (fun _ => (1 : ℝ)))
      (fun s _ => by simpa using (norm_indicator_le_norm_self (s := Eᶜ) (fun _ => (1 : ℝ)) s))
 theorem traceCompression_ae_deriv {E : Set ℝ} (hE : MeasurableSet E) (a : ℝ) :
    ∀ᵐ x ∂volume, x ∉ E → HasDerivAt (traceCompression E a) 1 x := by
  have hli : LocallyIntegrable (Eᶜ.indicator (fun _ => (1 : ℝ))) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hE.compl
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hli] with x hx hxe
  have hx' := hx a
  rw [indicator_of_mem (show x ∈ Eᶜ from hxe)] at hx'
  exact hx'
 theorem traceCompression_null_recovery {E S : Set ℝ} (hE : MeasurableSet E) (a : ℝ)
    (hn : volume (traceCompression E a '' S) = 0) : volume (S \ E) = 0 :=
  null_outside_of_compressed_image_null (traceCompression_lipschitz hE a).continuous
    (traceCompression_monotone hE a) hE (traceCompression_ae_deriv hE a) hn
 theorem null_of_tail_compressions {E : ℕ → Set ℝ} {S : Set ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (a : ℝ)
    (hnull : ∀ n, volume (traceCompression (E n) a '' S) = 0)
    (htail : Tendsto (fun n => volume (E n)) atTop (𝓝 0)) : volume S = 0 := by
  have hle (n : ℕ) : volume S ≤ volume (E n) := by
    calc
      volume S ≤ volume ((S \ E n) ∪ E n) := measure_mono (by intro x hx; by_cases he : x ∈ E n; exact Or.inr he; exact Or.inl ⟨hx,he⟩)
      _ ≤ volume (S \ E n) + volume (E n) := measure_union_le _ _
      _ = volume (E n) := by rw [traceCompression_null_recovery (hE n) a (hnull n),zero_add]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htail hle) bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskPrimitive ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def finiteTracePrimitive {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (a : ℝ) (x : X) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ s in a..t, finiteTraceMask cutoff I x s n
 public def infiniteTracePrimitive {X : Type*} (cutoff : ℕ → X → ℝ) (I : ℕ → Set ℝ)
    (a : ℝ) (x : X) (t : ℝ) : ℝ :=
  ∫ s in a..t, infiniteTraceMask cutoff I x s
 theorem finiteTraceMask_norm_le {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) (I : ℕ → Set ℝ) (x : X) (s : ℝ) (n : ℕ) :
    ‖finiteTraceMask cutoff I x s n‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (finiteTraceMask_bounds hc I x s n).1]
  exact (finiteTraceMask_bounds hc I x s n).2
 theorem finiteTraceMask_intervalIntegrable {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s => finiteTraceMask cutoff I x s n) volume a b := by
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).def'.mono'
    ((finiteTraceMask_measurable cutoff hI x n).aestronglyMeasurable.restrict)
    (Eventually.of_forall (fun s => finiteTraceMask_norm_le hc I x s n))
 theorem finiteTracePrimitive_sub {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (n : ℕ) (a s t : ℝ) :
    finiteTracePrimitive cutoff I a x t n-finiteTracePrimitive cutoff I a x s n =
      ∫ u in s..t, finiteTraceMask cutoff I x u n :=
  intervalIntegral.integral_interval_sub_left
    (finiteTraceMask_intervalIntegrable hc hI x n a t)
    (finiteTraceMask_intervalIntegrable hc hI x n a s)
 theorem finiteTracePrimitive_lipschitz {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (n : ℕ) (a : ℝ) :
    LipschitzWith 1 (fun t => finiteTracePrimitive cutoff I a x t n) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,Real.dist_eq,← Real.norm_eq_abs,finiteTracePrimitive_sub hc hI]
  simpa only [NNReal.coe_one,one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := s) (b := t)
      (fun u _ => finiteTraceMask_norm_le hc I x u n)
 theorem finiteTracePrimitive_variation {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    (x y : X) (a t : ℝ) (n : ℕ) :
    |finiteTracePrimitive cutoff I a x t n-finiteTracePrimitive cutoff I a y t n| ≤
      ∑ j ∈ Finset.range n, volume.real (I j)*|cutoff j x-cutoff j y| := by
  let p := fun s => ∑ j ∈ Finset.range n, (I j).indicator (fun _ => |cutoff j x-cutoff j y|) s
  have hi (j : ℕ) : Integrable ((I j).indicator (fun _ => |cutoff j x-cutoff j y|)) volume :=
    (integrableOn_const (hIf j)).integrable_indicator (hI j)
  have hp : Integrable p volume := integrable_finsetSum _ (fun j _ => hi j)
  have hp0 (s : ℝ) : 0 ≤ p s :=
    Finset.sum_nonneg (fun j _ => indicator_nonneg (fun _ _ => abs_nonneg _) s)
  rw [finiteTracePrimitive,finiteTracePrimitive,← intervalIntegral.integral_sub
    (finiteTraceMask_intervalIntegrable hc hI x n a t)
    (finiteTraceMask_intervalIntegrable hc hI y n a t),← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in uIoc a t, ‖finiteTraceMask cutoff I x s n-finiteTraceMask cutoff I y s n‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in uIoc a t, p s := integral_mono_of_nonneg
      (Eventually.of_forall (fun _ => norm_nonneg _)) hp.restrict
      (Eventually.of_forall (fun s => by
        simpa only [Real.norm_eq_abs] using finiteTraceMask_variation cutoff I x y s n))
    _ ≤ ∫ s, p s := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hp0) hp
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_indicator_const _ (hI j)
 theorem infiniteTraceMask_bounds {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) (I : ℕ → Set ℝ) (x : X) (s : ℝ) :
    infiniteTraceMask cutoff I x s ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (finiteTraceMask_tendsto hc I x s)
    (Eventually.of_forall (fun n => finiteTraceMask_bounds hc I x s n))
 theorem finiteTracePrimitive_tendsto {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (a t : ℝ) :
    Tendsto (fun n => finiteTracePrimitive cutoff I a x t n) atTop
      (𝓝 (infiniteTracePrimitive cutoff I a x t)) := by
  have ht : Tendsto (fun n => ∫ s in uIoc a t, finiteTraceMask cutoff I x s n) atTop
      (𝓝 (∫ s in uIoc a t, infiniteTraceMask cutoff I x s)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (finiteTraceMask_measurable cutoff hI x n).aestronglyMeasurable.restrict)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a t).def'
      (fun n => Eventually.of_forall (fun s => finiteTraceMask_norm_le hc I x s n))
      (Eventually.of_forall (fun s => finiteTraceMask_tendsto hc I x s))
  simpa only [finiteTracePrimitive,infiniteTracePrimitive,
    intervalIntegral.intervalIntegral_eq_integral_uIoc] using
    ht.const_smul (if a ≤ t then (1 : ℝ) else -1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskTail ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open scoped Classical
 theorem finiteTraceMask_tail_eq {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {N n : ℕ} (hn : N ≤ n)
    (htail : ∀ j, N ≤ j → t ∈ I j → cutoff j x = 1) :
    finiteTraceMask cutoff I x t n = finiteTraceMask cutoff I x t N := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [finiteTraceMask,ih]
    have he : (if t ∈ I n then cutoff n x else 1) = 1 := by
      split_ifs with ht
      · exact htail n hn ht
      · rfl
    rw [he,min_eq_left (finiteTraceMask_bounds hc I x t N).2]
 theorem infiniteTraceMask_tail_eq {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {N : ℕ}
    (htail : ∀ j, N ≤ j → t ∈ I j → cutoff j x = 1) :
    infiniteTraceMask cutoff I x t = finiteTraceMask cutoff I x t N := by
  apply tendsto_nhds_unique (finiteTraceMask_tendsto hc I x t)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (finiteTraceMask_tail_eq hc hn htail).symm
 theorem infiniteTraceMask_measurable {X : Type*} (cutoff : ℕ → X → ℝ)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (x : X) :
    Measurable (infiniteTraceMask cutoff I x) :=
  Measurable.iInf (fun n => finiteTraceMask_measurable cutoff hI x n)
 theorem infiniteTraceMask_intervalIntegrable {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (a b : ℝ) :
    IntervalIntegrable (infiniteTraceMask cutoff I x) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).def'.mono'
    ((infiniteTraceMask_measurable cutoff hI x).aestronglyMeasurable.restrict)
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (infiniteTraceMask_bounds hc I x s).1]
  exact (infiniteTraceMask_bounds hc I x s).2
 theorem tracePrimitive_tail_bound {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J ≠ ∞) {x : X} {N : ℕ}
    (htail : ∀ j, N ≤ j → ∀ t ∈ I j, t ∉ J → cutoff j x = 1)
    (a t : ℝ) :
    |infiniteTracePrimitive cutoff I a x t-finiteTracePrimitive cutoff I a x t N| ≤
      volume.real J := by
  let p := J.indicator (fun _ => (1 : ℝ))
  have hp : Integrable p volume := (integrableOn_const hJf).integrable_indicator hJ
  have hp0 (s : ℝ) : 0 ≤ p s := indicator_nonneg (fun _ _ => zero_le_one) s
  have hbound (s : ℝ) :
      ‖infiniteTraceMask cutoff I x s-finiteTraceMask cutoff I x s N‖ ≤ p s := by
    by_cases hs : s ∈ J
    · rw [show p s = 1 from indicator_of_mem hs _]
      rw [Real.norm_eq_abs,abs_le]
      have h1 := infiniteTraceMask_bounds hc I x s
      have h2 := finiteTraceMask_bounds hc I x s N
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    · rw [infiniteTraceMask_tail_eq hc (fun j hj hij => htail j hj s hij hs),sub_self,norm_zero]
      exact hp0 s
  rw [infiniteTracePrimitive,finiteTracePrimitive,← intervalIntegral.integral_sub
    (infiniteTraceMask_intervalIntegrable hc hI x a t)
    (finiteTraceMask_intervalIntegrable hc hI x N a t),← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in uIoc a t, ‖infiniteTraceMask cutoff I x s-finiteTraceMask cutoff I x s N‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in uIoc a t, p s := integral_mono_of_nonneg
      (Eventually.of_forall (fun _ => norm_nonneg _)) hp.restrict
      (Eventually.of_forall hbound)
    _ ≤ ∫ s, p s := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hp0) hp
    _ = volume.real J := integral_indicator_one hJ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TracePrimitiveContinuity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem finiteTracePrimitive_continuous {X : Type*} [TopologicalSpace X]
    {cutoff : ℕ → X → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    (a : ℝ) (n : ℕ) :
    Continuous (fun p : X × ℝ => finiteTracePrimitive cutoff I a p.1 p.2 n) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let B := fun q : X × ℝ => |q.2-p.2|+
    ∑ j ∈ Finset.range n, volume.real (I j)*|cutoff j q.1-cutoff j p.1|
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hB0 : B p = 0 := by simp [B]
  have hb : Tendsto B (𝓝 p) (𝓝 0) := hB0 ▸ hB.continuousAt.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hb
  intro q
  calc
    _ ≤ dist (finiteTracePrimitive cutoff I a q.1 q.2 n)
          (finiteTracePrimitive cutoff I a q.1 p.2 n)+
        dist (finiteTracePrimitive cutoff I a q.1 p.2 n)
          (finiteTracePrimitive cutoff I a p.1 p.2 n) := dist_triangle _ _ _
    _ ≤ B q := by
      apply add_le_add
      · simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
          (finiteTracePrimitive_lipschitz hc hI q.1 n a).dist_le_mul q.2 p.2
      · simpa only [Real.dist_eq] using finiteTracePrimitive_variation hc hI hIf q.1 p.1 a p.2 n
 theorem infinite_masked_scalar_continuousAt {X : Type*} [TopologicalSpace X]
    {cutoff : ℕ → X → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {b : X → ℝ} {x : X} (hb : ContinuousAt b x) (a : ℝ)
    (htail : ∀ δ > 0, ∃ N : ℕ, ∀ᶠ y in 𝓝 x,
      ∀ j, N ≤ j → ∀ t ∈ I j, t ∉ Ioo (b x-δ) (b x+δ) → cutoff j y = 1) :
    ContinuousAt (fun y => infiniteTracePrimitive cutoff I a y (b y)) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N,hN⟩ := htail δ hδ
  have hNx := hN.self_of_nhds
  have hcont := (finiteTracePrimitive_continuous hc hcc hI hIf a N).continuousAt.comp
    (continuousAt_id.prodMk hb)
  have hnear := hcont.eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hN,hnear] with y hy hnear
  have hJ : MeasurableSet (Ioo (b x-δ) (b x+δ)) := measurableSet_Ioo
  have hJf : volume (Ioo (b x-δ) (b x+δ)) ≠ ∞ := by simp
  have hlen : volume.real (Ioo (b x-δ) (b x+δ)) = 2*δ := by
    rw [Real.volume_real_Ioo_of_le (by linarith : b x-δ ≤ b x+δ)]
    ring
  have h1 := tracePrimitive_tail_bound hc hI hJ hJf hy a (b y)
  have h2 := tracePrimitive_tail_bound hc hI hJ hJf hNx a (b x)
  rw [hlen] at h1 h2
  have h3 : dist (finiteTracePrimitive cutoff I a y (b y) N)
      (finiteTracePrimitive cutoff I a x (b x) N) < δ := hnear
  have hd := dist_triangle (infiniteTracePrimitive cutoff I a y (b y))
    (finiteTracePrimitive cutoff I a y (b y) N) (infiniteTracePrimitive cutoff I a x (b x))
  have hd' := dist_triangle (finiteTracePrimitive cutoff I a y (b y) N)
    (finiteTracePrimitive cutoff I a x (b x) N) (infiniteTracePrimitive cutoff I a x (b x))
  simp only [Real.dist_eq] at hd hd' h3 ⊢
  have h2' : |finiteTracePrimitive cutoff I a x (b x) N-
      infiniteTracePrimitive cutoff I a x (b x)| ≤ 2*δ := by simpa only [abs_sub_comm] using h2
  dsimp only [δ] at *
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TracePrimitivePlateau ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem infiniteTraceMask_zero_of_active {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {t : ℝ} {j : ℕ} (ht : t ∈ I j) (hz : cutoff j x = 0) :
    infiniteTraceMask cutoff I x t = 0 := by
  apply tendsto_nhds_unique (finiteTraceMask_tendsto hc I x t)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  exact (finiteTraceMask_zero_of_active hc hn ht hz).symm
 theorem infiniteTracePrimitive_plateau {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) {x : X} {j : ℕ}
    (hconv : OrdConnected (I j)) (hz : cutoff j x = 0) {s t : ℝ}
    (hs : s ∈ I j) (ht : t ∈ I j) (a : ℝ) :
    infiniteTracePrimitive cutoff I a x s = infiniteTracePrimitive cutoff I a x t := by
  apply sub_eq_zero.mp
  rw [infiniteTracePrimitive,infiniteTracePrimitive,
    intervalIntegral.integral_interval_sub_left
      (infiniteTraceMask_intervalIntegrable hc hI x a s)
      (infiniteTraceMask_intervalIntegrable hc hI x a t)]
  calc
    _ = ∫ u in t..s, (0 : ℝ) := intervalIntegral.integral_congr (fun u hu =>
      infiniteTraceMask_zero_of_active hc (hconv.uIcc_subset ht hs hu) hz)
    _ = 0 := by simp
 theorem infiniteTraceMask_absorbed_tail {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {j N : ℕ} (hj : j < N) (hz : cutoff j x = 0)
    (htail : ∀ k, N ≤ k → ∀ t ∈ I k, cutoff k x ≠ 1 → t ∈ I j) (t : ℝ) :
    infiniteTraceMask cutoff I x t = finiteTraceMask cutoff I x t N := by
  by_cases ht : t ∈ I j
  · rw [infiniteTraceMask_zero_of_active hc ht hz,finiteTraceMask_zero_of_active hc hj ht hz]
  · apply infiniteTraceMask_tail_eq hc
    intro k hk hkI
    by_contra he
    exact ht (htail k hk t hkI he)
 theorem infiniteTracePrimitive_absorbed_tail {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    {x : X} {j N : ℕ} (hj : j < N) (hz : cutoff j x = 0)
    (htail : ∀ k, N ≤ k → ∀ t ∈ I k, cutoff k x ≠ 1 → t ∈ I j) (a t : ℝ) :
    infiniteTracePrimitive cutoff I a x t = finiteTracePrimitive cutoff I a x t N := by
  apply intervalIntegral.integral_congr
  intro u _
  exact infiniteTraceMask_absorbed_tail hc hj hz htail u
 theorem indexed_masked_scalar_continuousAt {X : Type*} [TopologicalSpace X]
    {cutoff : ℕ → X → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {b : X → ℝ} {x : X} {j N : ℕ} (hj : j < N)
    (hconv : OrdConnected (I j)) {β : ℝ} (hβ : β ∈ I j) (a : ℝ)
    (hnear : ∀ᶠ y in 𝓝 x, cutoff j y = 0 ∧ b y ∈ I j ∧
      ∀ k, N ≤ k → ∀ t ∈ I k, cutoff k y ≠ 1 → t ∈ I j) :
    ContinuousAt (fun y => infiniteTracePrimitive cutoff I a y (b y)) x := by
  have hh : (fun y => infiniteTracePrimitive cutoff I a y (b y)) =ᶠ[𝓝 x]
      (fun y => finiteTracePrimitive cutoff I a y β N) := by
    filter_upwards [hnear] with y hy
    rw [infiniteTracePrimitive_plateau hc hI hconv hy.1 hy.2.1 hβ a,
      infiniteTracePrimitive_absorbed_tail hc hj hy.1 hy.2.2 a β]
  have hcont : ContinuousAt (fun y => finiteTracePrimitive cutoff I a y β N) x :=
    (finiteTracePrimitive_continuous hc hcc hI hIf a N).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)
  exact hcont.congr_of_eventuallyEq hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedRelationNeighborhood ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem closed_relation_neighborhood {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {R : X → Y → Prop}
    (hR : IsClosed {p : X × Y | R p.1 p.2}) {K : Set X} {U : Set Y}
    (hU : IsOpen U) (hKU : ∀ x ∈ K, ∀ y, R x y → y ∈ U) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ∀ y, R x y → y ∈ U := by
  let B := {p : X × Y | R p.1 p.2} ∩ (univ ×ˢ Uᶜ)
  have hB : IsClosed B := hR.inter (isClosed_univ.prod hU.isClosed_compl)
  have hproj : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB
  refine ⟨(Prod.fst '' B)ᶜ,hproj.isOpen_compl,?_,?_⟩
  · intro x hx
    rintro ⟨p,hp,hpx⟩
    have hr : R p.1 p.2 := hp.1
    have hr' : R x p.2 := by simpa only [hpx] using hr
    exact hp.2.2 (hKU x hx p.2 hr')
  · intro x hx y hxy
    by_contra hy
    exact hx ⟨(x,y),⟨hxy,⟨mem_univ _,hy⟩⟩,rfl⟩
 theorem closed_relation_selection_continuousAt {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hR : IsClosed {p : X × Y | R p.1 p.2})
    (b : X → Y) (hb : ∀ x, R x (b x)) {x : X}
    (hfiber : ∀ y, R x y → y = b x) : ContinuousAt b x := by
  apply continuousAt_def.mpr
  intro U hU
  obtain ⟨W,hWU,hW,hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V,hV,hxV,hmap⟩ := closed_relation_neighborhood (K := {x}) hR hW (by
    intro z hz y hzy
    rw [mem_singleton_iff] at hz
    subst z
    rwa [hfiber y hzy])
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with z hz
  exact hWU (hmap z hz (b z) (hb z))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ShrinkingBallNeighborhoods ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem nonnegative_square_summable_tendsto_zero {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hs : Summable (fun j => d j^2)) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with j hj
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (hd j)]
  nlinarith
 theorem shrinking_balls_near_compact {X : Type*} [PseudoMetricSpace X]
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (c : ℕ → X) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ z ∈ V, z ∈ ball (c j) (d j) → c j ∈ W := by
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨thickening (δ/2) K,isOpen_thickening,self_subset_thickening (half_pos hδ) K,N,?_⟩
  intro j hj z hz hball
  obtain ⟨k,hk,hzk⟩ := mem_thickening_iff.mp hz
  apply hsub
  apply mem_cthickening_of_dist_le (c j) k δ K hk
  have hcz : dist (c j) z < d j := by simpa only [mem_ball,dist_comm] using hball
  exact (dist_triangle _ _ _).trans ((add_lt_add hcz hzk).le.trans (by linarith [hN j hj]))
 theorem closed_relation_shrinking_intervals {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {R : X → Y → Prop}
    (hR : IsClosed {p : X × Y | R p.1 p.2}) {φ : Y → ℝ} (hφ : Continuous φ)
    {K : Set X} (hK : IsCompact K) {a b η : ℝ} (hη : 0 < η)
    (hmargin : ∀ q ∈ K, ∀ p, R q p → φ p ∈ Ioo (a+η) (b-η))
    (c : ℕ → X) {d ε : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) (I : ℕ → Set ℝ)
    (hI : ∀ j t, t ∈ I j → ∃ p, R (c j) p ∧ |t-φ p| ≤ ε j) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ z ∈ V, z ∈ ball (c j) (d j) → I j ⊆ Ioo a b := by
  obtain ⟨W,hW,hKW,hw⟩ := closed_relation_neighborhood hR
    (isOpen_Ioo.preimage hφ) hmargin
  obtain ⟨V,hV,hKV,N,hN⟩ := shrinking_balls_near_compact hK hW hKW c hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds hη))
  refine ⟨V,hV,hKV,max N M,?_⟩
  intro j hj z hz hbz t ht
  obtain ⟨p,hp,hpt⟩ := hI j t ht
  have hpm := hw (c j) (hN j ((le_max_left _ _).trans hj) z hz hbz) p hp
  have hεj := hM j ((le_max_right _ _).trans hj)
  have habs := abs_le.mp hpt
  constructor <;> linarith [hpm.1,hpm.2,habs.1,habs.2]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CorrespondenceMaskContinuity ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem correspondence_mask_continuousAt_singleton
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hR : IsClosed {p : X × Y | R p.1 p.2})
    {s : X → Y} (hs : ∀ q, R q (s q)) {φ : Y → ℝ} (hφ : Continuous φ)
    {cutoff : ℕ → X → ℝ} (hc : ∀ j q, cutoff j q ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) (c : ℕ → X) {d ε : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hout : ∀ j q, d j ≤ dist q (c j) → cutoff j q = 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ⊤)
    (hrep : ∀ j t, t ∈ I j → ∃ p, R (c j) p ∧ |t-φ p| ≤ ε j)
    {x : X} (hsingle : ∀ p, R x p → p = s x) (a : ℝ) :
    ContinuousAt (fun q => infiniteTracePrimitive cutoff I a q (φ (s q))) x := by
  have hb := hφ.continuousAt.comp (closed_relation_selection_continuousAt hR s hs hsingle)
  apply infinite_masked_scalar_continuousAt hc hcc hI hIf hb a
  intro δ hδ
  obtain ⟨V,hV,hxV,N,hN⟩ := closed_relation_shrinking_intervals hR hφ
    (K := {x}) isCompact_singleton (half_pos hδ)
    (a := φ (s x)-δ) (b := φ (s x)+δ) (by
      intro q hq p hp
      rw [mem_singleton_iff] at hq
      subst q
      rw [hsingle p hp]
      constructor <;> linarith) c hd hε I hrep
  refine ⟨N,?_⟩
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with q hq
  intro j hj t ht hnot
  by_contra hne
  have hball : q ∈ ball (c j) (d j) := by
    rw [mem_ball]
    exact lt_of_not_ge (fun hh => hne (hout j q hh))
  exact hnot (hN j hj q hq hball ht)
 theorem correspondence_mask_indexed_neighborhood
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hR : IsClosed {p : X × Y | R p.1 p.2})
    {s : X → Y} (hs : ∀ q, R q (s q)) {φ : Y → ℝ} (hφ : Continuous φ)
    {cutoff : ℕ → X → ℝ} (hc : ∀ j q, cutoff j q ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) (c : ℕ → X) {d ε : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hout : ∀ j q, d j ≤ dist q (c j) → cutoff j q = 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ⊤)
    (hrep : ∀ j t, t ∈ I j → ∃ p, R (c j) p ∧ |t-φ p| ≤ ε j)
    {K Z : Set X} (hK : IsCompact K) (hZ : IsOpen Z) (hKZ : K ⊆ Z)
    {j : ℕ} (hzero : ∀ q ∈ Z, cutoff j q = 0)
    {A B η β : ℝ} (hη : 0 < η) (hIj : I j = Ioo A B) (hβ : β ∈ I j)
    (hmargin : ∀ q ∈ K, ∀ p, R q p → φ p ∈ Ioo (A+η) (B-η)) (a : ℝ) :
    ∃ (N : ℕ) (V : Set X), IsOpen V ∧ K ⊆ V ∧
      ContinuousOn (fun q => infiniteTracePrimitive cutoff I a q (φ (s q))) V ∧
      ∀ q ∈ V, infiniteTracePrimitive cutoff I a q (φ (s q)) =
        finiteTracePrimitive cutoff I a q β N := by
  obtain ⟨T,hT,hKT,N,hN⟩ := closed_relation_shrinking_intervals hR hφ hK hη
    hmargin c hd hε I hrep
  obtain ⟨W,hW,hKW,hraw⟩ := closed_relation_neighborhood hR ((isOpen_Ioo : IsOpen (Ioo A B)).preimage hφ) (by
    intro q hq p hp
    have h := hmargin q hq p hp
    exact ⟨by linarith [h.1],by linarith [h.2]⟩)
  let V := Z ∩ T ∩ W
  let M := max N (j+1)
  have hV : IsOpen V := (hZ.inter hT).inter hW
  have hKV : K ⊆ V := fun q hq => ⟨⟨hKZ hq,hKT hq⟩,hKW hq⟩
  have hj : j < M := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  have hdata (q : X) (hq : q ∈ V) : cutoff j q = 0 ∧ φ (s q) ∈ I j ∧
      ∀ k, M ≤ k → ∀ t ∈ I k, cutoff k q ≠ 1 → t ∈ I j := by
    refine ⟨hzero q hq.1.1,?_,?_⟩
    · rw [hIj]
      exact hraw q hq.2 _ (hs q)
    · intro k hk t ht hne
      rw [hIj]
      apply hN k ((le_max_left _ _).trans hk) q hq.1.2 _ ht
      rw [mem_ball]
      exact lt_of_not_ge (fun hh => hne (hout k q hh))
  refine ⟨M,V,hV,hKV,?_,?_⟩
  · intro q hq
    apply ContinuousAt.continuousWithinAt
    apply indexed_masked_scalar_continuousAt hc hcc hI hIf hj
      (hIj ▸ ordConnected_Ioo) hβ a
    filter_upwards [hV.mem_nhds hq] with z hz
    exact hdata z hz
  · intro q hq
    have h := hdata q hq
    rw [infiniteTracePrimitive_plateau hc hI (hIj ▸ ordConnected_Ioo) h.1 h.2.1 hβ a,
      infiniteTracePrimitive_absorbed_tail hc hj h.1 h.2.2 a β]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.Conformal ===
section
noncomputable section
open Set
open scoped OnePoint
namespace CircleDomainRigidity
theorem sphereInv_involutive : Function.Involutive sphereInv := by
  intro p
  cases p using OnePoint.rec with
  | infty => simp [sphereInv]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simp [sphereInv]
    · simp [sphereInv, hz, inv_ne_zero hz]
@[simp] theorem sphereInv_sphereInv (p : Sphere) : sphereInv (sphereInv p) = p :=
  sphereInv_involutive p
theorem chart_chartSymm (p : Sphere) (z : ℂ) :
    chart p (chartSymm p z) = z := by
  by_cases hp : p = ∞
  · simp [chart, chartSymm, hp, finiteCoord]
  · simp [chart, chartSymm, hp, finiteCoord]
theorem isConformalAt_id (p : Sphere) : IsConformalAt id p := by
  refine ⟨continuousAt_id, 1, one_ne_zero, ?_⟩
  have heq : (fun z => chart p (chartSymm p z)) = id := funext (chart_chartSymm p)
  change HasDerivAt (fun z => chart p (chartSymm p z)) 1 (chart p p)
  rw [heq]; exact hasDerivAt_id (chart p p)
theorem isConformalEquivalence_id (U : Set Sphere) :
    IsConformalEquivalence id U U := by
  refine ⟨fun p _ => isConformalAt_id p, fun _ h => h, id,
    fun p _ => isConformalAt_id p, fun _ h => h, ?_, ?_⟩
  · intro z _
    rfl
  · intro z _
    rfl
public def KoebeCircleDomainConjecture : Prop :=
  ∀ U : Set Sphere, IsOpen U → IsConnected U →
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f U V
public def CircleDomainRemovabilityRigidity : Prop :=
  ∀ (U V : Set Sphere) (f : Sphere → Sphere),
    IsCircleDomain U → IsCircleDomain V →
    IsConformallyRemovable (frontier U) → IsConformalEquivalence f U V →
    ∃ M : Mobius, ∀ p ∈ U, f p = M • p
theorem circleDomainModel_univ :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f univ V :=
  ⟨univ, id, isCircleDomain_univ, isConformalEquivalence_id univ⟩
theorem circleDomainModel_of_circleDomain {U : Set Sphere} (hU : IsCircleDomain U) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f U V :=
  ⟨U, id, hU, isConformalEquivalence_id U⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Geometry.Cannon.Conformal.Sphere ===
section
section
section
section
noncomputable section
open Set Filter Topology
open scoped OnePoint
namespace CannonMobius
public abbrev Sphere := OnePoint ℂ
public def inv (p : Sphere) : Sphere :=
  p.elim ((0:ℂ):Sphere) (fun z => if z=0 then ∞ else (z⁻¹:ℂ))
@[simp] lemma inv_infty : inv ∞=((0:ℂ):Sphere) := rfl
@[simp] lemma inv_zero : inv ((0:ℂ):Sphere)=∞ := by simp [inv]
lemma inv_coe {z : ℂ} (hz : z ≠ 0) : inv (z:Sphere)=(z⁻¹:ℂ) := by simp [inv,hz]
lemma inv_involutive : Function.Involutive inv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · simp [hz]
    · rw [inv_coe hz,inv_coe (inv_ne_zero hz),inv_inv]
lemma continuous_inv : Continuous inv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ):Sphere)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded : Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝 (0:ℂ)))
    apply ht.congr'
    have hn : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    exact (inv_coe hz).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z=0
    · subst z
      have ht : Tendsto (fun z : ℂ => ((z⁻¹:ℂ):Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
          (tendsto_inv₀_nhdsNE_zero : Tendsto Inv.inv (𝓝[≠] (0:ℂ)) (Bornology.cobounded ℂ))
      have hcon : Tendsto (fun z : ℂ => inv (z:Sphere)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := ht.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => (inv_coe hz).symm))
      have hw : ContinuousWithinAt (fun z : ℂ => inv (z:Sphere)) (univ \ {0}) 0 := by
        simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inv_zero] using hcon
      exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact inv_coe hw
public def inversion : Sphere ≃ₜ Sphere where
  toFun := inv
  invFun := inv
  left_inv := inv_involutive
  right_inv := inv_involutive
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv
public def sphereHomeomorph : Sphere ≃ₜ
    {x : EuclideanSpace ℝ (Fin 3) // x ∈ Metric.sphere 0 1} :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
end CannonMobius
noncomputable section
open Set Filter Topology
namespace CannonConformal
lemma homeomorph_tendsto_cobounded (f : ℂ ≃ₜ ℂ) :
    Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  simpa only [Metric.cobounded_eq_cocompact] using f.isClosedEmbedding.tendsto_cocompact
public def inverted (f : ℂ → ℂ) (z : ℂ) : ℂ := (f z⁻¹)⁻¹
lemma inverted_zero {f : ℂ → ℂ} (h0 : f 0=0) : inverted f 0=0 := by
  simp [inverted,h0]
lemma inverted_continuousAt_zero (f : ℂ ≃ₜ ℂ) (h0 : f 0=0) :
    ContinuousAt (inverted f) 0 := by
  have ht : Tendsto (inverted f) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((homeomorph_tendsto_cobounded f).comp tendsto_inv₀_nhdsNE_zero)
  have hw : ContinuousWithinAt (inverted f) (univ \ {0}) 0 := by
    simpa only [ContinuousWithinAt,compl_eq_univ_sdiff,inverted_zero h0] using ht
  exact (continuousWithinAt_univ _ _).mp (continuousWithinAt_sdiff_self.mp hw)
lemma inverted_differentiable (f : ℂ ≃ₜ ℂ) (h0 : f 0=0)
    (hf : Differentiable ℂ f) : Differentiable ℂ (inverted f) := by
  have hn (z : ℂ) (hz : z ≠ 0) : f z⁻¹ ≠ 0 := by
    intro hh
    exact (inv_ne_zero hz) (f.injective (hh.trans h0.symm))
  have hp (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (inverted f) z :=
    ((hf z⁻¹).comp z (differentiableAt_id.inv hz)).inv (hn z hz)
  intro z
  by_cases hz : z=0
  · subst z
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (show ∀ᶠ z : ℂ in 𝓝[≠] 0, DifferentiableAt ℂ (inverted f) z from
        Filter.Eventually.mono self_mem_nhdsWithin (fun z hz => hp z hz))
      (inverted_continuousAt_zero f h0)).differentiableAt
  · exact hp z hz
lemma inverted_leftInverse (f : ℂ ≃ₜ ℂ) :
    Function.LeftInverse (inverted f.symm) (inverted f) := by
  intro z
  simp [inverted]
theorem biholomorphic_fix_zero_linear (f : ℂ ≃ₜ ℂ) (h0 : f 0=0)
    (hf : Differentiable ℂ f) (hfi : Differentiable ℂ f.symm) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z, f z=a*z := by
  let g := inverted f
  let gi := inverted f.symm
  have h0i : f.symm 0=0 := f.injective (by simp [h0])
  have hg : Differentiable ℂ g := inverted_differentiable f h0 hf
  have hgi : Differentiable ℂ gi := inverted_differentiable f.symm h0i hfi
  have hg0 : g 0=0 := inverted_zero h0
  have hcomp : gi ∘ g=id := funext (inverted_leftInverse f)
  have hd := (hgi (g 0)).hasDerivAt.comp 0 (hg 0).hasDerivAt
  have ha : deriv g 0 ≠ 0 := by
    have hh : deriv gi (g 0)*deriv g 0=1 := by
      rw [hcomp] at hd
      exact hd.unique (hasDerivAt_id 0)
    intro he
    rw [he,mul_zero] at hh
    exact zero_ne_one hh
  let a : ℂ := (deriv g 0)⁻¹
  have hds : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp)).mpr hf.differentiableOn)
  have ht : Tendsto (fun z : ℂ => (dslope g 0 z⁻¹)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 a) := by
    have hh := (continuousAt_dslope_same.mpr (hg 0)).tendsto.comp tendsto_inv₀_cobounded
    rw [dslope_same] at hh
    exact hh.inv₀ ha
  have heq : (fun z : ℂ => (dslope g 0 z⁻¹)⁻¹) =ᶠ[Bornology.cobounded ℂ]
      dslope f 0 := by
    have hn : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hn] with z hz
    have hfz : f z ≠ 0 := fun hh => hz (f.injective (hh.trans h0.symm))
    rw [dslope_of_ne _ (inv_ne_zero hz),dslope_of_ne _ hz]
    simp only [slope,g,inverted,inv_inv,inv_zero,h0,vsub_eq_sub,sub_zero,smul_eq_mul]
    field_simp
  have ht' : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 a) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact ht.congr' heq
  refine ⟨a,inv_ne_zero ha,?_⟩
  intro z
  have hh := hds.apply_eq_of_tendsto_cocompact z ht'
  by_cases hz : z=0
  · simp [hz,h0]
  · rw [dslope_of_ne _ hz] at hh
    simp only [slope,h0,vsub_eq_sub,sub_zero,smul_eq_mul] at hh
    calc
      f z = z*(z⁻¹*f z) := by rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul]
      _ = a*z := by rw [hh,mul_comm]
theorem biholomorphic_affine (f : ℂ ≃ₜ ℂ)
    (hf : Differentiable ℂ f) (hfi : Differentiable ℂ f.symm) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z=a*z+b := by
  let h := f.trans (Homeomorph.addRight (-f 0))
  have h0 : h 0=0 := by simp [h]
  have hd : Differentiable ℂ h := hf.add_const (-f 0)
  have hdi : Differentiable ℂ h.symm := by
    change Differentiable ℂ (fun z => f.symm (z + -(-f 0)))
    simpa only [neg_neg,Function.comp_def,id_eq] using
      hfi.comp (differentiable_id.add_const (f 0))
  obtain ⟨a,ha,he⟩ := biholomorphic_fix_zero_linear h h0 hd hdi
  refine ⟨a,f 0,ha,?_⟩
  intro z
  have hh := he z
  change f z + -(f 0)=a*z at hh
  linear_combination hh
end CannonConformal
namespace CannonMobius
open Set Filter Topology
open scoped OnePoint
public def coordinate (p : Sphere) : ℂ := p.elim 0 id
@[simp] lemma coordinate_coe (z : ℂ) : coordinate (z:Sphere)=z := rfl
@[simp] lemma coordinate_infty : coordinate ∞=0 := rfl
lemma coe_coordinate {p : Sphere} (hp : p ≠ ∞) : (coordinate p:Sphere)=p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl
lemma continuousAt_coordinate {p : Sphere} (hp : p ≠ ∞) : ContinuousAt coordinate p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact OnePoint.continuousAt_coe.mpr continuousAt_id
lemma coe_map_ne_infty (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞) (z : ℂ) : f (z:Sphere) ≠ ∞ :=
  fun he => OnePoint.coe_ne_infty z (f.injective (he.trans hf.symm))
lemma symm_infty (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞) : f.symm ∞=∞ := by
  apply f.injective
  rw [f.apply_symm_apply,hf]
public def finiteRestriction (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞) : ℂ ≃ₜ ℂ where
  toFun z := coordinate (f (z:Sphere))
  invFun z := coordinate (f.symm (z:Sphere))
  left_inv z := by
    change coordinate (f.symm (coordinate (f (z:Sphere)):Sphere))=z
    rw [coe_coordinate (coe_map_ne_infty f hf z),f.symm_apply_apply,coordinate_coe]
  right_inv z := by
    change coordinate (f (coordinate (f.symm (z:Sphere)):Sphere))=z
    rw [coe_coordinate (coe_map_ne_infty f.symm (symm_infty f hf) z),f.apply_symm_apply,coordinate_coe]
  continuous_toFun := continuous_iff_continuousAt.mpr (fun z =>
    ContinuousAt.comp (f := fun w : ℂ => f (w:Sphere)) (x := z)
      (continuousAt_coordinate (coe_map_ne_infty f hf z))
      (f.continuous.comp OnePoint.continuous_coe).continuousAt)
  continuous_invFun := continuous_iff_continuousAt.mpr (fun z =>
    ContinuousAt.comp (f := fun w : ℂ => f.symm (w:Sphere)) (x := z)
      (continuousAt_coordinate (coe_map_ne_infty f.symm (symm_infty f hf) z))
      (f.symm.continuous.comp OnePoint.continuous_coe).continuousAt)
lemma restriction_extension (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞) :
    (finiteRestriction f hf).onePointCongr=f := by
  apply Homeomorph.ext
  intro p
  induction p using OnePoint.rec with
  | infty => exact hf.symm
  | coe z => exact coe_coordinate (coe_map_ne_infty f hf z)
public def chart : Bool → Sphere ≃ₜ Sphere
  | false => 1
  | true => inversion
lemma chart_involutive (b : Bool) (p : Sphere) : chart b (chart b p)=p := by
  cases b
  · rfl
  · exact inv_involutive p
@[simp] lemma coordinate_inv_coe (z : ℂ) : coordinate (inv (z:Sphere))=z⁻¹ := by
  by_cases hz : z=0
  · simp [hz]
  · rw [inv_coe hz,coordinate_coe]
public def inChart (s t : Bool) (f : Sphere ≃ₜ Sphere) (z : ℂ) : ℂ :=
  coordinate (chart t (f (chart s (z:Sphere))))
public def chartDomain (s t : Bool) (f : Sphere ≃ₜ Sphere) : Set ℂ :=
  {z | chart t (f (chart s (z:Sphere))) ≠ ∞}
lemma isOpen_chartDomain (s t : Bool) (f : Sphere ≃ₜ Sphere) : IsOpen (chartDomain s t f) :=
  isOpen_compl_singleton.preimage ((chart t).continuous.comp
    (f.continuous.comp ((chart s).continuous.comp OnePoint.continuous_coe)))
public def IsAnalytic (f : Sphere ≃ₜ Sphere) : Prop :=
  ∀ s t, DifferentiableOn ℂ (inChart s t f) (chartDomain s t f)
lemma analytic_differentiableAt {f : Sphere ≃ₜ Sphere} (hf : IsAnalytic f)
    (s t : Bool) {z : ℂ} (hz : z ∈ chartDomain s t f) :
    DifferentiableAt ℂ (inChart s t f) z :=
  (hf s t z hz).differentiableAt ((isOpen_chartDomain s t f).mem_nhds hz)
lemma isAnalytic_mul {f g : Sphere ≃ₜ Sphere} (hf : IsAnalytic f) (hg : IsAnalytic g) :
    IsAnalytic (f*g) := by
  classical
  intro s t z hz
  let p := g (chart s (z:Sphere))
  let u : Bool := if p=∞ then true else false
  have hu : chart u p ≠ ∞ := by
    by_cases hp : p=∞
    · dsimp [u]
      rw [if_pos hp]
      change inv p ≠ ∞
      rw [hp,inv_infty]
      exact OnePoint.coe_ne_infty 0
    · simp [u,hp,chart]
  have hgdom : z ∈ chartDomain s u g := hu
  have he : chart u (inChart s u g z : Sphere)=p := by
    change chart u (coordinate (chart u p):Sphere)=p
    rw [coe_coordinate hu,chart_involutive]
  have hfdom : inChart s u g z ∈ chartDomain u t f := by
    change chart t (f (chart u (inChart s u g z:Sphere))) ≠ ∞
    rw [he]
    exact hz
  have hd := (analytic_differentiableAt hf u t hfdom).comp z
    (analytic_differentiableAt hg s u hgdom)
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hn : ∀ᶠ w in 𝓝 z, w ∈ chartDomain s u g := (isOpen_chartDomain s u g).mem_nhds hgdom
  filter_upwards [hn] with w hw
  change coordinate (chart t (f (g (chart s (w:Sphere)))) )=
    coordinate (chart t (f (chart u (coordinate (chart u (g (chart s (w:Sphere)))):Sphere))))
  rw [coe_coordinate hw,chart_involutive]
lemma restriction_differentiable (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞)
    (ha : IsAnalytic f) : Differentiable ℂ (finiteRestriction f hf) := by
  intro z
  exact analytic_differentiableAt ha false false (coe_map_ne_infty f hf z)
lemma restriction_symm (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞) :
    (finiteRestriction f hf).symm=finiteRestriction f.symm (symm_infty f hf) := rfl
theorem analytic_fix_infty_affine (f : Sphere ≃ₜ Sphere) (hf : f ∞=∞)
    (ha : IsAnalytic f) (hi : IsAnalytic f.symm) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, f (z:Sphere)=(a*z+b:ℂ) := by
  obtain ⟨a,b,ha',he⟩ := CannonConformal.biholomorphic_affine (finiteRestriction f hf)
    (restriction_differentiable f hf ha)
    (restriction_differentiable f.symm (symm_infty f hf) hi)
  refine ⟨a,b,ha',?_⟩
  intro z
  have hh := congrArg (fun z : ℂ => (z:Sphere)) (he z)
  exact (coe_coordinate (coe_map_ne_infty f hf z)).symm.trans hh
end CannonMobius
end
end
end
section
noncomputable section
namespace CannonSphereReflection
open Set Metric Topology
open scoped OnePoint
public abbrev S := OnePoint ℂ
public def reflection : S ≃ₜ S :=
  Complex.conjCLE.toHomeomorph.onePointCongr.trans CannonMobius.inversion
lemma reflection_infty : reflection ∞=((0:ℂ):S) := by
  change CannonMobius.inv ∞=_
  exact CannonMobius.inv_infty
lemma reflection_zero : reflection ((0:ℂ):S)=∞ := by
  change CannonMobius.inv ((starRingEnd ℂ 0:ℂ):S)=_
  simpa only [map_zero] using CannonMobius.inv_zero
lemma reflection_coe {z : ℂ} (hz : z≠0) :
    reflection (z:S)=((starRingEnd ℂ z)⁻¹:ℂ) := by
  change CannonMobius.inv ((starRingEnd ℂ z:ℂ):S)=_
  exact CannonMobius.inv_coe ((map_ne_zero (starRingEnd ℂ)).mpr hz)
lemma reflection_fix {z : ℂ} (hz : z∈sphere (0:ℂ) 1) : reflection (z:S)=(z:S) := by
  have hn : ‖z‖=1 := by simpa only [mem_sphere,dist_zero_right] using hz
  have hne : z≠0 := by intro hh; simp [hh] at hn
  rw [reflection_coe hne,Complex.inv_eq_conj (by simpa using hn)]
  simp
lemma reflection_involutive : Function.Involutive reflection := by
  intro p
  induction p using OnePoint.rec with
  | infty => rw [reflection_infty,reflection_zero]
  | coe z =>
    by_cases hz : z=0
    · subst z; rw [reflection_zero,reflection_infty]
    · rw [reflection_coe hz,reflection_coe (inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz))]
      simp
lemma reflection_image_closedBall :
    reflection '' ((↑) '' closedBall (0:ℂ) 1 : Set S)=
      (((↑) '' ball (0:ℂ) 1 : Set S))ᶜ := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩ hp
    obtain ⟨w,hw,he⟩:=hp
    by_cases hz0 : z=0
    · subst z
      rw [reflection_zero] at he
      exact OnePoint.coe_ne_infty w he
    rw [reflection_coe hz0] at he
    have he' : w=(starRingEnd ℂ z)⁻¹ := OnePoint.coe_injective he
    rw [mem_ball,dist_zero_right,he',norm_inv,Complex.norm_conj] at hw
    rw [mem_closedBall,dist_zero_right] at hz
    have hn : 0<‖z‖ := norm_pos_iff.mpr hz0
    have hi : 1≤‖z‖⁻¹ := (one_le_inv₀ hn).mpr hz
    exact (not_lt_of_ge hi) hw
  · intro hp
    have hq : reflection p∈((↑) '' closedBall (0:ℂ) 1 : Set S) := by
      induction p using OnePoint.rec with
      | infty => rw [reflection_infty]; exact ⟨0,by simp,rfl⟩
      | coe z =>
        have hz : 1≤‖z‖ := by
          by_contra hh
          exact hp ⟨z,by simpa only [mem_ball,dist_zero_right] using lt_of_not_ge hh,rfl⟩
        have hz0 : z≠0 := by intro he; norm_num [he] at hz
        rw [reflection_coe hz0]
        refine ⟨(starRingEnd ℂ z)⁻¹,?_,rfl⟩
        rw [mem_closedBall,dist_zero_right,norm_inv,Complex.norm_conj]
        exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).mpr hz
    exact ⟨reflection p,hq,reflection_involutive p⟩
end CannonSphereReflection
end
end
section
noncomputable section
namespace CannonSphereReflection
open Set Metric Topology
open scoped OnePoint
lemma onePoint_image (h : ℂ≃ₜℂ) (A : Set ℂ) :
    h.onePointCongr '' ((↑) '' A : Set S)=((↑) '' (h '' A) : Set S) := by
  rw [image_image,image_image]
  rfl
theorem exists_convex_reflection (K : Set ℂ) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) :
    ∃ J : S≃ₜS,(∀ x∈frontier K,J (x:S)=(x:S)) ∧
      J '' ((↑) '' K : Set S)=(((↑) '' interior K : Set S))ᶜ := by
  obtain ⟨h,hi,hc,hf⟩:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hK.isBounded
  rw [hK.isClosed.closure_eq] at hc
  let J : S≃ₜS:=h.onePointCongr.trans (reflection.trans h.symm.onePointCongr)
  have hInv : h.symm.onePointCongr '' ((↑) '' ball (0:ℂ) 1 : Set S)=((↑) '' interior K : Set S) := by
    rw [onePoint_image,←hi]
    congr 1
    rw [image_image]
    simp only [h.symm_apply_apply,image_id']
  refine ⟨J,?_,?_⟩
  · intro x hx
    have hh : h x∈sphere (0:ℂ) 1 := by rw [←hf]; exact mem_image_of_mem h hx
    change h.symm.onePointCongr (reflection ((h x:ℂ):S))=(x:S)
    rw [reflection_fix hh]
    change ((h.symm (h x):ℂ):S)=(x:S)
    rw [h.symm_apply_apply]
  · calc
      J '' ((↑) '' K : Set S) = h.symm.onePointCongr ''
          (reflection '' (h.onePointCongr '' ((↑) '' K : Set S))) := by
            simp only [image_image]
            rfl
      _ = _ := by
        rw [onePoint_image,hc,reflection_image_closedBall,
          image_compl_eq h.symm.onePointCongr.bijective,hInv]
end CannonSphereReflection
end
end
end
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalComposition ===
section
open Set Filter Classical
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
public def chartTransform (p : Sphere) : Sphere ≃ₜ Sphere :=
  if p = ∞ then CannonMobius.inversion else Homeomorph.refl _
theorem chartTransform_involutive (p : Sphere) : Function.Involutive (chartTransform p) := by
  by_cases hp : p = ∞
  · rw [chartTransform, if_pos hp]
    change Function.Involutive CannonMobius.inv
    exact CannonMobius.inv_involutive
  · simp only [chartTransform, if_neg hp, Homeomorph.refl_apply]
    exact fun _ => rfl
theorem chart_eq_coordinate_transform (p q : Sphere) :
    chart p q = CannonMobius.coordinate (chartTransform p q) := by
  unfold chart chartTransform
  split_ifs <;> rfl
theorem chartSymm_eq_transform (p : Sphere) (z : ℂ) :
    chartSymm p z = chartTransform p (z : Sphere) := by
  unfold chartSymm chartTransform
  split_ifs <;> rfl
theorem chartTransform_center_ne_infty (p : Sphere) : chartTransform p p ≠ ∞ := by
  by_cases hp : p = ∞
  · subst p
    rw [chartTransform, if_pos rfl]
    change CannonMobius.inv ∞ ≠ ∞
    exact OnePoint.coe_ne_infty 0
  · rw [chartTransform, if_neg hp]
    exact hp
theorem chartSymm_chart_of_ne (p q : Sphere) (hq : chartTransform p q ≠ ∞) :
    chartSymm p (chart p q) = q := by
  rw [chartSymm_eq_transform, chart_eq_coordinate_transform, CannonMobius.coe_coordinate hq]
  exact chartTransform_involutive p q
theorem chartSymm_chart_self (p : Sphere) : chartSymm p (chart p p) = p :=
  chartSymm_chart_of_ne p p (chartTransform_center_ne_infty p)
theorem continuous_chartSymm (p : Sphere) : Continuous (chartSymm p) := by
  have heq : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (chartSymm_eq_transform p)
  rw [heq]
  exact (chartTransform p).continuous.comp OnePoint.continuous_coe
theorem eventually_chartSymm_chart (p : Sphere) :
    ∀ᶠ q in 𝓝 p, chartSymm p (chart p q) = q := by
  have hn : ∀ᶠ q in 𝓝 p, chartTransform p q ≠ ∞ :=
    ((chartTransform p).continuous.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds (chartTransform_center_ne_infty p))
  exact hn.mono (fun q hq => chartSymm_chart_of_ne p q hq)
theorem IsConformalAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsConformalAt g (f p)) (hf : IsConformalAt f p) : IsConformalAt (g ∘ f) p := by
  obtain ⟨hfc, df, hdf, hfder⟩ := hf
  obtain ⟨hgc, dg, hdg, hgder⟩ := hg
  refine ⟨hgc.comp hfc, dg * df, mul_ne_zero hdg hdf, ?_⟩
  have hx : chart (f p) (f (chartSymm p (chart p p))) = chart (f p) (f p) := by
    rw [chartSymm_chart_self]
  have hgder' : HasDerivAt
      (fun z => chart (g (f p)) (g (chartSymm (f p) z))) dg
      (chart (f p) (f (chartSymm p (chart p p)))) := hx.symm ▸ hgder
  have hd := hgder'.comp (chart p p) hfder
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc' : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hfc
    have hc := hfc'.comp (continuous_chartSymm p).continuousAt
    simpa only [Function.comp_def, chartSymm_chart_self] using hc.tendsto
  have he := hcont.eventually (eventually_chartSymm_chart (f p))
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz]
theorem IsConformalOn.comp {f g : Sphere → Sphere} {U V : Set Sphere}
    (hg : IsConformalOn g V) (hf : IsConformalOn f U) (hUV : MapsTo f U V) :
    IsConformalOn (g ∘ f) U :=
  fun p hp => (hg (f p) (hUV hp)).comp (hf p hp)
theorem IsConformalEquivalence.trans
    {f g : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hg : IsConformalEquivalence g V W) :
    IsConformalEquivalence (g ∘ f) U W := by
  obtain ⟨hfc, hfUV, fi, hfic, hfiVU, hfleft, hfright⟩ := hf
  obtain ⟨hgc, hgVW, gi, hgic, hgiWV, hgleft, hgright⟩ := hg
  refine ⟨hgc.comp hfc hfUV, hgVW.comp hfUV, fi ∘ gi,
    hfic.comp hgic hgiWV, hfiVU.comp hgiWV, ?_, ?_⟩
  · intro z hz
    simp only [Function.comp_apply, hgleft (f z) (hfUV hz), hfleft z hz]
  · intro w hw
    simp only [Function.comp_apply, hfright (gi w) (hgiWV hw), hgright w hw]
theorem IsConformalEquivalence.symm_exists
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    ∃ g : Sphere → Sphere, IsConformalEquivalence g V U := by
  obtain ⟨hfc, hfUV, g, hgc, hgVU, hleft, hright⟩ := hf
  exact ⟨g, hgc, hgVU, f, hfc, hfUV, hright, hleft⟩
theorem IsConformalEquivalence.bijOn
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V) :
    BijOn f U V := by
  obtain ⟨_, hmap, g, _, hgmap, hleft, hright⟩ := hf
  refine ⟨hmap, ?_, ?_⟩
  · intro x hx y hy hxy
    calc
      x = g (f x) := (hleft x hx).symm
      _ = g (f y) := congrArg g hxy
      _ = y := hleft y hy
  · intro y hy
    exact ⟨g y, hgmap hy, hright y hy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MobiusNormalization ===
section
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
public def affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by dsimp; field_simp; ring
  right_inv z := by dsimp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
public def affineSphere (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (affineHomeomorph a b ha).onePointCongr
public def affineMobius (a b : ℂ) (ha : a ≠ 0) : Mobius :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by simpa using ha)
public def inversionMobius : Mobius :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by norm_num)
theorem affineSphere_eq_smul (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    affineSphere a b ha p = affineMobius a b ha • p := by
  cases p using OnePoint.rec with
  | infty => simp [affineSphere, OnePoint.smul_infty_eq_ite, affineMobius]
  | coe z => simp [affineSphere, affineHomeomorph, OnePoint.smul_some_eq_ite, affineMobius]
theorem inversion_eq_smul (p : Sphere) : CannonMobius.inversion p = inversionMobius • p := by
  change CannonMobius.inv p = inversionMobius • p
  cases p using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, inversionMobius]
  | coe z =>
    by_cases hz : z = 0
    · simp [hz, OnePoint.smul_some_eq_ite, inversionMobius]
    · simp [hz, OnePoint.smul_some_eq_ite, inversionMobius,
        CannonMobius.inv, div_eq_mul_inv]
theorem isRoundClosedDisk_image_mobius {K : Set Sphere} (hK : IsRoundClosedDisk K)
    (M : Mobius) : IsRoundClosedDisk ((fun p : Sphere => M • p) '' K) := by
  obtain ⟨N, rfl⟩ := hK
  refine ⟨M * N, ?_⟩
  rw [Set.image_image]
  congr 1
  funext p
  exact (mul_smul M N p).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleMobiusImage ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
theorem isCircleDomain_image_mobius
    {U : Set Sphere} (hU : IsCircleDomain U) (M : Mobius) (e : Sphere ≃ₜ Sphere)
    (he : ∀ p, e p = M • p) : IsCircleDomain (e '' U) := by
  refine ⟨e.isOpenMap _ hU.1, hU.2.1.image e e.continuous.continuousOn, ?_⟩
  intro p hp
  have hpre : e.symm p ∈ Uᶜ := by
    intro hx
    exact hp ⟨e.symm p, hx, e.apply_symm_apply p⟩
  have hcomponent : e '' connectedComponentIn Uᶜ (e.symm p) =
      connectedComponentIn (e '' U)ᶜ p := by
    rw [e.image_connectedComponentIn hpre, e.image_compl, e.apply_symm_apply]
  rcases hU.2.2 (e.symm p) hpre with ⟨q, hq⟩ | hround
  · left
    refine ⟨e q, ?_⟩
    rw [← hcomponent, hq, image_singleton]
  · right
    rw [← hcomponent]
    have hefun : (e : Sphere → Sphere) = fun x => M • x := funext he
    simpa only [hefun] using isRoundClosedDisk_image_mobius hround M
public def pointToInfinity (p : Sphere) : Sphere ≃ₜ Sphere :=
  p.elim (Homeomorph.refl _) (fun z =>
    (affineSphere 1 (-z) one_ne_zero).trans CannonMobius.inversion)
public def pointToInfinityMobius (p : Sphere) : Mobius :=
  p.elim 1 (fun z => inversionMobius * affineMobius 1 (-z) one_ne_zero)
theorem pointToInfinity_eq_smul (p q : Sphere) :
    pointToInfinity p q = pointToInfinityMobius p • q := by
  cases p using OnePoint.rec with
  | infty => simp [pointToInfinity, pointToInfinityMobius]
  | coe z =>
    change CannonMobius.inversion (affineSphere 1 (-z) one_ne_zero q) = _
    rw [inversion_eq_smul, affineSphere_eq_smul, ← mul_smul]
    rfl
theorem pointToInfinity_apply_self (p : Sphere) : pointToInfinity p p = OnePoint.infty := by
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change CannonMobius.inv (affineSphere 1 (-z) one_ne_zero (z : Sphere)) = OnePoint.infty
    have heq : affineSphere 1 (-z) one_ne_zero (z : Sphere) = ((0 : ℂ) : Sphere) := by
      simp [affineSphere, affineHomeomorph]
    rw [heq]
    exact CannonMobius.inv_zero
theorem pointToInfinity_preserves_circleDomain (p : Sphere)
    {U : Set Sphere} (hU : IsCircleDomain U) :
    IsCircleDomain (pointToInfinity p '' U) :=
  isCircleDomain_image_mobius hU (pointToInfinityMobius p) (pointToInfinity p)
    (pointToInfinity_eq_smul p)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MobiusConformal ===
section
open Set Filter Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
@[simp] theorem finiteCoord_coe (z : ℂ) : finiteCoord (z : Sphere) = z := rfl
theorem finiteCoord_sphereInv_coe (z : ℂ) : finiteCoord (sphereInv (z : Sphere)) = z⁻¹ := by
  change CannonMobius.coordinate (CannonMobius.inv (z : Sphere)) = z⁻¹
  exact CannonMobius.coordinate_inv_coe z
@[simp] theorem chart_coe_apply (p : ℂ) (q : Sphere) :
    chart (p : Sphere) q = finiteCoord q := by
  simp [chart]
@[simp] theorem chart_coe_self (p : ℂ) : chart (p : Sphere) (p : Sphere) = p := by
  simp [finiteCoord]
@[simp] theorem chart_infty_apply (q : Sphere) :
    chart OnePoint.infty q = finiteCoord (sphereInv q) := by simp [chart]
@[simp] theorem sphereInv_infty : sphereInv OnePoint.infty = ((0 : ℂ) : Sphere) := rfl
@[simp] theorem sphereInv_zero : sphereInv ((0 : ℂ) : Sphere) = OnePoint.infty := by
  simp [sphereInv]
@[simp] theorem chart_infty_self : chart OnePoint.infty OnePoint.infty = 0 := by
  simp [finiteCoord]
@[simp] theorem chartSymm_coe_apply (p z : ℂ) : chartSymm (p : Sphere) z = (z : Sphere) := by
  simp [chartSymm]
@[simp] theorem affineSphere_coe (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineSphere a b ha (z : Sphere) = ((a * z + b : ℂ) : Sphere) := rfl
@[simp] theorem affineSphere_infty (a b : ℂ) (ha : a ≠ 0) :
    affineSphere a b ha OnePoint.infty = OnePoint.infty := rfl
theorem isConformalAt_inversion (p : Sphere) : IsConformalAt CannonMobius.inversion p := by
  refine ⟨CannonMobius.inversion.continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨1, one_ne_zero, ?_⟩
    have heq : (fun z => chart (sphereInv OnePoint.infty)
        (sphereInv (chartSymm OnePoint.infty z))) = id := by
      funext z
      simp only [sphereInv_infty, chart_coe_apply, chartSymm, ite_true,
        sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
    change HasDerivAt (fun z => chart (sphereInv OnePoint.infty)
      (sphereInv (chartSymm OnePoint.infty z))) 1 (chart OnePoint.infty OnePoint.infty)
    rw [heq, chart_infty_self]
    exact hasDerivAt_id 0
  | coe z =>
    by_cases hz : z = 0
    · subst z
      refine ⟨1, one_ne_zero, ?_⟩
      have heq : (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
          (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) = id := by
        funext w
        simp only [sphereInv_zero, chart_infty_apply, chartSymm_coe_apply,
          sphereInv_sphereInv, finiteCoord, OnePoint.elim_some, id_eq]
      change HasDerivAt (fun w => chart (sphereInv ((0 : ℂ) : Sphere))
        (sphereInv (chartSymm ((0 : ℂ) : Sphere) w))) 1 (chart ((0 : ℂ) : Sphere) ((0 : ℂ) : Sphere))
      rw [heq, chart_coe_self]
      exact hasDerivAt_id 0
    · refine ⟨-(z ^ 2)⁻¹, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz)), ?_⟩
      have hfp : sphereInv (z : Sphere) = ((z⁻¹ : ℂ) : Sphere) := by simp [sphereInv, hz]
      change HasDerivAt (fun w => chart (sphereInv (z : Sphere))
        (sphereInv (chartSymm (z : Sphere) w))) _ (chart (z : Sphere) (z : Sphere))
      simpa only [hfp, chart_coe_apply, chartSymm_coe_apply,
        finiteCoord_sphereInv_coe, finiteCoord_coe] using hasDerivAt_inv hz
theorem affine_chart_at_infinity (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    chart OnePoint.infty (affineSphere a b ha (chartSymm OnePoint.infty z)) = z / (a + b * z) := by
  by_cases hz : z = 0
  · simp [hz, chart, chartSymm, sphereInv, affineSphere, finiteCoord]
  · have hden : a * z⁻¹ + b = (a + b * z) / z := by field_simp
    have hs : chartSymm OnePoint.infty z = ((z⁻¹ : ℂ) : Sphere) := by
      simp [chartSymm, sphereInv, hz]
    rw [hs, affineSphere_coe]
    rw [chart_infty_apply, finiteCoord_sphereInv_coe, hden, inv_div]
theorem isConformalAt_affineSphere (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha) p := by
  refine ⟨(affineSphere a b ha).continuous.continuousAt, ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have hd := (hasDerivAt_id (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) a).add ((hasDerivAt_id (0 : ℂ)).const_mul b))
      (by simpa using ha)
    have heq : (fun z => chart (affineSphere a b ha OnePoint.infty)
        (affineSphere a b ha (chartSymm OnePoint.infty z))) = fun z => z / (a + b * z) := by
      funext z
      exact affine_chart_at_infinity a b ha z
    rw [heq, chart_infty_self]
    have hscalar : (1 * (a + b * 0) - 0 * (0 + b * 1)) / (a + b * 0) ^ 2 = a⁻¹ := by
      simp only [mul_zero, add_zero, zero_mul, sub_zero, one_mul]
      field_simp
    rw [← hscalar]; exact hd
  | coe z =>
    refine ⟨a, ha, ?_⟩
    simpa only [affineSphere_coe, chart_coe_apply, chartSymm_coe_apply,
      finiteCoord, OnePoint.elim_some, id_eq, mul_one] using
        ((hasDerivAt_id z).const_mul a).add_const b
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ConformalNormalization ===
section
open Set Function
open scoped OnePoint
noncomputable section
namespace CircleDomainRigidity
theorem affineSphere_symm_eq (a b : ℂ) (ha : a ≠ 0) :
    (affineSphere a b ha).symm = affineSphere a⁻¹ (-b / a) (inv_ne_zero ha) := by
  apply Homeomorph.ext
  intro p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (((z - b) / a : ℂ) : Sphere) = ((a⁻¹ * z + -b / a : ℂ) : Sphere)
    congr 1
    ring
theorem isConformalAt_affineSphere_symm (a b : ℂ) (ha : a ≠ 0) (p : Sphere) :
    IsConformalAt (affineSphere a b ha).symm p := by
  rw [affineSphere_symm_eq]
  exact isConformalAt_affineSphere _ _ _ p
theorem isConformalAt_pointToInfinity (p q : Sphere) :
    IsConformalAt (pointToInfinity p) q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt (CannonMobius.inversion ∘ affineSphere 1 (-z) one_ne_zero) q
    exact (isConformalAt_inversion _).comp (isConformalAt_affineSphere _ _ _ q)
theorem isConformalAt_pointToInfinity_symm (p q : Sphere) :
    IsConformalAt (pointToInfinity p).symm q := by
  cases p using OnePoint.rec with
  | infty => exact isConformalAt_id q
  | coe z =>
    change IsConformalAt ((affineSphere 1 (-z) one_ne_zero).symm ∘ CannonMobius.inversion) q
    exact (isConformalAt_affineSphere_symm _ _ _ _).comp (isConformalAt_inversion q)
theorem isConformalEquivalence_of_homeomorph (e : Sphere ≃ₜ Sphere) (U : Set Sphere)
    (he : IsConformalOn e U) (hi : IsConformalOn e.symm (e '' U)) :
    IsConformalEquivalence e U (e '' U) := by
  refine ⟨he, mapsTo_image _ _, e.symm, hi, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [e.symm_apply_apply] using hp
  · intro p _
    exact e.symm_apply_apply p
  · intro p _
    exact e.apply_symm_apply p
theorem isConformalEquivalence_pointToInfinity (p : Sphere) (U : Set Sphere) :
    IsConformalEquivalence (pointToInfinity p) U (pointToInfinity p '' U) :=
  isConformalEquivalence_of_homeomorph _ U (fun q _ => isConformalAt_pointToInfinity p q)
    (fun q _ => isConformalAt_pointToInfinity_symm p q)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MetricConformality ===
section
open Set Filter
open scoped Topology OnePoint Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def sphereLocalMap (f : Sphere → Sphere) (p : Sphere) : ℂ → ℂ :=
  fun z => chart (f p) (f (chartSymm p z))
public def sphereChartMetric (g : (ℝ × ℝ) → PlanarMetric) (p : Sphere) : PlanarMetric := by
  classical
  exact if p = ∞ then (4 : ℝ) • (1 : PlanarMetric) else g (Complex.equivRealProdCLM (finiteCoord p))
public def IsMetricConformalAt (g : (ℝ × ℝ) → PlanarMetric) (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧ DifferentiableAt ℝ (sphereLocalMap f p) (chart p p) ∧
    let A := fderiv ℝ (sphereLocalMap f p) (chart p p)
    ∃ scale : ℝ, 0 < scale ∧
      (A 1).re ^ 2 + (A 1).im ^ 2 = scale * sphereChartMetric g p 0 0 ∧
      (A Complex.I).re ^ 2 + (A Complex.I).im ^ 2 = scale * sphereChartMetric g p 1 1 ∧
      (A 1).re * (A Complex.I).re + (A 1).im * (A Complex.I).im = scale * sphereChartMetric g p 0 1 ∧
      0 < (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im
theorem complex_linear_of_positive_orthogonal_columns
    (A : ℂ →L[ℝ] ℂ) {q : ℝ} (hq : 0 < q)
    (hxx : (A 1).re ^ 2 + (A 1).im ^ 2 = q)
    (hyy : (A Complex.I).re ^ 2 + (A Complex.I).im ^ 2 = q)
    (hxy : (A 1).re * (A Complex.I).re + (A 1).im * (A Complex.I).im = 0)
    (hdet : 0 < (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) :
    A Complex.I = Complex.I • A 1 ∧ A 1 ≠ 0 := by
  let a := (A 1).re
  let b := (A Complex.I).re
  let c := (A 1).im
  let d := (A Complex.I).im
  change a ^ 2 + c ^ 2 = q at hxx
  change b ^ 2 + d ^ 2 = q at hyy
  change a * b + c * d = 0 at hxy
  change 0 < a * d - b * c at hdet
  have hsquare : (a * d - b * c) ^ 2 = q ^ 2 := by
    calc
      _ = (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 := by ring
      _ = q ^ 2 := by rw [hxx, hyy, hxy]; ring
  have hdetq : a * d - b * c = q := (sq_eq_sq₀ hdet.le hq.le).mp hsquare
  have hsum : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by nlinarith
  have had : a = d := by nlinarith [sq_nonneg (b + c)]
  have hbc : b = -c := by nlinarith [sq_nonneg (a - d)]
  constructor
  · apply Complex.ext
    · change b = (Complex.I * A 1).re
      simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] using hbc
    · change d = (Complex.I * A 1).im
      simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] using had.symm
  · intro hzero
    have ha : a = 0 := congrArg Complex.re hzero
    have hc : c = 0 := congrArg Complex.im hzero
    nlinarith
theorem IsMetricConformalAt.isConformalAt
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {p : Sphere}
    (hf : IsMetricConformalAt g f p)
    (hscalar : ∃ c : ℝ, 0 < c ∧ sphereChartMetric g p = c • (1 : PlanarMetric)) :
    IsConformalAt f p := by
  obtain ⟨hc, hd, scale, hscale, hxx, hyy, hxy, hdet⟩ := hf
  obtain ⟨c, hpos, hmetric⟩ := hscalar
  rw [hmetric] at hxx hyy hxy
  norm_num [Matrix.smul_apply, Matrix.one_apply] at hxx hyy hxy
  obtain ⟨hCR, hnonzero⟩ := complex_linear_of_positive_orthogonal_columns
    (fderiv ℝ (sphereLocalMap f p) (chart p p)) (mul_pos hscale hpos) hxx hyy hxy hdet
  refine ⟨hc, fderiv ℝ (sphereLocalMap f p) (chart p p) 1, hnonzero, ?_⟩
  exact complexOfReal_hasDerivAt hd hCR
theorem metric_conformal_on_spherical_background
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {U : Set Sphere}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p)
    (hbackground : ∀ z : ℂ, (z : Sphere) ∈ U →
      g (Complex.equivRealProdCLM z) = sphericalMetricFactor (Complex.equivRealProdCLM z) • 1) :
    IsConformalOn f U := by
  intro p hp
  apply (hf p hp).isConformalAt
  cases p using OnePoint.rec with
  | infty =>
    refine ⟨4, by norm_num, ?_⟩
    rw [sphereChartMetric, if_pos rfl]
  | coe z =>
    refine ⟨sphericalMetricFactor (Complex.equivRealProdCLM z), sphericalMetricFactor_pos _, ?_⟩
    simpa only [sphereChartMetric, OnePoint.coe_ne_infty, ite_false, finiteCoord, OnePoint.elim_some, id_eq] using hbackground z hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothSphereCharts ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def IsSmoothSphereAt (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧ ContDiffAt ℝ ∞ (sphereLocalMap f p) (chart p p)
public def IsSmoothSphereOn (f : Sphere → Sphere) (U : Set Sphere) : Prop :=
  ∀ p ∈ U, IsSmoothSphereAt f p
theorem IsSmoothSphereAt.comp {f g : Sphere → Sphere} {p : Sphere}
    (hg : IsSmoothSphereAt g (f p)) (hf : IsSmoothSphereAt f p) :
    IsSmoothSphereAt (g ∘ f) p := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  have hx : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  have hd := (hx.symm ▸ hg.2).comp (chart p p) hf.2
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hf.1
    simpa only [Function.comp_def, chartSymm_chart_self] using
      (hfc.comp (continuous_chartSymm p).continuousAt).tendsto
  apply hd.congr_of_eventuallyEq
  filter_upwards [hcont.eventually (eventually_chartSymm_chart (f p))] with z hz
  change chart (g (f p)) (g (f (chartSymm p z))) =
    chart (g (f p)) (g (chartSymm (f p) (chart (f p) (f (chartSymm p z)))))
  rw [hz]
theorem isConformalAt_chartTransform (p q : Sphere) : IsConformalAt (chartTransform p) q := by
  by_cases hp : p = OnePoint.infty
  · rw [chartTransform, if_pos hp]
    exact isConformalAt_inversion q
  · rw [chartTransform, if_neg hp]
    exact isConformalAt_id q
theorem analyticAt_finite_map_of_conformal
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U)
    (hf : IsConformalOn f U) {z : ℂ} (hz : (z : Sphere) ∈ U)
    (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    AnalyticAt ℂ (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hmem : ∀ᶠ w : ℂ in 𝓝 z, (w : Sphere) ∈ U :=
    OnePoint.continuous_coe.continuousAt.eventually (hU.mem_nhds hz)
  have hfin : ∀ᶠ w : ℂ in 𝓝 z, f (w : Sphere) ≠ OnePoint.infty :=
    ((hf _ hz).1.comp OnePoint.continuous_coe.continuousAt).eventually
      (isOpen_compl_singleton.mem_nhds hfinite)
  filter_upwards [hmem, hfin] with w hw hfw
  obtain ⟨_, d, _, hd⟩ := hf _ hw
  have heq : (fun y => chart (f (w : Sphere)) (f (chartSymm (w : Sphere) y))) =
      (fun y : ℂ => finiteCoord (f (y : Sphere))) := by
    funext y
    simp only [chart, hfw, ite_false, chartSymm_coe_apply]
  rw [heq, chart_coe_self] at hd
  exact hd.differentiableAt
theorem IsConformalOn.isSmoothSphereAt
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) {p : Sphere} (hp : p ∈ U) : IsSmoothSphereAt f p := by
  let g : Sphere → Sphere := chartTransform (f p) ∘ f ∘ chartTransform p
  let V : Set Sphere := (chartTransform p) ⁻¹' U
  have hV : IsOpen V := hU.preimage (chartTransform p).continuous
  have hg : IsConformalOn g V := by
    intro q hq
    exact (isConformalAt_chartTransform _ _).comp
      ((hf _ hq).comp (isConformalAt_chartTransform _ q))
  have hcenter : chartTransform p ((chart p p : ℂ) : Sphere) = p := by
    rw [← chartSymm_eq_transform]
    exact chartSymm_chart_self p
  have hzV : ((chart p p : ℂ) : Sphere) ∈ V := by
    change chartTransform p ((chart p p : ℂ) : Sphere) ∈ U
    rwa [hcenter]
  have hfin : g ((chart p p : ℂ) : Sphere) ≠ OnePoint.infty := by
    change chartTransform (f p) (f (chartTransform p ((chart p p : ℂ) : Sphere))) ≠ _
    rw [hcenter]
    exact chartTransform_center_ne_infty _
  have ha := analyticAt_finite_map_of_conformal hV hg hzV hfin
  have heq : (fun w : ℂ => finiteCoord (g (w : Sphere))) = sphereLocalMap f p := by
    funext w
    rw [sphereLocalMap, chart_eq_coordinate_transform, chartSymm_eq_transform]
    rfl
  refine ⟨(hf p hp).1, ?_⟩
  rw [heq] at ha
  exact ha.contDiffAt.restrict_scalars ℝ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LaurentNormalization ===
section
open Set Filter Function Asymptotics
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem analyticAt_dslope_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    AnalyticAt ℂ (dslope u 0) 0 := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
theorem reciprocal_germ_normalization {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) (hdu : deriv u 0 ≠ 0) :
    ∃ (a b : ℂ) (R : ℂ → ℂ), a ≠ 0 ∧ AnalyticAt ℂ R 0 ∧
      ∀ z : ℂ, z ≠ 0 → a * (u z)⁻¹ + b = z⁻¹ + z * R z := by
  let v := dslope u 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  have hv0 : v 0 ≠ 0 := by simpa only [v, dslope_same] using hdu
  let q : ℂ → ℂ := fun z => (v z)⁻¹
  have hq : AnalyticAt ℂ q 0 := hv.inv hv0
  let r := dslope q 0
  let t := dslope r 0
  have ht : AnalyticAt ℂ t 0 := analyticAt_dslope_zero (analyticAt_dslope_zero hq)
  have hu_eq (z : ℂ) : u z = z * v z := by
    simpa only [sub_zero, smul_eq_mul, hu0] using (sub_smul_dslope u 0 z).symm
  have hq_eq (z : ℂ) : q z = q 0 + z * r 0 + z ^ 2 * t z := by
    have h1 : z * r z = q z - q 0 := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope q 0 z
    have h2 : z * t z = r z - r 0 := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope r 0 z
    calc
      q z = q 0 + z * r z := by linear_combination -h1
      _ = q 0 + z * r 0 + z ^ 2 * t z := by linear_combination -z * h2
  refine ⟨v 0, -(v 0 * r 0), fun z => v 0 * t z, hv0, analyticAt_const.mul ht, ?_⟩
  intro z hz
  calc
    v 0 * (u z)⁻¹ + -(v 0 * r 0) = v 0 * z⁻¹ * q z - v 0 * r 0 := by
      rw [hu_eq, mul_inv_rev]
      dsimp only [q]
      ring
    _ = z⁻¹ + z * (v 0 * t z) := by
      rw [hq_eq]
      dsimp only [q]
      field_simp
      ring
theorem finiteCoord_sphereInv (p : Sphere) : finiteCoord (sphereInv p) = (finiteCoord p)⁻¹ := by
  cases p using OnePoint.rec with
  | infty => simp [finiteCoord]
  | coe z => simpa only [finiteCoord_coe] using finiteCoord_sphereInv_coe z
theorem analyticAt_infty_chart
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    AnalyticAt ℂ (sphereLocalMap f OnePoint.infty) 0 := by
  let F : Sphere → Sphere := CannonMobius.inversion ∘ f ∘ CannonMobius.inversion
  let V : Set Sphere := CannonMobius.inversion ⁻¹' U
  have hV : IsOpen V := hU.preimage CannonMobius.inversion.continuous
  have hF : IsConformalOn F V := by
    intro p hp
    exact (isConformalAt_inversion _).comp ((hf _ hp).comp (isConformalAt_inversion p))
  have hzero : ((0 : ℂ) : Sphere) ∈ V := by
    change CannonMobius.inv ((0 : ℂ) : Sphere) ∈ U
    simpa only [CannonMobius.inv_zero] using hinf
  have hFzero : F ((0 : ℂ) : Sphere) = ((0 : ℂ) : Sphere) := by
    change CannonMobius.inv (f (CannonMobius.inv ((0 : ℂ) : Sphere))) = _
    rw [CannonMobius.inv_zero, hfix, CannonMobius.inv_infty]
  have ha := analyticAt_finite_map_of_conformal hV hF hzero
    (by rw [hFzero]; exact OnePoint.coe_ne_infty (0 : ℂ))
  change AnalyticAt ℂ (fun z : ℂ => finiteCoord (sphereInv (f (sphereInv (z : Sphere))))) 0 at ha
  have heq : sphereLocalMap f OnePoint.infty =
      (fun z : ℂ => finiteCoord (sphereInv (f (sphereInv (z : Sphere))))) := by
    funext z
    change chart (f OnePoint.infty) (f (chartSymm OnePoint.infty z)) = _
    rw [hfix, chart_infty_apply, chartSymm, if_pos rfl]
  rw [heq]
  exact ha
theorem affine_normalization_expansion
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (a b : ℂ) (R : ℂ → ℂ), a ≠ 0 ∧ AnalyticAt ℂ R 0 ∧
      ∀ z : ℂ, z ≠ 0 → a * finiteCoord (f (z : Sphere)) + b = z + z⁻¹ * R z⁻¹ := by
  have ha := analyticAt_infty_chart hU hf hinf hfix
  have hzero : sphereLocalMap f OnePoint.infty 0 = 0 := by
    simp only [sphereLocalMap, chartSymm, ite_true, sphereInv_zero, hfix, chart_infty_self]
  obtain ⟨_, d, hd, hder⟩ := hf _ hinf
  have hder' : HasDerivAt (sphereLocalMap f OnePoint.infty) d 0 := by
    change HasDerivAt (sphereLocalMap f OnePoint.infty) d
      (chart OnePoint.infty OnePoint.infty) at hder
    rw [chart_infty_self] at hder
    exact hder
  have hdu : deriv (sphereLocalMap f OnePoint.infty) 0 ≠ 0 := hder'.deriv.symm ▸ hd
  obtain ⟨a, b, R, hane, hR, hexp⟩ := reciprocal_germ_normalization ha hzero hdu
  refine ⟨a, b, R, hane, hR, ?_⟩
  intro z hz
  have h := hexp z⁻¹ (inv_ne_zero hz)
  have hchart : (sphereLocalMap f OnePoint.infty z⁻¹)⁻¹ = finiteCoord (f (z : Sphere)) := by
    simp only [sphereLocalMap, hfix, chart_infty_apply, chartSymm, ite_true]
    have hinv : sphereInv ((z⁻¹ : ℂ) : Sphere) = (z : Sphere) := by
      simp [sphereInv, inv_ne_zero hz]
    rw [hinv, finiteCoord_sphereInv, inv_inv]
  simpa only [hchart, inv_inv] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricComposition ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem complex_mul_column_norm (a z : ℂ) :
    (a * z).re ^ 2 + (a * z).im ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
  simp only [Complex.mul_re, Complex.mul_im]
  ring
theorem complex_mul_column_dot (a z w : ℂ) :
    (a * z).re * (a * w).re + (a * z).im * (a * w).im =
      (a.re ^ 2 + a.im ^ 2) * (z.re * w.re + z.im * w.im) := by
  simp only [Complex.mul_re, Complex.mul_im]
  ring
theorem complex_mul_column_det (a z w : ℂ) :
    (a * z).re * (a * w).im - (a * w).re * (a * z).im =
      (a.re ^ 2 + a.im ^ 2) * (z.re * w.im - w.re * z.im) := by
  simp only [Complex.mul_re, Complex.mul_im]
  ring
theorem complex_column_norm_pos {a : ℂ} (ha : a ≠ 0) : 0 < a.re ^ 2 + a.im ^ 2 := by
  have hn : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
    intro h
    have hr : a.re = 0 := by nlinarith [sq_nonneg a.im]
    have hi : a.im = 0 := by nlinarith [sq_nonneg a.re]
    exact ha (Complex.ext hr hi)
  exact lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hn.symm
theorem IsMetricConformalAt.comp_conformal
    {g : (ℝ × ℝ) → FiniteTransfer.PlanarMetric} {f h : Sphere → Sphere} {p : Sphere}
    (hf : IsMetricConformalAt g f p) (hh : IsConformalAt h (f p)) :
    IsMetricConformalAt g (h ∘ f) p := by
  obtain ⟨hfc, hd, scale, hscale, hxx, hyy, hxy, hdet⟩ := hf
  obtain ⟨hhc, a, ha, hader⟩ := hh
  have hx : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  have had : HasFDerivAt (sphereLocalMap h (f p))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ)
      (sphereLocalMap f p (chart p p)) := by
    rw [hx]
    exact hader.hasFDerivAt.restrictScalars ℝ
  have hcomp := had.comp (chart p p) hd.hasFDerivAt
  have hcont : Tendsto (fun z => f (chartSymm p z)) (𝓝 (chart p p)) (𝓝 (f p)) := by
    have hfc' : ContinuousAt f (chartSymm p (chart p p)) := by
      rw [chartSymm_chart_self]
      exact hfc
    have hc := hfc'.comp (continuous_chartSymm p).continuousAt
    simpa only [Function.comp_def, chartSymm_chart_self] using hc.tendsto
  have heq : sphereLocalMap (h ∘ f) p =ᶠ[𝓝 (chart p p)]
      (sphereLocalMap h (f p)) ∘ sphereLocalMap f p := by
    filter_upwards [hcont.eventually (eventually_chartSymm_chart (f p))] with z hz
    simp only [sphereLocalMap, Function.comp_apply]
    rw [hz]
  have hdcomp := hcomp.congr_of_eventuallyEq heq
  have hvalue (z : ℂ) : fderiv ℝ (sphereLocalMap (h ∘ f) p) (chart p p) z =
      a * fderiv ℝ (sphereLocalMap f p) (chart p p) z := by
    rw [hdcomp.fderiv]
    change fderiv ℝ (sphereLocalMap f p) (chart p p) z * a =
      a * fderiv ℝ (sphereLocalMap f p) (chart p p) z
    exact mul_comm _ _
  refine ⟨hhc.comp hfc, hdcomp.differentiableAt,
    (a.re ^ 2 + a.im ^ 2) * scale, mul_pos (complex_column_norm_pos ha) hscale, ?_, ?_, ?_, ?_⟩
  · simp only [hvalue, complex_mul_column_norm, hxx]
    ring
  · simp only [hvalue, complex_mul_column_norm, hyy]
    ring
  · simp only [hvalue, complex_mul_column_dot, hxy]
    ring
  · simp only [hvalue, complex_mul_column_det]
    exact mul_pos (complex_column_norm_pos ha) hdet
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.UpperPairs ===
section
open Set MeasureTheory Finset Filter
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public abbrev UpperPairs (n : ℕ) := (j : Fin n) × Fin j.val
public def upperPair {n : ℕ} (p : UpperPairs n) : Fin n × Fin n :=
  (⟨p.2.val, p.2.isLt.trans p.1.isLt⟩, p.1)
theorem upperPair_ne {n : ℕ} (p : UpperPairs n) : (upperPair p).1 ≠ (upperPair p).2 := by
  intro heq
  have h := congrArg Fin.val heq
  exact (Nat.ne_of_lt p.2.isLt) h
theorem upperPair_covers {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∃ p : UpperPairs n, upperPair p = (i,j) ∨ upperPair p = (j,i) := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨j, ⟨i.val, h⟩⟩, Or.inl ?_⟩
    rfl
  · refine ⟨⟨i, ⟨j.val, h⟩⟩, Or.inr ?_⟩
    rfl
theorem covectorWedges_eq_sum_upperPairs (x y : ℕ → ℝ) (n : ℕ) :
    covectorWedges x y n =
      ∑ p : UpperPairs n, |x p.2.val * y p.1.val - x p.1.val * y p.2.val| := by
  rw [Fintype.sum_sigma]
  unfold covectorWedges
  rw [Finset.sum_range]
  apply sum_congr rfl
  intro j _
  exact Finset.sum_range (fun i : ℕ => |x i * y j.val - x j.val * y i|)
theorem coordinateWedges_eq_sum_upperPairs
    {n : ℕ} (f : Fin n → (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    coordinateWedges (natCoordinateFamily f) n z =
      ∑ p : UpperPairs n,
        |planarWedge (planarGradient (f (upperPair p).1) z)
          (planarGradient (f (upperPair p).2) z)| := by
  rw [coordinateWedges, covectorWedges_eq_sum_upperPairs]
  apply sum_congr rfl
  intro p _
  have h₁ := p.2.isLt.trans p.1.isLt
  have h₂ := p.1.isLt
  simp only [natCoordinateFamily, dif_pos h₁, dif_pos h₂, upperPair,
    planarWedge, mul_comm]
theorem integral_cutoff_wedges_eq_staircaseWedgeCost
    {μ : Measure (ℝ × ℝ)} {n : ℕ}
    (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ : Fin n → ℝ)
    (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ χ z ∧ ∀ i, DifferentiableAt ℝ (u i) z)
    (hi : ∀ p : UpperPairs n, Integrable (fun z => |planarWedge
      (staircaseCovector h δ (χ z) (θ (upperPair p).1) (u (upperPair p).1 z)
        (planarGradient (u (upperPair p).1) z) (planarGradient χ z))
      (staircaseCovector h δ (χ z) (θ (upperPair p).2) (u (upperPair p).2 z)
        (planarGradient (u (upperPair p).2) z) (planarGradient χ z))|) μ) :
    (∫ z, coordinateWedges (natCoordinateFamily
      (fun i => cutoffStaircase (u i) χ (shiftedStaircase h δ (θ i)))) n z ∂μ) =
      staircaseWedgeCost μ upperPair (fun i => planarGradient (u i)) (planarGradient χ)
        u χ h δ θ := by
  unfold staircaseWedgeCost staircasePairCost
  rw [← integral_finsetSum _ (fun p _ => hi p)]
  apply integral_congr_ae
  filter_upwards [hd] with z hz
  rw [coordinateWedges_eq_sum_upperPairs]
  apply sum_congr rfl
  intro p _
  rw [planarGradient_cutoffStaircase (hz.2 _) hz.1 hh hδ hδh,
    planarGradient_cutoffStaircase (hz.2 _) hz.1 hh hδ hδh]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FixedWidthIntegrability ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem periodic_deriv_shiftedStaircase {h δ : ℝ} (hh : 0 < h) (θ : ℝ) :
    Function.Periodic (deriv (shiftedStaircase h δ θ)) h := by
  intro x
  have heq : (fun t => shiftedStaircase h δ θ (t + h)) =
      (fun t => shiftedStaircase h δ θ t + h) :=
    funext (shiftedStaircase_add_period hh δ θ)
  have hd := congrArg (fun f : ℝ → ℝ => deriv f x) heq
  simpa only [deriv_comp_add_const, deriv_add_const] using hd
theorem bounded_staircase_multiplier {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ x : ℝ), χ ∈ Icc 0 1 →
      0 ≤ (1 - χ) + χ * deriv (shiftedStaircase h δ θ) x ∧
      (1 - χ) + χ * deriv (shiftedStaircase h δ θ) x ≤ C := by
  have hc := (contDiff_shiftedStaircase hh hδ hδh θ).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := ((periodic_deriv_shiftedStaircase hh θ).compact_of_continuous
    hh.ne' hc).exists_bound_of_continuousOn continuous_id.continuousOn
  let C : ℝ := 1 + max B 0
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro χ x hχ
  have hd0 := deriv_shiftedStaircase_nonneg hh hδ θ x
  have hdB : deriv (shiftedStaircase h δ θ) x ≤ max B 0 :=
    (le_abs_self _).trans ((hB _ (mem_range_self x)).trans (le_max_left B 0))
  refine ⟨add_nonneg (sub_nonneg.mpr hχ.2) (mul_nonneg hχ.1 hd0), ?_⟩
  have hmul : χ * deriv (shiftedStaircase h δ θ) x ≤ max B 0 := by
    calc
      _ ≤ χ * max B 0 := mul_le_mul_of_nonneg_left hdB hχ.1
      _ ≤ 1 * max B 0 := mul_le_mul_of_nonneg_right hχ.2 (le_max_right _ _)
      _ = _ := one_mul _
  dsimp [C]
  linarith [hχ.1]
theorem integrable_staircase_pair_at_shifts
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v c : X → ℝ × ℝ) (x y χ : X → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c)
    (hx : Measurable x) (hy : Measurable y) (hχ : Measurable χ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (huv : Integrable (fun z => |planarWedge (u z) (v z)|) μ)
    (huc : Integrable (fun z => |planarWedge (u z) (c z)|) μ)
    (hcv : Integrable (fun z => |planarWedge (c z) (v z)|) μ)
    (θ φ : ℝ) :
    Integrable (fun z => |planarWedge
      (staircaseCovector h δ (χ z) θ (x z) (u z) (c z))
      (staircaseCovector h δ (χ z) φ (y z) (v z) (c z))|) μ := by
  obtain ⟨A, hA0, hA⟩ := bounded_staircase_multiplier hh hδ hδh θ
  obtain ⟨B, hB0, hB⟩ := bounded_staircase_multiplier hh hδ hδh φ
  have hmajor := ((huv.const_mul (A * B)).add (huc.const_mul (h * A))).add
    (hcv.const_mul (h * B))
  have hmu := measurable_staircaseCovector hh hδ hδh hχ measurable_const hx hu hc
    (θ := fun _ => θ)
  have hmv := measurable_staircaseCovector hh hδ hδh hχ measurable_const hy hv hc
    (θ := fun _ => φ)
  apply hmajor.mono' (((hmu.fst.mul hmv.snd).sub (hmu.snd.mul hmv.fst)).abs.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_abs]
  have hAz := hA (χ z) (x z) ⟨hχ0 z, hχ1 z⟩
  have hBz := hB (χ z) (y z) ⟨hχ0 z, hχ1 z⟩
  have he := abs_planarWedge_cutoff_le (u z) (v z) (c z) hAz.1 hBz.1
    (abs_shiftedStaircase_sub_le hh δ θ (x z))
    (abs_shiftedStaircase_sub_le hh δ φ (y z))
  apply he.trans
  dsimp only [Pi.add_apply]
  gcongr <;> first | exact hAz.1 | exact hAz.2 | exact hBz.1 | exact hBz.2
theorem integrable_staircase_pair_at_shifts_of_memLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v c : X → ℝ × ℝ) (x y χ : X → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hc : Measurable c)
    (hx : Measurable x) (hy : Measurable y) (hχ : Measurable χ)
    (hu2 : MemLp u 2 μ) (hv2 : MemLp v 2 μ) (hc2 : MemLp c 2 μ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) (θ φ : ℝ) :
    Integrable (fun z => |planarWedge
      (staircaseCovector h δ (χ z) θ (x z) (u z) (c z))
      (staircaseCovector h δ (χ z) φ (y z) (v z) (c z))|) μ :=
  integrable_staircase_pair_at_shifts u v c x y χ hu hv hc hx hy hχ hh hδ hδh hχ0 hχ1
    (integrable_abs_planarWedge_of_memLp hu2 hv2)
    (integrable_abs_planarWedge_of_memLp hu2 hc2)
    (integrable_abs_planarWedge_of_memLp hc2 hv2) θ φ
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ActualWedgeCost ===
section
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def cutoffCoordinateFamily {n : ℕ}
    (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    (h δ : ℝ) (θ : Fin n → ℝ) : Fin n → (ℝ × ℝ) → ℝ :=
  fun i => cutoffStaircase (u i) χ (shiftedStaircase h δ (θ i))
theorem cutoff_wedges_integrable_and_eq_cost
    {μ : Measure (ℝ × ℝ)} {n : ℕ}
    (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    (hu : ∀ i, Measurable (u i)) (hχ : Measurable χ)
    (hdu : ∀ i, Measurable (planarGradient (u i))) (hdχ : Measurable (planarGradient χ))
    (hu2 : ∀ i, MemLp (planarGradient (u i)) 2 μ) (hχ2 : MemLp (planarGradient χ) 2 μ)
    (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ χ z ∧ ∀ i, DifferentiableAt ℝ (u i) z)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) (θ : Fin n → ℝ) :
    Integrable (coordinateWedges (natCoordinateFamily (cutoffCoordinateFamily u χ h δ θ)) n) μ ∧
      (∫ z, coordinateWedges (natCoordinateFamily (cutoffCoordinateFamily u χ h δ θ)) n z ∂μ) =
        staircaseWedgeCost μ upperPair (fun i => planarGradient (u i))
          (planarGradient χ) u χ h δ θ := by
  let d : UpperPairs n → (ℝ × ℝ) → ℝ := fun p z => |planarWedge
    (staircaseCovector h δ (χ z) (θ (upperPair p).1) (u (upperPair p).1 z)
      (planarGradient (u (upperPair p).1) z) (planarGradient χ z))
    (staircaseCovector h δ (χ z) (θ (upperPair p).2) (u (upperPair p).2 z)
      (planarGradient (u (upperPair p).2) z) (planarGradient χ z))|
  have hi (p : UpperPairs n) : Integrable (d p) μ :=
    integrable_staircase_pair_at_shifts_of_memLp _ _ _ _ _ _
      (hdu _) (hdu _) hdχ (hu _) (hu _) hχ (hu2 _) (hu2 _) hχ2
      hh hδ hδh hχ0 hχ1 _ _
  have heq : coordinateWedges (natCoordinateFamily (cutoffCoordinateFamily u χ h δ θ)) n
      =ᵐ[μ] fun z => ∑ p, d p z := by
    filter_upwards [hd] with z hz
    rw [coordinateWedges_eq_sum_upperPairs]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [cutoffCoordinateFamily, d]
    rw [planarGradient_cutoffStaircase (hz.2 _) hz.1 hh hδ hδh,
      planarGradient_cutoffStaircase (hz.2 _) hz.1 hh hδ hδh]
  refine ⟨(integrable_finsetSum _ (fun p _ => hi p)).congr heq.symm, ?_⟩
  exact integral_cutoff_wedges_eq_staircaseWedgeCost u χ hh hδ hδh θ hd hi
theorem exists_grid_for_actual_coordinate_wedges
    {μ : Measure (ℝ × ℝ)} [SFinite μ] {n : ℕ} {S : Type*} [Countable S]
    (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    (hu : ∀ i, Measurable (u i)) (hχ : Measurable χ)
    (hdu : ∀ i, Measurable (planarGradient (u i))) (hdχ : Measurable (planarGradient χ))
    (hu2 : ∀ i, MemLp (planarGradient (u i)) 2 μ) (hχ2 : MemLp (planarGradient χ) 2 μ)
    (hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ χ z ∧ ∀ i, DifferentiableAt ℝ (u i) z)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (Q : ℕ → (Fin n → ℝ) → Prop)
    (hQ : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, Q N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsmall : (∑ p : UpperPairs n, ∫ z,
      |planarWedge (planarGradient (u (upperPair p).1) z)
        (planarGradient (u (upperPair p).2) z)| ∂μ) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < ρ ∧ Q N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, Integrable (coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n) μ) ∧
      ∃ᶠ k in atTop, (∫ z, coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z ∂μ) < η := by
  obtain ⟨N, θ, hN, hQθ, hfin, hcard, hgood⟩ :=
    exists_grid_for_actual_wedge_cost upperPair upperPair_ne
      (fun i => planarGradient (u i)) (planarGradient χ) u χ
      hdu hdχ hu hχ hu2 hχ2 hχ0 hχ1 F hF a b hwidth hwidth2 Q hQ hη hρ hsmall
  have hcost (k : ℕ) := cutoff_wedges_integrable_and_eq_cost u χ hu hχ hdu hdχ hu2 hχ2 hd
    (reciprocalGridStep_pos N) (staircaseWidth_pos (reciprocalGridStep_pos N) k)
    (staircaseWidth_lt (reciprocalGridStep_pos N) k) hχ0 hχ1 θ
  refine ⟨N, θ, hN, hQθ, hfin, hcard, fun k => (hcost k).1, ?_⟩
  exact hgood.mono (fun k hk => (hcost k).2.trans_lt hk)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmallEnergyCore ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_compact_core_small_tail
    {G K₀ : Set (ℝ × ℝ)} (hG : IsOpen G) (hK₀ : IsCompact K₀) (hK₀G : K₀ ⊆ G)
    {f : (ℝ × ℝ) → ℝ} (hf : IntegrableOn f G) (hf0 : ∀ z, 0 ≤ f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧
      (∫ z in G \ K, f z) < ε := by
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let C := CompactExhaustion.choice G
  let T : ℕ → Set (ℝ × ℝ) := fun n => Subtype.val '' C n
  have hTc (n : ℕ) : IsCompact (T n) := (C.isCompact n).image continuous_subtype_val
  have hTG (n : ℕ) : T n ⊆ G := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  have hD : Antitone (fun n => G \ T n) := by
    intro m n hmn z hz
    exact ⟨hz.1, fun hzT => hz.2 (image_mono (C.subset hmn) hzT)⟩
  have hempty : (⋂ n, G \ T n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzG := (mem_iInter.mp hz 0).1
    obtain ⟨n, hn⟩ := C.exists_mem ⟨z, hzG⟩
    exact (mem_iInter.mp hz n).2 ⟨⟨z, hzG⟩, hn, rfl⟩
  have ht : Tendsto (fun n => ∫ z in G \ T n, f z) atTop (𝓝 0) := by
    have ht := tendsto_setIntegral_of_antitone
      (fun n => hG.measurableSet.diff (hTc n).isClosed.measurableSet) hD
      ⟨0, hf.mono_set sdiff_subset⟩
    simpa only [hempty, setIntegral_empty] using ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  have hA : IsCompact (K₀ ∪ T n) := hK₀.union (hTc n)
  obtain ⟨V, hV, hAV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hA hG
    (union_subset hK₀G (hTG n))
  refine ⟨closure V, hVc, (subset_union_left.trans hAV).trans hV.subset_interior_closure, hVG, ?_⟩
  apply lt_of_le_of_lt _ hn
  apply setIntegral_mono_set (hf.mono_set sdiff_subset) (Eventually.of_forall hf0)
  exact Eventually.of_forall (fun z hz => ⟨hz.1, fun hzT =>
    hz.2 (subset_closure (hAV (Or.inr hzT)))⟩)
theorem integrable_coordinateWedges_of_memLp
    {μ : Measure (ℝ × ℝ)} {n : ℕ} (u : Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i, MemLp (planarGradient (u i)) 2 μ) :
    Integrable (coordinateWedges (natCoordinateFamily u) n) μ := by
  have hi (p : UpperPairs n) :=
    integrable_abs_planarWedge_of_memLp (hu (upperPair p).1) (hu (upperPair p).2)
  have hsum := integrable_finsetSum Finset.univ (fun p _ => hi p)
  exact hsum.congr (Eventually.of_forall fun z => (coordinateWedges_eq_sum_upperPairs u z).symm)
theorem exists_compact_core_small_wedges
    {G K₀ : Set (ℝ × ℝ)} (hG : IsOpen G) (hK₀ : IsCompact K₀) (hK₀G : K₀ ⊆ G)
    {n : ℕ} (u : Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i, MemLp (planarGradient (u i)) 2 (volume.restrict G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧
      (∫ z in G \ K, coordinateWedges (natCoordinateFamily u) n z) < ε := by
  exact exists_compact_core_small_tail hG hK₀ hK₀G
    (integrable_coordinateWedges_of_memLp u hu) (coordinateWedges_nonneg _ _) hε
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CoreCutoff ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem continuous_planarGradient
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (planarGradient f) := by
  have hd : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ∞) (by simp)).continuous
  exact (hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const)
theorem hasCompactSupport_planarGradient
    {f : (ℝ × ℝ) → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (planarGradient f) := by
  apply hf.mono'
  intro z hz
  by_contra hzf
  have hd : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hzf
  exact hz (by simp [planarGradient, hd])
theorem planarGradient_const_sub (f : (ℝ × ℝ) → ℝ) (c : ℝ) :
    planarGradient (fun z => c - f z) = fun z => -planarGradient f z := by
  ext z <;> simp [planarGradient, fderiv_const_sub]
theorem exists_core_cutoff
    {G K : Set (ℝ × ℝ)} (hG : IsOpen G) (hK : IsCompact K) (hKG : K ⊆ G) :
    ∃ (χ : (ℝ × ℝ) → ℝ) (L : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ χ ∧ IsCompact L ∧ L ⊆ G ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧
      (∀ z ∉ L, χ z = 1) ∧ MemLp (planarGradient χ) 2 volume := by
  obtain ⟨V, hV, hKV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hK hG hKG
  obtain ⟨ψ, hzero, hone, hrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) hV.isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr hKV) (n := (⊤ : ℕ∞))
  have hψ : ContDiff ℝ ∞ (ψ : (ℝ × ℝ) → ℝ) := contMDiff_iff_contDiff.mp ψ.contMDiff
  have hsupport : support (ψ : (ℝ × ℝ) → ℝ) ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz (hzero.self_of_nhdsSet z hzV)
  have hψc : HasCompactSupport (ψ : (ℝ × ℝ) → ℝ) :=
    hVc.of_isClosed_subset isClosed_closure (closure_mono hsupport)
  have hψ2 : MemLp (planarGradient (ψ : (ℝ × ℝ) → ℝ)) 2 volume :=
    (continuous_planarGradient hψ).memLp_of_hasCompactSupport (hasCompactSupport_planarGradient hψc)
  refine ⟨fun z => 1 - ψ z, closure V, contDiff_const.sub hψ, hVc, hVG, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz := hrange z
    constructor <;> linarith [hz.1, hz.2]
  · filter_upwards [hone] with z hz
    simp only [hz, sub_self]
  · intro z hz
    change 1 - ψ z = 1
    rw [hzero.self_of_nhdsSet z (fun hv => hz (subset_closure hv)), sub_zero]
  · rw [planarGradient_const_sub]
    exact hψ2.neg
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridPreparation ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem measurable_planarGradient (f : (ℝ × ℝ) → ℝ) : Measurable (planarGradient f) :=
  (measurable_fderiv_apply_const ℝ f (1, 0)).prodMk
    (measurable_fderiv_apply_const ℝ f (0, 1))
theorem integral_coordinateWedges_eq_sum
    {μ : Measure (ℝ × ℝ)} {n : ℕ} (u : Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i, MemLp (planarGradient (u i)) 2 μ) :
    (∫ z, coordinateWedges (natCoordinateFamily u) n z ∂μ) =
      ∑ p : UpperPairs n, ∫ z, |planarWedge (planarGradient (u (upperPair p).1) z)
        (planarGradient (u (upperPair p).2) z)| ∂μ := by
  have hi (p : UpperPairs n) :=
    integrable_abs_planarWedge_of_memLp (hu (upperPair p).1) (hu (upperPair p).2)
  calc
    _ = ∫ z, ∑ p : UpperPairs n, |planarWedge
        (planarGradient (u (upperPair p).1) z) (planarGradient (u (upperPair p).2) z)| ∂μ :=
      integral_congr_ae (Eventually.of_forall (coordinateWedges_eq_sum_upperPairs u))
    _ = _ := integral_finsetSum _ (fun p _ => hi p)
theorem exists_core_cutoff_and_grid
    {G K₀ : Set (ℝ × ℝ)} (hG : IsOpen G) (hK₀ : IsCompact K₀) (hK₀G : K₀ ⊆ G)
    {n : ℕ} (u : Fin n → (ℝ × ℝ) → ℝ) (huM : ∀ i, Measurable (u i))
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) G)
    (hu2 : ∀ i, MemLp (planarGradient (u i)) 2 (volume.restrict G))
    {S : Type*} [Countable S] (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (P : ℕ → (Fin n → ℝ) → Prop)
    (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (K L : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (θ : Fin n → ℝ),
      IsCompact K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧
      IsCompact L ∧ L ⊆ G ∧ ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧ (∀ z ∉ L, χ z = 1) ∧
      reciprocalGridStep N < ρ ∧ P N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n) (G \ K)) ∧
      ∃ᶠ k in atTop, (∫ z in G \ K, coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < η := by
  obtain ⟨K, hK, hK₀K, hKG, hcost⟩ :=
    exists_compact_core_small_wedges hG hK₀ hK₀G u hu2 (ε := η / 4)
      (div_pos hη (by norm_num))
  obtain ⟨χ, L, hχ, hL, hLG, hχrange, hχzero, hχone, hχ2⟩ := exists_core_cutoff hG hK hKG
  have hu2' (i : Fin n) : MemLp (planarGradient (u i)) 2 (volume.restrict (G \ K)) :=
    MemLp.mono_measure (Measure.restrict_mono_set volume sdiff_subset) (hu2 i)
  have hχ2' : MemLp (planarGradient χ) 2 (volume.restrict (G \ K)) :=
    MemLp.mono_measure Measure.restrict_le_self hχ2
  have hd : ∀ᵐ z ∂volume.restrict (G \ K),
      DifferentiableAt ℝ χ z ∧ ∀ i, DifferentiableAt ℝ (u i) z := by
    filter_upwards [ae_restrict_mem (hG.measurableSet.diff hK.isClosed.measurableSet)] with z hz
    exact ⟨hχ.differentiable (by simp) z,
      fun i => ((hu i).contDiffAt (hG.mem_nhds hz.1)).differentiableAt (by simp)⟩
  have hsmall : (∑ p : UpperPairs n, ∫ z in G \ K,
      |planarWedge (planarGradient (u (upperPair p).1) z)
        (planarGradient (u (upperPair p).2) z)|) < η / 4 :=
    (integral_coordinateWedges_eq_sum u hu2').symm.trans_lt hcost
  obtain ⟨N, θ, hN, hPθ, hfin, hcard, hint, hgood⟩ :=
    exists_grid_for_actual_coordinate_wedges u χ huM hχ.continuous.measurable
      (fun i => measurable_planarGradient (u i)) (measurable_planarGradient χ)
      hu2' hχ2' hd (fun z => (hχrange z).1) (fun z => (hχrange z).2)
      F hF a b hwidth hwidth2 P hP hη hρ hsmall
  exact ⟨K, L, χ, N, θ, hK, hK₀K, hKG, hL, hLG, hχ, hχrange, hχzero, hχone,
    hN, hPθ, hfin, hcard, hint, hgood⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RegularCore ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_real_regular_value_in_interval (hsard : SmoothPlanarSard)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ z, f z = t → fderiv ℝ f z ≠ 0 := by
  let e := Complex.equivRealProdCLM
  let g : ℂ → ℝ := f ∘ e
  have hg : ContDiff ℝ ∞ g := hf.comp e.contDiff
  have hgc : HasCompactSupport g := hcompact.comp_homeomorph e.toHomeomorph
  obtain ⟨t, ht, hregular⟩ := exists_regular_value_in_interval hsard hg hgc hab
  refine ⟨t, ht, ?_⟩
  intro z hz hzero
  apply hregular (e.symm z) (by simpa only [g, Function.comp_apply, e.apply_symm_apply] using hz)
  change fderiv ℝ (f ∘ e) (e.symm z) = 0
  rw [fderiv_comp (e.symm z) (hf.differentiable (by simp) _) e.differentiableAt,
    e.fderiv, e.apply_symm_apply, hzero, ContinuousLinearMap.zero_comp]
theorem exists_smooth_real_cutoff
    {A O : Set (ℝ × ℝ)} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ f : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ z, f z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ A, f z = 1) := by
  obtain ⟨V, hV, hAV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure hA hO hAO
  obtain ⟨f, hzero, hone, hrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) hV.isClosed_compl hA.isClosed
    (disjoint_compl_left_iff_subset.mpr hAV) (n := (⊤ : ℕ∞))
  have hsupport : support (f : (ℝ × ℝ) → ℝ) ⊆ V := by
    intro z hz
    by_contra hzV
    exact hz (hzero.self_of_nhdsSet z hzV)
  have hts : tsupport (f : (ℝ × ℝ) → ℝ) ⊆ closure V := closure_mono hsupport
  exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff,
    hVc.of_isClosed_subset isClosed_closure hts, hts.trans hVO, hrange, hone⟩
theorem exists_regular_core_small_tail (hsard : SmoothPlanarSard)
    {G K₀ : Set (ℝ × ℝ)} (hG : IsOpen G) (hGc : IsCompact Gᶜ)
    (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ G)
    {f : (ℝ × ℝ) → ℝ} (hf : IntegrableOn f G) (hf0 : ∀ z, 0 ≤ f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : (ℝ × ℝ) → ℝ) (t : ℝ) (K : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ t ∈ Ioo 0 1 ∧
      (∀ z, ψ z = t → fderiv ℝ ψ z ≠ 0) ∧ K = {z | ψ z ≤ t} ∧
      IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧ IsCompact (closure Kᶜ) ∧
      (∫ z in G \ K, f z) < ε := by
  obtain ⟨A, hAc, _, hAG, htail⟩ := exists_compact_core_small_tail hG isCompact_empty
    (empty_subset G) hf hf0 hε
  have hB : IsClosed (K₀ ∪ A) := hK₀.union hAc.isClosed
  have hBG : K₀ ∪ A ⊆ G := union_subset hK₀G hAG
  obtain ⟨ψ, hψ, hψc, hψsupp, _, hone⟩ := exists_smooth_real_cutoff hGc hB.isOpen_compl
    (fun z hzG hzB => hzG (hBG hzB))
  obtain ⟨t, ht, hreg⟩ := exists_real_regular_value_in_interval hsard hψ hψc zero_lt_one
  let K : Set (ℝ × ℝ) := {z | ψ z ≤ t}
  have hzero (z : ℝ × ℝ) (hz : z ∈ K₀ ∪ A) : ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hψsupp hs hz)
  have hBK : K₀ ∪ A ⊆ K := fun z hz => by
    change ψ z ≤ t
    rw [hzero z hz]
    exact ht.1.le
  have hclosed : IsClosed K := isClosed_le hψ.continuous continuous_const
  have hcore : K₀ ⊆ interior K := by
    have hsmall : {z | ψ z < t} ⊆ interior K := by
      apply interior_maximal ?_ (isOpen_lt hψ.continuous continuous_const)
      intro z hz
      change ψ z ≤ t
      exact hz.le
    intro z hz
    apply hsmall
    change ψ z < t
    rw [hzero z (Or.inl hz)]
    exact ht.1
  have hKG : K ⊆ G := by
    intro z hz
    by_contra hzG
    have h1 := hone.self_of_nhdsSet z hzG
    have hle : ψ z ≤ t := hz
    rw [h1] at hle
    exact (not_le.mpr ht.2) hle
  have hsupp : Kᶜ ⊆ tsupport ψ := by
    intro z hz
    apply subset_tsupport
    change ψ z ≠ 0
    intro heq
    apply hz
    change ψ z ≤ t
    rw [heq]
    exact ht.1.le
  refine ⟨ψ, t, K, hψ, hψc, ht, hreg, rfl, hclosed, hcore, hKG,
    hψc.of_isClosed_subset isClosed_closure (closure_minimal hsupp (isClosed_tsupport ψ)), ?_⟩
  apply lt_of_le_of_lt _ htail
  apply setIntegral_mono_set (hf.mono_set sdiff_subset) (Eventually.of_forall hf0)
  exact Eventually.of_forall (fun z hz => ⟨hz.1, fun hzA => hz.2 (hBK (Or.inr hzA))⟩)
theorem exists_cutoff_near_complement
    {G K : Set (ℝ × ℝ)} (hGc : IsCompact Gᶜ) (hK : IsClosed K) (hKG : K ⊆ G) :
    ∃ χ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧
      (∀ᶠ z in 𝓝ˢ Gᶜ, χ z = 1) ∧ MemLp (planarGradient χ) 2 volume := by
  obtain ⟨χ, hχ, hχc, hsupport, hrange, hone⟩ := exists_smooth_real_cutoff hGc hK.isOpen_compl
    (fun z hzG hzK => hzG (hKG hzK))
  refine ⟨χ, hχ, hχc, hrange, ?_, hone,
    (continuous_planarGradient hχ).memLp_of_hasCompactSupport (hasCompactSupport_planarGradient hχc)⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro z hz
  exact notMem_tsupport_iff_eventuallyEq.mp (fun hs => hsupport hs hz)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphericalGridPreparation ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_regular_core_cutoff_and_grid
    (hsard : SmoothPlanarSard)
    {G K₀ : Set (ℝ × ℝ)} (hG : IsOpen G) (hGc : IsCompact Gᶜ)
    (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ G)
    {n : ℕ} (u : Fin n → (ℝ × ℝ) → ℝ) (huM : ∀ i, Measurable (u i))
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) G)
    (hu2 : ∀ i, MemLp (planarGradient (u i)) 2 (volume.restrict G))
    {S : Type*} [Countable S] (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (P : ℕ → (Fin n → ℝ) → Prop)
    (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (K : Set (ℝ × ℝ)) (ψ χ : (ℝ × ℝ) → ℝ) (t : ℝ) (N : ℕ) (θ : Fin n → ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ t ∈ Ioo 0 1 ∧
      (∀ z, ψ z = t → fderiv ℝ ψ z ≠ 0) ∧ K = {z | ψ z ≤ t} ∧
      IsClosed K ∧ K₀ ⊆ interior K ∧ K ⊆ G ∧ IsCompact (closure Kᶜ) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 0) ∧ (∀ᶠ z in 𝓝ˢ Gᶜ, χ z = 1) ∧
      reciprocalGridStep N < ρ ∧ P N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n) (G \ K)) ∧
      ∃ᶠ k in atTop, (∫ z in G \ K, coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < η := by
  obtain ⟨ψ, t, K, hψ, hψc, ht, hreg, hKdef, hK, hK₀K, hKG, hKc, hcost⟩ :=
    exists_regular_core_small_tail hsard hG hGc hK₀ hK₀G
      (integrable_coordinateWedges_of_memLp u hu2) (coordinateWedges_nonneg _ _)
      (ε := η / 4) (div_pos hη (by norm_num))
  obtain ⟨χ, hχ, hχc, hχrange, hχzero, hχone, hχ2⟩ :=
    exists_cutoff_near_complement hGc hK hKG
  have hu2' (i : Fin n) : MemLp (planarGradient (u i)) 2 (volume.restrict (G \ K)) :=
    MemLp.mono_measure (Measure.restrict_mono_set volume sdiff_subset) (hu2 i)
  have hχ2' : MemLp (planarGradient χ) 2 (volume.restrict (G \ K)) :=
    MemLp.mono_measure Measure.restrict_le_self hχ2
  have hd : ∀ᵐ z ∂volume.restrict (G \ K),
      DifferentiableAt ℝ χ z ∧ ∀ i, DifferentiableAt ℝ (u i) z := by
    filter_upwards [ae_restrict_mem (hG.measurableSet.diff hK.measurableSet)] with z hz
    exact ⟨hχ.differentiable (by simp) z,
      fun i => ((hu i).contDiffAt (hG.mem_nhds hz.1)).differentiableAt (by simp)⟩
  have hsmall : (∑ p : UpperPairs n, ∫ z in G \ K,
      |planarWedge (planarGradient (u (upperPair p).1) z)
        (planarGradient (u (upperPair p).2) z)|) < η / 4 :=
    (integral_coordinateWedges_eq_sum u hu2').symm.trans_lt hcost
  obtain ⟨N, θ, hN, hPθ, hfin, hcard, hint, hgood⟩ :=
    exists_grid_for_actual_coordinate_wedges u χ huM hχ.continuous.measurable
      (fun i => measurable_planarGradient (u i)) (measurable_planarGradient χ)
      hu2' hχ2' hd (fun z => (hχrange z).1) (fun z => (hχrange z).2)
      F hF a b hwidth hwidth2 P hP hη hρ hsmall
  exact ⟨K, ψ, χ, t, N, θ, hψ, hψc, ht, hreg, hKdef, hK, hK₀K, hKG, hKc,
    hχ, hχc, hχrange, hχzero, hχone, hN, hPθ, hfin, hcard, hint, hgood⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanExteriors ===
section
open Set Filter Function Metric
open scoped Topology
namespace CircleDomainRigidity
theorem isPreconnected_compl_finite_open_disks
    {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite I]
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hfront : ∀ i, IsPreconnected (frontier (U i)))
    (hdisj : Pairwise (Disjoint on fun i => closure (U i))) :
    IsPreconnected (⋃ i, U i)ᶜ := by
  classical
  let C : Set X := (⋃ i, U i)ᶜ
  have hC : IsClosed C := (isOpen_iUnion hU).isClosed_compl
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hC).mpr
  intro A B hA hB hcover hAB
  let A₀ := A ∩ C
  let B₀ := B ∩ C
  have hfrontC (i : I) : frontier (U i) ⊆ C := by
    intro x hx hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
    by_cases hij : i = j
    · subst j
      rw [(hU i).frontier_eq] at hx
      exact hx.2 hj
    · exact Set.disjoint_left.mp (hdisj hij) (frontier_subset_closure hx)
        (subset_closure hj)
  have hchoice (i : I) : frontier (U i) ⊆ A₀ ∨ frontier (U i) ⊆ B₀ := by
    apply (isPreconnected_iff_subset_of_disjoint_closed.mp (hfront i)) A₀ B₀
      (hA.inter hC) (hB.inter hC)
    · intro x hx
      exact (hcover (hfrontC i hx)).imp (fun h => ⟨h, hfrontC i hx⟩)
        (fun h => ⟨h, hfrontC i hx⟩)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, hxA, hxB⟩
      exact Set.disjoint_left.mp hAB hxA.1 hxB.1
  let P : Set I := {i | frontier (U i) ⊆ A₀}
  have hBfront (i : I) (hi : i ∉ P) : frontier (U i) ⊆ B₀ :=
    (hchoice i).resolve_left hi
  let A' := A₀ ∪ ⋃ i ∈ P, closure (U i)
  let B' := B₀ ∪ ⋃ i ∈ Pᶜ, closure (U i)
  have hA' : IsClosed A' := (hA.inter hC).union
    (P.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hB' : IsClosed B' := (hB.inter hC).union
    (Pᶜ.toFinite.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hclC (i : I) : closure (U i) ∩ C ⊆ frontier (U i) := by
    intro x hx
    rw [frontier, (hU i).interior_eq]
    exact ⟨hx.1, fun hxU => hx.2 (mem_iUnion.mpr ⟨i, hxU⟩)⟩
  have hA'B' : Disjoint A' B' := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    rcases hxA with hxA | hxA <;> rcases hxB with hxB | hxB
    · exact Set.disjoint_left.mp hAB hxA.1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp hAB hxA.1 (hBfront i hi (hclC i ⟨hxi, hxA.2⟩)).1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact Set.disjoint_left.mp hAB (hi (hclC i ⟨hxi, hxB.2⟩)).1 hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxB
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact Set.disjoint_left.mp (hdisj hij) hxi hxj
  have htotal : (univ : Set X) ⊆ A' ∪ B' := by
    intro x _
    by_cases hx : x ∈ C
    · exact (hcover hx).imp (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inl ⟨h, hx⟩)
    · have hxU : x ∈ ⋃ i, U i := by simpa only [C, mem_compl_iff, not_not] using hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      by_cases hiP : i ∈ P
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hiP, subset_closure hi⟩))
  have hside := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ A' B' hA' hB' htotal hA'B'
  rcases hside with hside | hside
  · left
    intro x hx
    rcases hside (mem_univ x) with hxA | hxA
    · exact hxA.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxA
      exact (hi (hclC i ⟨hxi, hx⟩)).1
  · right
    intro x hx
    rcases hside (mem_univ x) with hxB | hxB
    · exact hxB.1
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxB
      exact (hBfront i hi (hclC i ⟨hxi, hx⟩)).1
theorem exists_disjoint_jordan_enlargements
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (O : I → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hsub : ∀ i, closure (jordanInterior (H i)) ⊆ O i) :
    ∃ r : I → ℝ, (∀ i, 1 < r i) ∧
      (∀ i, H i '' closedBall (0 : ℂ) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => H i '' closedBall (0 : ℂ) (r i)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (closure (jordanInterior (H i)))) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_closure isClosed_closure (hdisj hij)
  obtain ⟨V, hV, hVdisj⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (closure (jordanInterior (H i))))
  have hex (i : I) : ∃ r : ℝ, 1 < r ∧
      H i '' closedBall (0 : ℂ) r ⊆ V i ∩ O i := by
    have hopen : IsOpen ((H i) ⁻¹' (V i ∩ O i)) :=
      ((hV i).1.inter (hO i)).preimage (H i).continuous
    have hcontain : closedBall (0 : ℂ) 1 ⊆ (H i) ⁻¹' (V i ∩ O i) := by
      intro x hx
      have hx' : H i x ∈ closure (jordanInterior (H i)) := by
        rw [closure_jordanInterior]
        exact mem_image_of_mem _ hx
      exact ⟨(hV i).2 hx', hsub i hx'⟩
    obtain ⟨δ, hδ, hδsub⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hopen hcontain
    refine ⟨δ + 1, by linarith, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply hδsub
    simpa only [cthickening_closedBall hδ.le zero_le_one] using hx
  choose r hr hrsub using hex
  refine ⟨r, hr, fun i x hx => (hrsub i hx).2, ?_⟩
  intro i j hij
  exact (hVdisj hij).mono (fun x hx => (hrsub i hx).1)
    (fun x hx => (hrsub j hx).1)
theorem isPreconnected_exterior_finite_jordanInteriors
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    IsPreconnected (⋃ i, closure (jordanInterior (H i)))ᶜ := by
  classical
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let O : Set ℂ := ({x, y} : Set ℂ)ᶜ
  have hO : IsOpen O := ((Set.finite_singleton y).insert x).isClosed.isOpen_compl
  have hsub (i : I) : closure (jordanInterior (H i)) ⊆ O := by
    intro z hz hzxy
    rcases hzxy with rfl | hzxy
    · exact hx (mem_iUnion.mpr ⟨i, hz⟩)
    · have hzy : z = y := mem_singleton_iff.mp hzxy
      subst z
      exact hy (mem_iUnion.mpr ⟨i, hz⟩)
  obtain ⟨r, hr, hrsub, hrdisj⟩ :=
    exists_disjoint_jordan_enlargements H hdisj (fun _ => O) (fun _ => hO) hsub
  let U : I → Set ℂ := fun i => H i '' ball (0 : ℂ) (r i)
  have hUopen (i : I) : IsOpen (U i) := (H i).isOpenMap _ isOpen_ball
  have hUcl (i : I) : closure (U i) = H i '' closedBall (0 : ℂ) (r i) := by
    change closure (H i '' ball (0 : ℂ) (r i)) = _
    rw [← (H i).image_closure, closure_ball _ (by linarith [hr i])]
  have hUfront (i : I) : IsPreconnected (frontier (U i)) := by
    change IsPreconnected (frontier (H i '' ball (0 : ℂ) (r i)))
    rw [← (H i).image_frontier, frontier_ball _ (by linarith [hr i])]
    exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (0 : ℂ) (by linarith [hr i])).image (H i) (H i).continuous.continuousOn).isPreconnected
  have hUd : Pairwise (Disjoint on fun i => closure (U i)) := by
    intro i j hij
    simpa only [hUcl] using hrdisj hij
  refine ⟨(⋃ i, U i)ᶜ, ?_, ?_, ?_,
    isPreconnected_compl_finite_open_disks U hUopen hUfront hUd⟩
  · intro z hz hzcl
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzcl
    rw [closure_jordanInterior] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    apply hz
    exact mem_iUnion.mpr ⟨i, w, (closedBall_subset_ball (hr i)) hw, rfl⟩
  · intro hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    have hxO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hxO (by simp)
  · intro hyU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyU
    have hyO := hrsub i (hUcl i ▸ subset_closure hi)
    exact hyO (by simp)
theorem open_subset_finite_jordan_fills_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hfront : frontier U ⊆ ⋃ i, closure (jordanInterior (H i))) :
    U ⊆ ⋃ i, closure (jordanInterior (H i)) := by
  let K : Set ℂ := ⋃ i, closure (jordanInterior (H i))
  have hKbdd : Bornology.IsBounded K :=
    (isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i))).isBounded
  have hS := isPreconnected_exterior_finite_jordanInteriors H hdisj
  have hsplit : Kᶜ ⊆ U ∨ Kᶜ ⊆ (closure U)ᶜ := by
    apply hS.subset_or_subset hU isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
    · intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · right
        intro hzcl
        have hzfront : z ∈ frontier U := by
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
        exact hz (hfront hzfront)
  rcases hsplit with hin | hout
  · have hbad := hKbdd.union (hUbdd.subset hin)
    rw [union_compl_self] at hbad
    exact (NormedSpace.unbounded_univ ℝ ℂ hbad).elim
  · intro z hzU
    by_contra hzK
    exact hout hzK (subset_closure hzU)
theorem open_subset_finite_jordanInteriors_of_frontier_subset
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {U : Set ℂ} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hcover : frontier U ⊆ ⋃ i, closure (jordanInterior (H i)))
    (hselected : ∀ i, frontier (jordanInterior (H i)) ⊆ frontier U) :
    U ⊆ ⋃ i, jordanInterior (H i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (open_subset_finite_jordan_fills_of_frontier_subset H hdisj hU hUbdd hcover hx)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_contra hxi
  have hxfront : x ∈ frontier (jordanInterior (H i)) := by
    rw [(jordanInterior_isOpen (H i)).frontier_eq]
    exact ⟨hi, hxi⟩
  have hxf := hselected i hxfront
  rw [hU.frontier_eq] at hxf
  exact hxf.2 hx
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothJordanNeighborhoods ===
section
open Set Filter Function
open scoped Topology ContDiff Manifold
namespace CircleDomainRigidity
theorem frontier_superlevel_eq_regular_level {f : ℂ → ℝ} {t : ℝ}
    (hf : Continuous f) (ht : IsPlanarRegularValue f t) :
    frontier {z | t < f z} = {z | f z = t} := by
  have hU : IsOpen {z | t < f z} := isOpen_lt continuous_const hf
  apply Set.Subset.antisymm
  · intro z hz
    exact (frontier_lt_subset_eq continuous_const hf hz).symm
  · intro z hz
    change f z = t at hz
    rw [hU.frontier_eq]
    refine ⟨?_, by simp [hz]⟩
    by_contra hnot
    have hlocal : IsLocalMax f z := by
      have hnbd : (closure {w | t < f w})ᶜ ∈ 𝓝 z :=
        isClosed_closure.isOpen_compl.mem_nhds hnot
      filter_upwards [hnbd] with w hw
      have hw' : ¬ t < f w := fun h => hw (subset_closure h)
      simpa only [hz] using le_of_not_gt hw'
    exact ht z hz hlocal.fderiv_eq_zero
theorem closed_jordanInterior_subset_of_unbounded_connected_compl
    (H : ℂ ≃ₜ ℂ) {V : Set ℂ}
    (hV : IsPreconnected Vᶜ) (hVunbounded : ¬ Bornology.IsBounded Vᶜ)
    (hfront : frontier (jordanInterior H) ⊆ V) :
    closure (jordanInterior H) ⊆ V := by
  have hsplit : Vᶜ ⊆ jordanInterior H ∨ Vᶜ ⊆ (closure (jordanInterior H))ᶜ := by
    apply hV.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
    · intro z hz
      by_cases hzin : z ∈ jordanInterior H
      · exact Or.inl hzin
      · right
        intro hzcl
        apply hz
        apply hfront
        rw [(jordanInterior_isOpen H).frontier_eq]
        exact ⟨hzcl, hzin⟩
  rcases hsplit with hin | hout
  · exact (hVunbounded ((isCompact_closure_jordanInterior H).isBounded.subset
      (hin.trans subset_closure))).elim
  · exact compl_subset_compl.mp hout
theorem exists_finite_smooth_jordan_cover
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {A F V : Set ℂ} (hA : IsCompact A) (hAF : A ⊆ F)
    (hFA : IsClosed (F \ A)) (hV : IsOpen V) (hAV : A ⊆ V)
    (hVconn : IsPreconnected Vᶜ) (hVunbounded : ¬ Bornology.IsBounded Vᶜ) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      s.Finite ∧ A ⊆ ⋃ i ∈ s, jordanInterior (H i) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆ V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
        Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        Disjoint (frontier (jordanInterior (H i))) F := by
  classical
  obtain ⟨f, t, hf, ht, hU, hAU, hUc, hUV, _, hlevel, hregular, havoid, _⟩ :=
    exists_regular_superlevel_isolating_obstacle hsard hA hAF hFA hV hAV
  obtain ⟨hfinite, γ, hγ, hγdisj, hγcover⟩ :=
    compact_regular_level_circle_contours hf hregular hlevel
  let : Finite (ConnectedComponents {z // f z = t}) := hfinite
  choose H hH using fun i => hschoenflies (γ i) (hγ i).2.continuous (hγ i).2.injective
  have hfront (i) : frontier (jordanInterior (H i)) = range (γ i) :=
    frontier_jordanInterior_eq_circle_range (H i) (γ i) (hH i)
  have hUd : frontier {z | t < f z} = {z | f z = t} :=
    frontier_superlevel_eq_regular_level hf.continuous hregular
  have hfrontlevel (i) : frontier (jordanInterior (H i)) ⊆ {z | f z = t} := by
    rw [hfront, ← hγcover]
    exact subset_iUnion (fun i => range (γ i)) i
  have hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    simpa only [hfront] using hγdisj hij
  obtain ⟨s, hs, hsd, hdom, _⟩ := exists_outer_jordanInteriors H hpair
  let : Finite s := hs.to_subtype
  have hsd' : Pairwise (Disjoint on fun i : s => closure (jordanInterior (H i))) := by
    intro i j hij
    exact hsd i.property j.property (fun h => hij (Subtype.ext h))
  have hcover : frontier {z | t < f z} ⊆ ⋃ i : s, closure (jordanInterior (H i)) := by
    intro z hz
    rw [hUd, ← hγcover] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hi' : z ∈ closure (jordanInterior (H i)) := by
      apply frontier_subset_closure
      simpa only [hfront] using hi
    obtain ⟨j, hj, hij⟩ := hdom i
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hi'⟩
  have hUcover : {z | t < f z} ⊆ ⋃ i : s, jordanInterior (H i) :=
    open_subset_finite_jordanInteriors_of_frontier_subset (fun i : s => H i) hsd'
      hU (hUc.isBounded.subset subset_closure) hcover
      (fun i => hUd.symm ▸ hfrontlevel i)
  refine ⟨f, t, γ, H, s, hs, ?_, hsd, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUcover (hAU hz))
    exact mem_iUnion₂.mpr ⟨i, i.property, hi⟩
  · intro i _
    apply closed_jordanInterior_subset_of_unbounded_connected_compl (H i) hVconn hVunbounded
    intro z hz
    apply hUV
    apply frontier_subset_closure
    rw [hUd]
    exact hfrontlevel i hz
  · intro i _
    exact ⟨(hγ i).1, (hγ i).2, hfront i, havoid.mono_left (hfrontlevel i)⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClopenNeighborhood ===
section
open Set
namespace CircleDomainRigidity
theorem exists_clopen_between_component_and_open
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {O : Set X} (hO : IsOpen O) (hC : connectedComponent x ⊆ O) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ O := by
  classical
  have hd : Disjoint Oᶜ (connectedComponent x) :=
    Set.disjoint_left.mpr (fun y hy hyC => hy (hC hyC))
  rw [connectedComponent_eq_iInter_isClopen x] at hd
  obtain ⟨s, hs⟩ := hO.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun V : {V : Set X // IsClopen V ∧ x ∈ V} => V.val)
    (fun V => V.property.1.isClosed) (Set.disjoint_iff_inter_eq_empty.mp hd)
  refine ⟨⋂ V ∈ s, (V : Set X), isClopen_biInter_finset (fun V _ => V.property.1),
    mem_iInter₂.mpr (fun V _ => V.property.2), ?_⟩
  intro y hy
  by_contra hyO
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hyO hy
theorem exists_clopen_neighborhood_of_singleton_component
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) (hC : connectedComponent x = {x}) {O : Set X}
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ O :=
  exists_clopen_between_component_and_open x hO (by simpa only [hC, singleton_subset_iff] using hx)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentLocalization ===
section
open Set Topology
namespace CircleDomainRigidity
theorem exists_nontrivial_subcontinuum_in_open
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {C U : Set X} (hcompact : IsCompact C) (hconn : IsConnected C)
    (hnt : C.Nontrivial) {x : X} (hx : x ∈ C) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ D.Nontrivial ∧ x ∈ D ∧ D ⊆ C ∩ U := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
  let : PreconnectedSpace C := Subtype.preconnectedSpace hconn.isPreconnected
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  let xc : C := ⟨x, hx⟩
  let yc : C := ⟨y, hy⟩
  let O : Set C := (Subtype.val ⁻¹' U) ∩ {yc}ᶜ
  have hO : IsOpen O := (hU.preimage continuous_subtype_val).inter
    isClosed_singleton.isOpen_compl
  have hxO : xc ∈ O := ⟨hxU, fun heq => hyx (congrArg Subtype.val heq).symm⟩
  obtain ⟨N, hNnhds, hNclosed, hNO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hxO)
  have hxN : xc ∈ N := mem_of_mem_nhds hNnhds
  have hNproper : N ≠ univ := by
    intro heq
    have hyN : yc ∈ N := by rw [heq]; trivial
    exact (hNO hyN).2 rfl
  obtain ⟨z, hz, hzfront⟩ := component_meets_frontier hNclosed hNproper hxN
  let K := connectedComponentIn N xc
  have hKclosed : IsClosed K := by
    change IsClosed (connectedComponentIn N xc)
    rw [connectedComponentIn_eq_image hxN]
    exact hNclosed.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr hxN
  let D : Set X := Subtype.val '' K
  have hxD : x ∈ D := ⟨xc, mem_connectedComponentIn hxN, rfl⟩
  have hzD : z.val ∈ D := ⟨z, hz, rfl⟩
  have hzx : z.val ≠ x := by
    intro heq
    have hzc : z = xc := Subtype.ext heq
    have hxfront : xc ∈ frontier N := hzc ▸ hzfront
    exact hxfront.2 (mem_interior_iff_mem_nhds.mpr hNnhds)
  refine ⟨D, hKclosed.isCompact.image continuous_subtype_val,
    hKconn.image _ continuous_subtype_val.continuousOn,
    ⟨x, hxD, z.val, hzD, hzx.symm⟩, hxD, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.property, (hNO (connectedComponentIn_subset N xc hw)).1⟩
theorem component_eq_singleton_of_local_no_continuum
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F U : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hU : IsOpen U) (hxU : x ∈ U)
    (hno : ∀ D : Set X, IsCompact D → IsConnected D → x ∈ D →
      D ⊆ F ∩ U → ¬ D.Nontrivial) :
    connectedComponentIn F x = {x} := by
  have hclosed : IsClosed (connectedComponentIn F x) := by
    rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hconn := isConnected_connectedComponentIn_iff.mpr hx
  have hsub : (connectedComponentIn F x).Subsingleton := by
    by_contra hn
    have hnt : (connectedComponentIn F x).Nontrivial := Set.not_subsingleton_iff.mp hn
    obtain ⟨D, hDcompact, hDconn, hDnt, hxD, hDsub⟩ :=
      exists_nontrivial_subcontinuum_in_open hclosed.isCompact hconn hnt
        (mem_connectedComponentIn hx) hU hxU
    exact hno D hDcompact hDconn hxD
      (fun y hy => ⟨connectedComponentIn_subset F x (hDsub hy).1, (hDsub hy).2⟩) hDnt
  exact hsub.eq_singleton_of_mem (mem_connectedComponentIn hx)
theorem component_union_dust_eq_singleton
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F B : Set X} (hF : IsClosed F) (hB : IsClosed B)
    (htd : IsTotallyDisconnected B) {x : X} (hx : x ∈ F ∪ B)
    (hsing : x ∈ F → connectedComponentIn F x = {x}) :
    connectedComponentIn (F ∪ B) x = {x} := by
  let C := connectedComponentIn (F ∪ B) x
  have hclosed : IsClosed C := by
    change IsClosed (connectedComponentIn (F ∪ B) x)
    rw [connectedComponentIn_eq_image hx]
    exact (hF.union hB).isClosedMap_subtype_val _ isClosed_connectedComponent
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hsub : C.Subsingleton := by
    by_contra hn
    have hnt : C.Nontrivial := Set.not_subsingleton_iff.mp hn
    have hCF : C ⊆ F := continuum_subset_closed_of_totallyDisconnected
      hclosed.isCompact hconn hnt hF htd (connectedComponentIn_subset (F ∪ B) x)
    have hCsing : C ⊆ {x} := by
      rw [← hsing (hCF hxC)]
      exact hconn.isPreconnected.subset_connectedComponentIn hxC hCF
    exact hn (fun _ ha _ hb => (mem_singleton_iff.mp (hCsing ha)).trans
      (mem_singleton_iff.mp (hCsing hb)).symm)
  exact hsub.eq_singleton_of_mem hxC
theorem component_finite_union_eq_singleton
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (s : Finset ι) (H : ι → Set X) (hH : ∀ i ∈ s, IsClosed (H i))
    {x : X} (hx : x ∈ ⋃ i ∈ s, H i)
    (hpresent : connectedComponentIn (⋃ i ∈ s, ⋃ (_ : x ∈ H i), H i) x = {x}) :
    connectedComponentIn (⋃ i ∈ s, H i) x = {x} := by
  classical
  let F := ⋃ i ∈ s, H i
  let B := ⋃ i ∈ s.filter (fun i => x ∉ H i), H i
  have hF : IsClosed F := isClosed_biUnion_finset (fun i hi => hH i hi)
  have hB : IsClosed B := isClosed_biUnion_finset (fun i hi => hH i (Finset.mem_filter.mp hi).1)
  have hxB : x ∉ B := by
    simp only [B, mem_iUnion, exists_prop, Finset.mem_filter]
    rintro ⟨i, ⟨_, hxi⟩, hxi'⟩
    exact hxi hxi'
  apply component_eq_singleton_of_local_no_continuum hF hx hB.isOpen_compl hxB
  intro D hDcompact hDconn hxD hDsub hDnt
  have hsub : D ⊆ ⋃ i ∈ s, ⋃ (_ : x ∈ H i), H i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hDsub hy).1
    have hxi : x ∈ H i := by
      by_contra hn
      exact (hDsub hy).2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, hyi⟩)
    exact mem_iUnion₂.mpr ⟨i, hi, mem_iUnion.mpr ⟨hxi, hyi⟩⟩
  have hsingle : D ⊆ {x} := by
    rw [← hpresent]
    exact hDconn.isPreconnected.subset_connectedComponentIn hxD hsub
  exact hDnt.not_subsingleton (fun _ ha _ hb => (mem_singleton_iff.mp (hsingle ha)).trans
    (mem_singleton_iff.mp (hsingle hb)).symm)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.Nonseparation ===
section
open Set Topology
namespace CircleDomainRigidity
private theorem isClosed_componentIn {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty
theorem nonseparating_complementaryComponent
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G : Set X} (hopen : IsOpen G) (hconn : IsConnected G) {p : X} (hp : p ∉ G) :
    IsConnected (connectedComponentIn Gᶜ p)ᶜ := by
  let Q := connectedComponentIn Gᶜ p
  have hQF : Q ⊆ Gᶜ := connectedComponentIn_subset _ _
  have hQclosed : IsClosed Q := isClosed_componentIn hopen.isClosed_compl p
  have hQconn : IsConnected Q := isConnected_connectedComponentIn_iff.mpr hp
  obtain ⟨a, ha⟩ := hconn.nonempty
  have haQ : a ∈ Qᶜ := fun ha' => hQF ha' ha
  have hcommon : ∀ x ∈ Qᶜ, a ∈ connectedComponentIn Qᶜ x := by
    intro x hx
    let V := connectedComponentIn Qᶜ x
    have hxV : x ∈ V := mem_connectedComponentIn hx
    have hVconn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
    have hVopen : IsOpen V := hQclosed.isOpen_compl.connectedComponentIn
    by_contra haV
    have hVF : V ⊆ Gᶜ := by
      intro y hyV hyG
      have hGy : G ⊆ connectedComponentIn Qᶜ y :=
        hconn.isPreconnected.subset_connectedComponentIn hyG
          (fun z hz hQz => hQF hQz hz)
      have heq : V = connectedComponentIn Qᶜ y := connectedComponentIn_eq hyV
      apply haV
      change a ∈ V
      rw [heq]
      exact hGy ha
    have hVne : V ≠ univ := by
      intro h
      apply haV
      change a ∈ V
      rw [h]
      exact mem_univ a
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x, hxV⟩, hVne⟩
    have hznotV : z ∉ V := by
      have hn : z ∉ interior V := hz.2
      simpa only [hVopen.interior_eq] using hn
    have hzQ : z ∈ Q := by
      by_contra hzQ
      let W := connectedComponentIn Qᶜ z
      have hzW : z ∈ W := mem_connectedComponentIn hzQ
      have hWopen : IsOpen W := hQclosed.isOpen_compl.connectedComponentIn
      obtain ⟨t, htW, htV⟩ := mem_closure_iff.mp hz.1 W hWopen hzW
      have heq : V = W :=
        (connectedComponentIn_eq htV).trans (connectedComponentIn_eq htW).symm
      exact hznotV (heq.symm ▸ hzW)
    have hclVF : closure V ⊆ Gᶜ :=
      hopen.isClosed_compl.closure_subset_iff.mpr hVF
    have hunion : IsConnected (Q ∪ closure V) :=
      hQconn.union ⟨z, hzQ, hz.1⟩ hVconn.closure
    have hmax : Q ∪ closure V ⊆ Q :=
      hunion.isPreconnected.subset_connectedComponentIn
        (Or.inl (mem_connectedComponentIn hp)) (union_subset hQF hclVF)
    exact hx (hmax (Or.inr (subset_closure hxV)))
  have heq : connectedComponentIn Qᶜ a = Qᶜ := by
    apply Set.Subset.antisymm (connectedComponentIn_subset _ _)
    intro x hx
    rw [← connectedComponentIn_eq (hcommon x hx)]
    exact mem_connectedComponentIn hx
  rw [← heq]
  exact isConnected_connectedComponentIn_iff.mpr haQ
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MooreReduction ===
section
open Set Topology
namespace CircleDomainRigidity
public def MooreSphereDecomposition : Prop :=
  ∀ r : Setoid Sphere,
    IsClosed {p : Sphere × Sphere | r.r p.1 p.2} →
    (∀ x, {y | r.r x y} = {x} ∨
      (IsConnected {y | r.r x y} ∧ IsConnected {y | r.r x y}ᶜ)) →
    ∃ π : Sphere → Sphere, Continuous π ∧ Function.Surjective π ∧
      ∀ x y, π x = π y ↔ r.r x y
public def componentSetoid (G : Set Sphere) : Setoid Sphere where
  r x y := x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | ⟨hx, hxy⟩
      · exact Or.inl h.symm
      · refine Or.inr ⟨connectedComponentIn_subset _ _ hxy, ?_⟩
        rw [← connectedComponentIn_eq hxy]
        exact mem_connectedComponentIn hx
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | ⟨hx, hxy⟩
      · exact hyz
      rcases hyz with rfl | ⟨_, hyz⟩
      · exact Or.inr ⟨hx, hxy⟩
      · refine Or.inr ⟨hx, ?_⟩
        rw [connectedComponentIn_eq hxy]
        exact hyz }
private theorem componentSetoid_class_of_mem {G : Set Sphere} {x : Sphere} (hx : x ∈ G) :
    {y | (componentSetoid G).r x y} = {x} := by
  ext y
  constructor
  · rintro (h | ⟨hx', _⟩)
    · exact h.symm
    · exact (hx' hx).elim
  · intro h
    exact Or.inl h.symm
private theorem componentSetoid_class_of_notMem {G : Set Sphere} {x : Sphere} (hx : x ∉ G) :
    {y | (componentSetoid G).r x y} = connectedComponentIn Gᶜ x := by
  ext y
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h ▸ mem_connectedComponentIn hx
    · exact h
  · exact fun h => Or.inr ⟨hx, h⟩
private theorem locallyConnected_sphere : LocallyConnectedSpace Sphere := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  exact e.locallyConnectedSpace
theorem componentSphereQuotient_of_moore (hMoore : MooreSphereDecomposition)
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔
        x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  let : LocallyConnectedSpace Sphere := locallyConnected_sphere
  have hclosed : IsClosed {p : Sphere × Sphere | (componentSetoid G).r p.1 p.2} :=
    isClosed_componentCollapseRelation hopen.isClosed_compl
  have hclasses (x : Sphere) : {y | (componentSetoid G).r x y} = {x} ∨
      (IsConnected {y | (componentSetoid G).r x y} ∧
        IsConnected {y | (componentSetoid G).r x y}ᶜ) := by
    by_cases hx : x ∈ G
    · exact Or.inl (componentSetoid_class_of_mem hx)
    · right
      rw [componentSetoid_class_of_notMem hx]
      exact ⟨isConnected_connectedComponentIn_iff.mpr hx,
        nonseparating_complementaryComponent hopen hconn hx⟩
  obtain ⟨π, hc, hs, hr⟩ := hMoore (componentSetoid G) hclosed hclasses
  have hcl : IsClosedMap π := hc.isClosedMap
  exact ⟨π, hc, hcl, hs, hr,
    totallyDisconnected_of_component_collapse G hopen π hc hcl hs hr⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientTopology ===
section
open Set Topology
namespace CircleDomainRigidity
theorem homeomorph_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Set X) (hG : IsOpen G) (π : X → Y) (hc : Continuous π)
    (hcl : IsClosedMap π) (hs : Function.Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsOpen (π '' G) ∧ ∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val := by
  have hsat : π ⁻¹' (π '' G) = G := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (hr y x).mp hxy with rfl | ⟨hy', _⟩
      · exact hy
      · exact (hy' hy).elim
    · exact fun hx => ⟨x, hx, rfl⟩
  have hq : IsQuotientMap π := hcl.isQuotientMap hc hs
  have hopen : IsOpen (π '' G) := hq.isOpen_preimage.mp (by simpa [hsat] using hG)
  let f := (π '' G).restrictPreimage π
  have hfq : IsQuotientMap f := hq.restrictPreimage_isOpen hopen
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx : x.val ∈ G := hsat.subset x.property
    rcases (hr x.val y.val).mp (congrArg Subtype.val hxy) with h | ⟨hx', _⟩
    · exact h
    · exact (hx' hx).elim
  let e := Equiv.ofBijective f ⟨hinj, hfq.surjective⟩
  let eh : (π ⁻¹' (π '' G)) ≃ₜ (π '' G) :=
    e.toHomeomorphOfContinuousOpen hfq.continuous
      (hfq.isCoinducing.isOpenMap_of_injective hinj)
  exact ⟨hopen, (Homeomorph.setCongr hsat.symm).trans eh, fun _ => rfl⟩
theorem connected_fibers_of_component_collapse
    {X Y : Type*} [TopologicalSpace X] (G : Set X) (π : X → Y)
    (hs : Function.Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    ∀ y, IsConnected (π ⁻¹' {y}) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  by_cases hx : x ∈ G
  · have heq : π ⁻¹' {π x} = {x} := by
      ext z
      constructor
      · intro hz
        rcases (hr x z).mp (show π x = π z from hz.symm) with heq | ⟨hx', _⟩
        · exact heq.symm
        · exact (hx' hx).elim
      · rintro rfl
        rfl
    rw [heq]
    exact isConnected_singleton
  · have heq : π ⁻¹' {π x} = connectedComponentIn Gᶜ x := by
      ext z
      constructor
      · intro hz
        rcases (hr x z).mp (show π x = π z from hz.symm) with heq | ⟨_, hz'⟩
        · exact heq ▸ mem_connectedComponentIn hx
        · exact hz'
      · intro hz
        exact ((hr x z).mpr (Or.inr ⟨hx, hz⟩)).symm
    rw [heq]
    exact isConnected_connectedComponentIn_iff.mpr hx
theorem quotientSphere_of_moore (hMoore : MooreSphereDecomposition)
    {G : Set Sphere} (hopen : IsOpen G) (hconn : IsConnected G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔
        x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsOpen (π '' G) ∧ (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧
      IsCompact (π '' G)ᶜ ∧ IsTotallyDisconnected (π '' G)ᶜ ∧
      (∀ K : Set Sphere, IsClosed K → IsConnected K → IsConnected (π ⁻¹' K)) := by
  obtain ⟨π, hc, hcl, hs, hr, hdust⟩ := componentSphereQuotient_of_moore hMoore hopen hconn
  obtain ⟨himage, he⟩ := homeomorph_of_component_collapse G hopen π hc hcl hs hr
  refine ⟨π, hc, hcl, hs, hr, himage, he, himage.isClosed_compl.isCompact, hdust, ?_⟩
  intro K hK hKconn
  exact IsCoinducing.isConnected_preimage_of_isClosed
    (connected_fibers_of_component_collapse G π hs hr)
    (hcl.isQuotientMap hc hs).isCoinducing hK hKconn
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallPhysicalDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_compact_piece_of_singleton_component
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ A : Set X, IsCompact A ∧ x ∈ A ∧ A ⊆ F ∧ A ⊆ V ∧ IsClosed (F \ A) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let xf : F := ⟨x, hx⟩
  have hcomp : connectedComponent xf = {xf} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy' : y.val ∈ connectedComponentIn F x := by
        rw [connectedComponentIn_eq_image hx]
        exact ⟨y, hy, rfl⟩
      rw [hcomponent] at hy'
      exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hy'))
    · exact singleton_subset_iff.mpr mem_connectedComponent
  obtain ⟨B, hB, hxB, hBV⟩ := exists_clopen_neighborhood_of_singleton_component xf hcomp
    (hV.preimage continuous_subtype_val) hxV
  let A : Set X := Subtype.val '' B
  have hdiff : F \ A = Subtype.val '' Bᶜ := by
    ext y
    constructor
    · rintro ⟨hyF, hyA⟩
      exact ⟨⟨y, hyF⟩, fun h => hyA ⟨⟨y, hyF⟩, h, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      rintro ⟨z, hz, hzy⟩
      have hzy' : z = y := Subtype.ext hzy
      exact hy (hzy' ▸ hz)
  refine ⟨A, hB.isClosed.isCompact.image continuous_subtype_val,
    ⟨xf, hxB, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨y, hy, rfl⟩
    exact hBV hy
  · rw [hdiff]
    exact hF.isClosedMap_subtype_val _ hB.isOpen.isClosed_compl
theorem isCompact_finite_preimage {K : Set Sphere} (hK : IsClosed K) (hinfty : OnePoint.infty ∉ K) :
    IsCompact (((↑) : ℂ → Sphere) ⁻¹' K) :=
  ((OnePoint.isClosed_iff_of_notMem hinfty).mp hK).2
theorem exists_small_physical_disks_at_singleton_component
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (π : Sphere → X) (hπ : Continuous π) {F V : Set X}
    (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hinfty : π OnePoint.infty ∉ V)
    (hVconn : IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    (hVunbounded : ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    {G : Set Sphere} (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      s.Finite ∧
      (∀ z : ℂ, π (z : Sphere) = x → z ∈ ⋃ i ∈ s, jordanInterior (H i)) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
        Topology.IsEmbedding (γ i) ∧ frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F) := by
  obtain ⟨A, hAc, hxA, hAF, hAV, hFA⟩ :=
    exists_compact_piece_of_singleton_component hF hx hcomponent hV hxV
  let q : ℂ → X := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hAp : IsCompact (q ⁻¹' A) := by
    apply isCompact_finite_preimage (hAc.isClosed.preimage hπ)
    exact fun h => hinfty (hAV h)
  have hFp : IsClosed ((q ⁻¹' F) \ (q ⁻¹' A)) := by
    simpa only [preimage_sdiff] using hFA.preimage hq
  obtain ⟨f, t, γ, H, s, hs, hcov, hd, hinside, hcurves⟩ :=
    exists_finite_smooth_jordan_cover hsard hschoenflies hAp
      (preimage_mono hAF) hFp (hV.preimage hq) (preimage_mono hAV) hVconn hVunbounded
  refine ⟨f, t, γ, H, s, hs, ?_, hd, hinside, ?_⟩
  · intro z hz
    apply hcov
    change π (z : Sphere) ∈ A
    simpa only [hz] using hxA
  · intro i hi
    obtain ⟨hγsmooth, hγemb, hγfront, havoid⟩ := hcurves i hi
    refine ⟨hγsmooth, hγemb, hγfront, ?_⟩
    intro z hz
    have hnotF : π (z : Sphere) ∉ F := fun h => Set.disjoint_left.mp havoid hz h
    refine ⟨?_, hnotF⟩
    by_contra h
    exact hnotF (hbad _ h)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.FiniteChartConnectivity ===
section
open Set Filter Function Metric
open scoped Topology OnePoint
namespace CircleDomainRigidity
private theorem puncture_subset_of_boundary_color
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S A B U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S))
    (hA : IsClosed A) (hB : IsClosed B) (hcover : S ⊆ A ∪ B)
    (hAB : S ∩ (A ∩ B) = ∅) (hU : U ∈ 𝓝 p)
    (hcolor : U \ {p} ⊆ A) : S ⊆ A := by
  have hpB : p ∉ closure (S ∩ B) := by
    intro h
    obtain ⟨z, hzU, hzS, hzB⟩ := mem_closure_iff_nhds.mp h U hU
    have hzp : z ≠ p := fun heq => hp (heq ▸ hzS)
    have hzA := hcolor ⟨hzU, by simpa using hzp⟩
    have hbad : z ∈ S ∩ (A ∩ B) := ⟨hzS, hzA, hzB⟩
    simp only [hAB, mem_empty_iff_false] at hbad
  let A' := closure (S ∩ A) ∪ {p}
  let B' := closure (S ∩ B)
  have hcov : insert p S ⊆ A' ∪ B' := by
    intro z hz
    rcases hz with rfl | hz
    · exact Or.inl (Or.inr rfl)
    · rcases hcover hz with hzA | hzB
      · exact Or.inl (Or.inl (subset_closure ⟨hz, hzA⟩))
      · exact Or.inr (subset_closure ⟨hz, hzB⟩)
  have hdisj : insert p S ∩ (A' ∩ B') = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzA, hzB⟩
    rcases hz with rfl | hz
    · exact hpB hzB
    · have hzA' : z ∈ A := by
        rcases hzA with hzA | hzA
        · exact closure_minimal inter_subset_right hA hzA
        · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
      have hzB' : z ∈ B := closure_minimal inter_subset_right hB hzB
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hz, hzA', hzB'⟩
      simp only [hAB, mem_empty_iff_false] at hbad
  have hside := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) A' B'
    (isClosed_closure.union isClosed_singleton) isClosed_closure hcov hdisj
  rcases hside with hside | hside
  · intro z hz
    rcases hside (Or.inr hz) with hzA | hzA
    · exact closure_minimal inter_subset_right hA hzA
    · exact (hp (mem_singleton_iff.mp hzA ▸ hz)).elim
  · exact (hpB (hside (Or.inl rfl))).elim
theorem isPreconnected_puncture_of_connected_neighborhood
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {S U : Set X} {p : X} (hp : p ∉ S)
    (hconn : IsPreconnected (insert p S)) (hU : U ∈ 𝓝 p)
    (hUS : U \ {p} ⊆ S) (hpuncture : IsPreconnected (U \ {p})) :
    IsPreconnected S := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B hA hB hcover hAB
  have hchoice := (isPreconnected_iff_subset_of_disjoint_closed.mp hpuncture)
    A B hA hB (hUS.trans hcover) (by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hzA, hzB⟩
      have hbad : z ∈ S ∩ (A ∩ B) := ⟨hUS hz, hzA, hzB⟩
      simp only [hAB, mem_empty_iff_false] at hbad)
  rcases hchoice with hchoice | hchoice
  · exact Or.inl (puncture_subset_of_boundary_color hp hconn hA hB hcover hAB hU hchoice)
  · right
    apply puncture_subset_of_boundary_color hp hconn hB hA
      (by simpa only [union_comm] using hcover) _ hU hchoice
    simpa only [inter_comm A B] using hAB
theorem isConnected_complex_exterior_closedBall {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (closedBall (0 : ℂ) R)ᶜ := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have hg : Continuous g := continuous_snd.smul continuous_fst
  have heq : g '' (sphere (0 : ℂ) 1 ×ˢ Ioi R) = (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hr0 : 0 < r := hR.trans_lt hr
      simpa [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hw'] using hr
    · intro hz
      have hz' : R < ‖z‖ := by simpa using hz
      have hn : ‖z‖ ≠ 0 := (hR.trans_lt hz').ne'
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz'⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [hn]
      · simp [g, hn]
  rw [← heq]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
    (0 : ℂ) zero_le_one).prod isConnected_Ioi).image g hg.continuousOn
theorem finite_part_connected_unbounded {K : Set Sphere}
    (hK : IsPreconnected K) (hinfty : ∞ ∈ interior K) :
    IsPreconnected (((↑) : ℂ → Sphere) ⁻¹' K) ∧
      ¬ Bornology.IsBounded (((↑) : ℂ → Sphere) ⁻¹' K) := by
  have hsmall := (OnePoint.isOpen_iff_of_mem hinfty).mp isOpen_interior
  obtain ⟨R, hR, hbound⟩ := hsmall.2.isBounded.exists_pos_norm_lt
  let E : Set ℂ := (closedBall (0 : ℂ) R)ᶜ
  let U : Set Sphere := (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) R)ᶜ
  have hUopen : IsOpen U :=
    (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
  have hinftyU : (∞ : Sphere) ∈ U := OnePoint.infty_notMem_image_coe
  have hUeq : U \ {∞} = ((↑) : ℂ → Sphere) '' E := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [U]
    | coe z => simp [U, E, OnePoint.coe_injective.mem_set_image]
  have hEs : E ⊆ ((↑) : ℂ → Sphere) ⁻¹' K := by
    intro z hz
    by_contra hzK
    have hzsmall : z ∈ (((↑) : ℂ → Sphere) ⁻¹' interior K)ᶜ := by
      intro h
      apply hzK
      change (z : Sphere) ∈ K
      exact interior_subset h
    have hn : R < ‖z‖ := by simpa [E] using hz
    exact (not_lt_of_ge (hbound z hzsmall).le) hn
  have hpuncture : IsPreconnected (U \ {∞}) := by
    rw [hUeq]
    exact (isConnected_complex_exterior_closedBall hR.le).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hset : insert (∞ : Sphere) (K \ {∞}) = K := by
    rw [insert_sdiff_singleton, insert_eq_of_mem (interior_subset hinfty)]
  have hfinite : IsPreconnected (K \ {∞}) := by
    apply isPreconnected_puncture_of_connected_neighborhood
      (by simp) (hset.symm ▸ hK) (hUopen.mem_nhds hinftyU) _ hpuncture
    rw [hUeq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hEs hz, by simp⟩
  have himage : ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' K) = K \ {∞} := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp
    | coe z => simp [OnePoint.coe_injective.mem_set_image]
  refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    (himage.symm ▸ hfinite), ?_⟩
  intro hb
  have hball : Bornology.IsBounded (closedBall (0 : ℂ) R) := isBounded_closedBall
  have htotal := hball.union (hb.subset hEs)
  rw [union_compl_self] at htotal
  exact NormedSpace.unbounded_univ ℝ ℂ htotal
theorem physical_exterior_connected_unbounded_of_quotient
    {X : Type*} [TopologicalSpace X]
    (π : Sphere → X) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hsurj : Surjective π) (hfibers : ∀ x, IsConnected (π ⁻¹' {x}))
    {V : Set X} (hV : IsOpen V) (hVconn : IsConnected Vᶜ)
    (hinfty : π ∞ ∉ closure V) :
    IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ ∧
      ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ := by
  have hK : IsConnected (π ⁻¹' Vᶜ) :=
    (hclosed.isQuotientMap hπ hsurj).isCoinducing.isConnected_preimage_of_isClosed
      hfibers hV.isClosed_compl hVconn
  have hnbd : π ⁻¹' (closure V)ᶜ ∈ 𝓝 (∞ : Sphere) :=
    (isClosed_closure.isOpen_compl.preimage hπ).mem_nhds hinfty
  have hnear : π ⁻¹' Vᶜ ∈ 𝓝 (∞ : Sphere) :=
    Filter.mem_of_superset hnbd (preimage_mono (compl_subset_compl.mpr subset_closure))
  have h := finite_part_connected_unbounded hK.isPreconnected
    (mem_interior_iff_mem_nhds.mpr hnear)
  simpa only [preimage_compl, preimage_preimage, Function.comp_def] using h
theorem physical_exterior_connected_unbounded_of_component_collapse
    {X : Type*} [TopologicalSpace X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {V : Set X} (hV : IsOpen V) (hVconn : IsConnected Vᶜ)
    (hinfty : π ∞ ∉ closure V) :
    IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ ∧
      ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ :=
  physical_exterior_connected_unbounded_of_quotient π hπ hclosed hsurj
    (connected_fibers_of_component_collapse G π hsurj hr) hV hVconn hinfty
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallQuotientDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
public def SmoothPhysicalDiskCover {X : Type*} (π : Sphere → X) (x : X)
    (V F : Set X) (G : Set Sphere) : Prop :=
  ∃ (f : ℂ → ℝ) (t : ℝ)
    (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
    (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
    (s : Set (ConnectedComponents {z // f z = t})),
    s.Finite ∧
    (∀ z : ℂ, π (z : Sphere) = x → z ∈ ⋃ i ∈ s, jordanInterior (H i)) ∧
    s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))) ∧
    (∀ i ∈ s, closure (jordanInterior (H i)) ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
    ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
      Topology.IsEmbedding (γ i) ∧ frontier (jordanInterior (H i)) = range (γ i) ∧
      (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F)
theorem smoothPhysicalDiskCover_of_component_quotient
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    SmoothPhysicalDiskCover π x V F G := by
  obtain ⟨hphysical, hunbounded⟩ :=
    physical_exterior_connected_unbounded_of_component_collapse G π hπ hclosed hsurj hr
      hV hVconn hinfty
  exact exists_small_physical_disks_at_singleton_component hsard hschoenflies
    π hπ hF hx hcomponent hV hxV (fun h => hinfty (subset_closure h))
      hphysical hunbounded hbad
theorem smoothPhysicalDiskCover_after_adjoining_dust
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F B V : Set X} (hF : IsClosed F) (hB : IsClosed B)
    (hTD : IsTotallyDisconnected B) {x : X} (hx : x ∈ F ∪ B)
    (hsing : x ∈ F → connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) :
    SmoothPhysicalDiskCover π x V (F ∪ B) G := by
  apply smoothPhysicalDiskCover_of_component_quotient hsard hschoenflies
    G π hπ hclosed hsurj hr (hF.union hB) hx
    (component_union_dust_eq_singleton hF hB hTD hx hsing) hV hxV hVconn hinfty
  intro p hp
  exact Or.inr (hbad p hp)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SinglePhysicalDisk ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_member_containing_connected_set
    {X I : Type*} [TopologicalSpace X] {S : Set X} (hS : IsConnected S)
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Disjoint on U)) (hcover : S ⊆ ⋃ i, U i) :
    ∃ i, S ⊆ U i := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  let V : Set X := ⋃ j ∈ ({i}ᶜ : Set I), U j
  have hV : IsOpen V := isOpen_biUnion (fun j _ => hU j)
  have hUV : Disjoint (U i) V := by
    apply Set.disjoint_left.mpr
    intro z hz hzV
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzV
    exact Set.disjoint_left.mp (hd (fun h => hj (mem_singleton_iff.mpr h.symm))) hz hzj
  have hSC : S ⊆ U i ∪ V := by
    intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcover hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hzj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, by simpa using hji, hzj⟩)
  rcases hS.isPreconnected.subset_or_subset (hU i) hV hUV hSC with h | h
  · exact ⟨i, h⟩
  · exact (Set.disjoint_left.mp hUV hxi (h hx)).elim
theorem isConnected_finite_fiber
    {X : Type*} (π : Sphere → X) (hfibers : ∀ x, IsConnected (π ⁻¹' {x}))
    {x : X} (hne : π OnePoint.infty ≠ x) :
    IsConnected {z : ℂ | π (z : Sphere) = x} := by
  have heq : ((↑) : ℂ → Sphere) '' {z : ℂ | π (z : Sphere) = x} = π ⁻¹' {x} := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [hne]
    | coe z => simp [OnePoint.coe_injective.mem_set_image]
  have hconn : IsConnected (((↑) : ℂ → Sphere) '' {z : ℂ | π (z : Sphere) = x}) :=
    heq.symm ▸ hfibers x
  refine ⟨?_, OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
    hconn.isPreconnected⟩
  obtain ⟨p, hp⟩ := hconn.nonempty
  obtain ⟨z, hz, _⟩ := hp
  exact ⟨z, hz⟩
theorem SmoothPhysicalDiskCover.exists_single_disk
    {X : Type*} {π : Sphere → X} {x : X} {V F : Set X} {G : Set Sphere}
    (hcover : SmoothPhysicalDiskCover π x V F G)
    (hfiber : IsConnected {z : ℂ | π (z : Sphere) = x}) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ),
      {z : ℂ | π (z : Sphere) = x} ⊆ jordanInterior H ∧
      closure (jordanInterior H) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F := by
  classical
  obtain ⟨f, t, γ, H, s, _, hcov, hd, hinside, hcurves⟩ := hcover
  have hpair : Pairwise (Disjoint on fun i : s => jordanInterior (H i)) := by
    intro i j hij
    exact (hd i.property j.property (fun h => hij (Subtype.ext h))).mono
      subset_closure subset_closure
  have hcov' : {z : ℂ | π (z : Sphere) = x} ⊆ ⋃ i : s, jordanInterior (H i) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov z hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨i, hi⟩ := exists_member_containing_connected_set hfiber
    (fun i : s => jordanInterior (H i)) (fun i => jordanInterior_isOpen (H i)) hpair hcov'
  exact ⟨H i, γ i, hi, hinside i i.property, hcurves i i.property⟩
theorem exists_single_small_physical_disk
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set Sphere) (π : Sphere → X) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {F V : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F)
    (hcomponent : connectedComponentIn F x = {x})
    (hV : IsOpen V) (hxV : x ∈ V) (hVconn : IsConnected Vᶜ)
    (hinfty : π OnePoint.infty ∉ closure V)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ),
      {z : ℂ | π (z : Sphere) = x} ⊆ jordanInterior H ∧
      closure (jordanInterior H) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' V ∧
      ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ γ ∧ Topology.IsEmbedding γ ∧
      frontier (jordanInterior H) = range γ ∧
      ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F := by
  have hcover := smoothPhysicalDiskCover_of_component_quotient hsard hschoenflies
    G π hπ hclosed hsurj hr hF hx hcomponent hV hxV hVconn hinfty hbad
  apply hcover.exists_single_disk
  apply isConnected_finite_fiber π (connected_fibers_of_component_collapse G π hsurj hr)
  intro heq
  exact hinfty (subset_closure (heq.symm ▸ hxV))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DustCover ===
section
open Set Metric TopologicalSpace Filter Function
open scoped Topology
namespace CircleDomainRigidity
theorem exists_small_disjoint_open_cover_of_compact_dust
    {X : Type*} [MetricSpace X] {B : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ B ⊆ ⋃ i, U i ∧
      Pairwise (Disjoint on fun i => closure (U i)) ∧
      ∀ i, diam (closure (U i)) < ε := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_subtype_iff.mpr hTD
  have hcover : IsOpenCover (fun b : B => (⟨ball b (ε / 4), isOpen_ball⟩ : Opens B)) := by
    apply IsOpenCover.of_sets
    apply Set.eq_univ_of_forall
    intro b
    exact mem_iUnion.mpr ⟨b, mem_ball_self (by positivity)⟩
  obtain ⟨n, C, hC, hCov, hDisj⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  let A : Fin n → Set X := fun i => Subtype.val '' (C i : Set B)
  have hAc (i) : IsCompact (A i) := (C i).isClosed.isCompact.image continuous_subtype_val
  have hAd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    have heq : v = u := Subtype.ext huv
    subst v
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hDisj hij)) hu hv
  have hAn : Pairwise (Disjoint on fun i => 𝓝ˢ (A i)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hAc i).isClosed (hAc j).isClosed (hAd hij)
  obtain ⟨V, hV, hVd⟩ := hAn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (A i))
  have hsmall (i : Fin n) : ∃ b : B, A i ⊆ ball (b : X) (ε / 4) := by
    obtain ⟨b, hb⟩ := (hC i).2
    refine ⟨b, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact hb hu
  choose b hb using hsmall
  have hshrink (i : Fin n) : ∃ U : Set X,
      IsOpen U ∧ A i ⊆ U ∧ closure U ⊆ V i ∩ ball (b i : X) (ε / 4) := by
    apply (hAc i).exists_isOpen_closure_subset
    exact ((hV i).1.inter isOpen_ball).mem_nhdsSet.mpr
      (subset_inter (hV i).2 (hb i))
  choose U hUo hAU hUV using hshrink
  refine ⟨n, U, hUo, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCov (mem_univ (⟨x, hx⟩ : B)))
    exact mem_iUnion.mpr ⟨i, hAU i ⟨⟨x, hx⟩, hi, rfl⟩⟩
  · intro i j hij
    exact (hVd hij).mono (fun _ hx => (hUV i hx).1) (fun _ hx => (hUV j hx).1)
  · intro i
    have hdiam : diam (closure (U i)) ≤ 2 * (ε / 4) :=
      diam_le_of_subset_closedBall (by positivity)
        (fun _ hx => ball_subset_closedBall ((hUV i hx).2))
    linarith
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.HausdorffPayment ===
section
open Set Metric MeasureTheory
open scoped ENNReal Topology
namespace CircleDomainRigidity
theorem dist_le_hausdorffMeasure_one_of_preconnected
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {C : Set X} (hC : IsPreconnected C) {p q : X} (hp : p ∈ C) (hq : q ∈ C) :
    ENNReal.ofReal (dist q p) ≤ (μH[1] : Measure X) C := by
  have himage : IsPreconnected ((fun z => dist z p) '' C) :=
    hC.image _ (LipschitzWith.dist_left p).continuous.continuousOn
  have hinterval : Icc 0 (dist q p) ⊆ (fun z => dist z p) '' C :=
    himage.Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  calc
    ENNReal.ofReal (dist q p) = (μH[1] : Measure ℝ) (Icc 0 (dist q p)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc]
      simp only [sub_zero]
    _ ≤ (μH[1] : Measure ℝ) ((fun z => dist z p) '' C) := measure_mono hinterval
    _ ≤ (μH[1] : Measure X) C := by
      simpa using (LipschitzWith.dist_left p).hausdorffMeasure_image_le
        (show (0 : ℝ) ≤ 1 by norm_num) C
theorem radius_le_hausdorffMeasure_inter_of_exits_closedBall
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {C G : Set X} (hcompact : IsCompact C) (hconn : IsConnected C)
    {p : X} (hp : p ∈ C) {r : ℝ} (hr : 0 < r)
    (hball : closedBall p r ⊆ G) (hexit : ∃ q ∈ C, r < dist q p) :
    ENNReal.ofReal r ≤ (μH[1] : Measure X) (C ∩ G) := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
  let : PreconnectedSpace C := Subtype.preconnectedSpace hconn.isPreconnected
  let pc : C := ⟨p, hp⟩
  let F : Set C := Subtype.val ⁻¹' closedBall p r
  have hFclosed : IsClosed F := isClosed_closedBall.preimage continuous_subtype_val
  have hpF : pc ∈ F := by
    change dist p p ≤ r
    simpa using hr.le
  have hproper : F ≠ univ := by
    obtain ⟨q, hq, hqout⟩ := hexit
    intro heq
    have hqF : (⟨q, hq⟩ : C) ∈ F := by rw [heq]; trivial
    exact (not_le.mpr hqout) hqF
  obtain ⟨z, hz, hzfront⟩ := component_meets_frontier hFclosed hproper hpF
  have hzboundary : z.val ∈ frontier (closedBall p r) :=
    continuous_subtype_val.frontier_preimage_subset _ hzfront
  have hzdist : dist z.val p = r := frontier_closedBall_subset_sphere hzboundary
  let K := connectedComponentIn F pc
  let D : Set X := Subtype.val '' K
  have hDconn : IsPreconnected D :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  have hpD : p ∈ D := ⟨pc, mem_connectedComponentIn hpF, rfl⟩
  have hzD : z.val ∈ D := ⟨z, hz, rfl⟩
  have hDsub : D ⊆ C ∩ G := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.property, hball (connectedComponentIn_subset F pc hw)⟩
  calc
    ENNReal.ofReal r = ENNReal.ofReal (dist z.val p) := congrArg _ hzdist.symm
    _ ≤ (μH[1] : Measure X) D :=
      dist_le_hausdorffMeasure_one_of_preconnected hDconn hpD hzD
    _ ≤ (μH[1] : Measure X) (C ∩ G) := measure_mono hDsub
theorem finite_large_continuum_bound_of_quotient_length
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) {G : Set Y}
    (hlength : (μH[1] : Measure Y) G < ∞)
    (hcross : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ C : Set X, IsCompact C → IsConnected C → ε ≤ diam C →
        ∃ p ∈ π ⁻¹' C, closedBall p r ⊆ G ∧ ∃ q ∈ π ⁻¹' C, r < dist q p) :
    HasFiniteLargeContinuumBound X := by
  let ν : Measure Y := (μH[1] : Measure Y).restrict G
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hlength.ne
  let μ : Measure X := ν.map π
  apply finite_large_continuum_bound_of_measure μ
  intro ε hε
  obtain ⟨r, hr, hcrossr⟩ := hcross ε hε
  refine ⟨r, hr, ?_⟩
  intro C hcompact hconn hdiam
  obtain ⟨p, hp, hball, hexit⟩ := hcrossr C hcompact hconn hdiam
  have hCmeas : MeasurableSet C := hcompact.isClosed.measurableSet
  have hprecompact : IsCompact (π ⁻¹' C) := (hcompact.isClosed.preimage hπ).isCompact
  have hpreconn : IsConnected (π ⁻¹' C) :=
    Topology.IsCoinducing.isConnected_preimage_of_isClosed hfiber
      (hπ.isClosedMap.isQuotientMap hπ hsurj).isCoinducing hcompact.isClosed hconn
  have hpay := radius_le_hausdorffMeasure_inter_of_exits_closedBall
    hprecompact hpreconn hp hr hball hexit
  have hμC : μ C = (μH[1] : Measure Y) ((π ⁻¹' C) ∩ G) := by
    change ν.map π C = _
    rw [Measure.map_apply hπ.measurable hCmeas]
    exact Measure.restrict_apply (hCmeas.preimage hπ.measurable)
  have hpay' : ENNReal.ofReal r ≤ μ C := hμC.symm ▸ hpay
  have hreal := ENNReal.toReal_mono (measure_ne_top μ C) hpay'
  simpa only [ENNReal.toReal_ofReal hr.le, measureReal_def] using hreal
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.CoreCrossing ===
section
open Set Metric MeasureTheory Function
open scoped ENNReal
namespace CircleDomainRigidity
theorem continuum_meets_core_of_small_open_cover
    {X ι : Type*} [MetricSpace X] [CompactSpace X]
    {F C : Set X} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) (hcover : Fᶜ ⊆ ⋃ i, U i)
    {ε : ℝ} (hsmall : ∀ i, diam (U i) < ε)
    (hconn : IsConnected C) (hdiam : ε ≤ diam C) : (C ∩ F).Nonempty := by
  classical
  by_contra hmeet
  have hCU : C ⊆ ⋃ i, U i := by
    intro x hx
    apply hcover
    intro hxF
    exact hmeet ⟨x, hx, hxF⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hCU hx)
  let V : Set X := ⋃ j : {j : ι // j ≠ i}, U j.val
  have hVopen : IsOpen V := isOpen_iUnion (fun j => hopen j.val)
  have hiV : Disjoint (U i) V := by
    apply disjoint_iUnion_right.mpr
    intro j
    exact hdisj j.property.symm
  have hunion : C ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCU hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hCi := hconn.isPreconnected.subset_left_of_subset_union
    (hopen i) hVopen hiV hunion ⟨x, hx, hi⟩
  have hd : diam C ≤ diam (U i) :=
    diam_mono hCi (isCompact_univ.isBounded.subset (subset_univ _))
  exact (not_lt_of_ge (hdiam.trans hd)) (hsmall i)
theorem uniform_ball_crossing_of_compact_core
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    {G K : Set Y} (hG : IsOpen G) (hK : IsCompact K) (hKG : K ⊆ G)
    {ε : ℝ} (hε : 0 < ε)
    (hcore : ∀ C : Set X, IsCompact C → IsConnected C → ε ≤ diam C →
      (C ∩ π '' K).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : Set X,
      IsCompact C → IsConnected C → ε ≤ diam C →
      ∃ p ∈ π ⁻¹' C, closedBall p r ⊆ G ∧ ∃ q ∈ π ⁻¹' C, r < dist q p := by
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_cthickening_subset_open hG hKG
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hπ) (ε / 3) (by positivity)
  let r := min ρ (δ / 2)
  have hr : 0 < r := lt_min hρ (half_pos hδ)
  refine ⟨r, hr, ?_⟩
  intro C hcompact hconn hdiam
  obtain ⟨x, hxC, p, hpK, hpx⟩ := hcore C hcompact hconn hdiam
  have hpC : p ∈ π ⁻¹' C := by simpa only [mem_preimage, hpx] using hxC
  refine ⟨p, hpC, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (min_le_left ρ (δ / 2))).trans
      ((closedBall_subset_cthickening hpK ρ).trans hthick)
  · by_contra hno
    push Not at hno
    have hCball : C ⊆ closedBall (π p) (ε / 3) := by
      intro y hy
      obtain ⟨q, hq⟩ := hsurj y
      have hqC : q ∈ π ⁻¹' C := by simpa only [mem_preimage, hq] using hy
      have hqp : dist q p < δ :=
        (hno q hqC).trans_lt ((min_le_right ρ (δ / 2)).trans_lt (half_lt_self hδ))
      have hdist := hsmall hqp
      change dist y (π p) ≤ ε / 3
      exact hq ▸ hdist.le
    have hd := diam_le_of_subset_closedBall (by positivity : 0 ≤ ε / 3) hCball
    linarith
theorem finite_large_continuum_bound_of_compact_cores
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) {G : Set Y} (hG : IsOpen G)
    (hlength : (μH[1] : Measure Y) G < ∞)
    (hcores : ∀ ε : ℝ, 0 < ε → ∃ K : Set Y,
      IsCompact K ∧ K ⊆ G ∧
      ∀ C : Set X, IsCompact C → IsConnected C → ε ≤ diam C →
        (C ∩ π '' K).Nonempty) : HasFiniteLargeContinuumBound X := by
  apply finite_large_continuum_bound_of_quotient_length π hπ hsurj hfiber hlength
  intro ε hε
  obtain ⟨K, hK, hKG, hcore⟩ := hcores ε hε
  exact uniform_ball_crossing_of_compact_core π hπ hsurj hG hK hKG hε hcore
theorem finite_large_continuum_bound_of_small_open_core_covers
    {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) {G : Set Y} (hG : IsOpen G)
    (hlength : (μH[1] : Measure Y) G < ∞)
    (hcovers : ∀ ε : ℝ, 0 < ε → ∃ (K : Set Y) (U : ι → Set X),
      IsCompact K ∧ K ⊆ G ∧ (∀ i, IsOpen (U i)) ∧
      Pairwise (Disjoint on U) ∧ (π '' K)ᶜ ⊆ ⋃ i, U i ∧ ∀ i, diam (U i) < ε) :
    HasFiniteLargeContinuumBound X := by
  apply finite_large_continuum_bound_of_compact_cores π hπ hsurj hfiber hG hlength
  intro ε hε
  obtain ⟨K, U, hK, hKG, hopen, hdisj, hcover, hsmall⟩ := hcovers ε hε
  refine ⟨K, hK, hKG, ?_⟩
  intro C _ hconn hdiam
  exact continuum_meets_core_of_small_open_cover U hopen hdisj hcover hsmall hconn hdiam
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GenericLevelTopology ===
section
open Set Metric MeasureTheory Function
open scoped ENNReal
namespace CircleDomainRigidity
theorem finite_large_continuum_bound_of_compact_quotient_dust
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) {G : Set Y} (hG : IsOpen G)
    {B : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hdust : π '' Gᶜ ⊆ B) (hlength : (μH[1] : Measure Y) G < ∞) :
    HasFiniteLargeContinuumBound X := by
  apply finite_large_continuum_bound_of_compact_cores π hπ hsurj hfiber hG hlength
  intro ε hε
  obtain ⟨n, U, hopen, hcoverB, hdisj, hsmall⟩ :=
    exists_small_disjoint_open_cover_of_compact_dust hB hTD hε
  let K : Set Y := π ⁻¹' (⋃ i, U i)ᶜ
  have hK : IsCompact K := ((isOpen_iUnion hopen).isClosed_compl.preimage hπ).isCompact
  have hKG : K ⊆ G := by
    intro p hp
    by_contra hpG
    have hpB : π p ∈ B := hdust ⟨p, hpG, rfl⟩
    exact hp (hcoverB hpB)
  have hcoreCover : (π '' K)ᶜ ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hxU
    obtain ⟨p, rfl⟩ := hsurj x
    exact hx ⟨p, hxU, rfl⟩
  have hUdisj : Pairwise (Disjoint on U) := by
    intro i j hij
    exact (hdisj hij).mono subset_closure subset_closure
  have hUsmall (i : Fin n) : diam (U i) < ε := by
    simpa only [diam_closure] using hsmall i
  refine ⟨K, hK, hKG, ?_⟩
  intro C _ hconn hdiam
  exact continuum_meets_core_of_small_open_cover U hopen hUdisj hcoreCover hUsmall hconn hdiam
theorem generic_level_topology_of_compact_quotient_dust
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) {G : Set Y} (hG : IsOpen G)
    {B : Set X} (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (hdust : π '' Gᶜ ⊆ B) (hlength : (μH[1] : Measure Y) G < ∞) :
    HasFiniteLargeContinuumBound X ∧
      {C : Set X | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable ∧
      ∀ C : Set X, IsCompact C → IsConnected C → LocallyConnectedSpace C := by
  have hbound := finite_large_continuum_bound_of_compact_quotient_dust
    π hπ hsurj hfiber hG hB hTD hdust hlength
  exact ⟨hbound, countable_nontrivial_connectedComponents hbound,
    fun _ hcompact hconn =>
      locallyConnected_subcontinuum_of_finite_large_continuum_bound hbound hcompact hconn⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LevelQuotient ===
section
open Set Metric MeasureTheory Function
open scoped ENNReal
namespace CircleDomainRigidity
public def levelQuotientMap {X Y : Type*} (π : Y → X) (H : Set X) : (π ⁻¹' H) → H :=
  fun y => ⟨π y.val, y.property⟩
theorem continuous_levelQuotientMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {π : Y → X} (hπ : Continuous π) (H : Set X) :
    Continuous (levelQuotientMap π H) :=
  (hπ.comp continuous_subtype_val).subtype_mk _
theorem surjective_levelQuotientMap {X Y : Type*} {π : Y → X}
    (hsurj : Surjective π) (H : Set X) : Surjective (levelQuotientMap π H) := by
  intro x
  obtain ⟨y, hy⟩ := hsurj x.val
  have hyH : y ∈ π ⁻¹' H := by simpa only [mem_preimage, hy] using x.property
  exact ⟨⟨y, hyH⟩, Subtype.ext hy⟩
theorem connected_fibers_levelQuotientMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {π : Y → X} (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x})) (H : Set X) (x : H) :
    IsConnected (levelQuotientMap π H ⁻¹' {x}) := by
  have himage : (Subtype.val : (π ⁻¹' H) → Y) '' (levelQuotientMap π H ⁻¹' {x}) =
      π ⁻¹' {x.val} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact congrArg Subtype.val hz
    · intro hy
      have hyH : y ∈ π ⁻¹' H := by
        change π y ∈ H
        simpa only [show π y = x.val from hy] using x.property
      exact ⟨⟨y, hyH⟩, Subtype.ext hy, rfl⟩
  refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  · obtain ⟨y, hy⟩ := surjective_levelQuotientMap hsurj H x
    exact ⟨y, hy⟩
  · rw [himage]
    exact (hfiber x.val).isPreconnected
theorem finite_large_continuum_bound_on_level
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B H : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (hH : IsCompact H)
    (hlength : (μH[1] : Measure Y) ((π ⁻¹' H) ∩ G) < ∞) :
    HasFiniteLargeContinuumBound H := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hpreclosed : IsClosed (π ⁻¹' H) := hH.isClosed.preimage hπ
  let : CompactSpace (π ⁻¹' H) := isCompact_iff_compactSpace.mp hpreclosed.isCompact
  let GH : Set (π ⁻¹' H) := Subtype.val ⁻¹' G
  let BH : Set H := Subtype.val ⁻¹' B
  have hGH : IsOpen GH := hG.preimage continuous_subtype_val
  have hBH : IsCompact BH := (hB.isClosed.preimage continuous_subtype_val).isCompact
  have hTDH : IsTotallyDisconnected BH := by
    apply isTotallyDisconnected_of_image continuous_subtype_val.continuousOn
      Subtype.val_injective
    intro C hC hconn
    apply hTD C ?_ hconn
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hC hz
    exact hx
  have hdustH : levelQuotientMap π H '' GHᶜ ⊆ BH := by
    rintro _ ⟨y, hy, rfl⟩
    exact hdust ⟨y.val, hy, rfl⟩
  have hiso : Isometry (Subtype.val : (π ⁻¹' H) → Y) := fun _ _ => rfl
  have hlengthH : (μH[1] : Measure (π ⁻¹' H)) GH < ∞ := by
    rw [← hiso.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1))]
    simpa only [GH, Subtype.image_preimage_coe] using hlength
  exact finite_large_continuum_bound_of_compact_quotient_dust
    (levelQuotientMap π H) (continuous_levelQuotientMap hπ H)
    (surjective_levelQuotientMap hsurj H) (connected_fibers_levelQuotientMap hsurj hfiber H)
    hGH hBH hTDH hdustH hlengthH
theorem level_topology_of_finite_physical_length
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (π : Y → X) (hπ : Continuous π) (hsurj : Surjective π)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    {G : Set Y} (hG : IsOpen G) {B H : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B) (hdust : π '' Gᶜ ⊆ B)
    (hH : IsCompact H)
    (hlength : (μH[1] : Measure Y) ((π ⁻¹' H) ∩ G) < ∞) :
    HasFiniteLargeContinuumBound H ∧
      {C : Set H | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable ∧
      ∀ C : Set H, IsCompact C → IsConnected C → LocallyConnectedSpace C := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hbound := finite_large_continuum_bound_on_level π hπ hsurj hfiber
    hG hB hTD hdust hH hlength
  exact ⟨hbound, countable_nontrivial_connectedComponents hbound,
    fun _ hcompact hconn =>
      locallyConnected_subcontinuum_of_finite_large_continuum_bound hbound hcompact hconn⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereLevels ===
section
open Set Metric MeasureTheory
open scoped ENNReal
namespace CircleDomainRigidity
public noncomputable def roundSphereEquiv :
    Sphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
public noncomputable abbrev sphereMetric : MetricSpace Sphere :=
  roundSphereEquiv.isEmbedding.comapMetricSpace roundSphereEquiv
noncomputable local instance : MetricSpace Sphere := sphereMetric
public noncomputable abbrev sphereBorel : MeasurableSpace Sphere := borel Sphere
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
theorem roundSphereEquiv_isometry : Isometry roundSphereEquiv := fun _ _ => rfl
theorem quotientSphere_with_finite_length_levels (hMoore : MooreSphereDecomposition)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G) :
    ∃ π : Sphere → Sphere,
      Continuous π ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔
        x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      (∀ H : Set Sphere, IsCompact H →
        (μH[1] : Measure Sphere) ((π ⁻¹' H) ∩ G) < ∞ →
        HasFiniteLargeContinuumBound H ∧
          {C : Set H | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}.Countable ∧
          ∀ C : Set H, IsCompact C → IsConnected C → LocallyConnectedSpace C) := by
  obtain ⟨π, hπ, _, hsurj, hr, _, _, hB, hTD, _⟩ :=
    quotientSphere_of_moore hMoore hG hconn
  have hdust : π '' Gᶜ ⊆ (π '' G)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    rcases (hr y x).mp heq with heq | ⟨hy', _⟩
    · exact hx (heq ▸ hy)
    · exact hy' hy
  refine ⟨π, hπ, hsurj, hr, ?_⟩
  intro H hH hlength
  exact level_topology_of_finite_physical_length π hπ hsurj
    (connected_fibers_of_component_collapse G π hsurj hr)
    hG hB hTD hdust hH hlength
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SaturatedDisks ===
section
open Set Function
open scoped Topology
namespace CircleDomainRigidity
theorem preimage_image_open_of_singleton_boundary_fibers
    {X Y : Type*} [TopologicalSpace X]
    (π : X → Y) (hfibers : ∀ y, IsPreconnected (π ⁻¹' {y}))
    {U : Set X} (hU : IsOpen U)
    (hsing : ∀ p ∈ frontier U, ∀ q, π q = π p → q = p) :
    π ⁻¹' (π '' U) = U := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, hp, hpq⟩
    let K : Set X := π ⁻¹' {π p}
    have hpK : p ∈ K := rfl
    have hmiss : Disjoint K (frontier U) := by
      apply Set.disjoint_left.mpr
      intro z hz hzfront
      have hpz : p = z := hsing z hzfront p hz.symm
      have hpfront : p ∈ frontier U := hpz.symm ▸ hzfront
      rw [hU.frontier_eq] at hpfront
      exact hpfront.2 hp
    have hsplit : K ⊆ U ∨ K ⊆ (closure U)ᶜ := by
      apply (hfibers (π p)).subset_or_subset hU isClosed_closure.isOpen_compl
      · exact Set.disjoint_left.mpr (fun z hz hz' => hz' (subset_closure hz))
      · intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · right
          intro hzcl
          apply Set.disjoint_left.mp hmiss hz
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
    rcases hsplit with hin | hout
    · exact hin hpq.symm
    · exact (hout hpK (subset_closure hp)).elim
  · exact subset_preimage_image π U
theorem closure_sphere_image_jordanInterior (H : ℂ ≃ₜ ℂ) :
    closure (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' closure (jordanInterior H) := by
  apply Set.Subset.antisymm
  · apply closure_minimal (image_mono subset_closure)
    exact OnePoint.isClosed_image_coe.mpr
      ⟨isClosed_closure, isCompact_closure_jordanInterior H⟩
  · exact image_closure_subset_closure_image OnePoint.continuous_coe
theorem frontier_sphere_image_jordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) := by
  have ho : IsOpen (((↑) : ℂ → Sphere) '' jordanInterior H) :=
    OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  rw [ho.frontier_eq, closure_sphere_image_jordanInterior,
    (jordanInterior_isOpen H).frontier_eq, Set.image_sdiff OnePoint.coe_injective]
theorem preimage_image_jordanInterior_of_component_collapse
    {Y : Type*} (G : Set Sphere) (π : Sphere → Y) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    π ⁻¹' (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' jordanInterior H := by
  apply preimage_image_open_of_singleton_boundary_fibers π
    (fun y => (connected_fibers_of_component_collapse G π hsurj hr y).isPreconnected)
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H))
  intro p hp q hqp
  rw [frontier_sphere_image_jordanInterior] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  rcases (hr (z : Sphere) q).mp hqp.symm with heq | ⟨hznot, _⟩
  · exact heq.symm
  · exact (hznot (hboundary z hz)).elim
theorem isOpen_image_jordanInterior_of_component_collapse
    {Y : Type*} [TopologicalSpace Y]
    (G : Set Sphere) (π : Sphere → Y) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    IsOpen (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) := by
  apply (hclosed.isQuotientMap hπ hsurj).isOpen_preimage.mp
  rw [preimage_image_jordanInterior_of_component_collapse G π hsurj hr H hboundary]
  exact OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
end CircleDomainRigidity
end
-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereNeighborhoods ===
section
open Set Filter Function Metric
open scoped Topology OnePoint
namespace CircleDomainRigidity
theorem infty_mem_closure_image_of_unbounded {S : Set ℂ}
    (hS : ¬ Bornology.IsBounded S) :
    (∞ : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' S) := by
  by_contra h
  have hc := isCompact_finite_preimage isClosed_closure h
  apply hS
  apply hc.isBounded.subset
  intro z hz
  exact subset_closure (mem_image_of_mem _ hz)
theorem isConnected_complex_exterior_closedBall_center (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (closedBall c R)ᶜ := by
  have heq : (fun z : ℂ => z + c) '' (closedBall (0 : ℂ) R)ᶜ = (closedBall c R)ᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [mem_closedBall, dist_eq_norm] using hw
    · intro hz
      refine ⟨z - c, ?_, sub_add_cancel z c⟩
      simpa [mem_closedBall, dist_eq_norm] using hz
  rw [← heq]
  exact (isConnected_complex_exterior_closedBall hR).image _
    (continuous_id.add_const c).continuousOn
private theorem unbounded_complex_exterior (c : ℂ) (R : ℝ) :
    ¬ Bornology.IsBounded (closedBall c R)ᶜ := by
  intro h
  have hb := (isBounded_closedBall (x := c) (r := R)).union h
  rw [union_compl_self] at hb
  exact NormedSpace.unbounded_univ ℝ ℂ hb
theorem isConnected_sphere_exterior_closedBall (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsConnected ((((↑) : ℂ → Sphere) '' closedBall c R)ᶜ) := by
  let E : Set ℂ := (closedBall c R)ᶜ
  have hE : IsConnected (((↑) : ℂ → Sphere) '' E) :=
    (isConnected_complex_exterior_closedBall_center c hR).image _
      OnePoint.continuous_coe.continuousOn
  have hInf : (∞ : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' E) :=
    infty_mem_closure_image_of_unbounded (unbounded_complex_exterior c R)
  apply hE.subset_closure
  · rintro p ⟨z, hz, rfl⟩
    simpa [E, OnePoint.coe_injective.mem_set_image] using hz
  · intro p hp
    cases p using OnePoint.rec with
    | infty => exact hInf
    | coe z =>
      apply subset_closure
      exact mem_image_of_mem _ (by simpa [E, OnePoint.coe_injective.mem_set_image] using hp)
theorem isConnected_sphere_exterior_ball (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IsConnected ((((↑) : ℂ → Sphere) '' ball c R)ᶜ) := by
  have hE : IsConnected (ball c R)ᶜ := by
    have hc := (isConnected_complex_exterior_closedBall_center c hR.le).closure
    simpa only [closure_compl, interior_closedBall c hR.ne'] using hc
  have hi : IsConnected (((↑) : ℂ → Sphere) '' (ball c R)ᶜ) :=
    hE.image _ OnePoint.continuous_coe.continuousOn
  have hu : ¬ Bornology.IsBounded (ball c R)ᶜ := fun h =>
    unbounded_complex_exterior c R (h.subset (compl_subset_compl.mpr ball_subset_closedBall))
  have hInf := infty_mem_closure_image_of_unbounded hu
  apply hi.subset_closure
  · rintro p ⟨z, hz, rfl⟩
    simpa [OnePoint.coe_injective.mem_set_image] using hz
  · intro p hp
    cases p using OnePoint.rec with
    | infty => exact hInf
    | coe z =>
      apply subset_closure
      exact mem_image_of_mem _ (by simpa [OnePoint.coe_injective.mem_set_image] using hp)
theorem exists_sphere_neighborhood_connected_compl
    {W : Set Sphere} (hW : IsOpen W) {x : Sphere} (hx : x ∈ W) :
    ∃ V : Set Sphere, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧ IsConnected Vᶜ := by
  cases x using OnePoint.rec with
  | coe z =>
    have hn : ((↑) : ℂ → Sphere) ⁻¹' W ∈ 𝓝 z :=
      (hW.preimage OnePoint.continuous_coe).mem_nhds hx
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hn
    let V : Set Sphere := ((↑) : ℂ → Sphere) '' ball z r
    have hcl : closure V = ((↑) : ℂ → Sphere) '' closedBall z r := by
      apply Set.Subset.antisymm
      · apply closure_minimal (image_mono ball_subset_closedBall)
        exact OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      · rw [← closure_ball z hr.ne']
        exact image_closure_subset_closure_image OnePoint.continuous_coe
    refine ⟨V, OnePoint.isOpen_image_coe.mpr isOpen_ball,
      mem_image_of_mem _ (mem_ball_self hr), ?_, isConnected_sphere_exterior_ball z hr⟩
    rw [hcl]
    rintro p ⟨w, hw, rfl⟩
    exact hball hw
  | infty =>
    have hc := (OnePoint.isOpen_iff_of_mem hx).mp hW
    obtain ⟨R, hR, hbound⟩ := hc.2.isBounded.exists_pos_norm_lt
    let V : Set Sphere := (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) R)ᶜ
    let T : Set Sphere := (((↑) : ℂ → Sphere) '' ball (0 : ℂ) R)ᶜ
    have hV : IsOpen V :=
      (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
    have hT : IsClosed T := (OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl
    have hVT : V ⊆ T := compl_subset_compl.mpr (image_mono ball_subset_closedBall)
    have hTW : T ⊆ W := by
      intro p hp
      cases p using OnePoint.rec with
      | infty => exact hx
      | coe z =>
        by_contra hzW
        have hzR := hbound z hzW
        apply hp
        exact mem_image_of_mem _ (by simpa using hzR)
    refine ⟨V, hV, OnePoint.infty_notMem_image_coe,
      (closure_minimal hVT hT).trans hTW, ?_⟩
    change IsConnected (((((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) R)ᶜ)ᶜ)
    rw [compl_compl]
    exact (Metric.isConnected_closedBall hR.le).image _ OnePoint.continuous_coe.continuousOn
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalDisks ===
section
open Set Filter Metric Function
open scoped Topology
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_disjoint_closedBalls_in_neighborhoods
    {X I : Type*} [MetricSpace X] [Fintype I]
    (p : I → X) (hp : Injective p) (O : I → Set X)
    (hO : ∀ i, O i ∈ 𝓝 (p i)) (ρ : I → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∃ r : I → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) ∧
      (∀ i, closedBall (p i) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => closedBall (p i) (r i)) := by
  classical
  have hdisj : Pairwise (Disjoint on fun i => ({p i} : Set X)) := by
    intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (hp h))
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ ({p i} : Set X)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_singleton isClosed_singleton (hdisj hij)
  obtain ⟨V, hV, hVd⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet ({p i} : Set X))
  have hlocal (i : I) : V i ∩ O i ∈ 𝓝 (p i) :=
    inter_mem ((hV i).1.mem_nhds ((hV i).2 (mem_singleton _))) (hO i)
  have hball (i : I) : ∃ R : ℝ, 0 < R ∧ closedBall (p i) R ⊆ V i ∩ O i :=
    nhds_basis_closedBall.mem_iff.mp (hlocal i)
  choose R hR hRV using hball
  let r : I → ℝ := fun i => min (R i / 2) (ρ i / 2)
  have hr (i : I) : 0 < r i ∧ r i < ρ i := by
    dsimp [r]
    exact ⟨lt_min (half_pos (hR i)) (half_pos (hρ i)),
      (min_le_right _ _).trans_lt (by linarith [hρ i])⟩
  have hsub (i : I) : closedBall (p i) (r i) ⊆ V i ∩ O i := by
    apply (closedBall_subset_closedBall ?_).trans (hRV i)
    exact (min_le_left _ _).trans (by linarith [hR i])
  refine ⟨r, hr, fun i x hx => (hsub i hx).2, ?_⟩
  intro i j hij
  exact (hVd hij).mono (fun _ hx => (hsub i hx).1) (fun _ hx => (hsub j hx).1)
theorem eventually_mem_enlarged_boundary_band
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ} {M : ℝ}
    (hM : ∀ y ∈ G, |f y| ≤ M) (x : X) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ y in 𝓝[G] x,
      liminf f (𝓝[G] x) - h < f y ∧ f y < limsup f (𝓝[G] x) + h := by
  have hb : ∀ᶠ y in 𝓝[G] x, -M ≤ f y ∧ f y ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact abs_le.mp (hM y hy)
  have hlo : IsBoundedUnder (· ≥ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_ge (hb.mono (fun _ hy => hy.1))
  have hhi : IsBoundedUnder (· ≤ ·) (𝓝[G] x) f :=
    isBoundedUnder_of_eventually_le (hb.mono (fun _ hy => hy.2))
  exact (eventually_lt_of_lt_liminf (by linarith) hlo).and
    (eventually_lt_of_limsup_lt (by linarith) hhi)
theorem exists_terminal_balls_with_band_control
    {X I J : Type*} [MetricSpace X] [Fintype I] [Fintype J]
    (p : I → X) (hp : Injective p) (O : I → Set X)
    (hO : ∀ i, O i ∈ 𝓝 (p i)) (ρ : I → ℝ) (hρ : ∀ i, 0 < ρ i)
    (G : I → Set X) (f : I → J → X → ℝ) (M : I → J → ℝ)
    (hM : ∀ i j y, y ∈ G i → |f i j y| ≤ M i j)
    (active : I → J → Prop) {h : ℝ} (hh : 0 < h) :
    ∃ r : I → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) ∧
      (∀ i, closedBall (p i) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => closedBall (p i) (r i)) ∧
      ∀ i j, active i j → ∀ y ∈ closedBall (p i) (r i) ∩ G i,
        liminf (f i j) (𝓝[G i] (p i)) - h < f i j y ∧
          f i j y < limsup (f i j) (𝓝[G i] (p i)) + h := by
  let Q : I → Set X := fun i => {y | y ∈ G i → ∀ j, active i j →
    liminf (f i j) (𝓝[G i] (p i)) - h < f i j y ∧
      f i j y < limsup (f i j) (𝓝[G i] (p i)) + h}
  have hQ (i : I) : Q i ∈ 𝓝 (p i) := by
    apply eventually_nhdsWithin_iff.mp
    apply eventually_all.mpr
    intro j
    exact (eventually_mem_enlarged_boundary_band (hM i j) (p i) hh).mono
      (fun _ hy _ => hy)
  obtain ⟨r, hr, hsub, hdisj⟩ := exists_disjoint_closedBalls_in_neighborhoods
    p hp (fun i => O i ∩ Q i) (fun i => inter_mem (hO i) (hQ i)) ρ hρ
  refine ⟨r, hr, fun i y hy => (hsub i hy).1, hdisj, ?_⟩
  intro i j hj y hy
  exact (hsub i hy.1).2 hy.2 j hj
theorem abs_sub_le_of_enlarged_boundary_band
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ}
    {s x y : X} {a h : ℝ}
    (hband : limsup f (𝓝[G] s) - liminf f (𝓝[G] s) ≤ a)
    (hx : liminf f (𝓝[G] s) - h < f x ∧ f x < limsup f (𝓝[G] s) + h)
    (hy : liminf f (𝓝[G] s) - h < f y ∧ f y < limsup f (𝓝[G] s) + h) :
    |f x - f y| ≤ a + 2 * h := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem terminal_staircase_oscillation_le
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ}
    {s x y : X} {a h : ℝ} (hh : 0 < h)
    (hband : limsup f (𝓝[G] s) - liminf f (𝓝[G] s) ≤ a)
    (hx : liminf f (𝓝[G] s) - h < f x ∧ f x < limsup f (𝓝[G] s) + h)
    (hy : liminf f (𝓝[G] s) - h < f y ∧ f y < limsup f (𝓝[G] s) + h)
    (δ θ : ℝ) :
    |shiftedStaircase h δ θ (f x) - shiftedStaircase h δ θ (f y)| ≤ a + 4 * h := by
  have hu := abs_sub_le_of_enlarged_boundary_band hband hx hy
  have hpx := abs_shiftedStaircase_sub_le hh δ θ (f x)
  have hpy := abs_shiftedStaircase_sub_le hh δ θ (f y)
  rw [abs_le] at hu hpx hpy ⊢
  constructor <;> linarith [hu.1, hu.2, hpx.1, hpx.2, hpy.1, hpy.2]
theorem exists_terminal_balls_with_uniform_staircase_oscillation
    {X I J : Type*} [MetricSpace X] [Fintype I] [Fintype J]
    (p : I → X) (hp : Injective p) (O : I → Set X)
    (hO : ∀ i, O i ∈ 𝓝 (p i)) (ρ : I → ℝ) (hρ : ∀ i, 0 < ρ i)
    (G : I → Set X) (f : I → J → X → ℝ) (M : I → J → ℝ)
    (hM : ∀ i j y, y ∈ G i → |f i j y| ≤ M i j)
    (active : I → J → Prop) (a : I → J → ℝ)
    (hbudget : ∀ i j, active i j →
      limsup (f i j) (𝓝[G i] (p i)) - liminf (f i j) (𝓝[G i] (p i)) ≤ a i j)
    {h : ℝ} (hh : 0 < h) :
    ∃ r : I → ℝ, (∀ i, 0 < r i ∧ r i < ρ i) ∧
      (∀ i, closedBall (p i) (r i) ⊆ O i) ∧
      Pairwise (Disjoint on fun i => closedBall (p i) (r i)) ∧
      ∀ i j, active i j → ∀ δ θ : ℝ,
        ∀ x ∈ closedBall (p i) (r i) ∩ G i,
        ∀ y ∈ closedBall (p i) (r i) ∩ G i,
          |shiftedStaircase h δ θ (f i j x) - shiftedStaircase h δ θ (f i j y)| ≤
            a i j + 4 * h := by
  obtain ⟨r, hr, hsub, hdisj, hcontrol⟩ :=
    exists_terminal_balls_with_band_control p hp O hO ρ hρ G f M hM active hh
  refine ⟨r, hr, hsub, hdisj, ?_⟩
  intro i j hj δ θ x hx y hy
  exact terminal_staircase_oscillation_le hh (hbudget i j hj)
    (hcontrol i j hj x hx) (hcontrol i j hj y hy) δ θ
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PhysicalTerminals ===
section
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public structure PhysicalTerminalDisks {I : Type*} (G : Set Sphere) (π : Sphere → Sphere)
    (B : Set Sphere) (p : I → Sphere) (O : I → Set Sphere) where
  H : I → ℂ ≃ₜ ℂ
  curve : I → Circle → ℂ
  fiber_subset : ∀ i, {z : ℂ | π (z : Sphere) = p i} ⊆ jordanInterior (H i)
  closure_subset : ∀ i, closure (jordanInterior (H i)) ⊆
    (fun z : ℂ => π (z : Sphere)) ⁻¹' O i
  disjoint_closures : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))
  curve_smooth : ∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (curve i)
  curve_embedding : ∀ i, Topology.IsEmbedding (curve i)
  frontier_eq : ∀ i, frontier (jordanInterior (H i)) = range (curve i)
  frontier_good : ∀ i z, z ∈ frontier (jordanInterior (H i)) →
    (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B
theorem exists_physical_terminal_disks_in_disjoint_containers
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} (G : Set Sphere) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (p : I → Sphere) (hpB : ∀ i, p i ∈ B) (V : I → Set Sphere)
    (hV : ∀ i, IsOpen (V i)) (hpV : ∀ i, p i ∈ V i)
    (hVconn : ∀ i, IsConnected (V i)ᶜ)
    (hinfty : ∀ i, π OnePoint.infty ∉ closure (V i))
    (hdisj : Pairwise (Disjoint on V)) :
    Nonempty (PhysicalTerminalDisks G π B p V) := by
  classical
  have hcomponent (i : I) : connectedComponentIn B (p i) = {p i} :=
    (hTD _ (connectedComponentIn_subset B (p i))
      isPreconnected_connectedComponentIn).eq_singleton_of_mem
        (mem_connectedComponentIn (hpB i))
  have hsingle (i : I) := exists_single_small_physical_disk
    hsard hschoenflies G π hπ hclosed hsurj hr hB (hpB i)
      (hcomponent i) (hV i) (hpV i) (hVconn i) (hinfty i) hbad
  choose H γ hH using hsingle
  refine ⟨⟨H, γ, fun i => (hH i).1, fun i => (hH i).2.1, ?_,
    fun i => (hH i).2.2.1, fun i => (hH i).2.2.2.1,
    fun i => (hH i).2.2.2.2.1, fun i => (hH i).2.2.2.2.2⟩⟩
  intro i j hij
  exact ((hdisj hij).preimage (fun z : ℂ => π (z : Sphere))).mono
    (hH i).2.1 (hH j).2.1
theorem exists_disjoint_physical_terminal_disks
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Fintype I] (G : Set Sphere) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (p : I → Sphere) (hp : Injective p) (hpB : ∀ i, p i ∈ B)
    (hinfty : ∀ i, p i ≠ π OnePoint.infty)
    (O : I → Set Sphere) (hO : ∀ i, O i ∈ 𝓝 (p i)) :
    Nonempty (PhysicalTerminalDisks G π B p O) := by
  classical
  have hdisj : Pairwise (Disjoint on fun i => ({p i} : Set Sphere)) := by
    intro i j hij
    exact disjoint_singleton.mpr (fun h => hij (hp h))
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ ({p i} : Set Sphere)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet isClosed_singleton isClosed_singleton (hdisj hij)
  obtain ⟨W, hW, hWd⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet ({p i} : Set Sphere))
  have hsmall (i : I) : ∃ V : Set Sphere, IsOpen V ∧ p i ∈ V ∧
      closure V ⊆ W i ∩ interior (O i) ∩ ({π OnePoint.infty} : Set Sphere)ᶜ ∧
      IsConnected Vᶜ := by
    apply exists_sphere_neighborhood_connected_compl
      (((hW i).1.inter isOpen_interior).inter isClosed_singleton.isOpen_compl)
    exact ⟨⟨(hW i).2 (mem_singleton _), mem_interior_iff_mem_nhds.mpr (hO i)⟩,
      by simpa using hinfty i⟩
  choose V hV hpV hsub hconn using hsmall
  have hVd : Pairwise (Disjoint on V) := by
    intro i j hij
    exact (hWd hij).mono (fun _ hx => (hsub i (subset_closure hx)).1.1)
      (fun _ hx => (hsub j (subset_closure hx)).1.1)
  obtain ⟨D⟩ := exists_physical_terminal_disks_in_disjoint_containers
    hsard hschoenflies G π hπ hclosed hsurj hr hB hTD hbad p hpB
      V hV hpV hconn (fun i hi => (hsub i hi).2 (mem_singleton _)) hVd
  refine ⟨{ D with closure_subset := ?_ }⟩
  intro i z hz
  change π (z : Sphere) ∈ O i
  exact (interior_subset : interior (O i) ⊆ O i)
    (hsub i (subset_closure (D.closure_subset i hz))).1.2
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem exists_physical_terminals_with_uniform_staircase_oscillation
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I J : Type*} [Fintype I] [Fintype J]
    (G : Set Sphere) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (p : I → Sphere) (hp : Injective p) (hpB : ∀ i, p i ∈ B)
    (hinfty : ∀ i, p i ≠ π OnePoint.infty)
    (O : I → Set Sphere) (hO : ∀ i, O i ∈ 𝓝 (p i))
    (U : I → Set Sphere) (f : I → J → Sphere → ℝ) (M : I → J → ℝ)
    (hM : ∀ i j y, y ∈ U i → |f i j y| ≤ M i j)
    (hphysical : ∀ (i : I) (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O i →
      π (z : Sphere) ∈ U i)
    (active : I → J → Prop) (a : I → J → ℝ)
    (hbudget : ∀ i j, active i j →
      limsup (f i j) (𝓝[U i] (p i)) - liminf (f i j) (𝓝[U i] (p i)) ≤ a i j)
    {h : ℝ} (hh : 0 < h) :
    ∃ D : PhysicalTerminalDisks G π B p O,
      ∀ i j, active i j → ∀ δ θ : ℝ,
        ∀ x ∈ frontier (jordanInterior (D.H i)),
        ∀ y ∈ frontier (jordanInterior (D.H i)),
          |shiftedStaircase h δ θ (f i j (π (x : Sphere))) -
            shiftedStaircase h δ θ (f i j (π (y : Sphere)))| ≤ a i j + 4 * h := by
  classical
  obtain ⟨r, hrpos, hrO, _, hosc⟩ :=
    exists_terminal_balls_with_uniform_staircase_oscillation p hp O hO
      (fun _ => 1) (fun _ => zero_lt_one) U f M hM active a hbudget hh
  obtain ⟨D⟩ := exists_disjoint_physical_terminal_disks hsard hschoenflies
    G π hπ hclosed hsurj hr hB hTD hbad p hp hpB hinfty
      (fun i => ball (p i) (r i)) (fun i => ball_mem_nhds (p i) (hrpos i).1)
  let D' : PhysicalTerminalDisks G π B p O :=
    { D with closure_subset := fun i z hz => hrO i (ball_subset_closedBall
      (D.closure_subset i hz)) }
  refine ⟨D', ?_⟩
  intro i j hj δ θ x hx y hy
  have hxball : π (x : Sphere) ∈ closedBall (p i) (r i) :=
    ball_subset_closedBall (D.closure_subset i (frontier_subset_closure hx))
  have hyball : π (y : Sphere) ∈ closedBall (p i) (r i) :=
    ball_subset_closedBall (D.closure_subset i (frontier_subset_closure hy))
  exact hosc i j hj δ θ (π (x : Sphere))
    ⟨hxball, hphysical i x (D.frontier_good i x hx).1 (hrO i hxball)⟩
    (π (y : Sphere))
    ⟨hyball, hphysical i y (D.frontier_good i y hy).1 (hrO i hyball)⟩
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteCompletion ===
section
open Set Filter Function Metric
open scoped Topology ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public def sphericalDiskUnion {I : Type*} (H : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i)
public def completionCore {I J : Type*} (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ) : Set Sphere :=
  (sphericalDiskUnion T ∪ sphericalDiskUnion F)ᶜ
public def completedRegion {I : Type*} (T : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  (sphericalDiskUnion T)ᶜ
theorem isOpen_sphericalDiskUnion {I : Type*} (H : I → ℂ ≃ₜ ℂ) :
    IsOpen (sphericalDiskUnion H) :=
  isOpen_iUnion fun i => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H i))
@[simp] theorem coe_mem_sphericalDiskUnion {I : Type*} (H : I → ℂ ≃ₜ ℂ) (z : ℂ) :
    (z : Sphere) ∈ sphericalDiskUnion H ↔ ∃ i, z ∈ jordanInterior (H i) := by
  simp [sphericalDiskUnion, OnePoint.coe_injective.mem_set_image]
@[simp] theorem infty_not_mem_sphericalDiskUnion {I : Type*} (H : I → ℂ ≃ₜ ℂ) :
    OnePoint.infty ∉ sphericalDiskUnion H := by
  simp [sphericalDiskUnion]
theorem isCompact_completionCore {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ) : IsCompact (completionCore T F) :=
  ((isOpen_sphericalDiskUnion T).union (isOpen_sphericalDiskUnion F)).isClosed_compl.isCompact
theorem isCompact_completedRegion {I : Type*} (T : I → ℂ ≃ₜ ℂ) :
    IsCompact (completedRegion T) :=
  (isOpen_sphericalDiskUnion T).isClosed_compl.isCompact
theorem completionCore_subset_domain {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion F) :
    completionCore T F ⊆ G := by
  intro x hx
  by_contra hxG
  exact hx (hcover (hbad x hxG))
theorem disjoint_sphericalDiskUnion_of_closures {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (hTF : ∀ i j, Disjoint (closure (jordanInterior (T i)))
      (closure (jordanInterior (F j)))) :
    Disjoint (sphericalDiskUnion T) (sphericalDiskUnion F) := by
  apply Set.disjoint_left.mpr
  intro x hxT hxF
  cases x using OnePoint.rec with
  | infty => exact infty_not_mem_sphericalDiskUnion T hxT
  | coe z =>
    obtain ⟨i, hi⟩ := (coe_mem_sphericalDiskUnion T z).mp hxT
    obtain ⟨j, hj⟩ := (coe_mem_sphericalDiskUnion F z).mp hxF
    exact Set.disjoint_left.mp (hTF i j) (subset_closure hi) (subset_closure hj)
theorem completedRegion_eq_core_union_fillings {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (hTF : ∀ i j, Disjoint (closure (jordanInterior (T i)))
      (closure (jordanInterior (F j)))) :
    completedRegion T = completionCore T F ∪ sphericalDiskUnion F := by
  have hd := disjoint_sphericalDiskUnion_of_closures T F hTF
  ext x
  constructor
  · intro hx
    by_cases hf : x ∈ sphericalDiskUnion F
    · exact Or.inr hf
    · exact Or.inl (fun h => h.elim hx hf)
  · rintro (hx | hx)
    · exact fun h => hx (Or.inl h)
    · exact fun h => Set.disjoint_left.mp hd h hx
theorem filling_closure_subset_completedRegion {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (hTF : ∀ i j, Disjoint (closure (jordanInterior (T i)))
      (closure (jordanInterior (F j)))) (j : J) :
    ((↑) : ℂ → Sphere) '' closure (jordanInterior (F j)) ⊆ completedRegion T := by
  rintro _ ⟨z, hz, rfl⟩ hT
  obtain ⟨i, hi⟩ := (coe_mem_sphericalDiskUnion T z).mp hT
  exact Set.disjoint_left.mp (hTF i j) (subset_closure hi) hz
theorem preimage_image_sphericalDiskUnion
    {I : Type*} (T : I → ℂ ≃ₜ ℂ) (G : Set Sphere) (π : Sphere → Sphere)
    (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hboundary : ∀ i z, z ∈ frontier (jordanInterior (T i)) → (z : Sphere) ∈ G) :
    π ⁻¹' (π '' sphericalDiskUnion T) = sphericalDiskUnion T := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, heq⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hx : x ∈ π ⁻¹' (π '' (((↑) : ℂ → Sphere) '' jordanInterior (T i))) :=
      ⟨y, hi, heq⟩
    rw [preimage_image_jordanInterior_of_component_collapse G π hsurj hr (T i)
      (hboundary i)] at hx
    exact mem_iUnion.mpr ⟨i, hx⟩
  · exact subset_preimage_image π _
theorem dust_preimage_covered_of_remainder_cover
    {I J : Type*} (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (π : Sphere → Sphere) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hboundary : ∀ i z, z ∈ frontier (jordanInterior (T i)) → (z : Sphere) ∈ G)
    (hfill : π ⁻¹' (B \ (π '' sphericalDiskUnion T)) ⊆ sphericalDiskUnion F) :
    π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion F := by
  intro x hxB
  by_cases hxT : π x ∈ π '' sphericalDiskUnion T
  · left
    have hx : x ∈ π ⁻¹' (π '' sphericalDiskUnion T) := hxT
    rwa [preimage_image_sphericalDiskUnion T G π hsurj hr hboundary] at hx
  · exact Or.inr (hfill ⟨hxB, hxT⟩)
theorem spherical_remainder_cover_of_physical_cover
    {I J : Type*} (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (B : Set Sphere) (π : Sphere → Sphere)
    (hinfty : π OnePoint.infty ∉ B \ (π '' sphericalDiskUnion T))
    (hfill : (fun z : ℂ => π (z : Sphere)) ⁻¹' (B \ (π '' sphericalDiskUnion T)) ⊆
      ⋃ j, jordanInterior (F j)) :
    π ⁻¹' (B \ (π '' sphericalDiskUnion T)) ⊆ sphericalDiskUnion F := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hinfty hx).elim
  | coe z =>
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hfill hx)
    exact (coe_mem_sphericalDiskUnion F z).mpr ⟨j, hj⟩
theorem completedRegion_subset_extension_domain {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion F) :
    completedRegion T ⊆ G ∪ sphericalDiskUnion F := by
  intro x hx
  by_cases hxG : x ∈ G
  · exact Or.inl hxG
  · rcases hcover (hbad x hxG) with hT | hF
    · exact (hx hT).elim
    · exact Or.inr hF
theorem completion_has_open_extension_domain {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (hG : IsOpen G) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion F) :
    IsOpen (G ∪ sphericalDiskUnion F) ∧
      completedRegion T ⊆ G ∪ sphericalDiskUnion F ∧
      G ∪ sphericalDiskUnion F ∈ 𝓝ˢ (completedRegion T) := by
  have ho := hG.union (isOpen_sphericalDiskUnion F)
  have hs := completedRegion_subset_extension_domain T F G B π hbad hcover
  exact ⟨ho, hs, ho.mem_nhdsSet.mpr hs⟩
theorem PhysicalTerminalDisks.completion_geometry
    {I J : Type*} {G B : Set Sphere} {π : Sphere → Sphere}
    {p : I → Sphere} {O : I → Set Sphere}
    (D : PhysicalTerminalDisks G π B p O) (F : J → ℂ ≃ₜ ℂ)
    (hG : IsOpen G) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hfill : π ⁻¹' (B \ (π '' sphericalDiskUnion D.H)) ⊆ sphericalDiskUnion F) :
    IsCompact (completionCore D.H F) ∧ completionCore D.H F ⊆ G ∧
      IsCompact (completedRegion D.H) ∧ IsOpen (G ∪ sphericalDiskUnion F) ∧
      completedRegion D.H ⊆ G ∪ sphericalDiskUnion F := by
  have hcover := dust_preimage_covered_of_remainder_cover D.H F G B π hsurj hr
    (fun i z hz => (D.frontier_good i z hz).1) hfill
  exact ⟨isCompact_completionCore D.H F,
    completionCore_subset_domain D.H F G B π hbad hcover,
    isCompact_completedRegion D.H, hG.union (isOpen_sphericalDiskUnion F),
    completedRegion_subset_extension_domain D.H F G B π hbad hcover⟩
theorem compact_chart_completion_in_extension_domain {I J : Type*}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion F)
    (c : ℂ) (R : ℝ) :
    IsCompact ((((↑) : ℂ → Sphere) ⁻¹' completedRegion T) ∩ closedBall c R) ∧
      (((↑) : ℂ → Sphere) ⁻¹' completedRegion T) ∩ closedBall c R ⊆
        ((↑) : ℂ → Sphere) ⁻¹' (G ∪ sphericalDiskUnion F) := by
  refine ⟨(isCompact_closedBall c R).of_isClosed_subset ?_ inter_subset_right, ?_⟩
  · exact (((isOpen_sphericalDiskUnion T).isClosed_compl).preimage
      OnePoint.continuous_coe).inter isClosed_closedBall
  · intro z hz
    exact completedRegion_subset_extension_domain T F G B π hbad hcover hz.1
theorem contDiffOn_finite_completion_patch
    {J : Type*} [Fintype J] (F : J → ℂ ≃ₜ ℂ)
    (hF : Pairwise (Disjoint on fun j => closure (jordanInterior (F j))))
    {G : Set Sphere} (hG : IsOpen G)
    (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f (((↑) : ℂ → Sphere) ⁻¹' G))
    (g : J → ℂ → ℝ) (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (jordanInterior (F j)))
    (hagree : ∀ j z, z ∈ frontier (jordanInterior (F j)) → g j =ᶠ[𝓝 z] f) :
    ContDiffOn ℝ ∞ (patchOpenRegions (fun j => jordanInterior (F j)) g f)
      (((↑) : ℂ → Sphere) ⁻¹' (G ∪ sphericalDiskUnion F)) := by
  apply contDiffOn_patchOpenRegions _ _ _ (fun j => jordanInterior_isOpen (F j))
    (fun i j hij => (hF hij).mono subset_closure subset_closure)
  · intro z hz hn
    rcases hz with hzG | hzF
    · exact hf.contDiffAt ((hG.preimage OnePoint.continuous_coe).mem_nhds hzG)
    · obtain ⟨j, hj⟩ := (coe_mem_sphericalDiskUnion F z).mp hzF
      exact (hn j hj).elim
  · intro j z hz
    exact (hg j).contDiffAt ((jordanInterior_isOpen (F j)).mem_nhds hz.2)
  · intro j z hz
    exact hagree j z hz.2
theorem finite_completion_patch_eq_near_core
    {I J : Type*} [Fintype J] (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (f : ℂ → ℝ) (g : J → ℂ → ℝ)
    (hagree : ∀ j z, z ∈ frontier (jordanInterior (F j)) → g j =ᶠ[𝓝 z] f) :
    patchOpenRegions (fun j => jordanInterior (F j)) g f =ᶠ[
      𝓝ˢ (((↑) : ℂ → Sphere) ⁻¹' completionCore T F)] f := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro z hz
  apply patchOpenRegions_eventuallyEq_outside _ _ _
    (fun j => jordanInterior_isOpen (F j))
  · intro j hj
    exact hz (Or.inr ((coe_mem_sphericalDiskUnion F z).mpr ⟨j, hj⟩))
  · intro j hj
    exact hagree j z hj
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.CoreGeometry ===
section
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def sphericalCore (K : Set (ℝ × ℝ)) : Set Sphere :=
  (((↑) : ℂ → Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
@[simp] theorem coe_mem_sphericalCore (K : Set (ℝ × ℝ)) (z : ℂ) :
    (z : Sphere) ∈ sphericalCore K ↔ Complex.equivRealProdCLM z ∈ K := by
  simp [sphericalCore, OnePoint.coe_injective.mem_set_image]
@[simp] theorem infty_mem_sphericalCore (K : Set (ℝ × ℝ)) :
    OnePoint.infty ∈ sphericalCore K := by
  simp [sphericalCore]
theorem isCompact_sphericalCore {K : Set (ℝ × ℝ)} (hK : IsClosed K) :
    IsCompact (sphericalCore K) := by
  apply IsClosed.isCompact
  exact (OnePoint.isOpen_image_coe.mpr
    (hK.isOpen_compl.preimage Complex.equivRealProdCLM.continuous)).isClosed_compl
theorem sphericalCore_subset_domain
    {G : Set Sphere} {K : Set (ℝ × ℝ)} (hinfty : OnePoint.infty ∈ G)
    (hKG : ∀ z : ℂ, Complex.equivRealProdCLM z ∈ K → (z : Sphere) ∈ G) :
    sphericalCore K ⊆ G := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact hinfty
  | coe z => exact hKG z ((coe_mem_sphericalCore K z).mp hx)
theorem quotient_core_disjoint_dust
    {G C : Set Sphere} (π : Sphere → Sphere) (hCG : C ⊆ G)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    Disjoint (π '' C) (π '' Gᶜ) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  rcases (hr x y).mp heq.symm with hxy | hxG
  · exact hy (hxy ▸ hCG hx)
  · exact hxG.1 (hCG hx)
theorem quotient_core_safe_open
    {G C : Set Sphere} (π : Sphere → Sphere) (hπ : Continuous π)
    (hC : IsCompact C) (hCG : C ⊆ G)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    IsOpen (π '' C)ᶜ ∧ π '' Gᶜ ⊆ (π '' C)ᶜ ∧
      Disjoint (π ⁻¹' (π '' C)ᶜ) C := by
  refine ⟨(hC.image hπ).isClosed.isOpen_compl, ?_, ?_⟩
  · exact Set.disjoint_left.mp (quotient_core_disjoint_dust π hCG hr).symm
  · exact Set.disjoint_left.mpr (fun x hx hc => hx ⟨x, hc, rfl⟩)
theorem PhysicalTerminalDisks.closure_disjoint_core
    {I : Type*} {G B C : Set Sphere} {π : Sphere → Sphere}
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O)
    (hO : ∀ i, O i ⊆ (π '' C)ᶜ) (i : I) :
    Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (D.H i))) C := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ hc
  exact hO i (D.closure_subset i hz) ⟨(z : Sphere), hc, rfl⟩
theorem PhysicalTerminalDisks.core_subset_completedRegion
    {I : Type*} {G B C : Set Sphere} {π : Sphere → Sphere}
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O)
    (hO : ∀ i, O i ⊆ (π '' C)ᶜ) : C ⊆ completedRegion D.H := by
  intro x hx hterminal
  obtain ⟨i, hi⟩ := mem_iUnion.mp hterminal
  obtain ⟨z, hz, rfl⟩ := hi
  exact Set.disjoint_left.mp (D.closure_disjoint_core hO i) ⟨z, subset_closure hz, rfl⟩ hx
theorem quotient_dust_eq_compl_image
    {G : Set Sphere} (π : Sphere → Sphere) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) :
    π '' Gᶜ = (π '' G)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    rcases (hr z x).mp heq with hzx | hzG
    · exact hx (hzx ▸ hz)
    · exact hzG.1 hz
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
theorem exists_physical_terminals_avoiding_core
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Fintype I] {G C : Set Sphere} (hG : IsOpen G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ)) (hC : IsCompact C) (hCG : C ⊆ G)
    (hinfty : OnePoint.infty ∈ C) (p : I → Sphere) (hp : Injective p)
    (hpB : ∀ i, p i ∈ π '' Gᶜ) (O : I → Set Sphere) (hO : ∀ i, O i ∈ 𝓝 (p i)) :
    ∃ D : PhysicalTerminalDisks G π (π '' Gᶜ) p O,
      ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (D.H i))) C := by
  have hs := quotient_core_safe_open π hπ hC hCG hr
  let O' : I → Set Sphere := fun i => O i ∩ (π '' C)ᶜ
  have hO' (i : I) : O' i ∈ 𝓝 (p i) :=
    inter_mem (hO i) (hs.1.mem_nhds (hs.2.1 (hpB i)))
  have hpinfty (i : I) : p i ≠ π OnePoint.infty := by
    intro heq
    exact hs.2.1 (hpB i) (heq ▸ (show π OnePoint.infty ∈ π '' C from
      ⟨OnePoint.infty, hinfty, rfl⟩))
  obtain ⟨D⟩ := exists_disjoint_physical_terminal_disks hsard hschoenflies
    G π hπ hclosed hsurj hr (hG.isClosed_compl.isCompact.image hπ).isClosed hTD
    (fun x hx => ⟨x, hx, rfl⟩) p hp hpB hpinfty O' hO'
  let E : PhysicalTerminalDisks G π (π '' Gᶜ) p O :=
    { D with closure_subset := fun i z hz => (D.closure_subset i hz).1 }
  exact ⟨E, fun i => D.closure_disjoint_core (fun _ _ hz => hz.2) i⟩
theorem exists_compact_tail_piece
    {Q K : Set (ℝ × ℝ)} (hQ : IsClosed Q) (hK : IsCompact (closure Kᶜ)) :
    ∃ R : ℝ, 0 < R ∧ IsCompact (Q ∩ closedBall 0 R) ∧
      Q \ K = (Q ∩ closedBall 0 R) \ K := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    (hQ.inter isClosed_closedBall) inter_subset_right, ?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨⟨hz.1, ?_⟩, hz.2⟩
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_zero_right] using hbound z (subset_closure hz.2)
  · exact fun hz => ⟨hz.1.1, hz.2⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteUniformization ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
public def FiniteNondegenerateComplement (U : Set Sphere) : Prop :=
  (connectedComponentIn Uᶜ '' Uᶜ).Finite ∧
    ∀ p ∈ Uᶜ, (connectedComponentIn Uᶜ p).Nontrivial
public def FiniteCircleUniformization : Prop :=
  ∀ U : Set Sphere, IsOpen U → IsConnected U → Uᶜ.Nonempty →
    FiniteNondegenerateComplement U →
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f U V
theorem connectedComponentIn_finite_disjoint_closed
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (C : I → Set X) (hC : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (hdisj : Pairwise (Disjoint on C))
    {i : I} {p : X} (hp : p ∈ C i) :
    connectedComponentIn (⋃ j, C j) p = C i := by
  classical
  let R : Set X := ⋃ j : {j : I // j ≠ i}, C j
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hC j)
  have hCR : Disjoint (C i) R := by
    apply Set.disjoint_left.mpr
    intro x hx hxR
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
    exact Set.disjoint_left.mp (hdisj j.property.symm) hx hj
  have hcover : (⋃ j, C j) ⊆ C i ∪ R := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  have hsub : connectedComponentIn (⋃ j, C j) p ⊆ C i := by
    have hs := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := ⋃ j, C j) (x := p))
      (C i) R (hC i) hR ((connectedComponentIn_subset _ _).trans hcover)
      (by rw [hCR.inter_eq, inter_empty])
    rcases hs with h | h
    · exact h
    · exact fun x hx => (Set.disjoint_left.mp hCR hp
        (h (mem_connectedComponentIn (mem_iUnion.mpr ⟨i, hp⟩)))).elim
  exact hsub.antisymm ((hconn i).subset_connectedComponentIn hp (subset_iUnion C i))
theorem finite_nondegenerate_complement_of_disjoint_closed
    {I : Type*} [Finite I] {U : Set Sphere}
    (C : I → Set Sphere) (hC : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (hdisj : Pairwise (Disjoint on C))
    (hneq : ∀ i, (C i).Nontrivial) (hcomp : Uᶜ = ⋃ i, C i) :
    FiniteNondegenerateComplement U := by
  have hcomponent {p : Sphere} (hp : p ∈ Uᶜ) :
      ∃ i, connectedComponentIn Uᶜ p = C i := by
    rw [hcomp] at hp ⊢
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ⟨i, connectedComponentIn_finite_disjoint_closed C hC hconn hdisj hi⟩
  refine ⟨(finite_range C).subset ?_, ?_⟩
  · rintro B ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hcomponent hp
    exact ⟨i, hi.symm⟩
  · intro p hp
    obtain ⟨i, hi⟩ := hcomponent hp
    simpa only [hi] using hneq i
theorem circle_model_of_finite_disjoint_complement
    (hfinite : FiniteCircleUniformization)
    {I : Type*} [Finite I] {U : Set Sphere} (hU : IsOpen U) (hconnU : IsConnected U)
    (C : I → Set Sphere) (hC : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (hdisj : Pairwise (Disjoint on C))
    (hneq : ∀ i, (C i).Nontrivial) (hcomp : Uᶜ = ⋃ i, C i) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f U V := by
  by_cases hne : Uᶜ.Nonempty
  · exact hfinite U hU hconnU hne
      (finite_nondegenerate_complement_of_disjoint_closed C hC hconn hdisj hneq hcomp)
  · have hUniv : U = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hx
      exact hne ⟨x, hx⟩
    subst U
    exact circleDomainModel_univ
theorem circle_model_after_homeomorphism
    (hfinite : FiniteCircleUniformization)
    {I : Type*} [Finite I] {U W : Set Sphere} (hU : IsOpen U) (hconnU : IsConnected U)
    (C : I → Set Sphere) (hC : ∀ i, IsClosed (C i))
    (hconn : ∀ i, IsPreconnected (C i)) (hdisj : Pairwise (Disjoint on C))
    (hneq : ∀ i, (C i).Nontrivial) (hcomp : Uᶜ = ⋃ i, C i)
    (e : Sphere ≃ₜ Sphere) (hW : W ⊆ U) (he : IsConformalOn e W) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ BijOn f U V ∧ IsConformalOn f W ∧
        IsConformalEquivalence (f ∘ e.symm) (e '' U) V := by
  have hcomp' : (e '' U)ᶜ = ⋃ i, e '' C i := by
    rw [← e.image_compl, hcomp, image_iUnion]
  have hdisj' : Pairwise (Disjoint on fun i => e '' C i) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have hzx : z = x := e.injective heq
    exact Set.disjoint_left.mp (hdisj hij) hx (hzx ▸ hz)
  obtain ⟨V, g, hV, hg⟩ := circle_model_of_finite_disjoint_complement hfinite
    (e.isOpenMap _ hU) (hconnU.image e e.continuous.continuousOn)
    (fun i => e '' C i) (fun i => e.isClosedMap _ (hC i))
    (fun i => (hconn i).image e e.continuous.continuousOn) hdisj'
    (fun i => (hneq i).image e.injective) hcomp'
  refine ⟨V, g ∘ e, hV, hg.bijOn.comp e.injective.bijOn_image,
    hg.1.comp he (fun p hp => ⟨p, hW hp, rfl⟩), ?_⟩
  have heq : (g ∘ e) ∘ e.symm = g := by funext p; simp only [Function.comp_apply, e.apply_symm_apply]
  simpa only [heq] using hg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteCompletionUniformization ===
section
open Set Function Filter
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def closedTerminalCap (H : ℂ ≃ₜ ℂ) : Set Sphere :=
  ((↑) : ℂ → Sphere) '' closure (jordanInterior H)
public def openCompletedRegion {I : Type*} (H : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  (⋃ i, closedTerminalCap (H i))ᶜ
theorem isCompact_closedTerminalCap (H : ℂ ≃ₜ ℂ) : IsCompact (closedTerminalCap H) :=
  (isCompact_closure_jordanInterior H).image OnePoint.continuous_coe
theorem isPreconnected_closedTerminalCap (H : ℂ ≃ₜ ℂ) : IsPreconnected (closedTerminalCap H) :=
  (isConnected_jordanInterior H).isPreconnected.closure.image _ OnePoint.continuous_coe.continuousOn
theorem nontrivial_closedTerminalCap (H : ℂ ≃ₜ ℂ) : (closedTerminalCap H).Nontrivial := by
  have hzero : H 0 ∈ closure (jordanInterior H) := by
    rw [closure_jordanInterior]
    exact ⟨0, by simp, rfl⟩
  have hone : H 1 ∈ closure (jordanInterior H) := by
    rw [closure_jordanInterior]
    exact ⟨1, by simp, rfl⟩
  refine ⟨(H 0 : ℂ), ⟨H 0, hzero, rfl⟩, (H 1 : ℂ), ⟨H 1, hone, rfl⟩, ?_⟩
  intro heq
  exact zero_ne_one (H.injective (OnePoint.coe_injective heq))
theorem disjoint_closedTerminalCaps {I : Type*} (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    Pairwise (Disjoint on fun i => closedTerminalCap (H i)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hyx : y = x := OnePoint.coe_injective heq
  exact Set.disjoint_left.mp (hdisj hij) hx (hyx ▸ hy)
theorem isOpen_openCompletedRegion {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) :
    IsOpen (openCompletedRegion H) :=
  (isClosed_iUnion_of_finite fun i => (isCompact_closedTerminalCap (H i)).isClosed).isOpen_compl
theorem isConnected_openCompletedRegion {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    IsConnected (openCompletedRegion H) := by
  let S : Set ℂ := (⋃ i, closure (jordanInterior (H i)))ᶜ
  have hS : IsPreconnected S := isPreconnected_exterior_finite_jordanInteriors H hdisj
  have hinf : (∞ : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' S) := by
    have hmem : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ∈ S := by
      rw [coclosedCompact_eq_cocompact]
      exact (isCompact_iUnion fun i => isCompact_closure_jordanInterior (H i)).compl_mem_cocompact
    exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
      (hmem.mono fun z hz => ⟨z, hz, rfl⟩)
  have hsub : ((↑) : ℂ → Sphere) '' S ⊆ openCompletedRegion H := by
    rintro _ ⟨z, hz, rfl⟩ hb
    obtain ⟨i, x, hx, heq⟩ := mem_iUnion.mp hb
    have hxz : x = z := OnePoint.coe_injective heq
    exact hz (mem_iUnion.mpr ⟨i, hxz ▸ hx⟩)
  have hupper : openCompletedRegion H ⊆ closure (((↑) : ℂ → Sphere) '' S) := by
    intro p hp
    cases p using OnePoint.rec with
    | infty => exact hinf
    | coe z =>
      apply subset_closure
      refine ⟨z, ?_, rfl⟩
      intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hp (mem_iUnion.mpr ⟨i, z, hi, rfl⟩)
  refine ⟨⟨∞, ?_⟩, (hS.image _ OnePoint.continuous_coe.continuousOn).subset_closure hsub hupper⟩
  intro hb
  obtain ⟨i, z, _, heq⟩ := mem_iUnion.mp hb
  exact OnePoint.coe_ne_infty z heq
theorem uniformize_finite_completion_after_homeomorphism
    (hfinite : FiniteCircleUniformization)
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {W : Set Sphere} (e : Sphere ≃ₜ Sphere)
    (hW : W ⊆ openCompletedRegion H) (he : IsConformalOn e W) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ BijOn f (openCompletedRegion H) V ∧ IsConformalOn f W ∧
        IsConformalEquivalence (f ∘ e.symm) (e '' openCompletedRegion H) V := by
  apply circle_model_after_homeomorphism hfinite
    (isOpen_openCompletedRegion H) (isConnected_openCompletedRegion H hdisj)
    (fun i => closedTerminalCap (H i))
    (fun i => (isCompact_closedTerminalCap (H i)).isClosed)
    (fun i => isPreconnected_closedTerminalCap (H i)) (disjoint_closedTerminalCaps H hdisj)
    (fun i => nontrivial_closedTerminalCap (H i)) (compl_compl _) e hW he
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MetricUniformization ===
section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def CompactMetricSphereUniformization : Prop :=
  ∀ (g : (ℝ × ℝ) → PlanarMetric), ContDiff ℝ ∞ g → (∀ z, (g z).PosDef) →
    (∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) →
    ∃ e : Sphere ≃ₜ Sphere, ∀ p, IsMetricConformalAt g e p
namespace FiniteTransfer
theorem uniformize_finite_metric_completion
    (hcompact : CompactMetricSphereUniformization) (hfinite : FiniteCircleUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    ∃ (e : Sphere ≃ₜ Sphere) (V : Set Sphere) (f : Sphere → Sphere),
      (∀ p, IsMetricConformalAt g e p) ∧ IsCircleDomain V ∧
      BijOn f (openCompletedRegion T) V ∧ IsConformalOn f (sphericalCore K) ∧
      IsConformalEquivalence (f ∘ e.symm) (e '' openCompletedRegion T) V ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) := by
  obtain ⟨e, he⟩ := hcompact g hg hPD hfar
  have hecore : IsConformalOn e (sphericalCore K) := by
    apply metric_conformal_on_spherical_background (fun p _ => he p)
    intro z hz
    have hzK : Complex.equivRealProdCLM z ∈ K := (coe_mem_sphericalCore K z).mp hz
    exact hcore.self_of_nhdsSet _ hzK
  obtain ⟨V, f, hV, hbij, hfcore, hfconf⟩ :=
    uniformize_finite_completion_after_homeomorphism hfinite T hdisj e hKQ hecore
  refine ⟨e, V, f, he, hV, hbij, hfcore, hfconf, ?_⟩
  intro p hp
  have hcomp := (he p).comp_conformal (hfconf.1 (e p) ⟨p, hp, rfl⟩)
  have heq : (f ∘ e.symm) ∘ e = f := by
    funext x
    simp only [Function.comp_apply, e.symm_apply_apply]
  simpa only [heq] using hcomp
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedMetricUniformization ===
section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem finite_image_of_fixes_infty
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hU : OnePoint.infty ∈ U) (hf : f OnePoint.infty = OnePoint.infty)
    {z : ℂ} (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ OnePoint.infty := by
  intro h
  exact OnePoint.coe_ne_infty z (hinj hz hU (h.trans hf.symm))
theorem normalize_metric_circle_model
    {U V K : Set Sphere} {f : Sphere → Sphere} {g : (ℝ × ℝ) → PlanarMetric}
    (hU : OnePoint.infty ∈ U) (hV : IsCircleDomain V) (hbij : BijOn f U V)
    (hcore : IsConformalOn f K) (hmetric : ∀ p ∈ U, IsMetricConformalAt g f p) :
    ∃ (W : Set Sphere) (ψ : Sphere → Sphere),
      IsCircleDomain W ∧ BijOn ψ U W ∧ IsConformalOn ψ K ∧
      (∀ p ∈ U, IsMetricConformalAt g ψ p) ∧ ψ OnePoint.infty = OnePoint.infty ∧
      (∀ z : ℂ, (z : Sphere) ∈ U → ψ (z : Sphere) ≠ OnePoint.infty) := by
  let e := pointToInfinity (f OnePoint.infty)
  let ψ : Sphere → Sphere := e ∘ f
  have hψbij : BijOn ψ U (e '' V) := e.injective.bijOn_image.comp hbij
  have hψinf : ψ OnePoint.infty = OnePoint.infty := pointToInfinity_apply_self _
  refine ⟨e '' V, ψ, pointToInfinity_preserves_circleDomain _ hV, hψbij, ?_, ?_, hψinf, ?_⟩
  · exact (show IsConformalOn e univ from fun p _ =>
      isConformalAt_pointToInfinity _ p).comp hcore (mapsTo_univ _ _)
  · intro p hp
    exact (hmetric p hp).comp_conformal (isConformalAt_pointToInfinity _ _)
  · intro z hz
    exact finite_image_of_fixes_infty hψbij.injOn hU hψinf hz
namespace FiniteTransfer
theorem uniformize_finite_metric_completion_fixing_infty
    (hcompact : CompactMetricSphereUniformization) (hfinite : FiniteCircleUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ BijOn f (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) ∧
      f OnePoint.infty = OnePoint.infty ∧
      (∀ z : ℂ, (z : Sphere) ∈ openCompletedRegion T → f (z : Sphere) ≠ OnePoint.infty) := by
  obtain ⟨_, V, f, _, hV, hbij, hfcore, _, hfmetric⟩ :=
    uniformize_finite_metric_completion hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
  exact normalize_metric_circle_model (hKQ (infty_mem_sphericalCore K)) hV hbij hfcore hfmetric
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PrincipalNormalization ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def IsPrincipalNormalized (f : Sphere → Sphere) : Prop :=
  f OnePoint.infty = OnePoint.infty ∧
    (fun z : ℂ => finiteCoord (f (z : Sphere)) - z) =O[cobounded ℂ] (fun z => z⁻¹)
theorem affine_normalization_bigO
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ a b : ℂ, a ≠ 0 ∧
      (fun z : ℂ => a * finiteCoord (f (z : Sphere)) + b - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  obtain ⟨a, b, R, ha, hR, hexp⟩ := affine_normalization_expansion hU hf hinf hfix
  have hb : (fun z : ℂ => R z⁻¹) =O[cobounded ℂ] (fun _ => (1 : ℂ)) := by
    simpa only [Function.comp_def] using
      (hR.continuousAt.isBigO (F := ℂ)).comp_tendsto (tendsto_inv₀_cobounded (α := ℂ))
  have hp := (isBigO_refl (fun z : ℂ => z⁻¹) (cobounded ℂ)).mul hb
  refine ⟨a, b, ha, hp.congr' ?_ ?_⟩
  · have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_singleton.compl_mem_cocompact : {0}ᶜ ∈ cocompact ℂ)
    filter_upwards [hn] with z hz
    change z⁻¹ * R z⁻¹ = a * finiteCoord (f (z : Sphere)) + b - z
    rw [hexp z hz]
    ring
  · exact Eventually.of_forall (fun z => mul_one z⁻¹)
theorem principal_normalize_at_infty
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hf : IsConformalOn f U)
    (hinj : InjOn f U) (hinf : OnePoint.infty ∈ U)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (a b : ℂ) (ha : a ≠ 0), IsPrincipalNormalized (affineSphere a b ha ∘ f) := by
  obtain ⟨a, b, ha, hbig⟩ := affine_normalization_bigO hU hf hinf hfix
  refine ⟨a, b, ha, ?_, ?_⟩
  · simp only [Function.comp_apply, hfix, affineSphere_infty]
  · have hm : ∀ᶠ z : ℂ in cobounded ℂ, (z : Sphere) ∈ U := by
      have hm := OnePoint.tendsto_coe_infty (hU.mem_nhds hinf)
      change {z : ℂ | (z : Sphere) ∈ U} ∈ cobounded ℂ
      rw [Metric.cobounded_eq_cocompact]
      rw [coclosedCompact_eq_cocompact] at hm
      exact hm
    apply hbig.congr' _ EventuallyEq.rfl
    filter_upwards [hm] with z hz
    have hfin := finite_image_of_fixes_infty hinj hinf hfix hz
    have hp : f (z : Sphere) = ((finiteCoord (f (z : Sphere)) : ℂ) : Sphere) :=
      (CannonMobius.coe_coordinate hfin).symm
    have he := congrArg (fun p : Sphere => finiteCoord (affineSphere a b ha p)) hp
    simpa only [Function.comp_apply, affineSphere_coe, finiteCoord_coe] using
      congrArg (fun w : ℂ => w - z) he.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ExteriorCoefficientBounds ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def ExteriorCoefficientAreaTheorem : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 1 < ‖z‖} → InjOn F {z | 1 < ‖z‖} →
    (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) →
    ∃ c : ℕ → ℂ, Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖c n‖ ^ 2) ≤ 1 ∧
      ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) (F z - z)
theorem norm_coefficient_le_one {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖c n‖ ^ 2))
    (hbound : (∑' n : ℕ, ((n : ℝ) + 1) * ‖c n‖ ^ 2) ≤ 1) (n : ℕ) : ‖c n‖ ≤ 1 := by
  have hterm : ((n : ℝ) + 1) * ‖c n‖ ^ 2 ≤ 1 :=
    (hc.le_tsum n (fun i _ => mul_nonneg (by positivity) (sq_nonneg _))).trans hbound
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcross : 0 ≤ (n : ℝ) * ‖c n‖ ^ 2 := mul_nonneg hn (sq_nonneg _)
  nlinarith [norm_nonneg (c n)]
theorem norm_exterior_series_le_one {c : ℕ → ℂ} {z w : ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) (hz : 2 ≤ ‖z‖)
    (hw : HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) w) : ‖w‖ ≤ 1 := by
  let r : ℝ := ‖z‖⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (norm_nonneg z)
  have hrhalf : r ≤ 1 / 2 := by
    dsimp only [r]
    simpa only [one_div] using
      (inv_le_inv₀ (by linarith : 0 < ‖z‖) (by norm_num : (0 : ℝ) < 2)).mpr hz
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle := hw.norm_le_of_bounded hg (fun n => show ‖c n * (z⁻¹) ^ (n + 1)‖ ≤ r ^ (n + 1) from by
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
  refine hle.trans ?_
  apply (div_le_one (by linarith : 0 < 1 - r)).mpr
  linarith
theorem ExteriorCoefficientAreaTheorem.exterior_bound
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj : InjOn F {z | 1 < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖F z - z‖ ≤ 1 := by
  obtain ⟨c, hc, hbound, hseries⟩ := harea F hF hinj hnorm
  intro z hz
  exact norm_exterior_series_le_one (norm_coefficient_le_one hc hbound) hz
    (hseries z (by linarith))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScaledExteriorBounds ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem principal_remainder_rescale {F : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    (fun z => F (a * z) / a - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  have hs := hF.comp_tendsto (tendsto_mul_left_cobounded ha)
  have hi : (fun z : ℂ => (a * z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    simpa only [smul_eq_mul, mul_inv_rev, mul_comm] using
      (IsBigO.const_smul_self (f' := fun z : ℂ => z⁻¹) (l := cobounded ℂ) a⁻¹)
  have hm := (hs.trans hi).const_smul_left a⁻¹
  apply hm.congr_left
  intro z
  change a⁻¹ * (F (a * z) - a * z) = F (a * z) / a - z
  field_simp
theorem ExteriorCoefficientAreaTheorem.scaled_exterior_bound
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj : InjOn F {z | R < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ R := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  let H : ℂ → ℂ := fun z => F ((R : ℂ) * z) / (R : ℂ)
  have harg {z : ℂ} (hz : 1 < ‖z‖) : R < ‖(R : ℂ) * z‖ := by
    rw [norm_mul, hnormR]
    nlinarith
  have hH : DifferentiableOn ℂ H {z | 1 < ‖z‖} := by
    intro z hz
    have hfd := (hF _ (harg hz)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (harg hz))
    exact ((hfd.comp z ((differentiableAt_id.const_mul (R : ℂ)))).div_const _).differentiableWithinAt
  have hHi : InjOn H {z | 1 < ‖z‖} := by
    intro z hz w hw heq
    have heq' : F ((R : ℂ) * z) = F ((R : ℂ) * w) := (div_left_inj' hRc).mp heq
    exact mul_left_cancel₀ hRc (hinj (harg hz) (harg hw) heq')
  have hnH := principal_remainder_rescale hRc hnorm
  intro z hz
  have hnormquot : ‖z / (R : ℂ)‖ = ‖z‖ / R := by rw [norm_div, hnormR]
  have hquot : 2 ≤ ‖z / (R : ℂ)‖ := by
    rw [hnormquot]
    exact (le_div_iff₀ hR).mpr (by linarith)
  have hb := harea.exterior_bound hH hHi hnH (z / (R : ℂ)) hquot
  have heq : H (z / (R : ℂ)) - z / (R : ℂ) = (F z - z) / (R : ℂ) := by
    dsimp only [H]
    rw [mul_div_cancel₀ z hRc]
    ring
  rw [heq, norm_div, hnormR] at hb
  exact (div_le_one hR).mp hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCoordinates ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def maskedGradient (M : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  M.indicator (planarGradient f) z
theorem exists_smooth_masked_coordinate
    {Ω Q K M : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hM : IsClosed M) (hboundary : frontier M ⊆ interior K)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (Ω ∩ interior M)) :
    ∃ F : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ z ∈ Q \ K, planarGradient F z = maskedGradient M f z := by
  let A := (Q ∩ (interior K)ᶜ) ∩ M
  have hA : IsClosed A := (hQ.isClosed.inter isOpen_interior.isClosed_compl).inter hM
  have hAU : A ⊆ Ω ∩ interior M := by
    intro z hz
    refine ⟨hQΩ hz.1.1, (mem_interior_iff_notMem_frontier hz.2).mpr ?_⟩
    exact fun hb => hz.1.2 (hboundary hb)
  obtain ⟨F, hF, heq, hzero⟩ :=
    exists_smooth_collar_extension (hΩ.inter isOpen_interior) hA hAU hf 0
  refine ⟨F, hF, ?_⟩
  intro z hz
  by_cases hzM : z ∈ M
  · have hzA : z ∈ A := ⟨⟨hz.1, fun hi => hz.2 (interior_subset hi)⟩, hzM⟩
    have hder := (heq.filter_mono (nhds_le_nhdsSet hzA)).fderiv_eq (𝕜 := ℝ)
    simp only [maskedGradient, indicator_of_mem hzM, planarGradient, hder]
  · have hlocal : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hM.isOpen_compl.mem_nhds hzM] with w hw
      exact hzero w (fun h => hw (interior_subset h.2))
    have hder := hlocal.fderiv_eq (𝕜 := ℝ)
    simp only [maskedGradient, indicator_of_notMem hzM, planarGradient, hder,
      fderiv_const_apply, zero_apply]
    rfl
theorem exists_smooth_masked_family
    {n : ℕ} {Ω Q K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω ∩ interior (M i))) :
    ∃ F : Fin n → (ℝ × ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (F i)) ∧
      ∀ i z, z ∈ Q \ K → planarGradient (F i) z = maskedGradient (M i) (f i) z := by
  choose F hF hgrad using fun i =>
    exists_smooth_masked_coordinate hΩ hQ hQΩ (hM i) (hboundary i) (hf i)
  exact ⟨F, hF, hgrad⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedMetric ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def maskedWedges {n : ℕ} (M : Fin n → Set (ℝ × ℝ))
    (f : Fin n → (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ p : UpperPairs n, |planarWedge
    (maskedGradient (M (upperPair p).1) (f (upperPair p).1) z)
    (maskedGradient (M (upperPair p).2) (f (upperPair p).2) z)|
theorem gradientEnergy_eq_indicator_of_maskedGradient
    {M : Set (ℝ × ℝ)} {F f : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hgrad : planarGradient F z = maskedGradient M f z)
    (g : (ℝ × ℝ) → PlanarMetric) :
    gradientEnergy F g z = M.indicator (gradientEnergy f g) z := by
  by_cases hz : z ∈ M
  · simpa only [maskedGradient, indicator_of_mem hz, gradientEnergy] using
      congrArg (fun v : ℝ × ℝ => covectorEnergy ![v.1, v.2] (g z)) hgrad
  · simp only [maskedGradient, indicator_of_notMem hz] at hgrad
    simp [gradientEnergy, hgrad, indicator_of_notMem hz, covectorEnergy]
theorem exists_spherical_metric_for_masked_coordinates
    {n : ℕ} {Ω Q K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω ∩ interior (M i)))
    {ε : ℝ} (hbudget : (∫ z in Q \ K, 2 * maskedWedges M f z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, gradientEnergy (f i) g z) < ε := by
  obtain ⟨F, hF, hgrad⟩ := exists_smooth_masked_family hΩ hQ hQΩ M hM hboundary f hf
  have hFn : ∀ i, ContDiffOn ℝ ∞ (natCoordinateFamily F i) Ω :=
    contDiffOn_natCoordinateFamily (fun i => (hF i).contDiffOn)
  have hW {z : ℝ × ℝ} (hz : z ∈ Q \ K) :
      coordinateWedges (natCoordinateFamily F) n z = maskedWedges M f z := by
    rw [coordinateWedges_eq_sum_upperPairs]
    apply sum_congr rfl
    intro p _
    rw [hgrad _ z hz, hgrad _ z hz]
  have hbudget' : (∫ z in Q \ K, 2 * coordinateWedges (natCoordinateFamily F) n z) < ε := by
    have heq := setIntegral_congr_fun (μ := volume) (hQ.isClosed.measurableSet.diff hK.measurableSet)
      (fun z hz => congrArg (fun a : ℝ => 2 * a) (hW hz))
    exact heq.trans_lt hbudget
  obtain ⟨R, g, hR, hg, hPD, hcore, hfar, henergy⟩ :=
    exists_supported_spherical_metric_for_coordinates _ n hΩ hQ hQΩ hFn hK hbudget'
  refine ⟨R, g, hR, hg, hPD, hcore, hfar, ?_⟩
  have heq : (∫ z in Q \ K, matrixEnergy (coordinateGram (natCoordinateFamily F) n z) (g z)) =
      ∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, gradientEnergy (f i) g z := by
    rw [integral_coordinateGram_eq_sum hΩ hQ hQΩ _ hFn n hg.continuous hPD, Finset.sum_range]
    apply sum_congr rfl
    intro i _
    simp only [natCoordinateFamily, dif_pos i.isLt]
    calc
      (∫ z in Q \ K, gradientEnergy (F i) g z) =
          ∫ z in Q \ K, (M i).indicator (gradientEnergy (f i) g) z :=
        setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
          (fun z hz => gradientEnergy_eq_indicator_of_maskedGradient (hgrad i z hz) g)
      _ = _ := setIntegral_indicator (hM i).measurableSet
  exact heq.symm.trans_lt henergy
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleLifts ===
section
open Set Filter Function Metric
open scoped Topology ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public def SmoothCircleOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → UnitAddCircle) (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ a : ℝ, f x ≠ (a : UnitAddCircle) →
    ContDiffAt ℝ ∞ (fun y => (AddCircle.equivIco (1 : ℝ) a (f y) : ℝ)) x
theorem smoothCircleOn_coe
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    SmoothCircleOn (fun x => (u x : UnitAddCircle)) U := by
  intro x hx a ha
  have hux := hu.contDiffAt (hU.mem_nhds hx)
  have hmod : ¬ u x ≡ a [PMOD (1 : ℝ)] := AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha
  have hconst := (eventuallyEq_toIcoDiv_nhds (by norm_num : (0 : ℝ) < 1) a hmod).comp_tendsto
    hux.continuousAt
  have heq : (fun y => (AddCircle.equivIco (1 : ℝ) a (u y : UnitAddCircle) : ℝ))
      =ᶠ[𝓝 x] (fun y => u y - (toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) : ℝ)) := by
    filter_upwards [hconst] with y hy
    change toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u y) =
      toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) at hy
    change toIcoMod (by norm_num : (0 : ℝ) < 1) a (u y) = _
    simp only [toIcoMod, hy, zsmul_eq_mul, mul_one]
  exact (hux.sub contDiffAt_const).congr_of_eventuallyEq heq
theorem exists_continuous_circle_lift
    {X : Type*} [TopologicalSpace X] {U : Set X}
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f : X → UnitAddCircle) (hf : ContinuousOn f U)
    {x₀ : X} (hx₀ : x₀ ∈ U) (r₀ : ℝ) (hr₀ : (r₀ : UnitAddCircle) = f x₀) :
    ∃ u : X → ℝ, ContinuousOn u U ∧ u x₀ = r₀ ∧
      ∀ x ∈ U, (u x : UnitAddCircle) = f x := by
  classical
  let f' : C(U, UnitAddCircle) := ⟨fun x => f x, hf.domRestrict⟩
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      f' ⟨x₀, hx₀⟩ r₀ hr₀
  let u : X → ℝ := fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    funext x
    change u x = g x
    simp only [u, dif_pos x.property]
  · simpa only [u, dif_pos hx₀] using hg₀
  · intro x hx
    have h := congrFun hg (⟨x, hx⟩ : U)
    change (g ⟨x, hx⟩ : UnitAddCircle) = f x at h
    simpa only [u, dif_pos hx] using h
theorem contDiffOn_circle_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → UnitAddCircle} {u : E → ℝ}
    (hu : ContinuousOn u U) (hlift : ∀ x ∈ U, (u x : UnitAddCircle) = f x)
    (hf : SmoothCircleOn f U) : ContDiffOn ℝ ∞ u U := by
  intro x hx
  let a := u x - 1 / 2
  have hux : u x ∈ Ioo a (a + 1) := by dsimp [a]; constructor <;> linarith
  have hcut : f x ≠ (a : UnitAddCircle) := by
    rw [← hlift x hx]
    intro heq
    have ha : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
    have heq' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hux) ha).mp heq
    dsimp [a] at heq'
    linarith
  have hsmooth := hf x hx a hcut
  have hloc : u =ᶠ[𝓝 x] (fun y => (AddCircle.equivIco (1 : ℝ) a (f y) : ℝ)) := by
    have hnear : ∀ᶠ y in 𝓝 x, u y ∈ Ioo a (a + 1) :=
      (hu.continuousAt (hU.mem_nhds hx)).eventually (isOpen_Ioo.mem_nhds hux)
    filter_upwards [hnear, hU.mem_nhds hx] with y hy hyU
    rw [← hlift y hyU, AddCircle.equivIco_coe_eq (Ioo_subset_Ico_self hy)]
  exact (hsmooth.congr_of_eventuallyEq hloc).contDiffWithinAt
theorem exists_smooth_circle_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : IsOpen U) (f : E → UnitAddCircle) (hf : ContinuousOn f U)
    (hfs : SmoothCircleOn f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (r₀ : ℝ) (hr₀ : (r₀ : UnitAddCircle) = f x₀) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u U ∧ u x₀ = r₀ ∧
      ∀ x ∈ U, (u x : UnitAddCircle) = f x := by
  obtain ⟨u, hu, hu₀, hlift⟩ := exists_continuous_circle_lift f hf hx₀ r₀ hr₀
  exact ⟨u, contDiffOn_circle_lift hU hu hlift hfs, hu₀, hlift⟩
theorem isSimplyConnected_homeomorph_ball (H : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (H '' ball (0 : ℂ) r) := by
  let : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace (nonempty_ball.mpr hr)
  exact H.isSimplyConnected_image.mpr
    (show SimplyConnectedSpace (ball (0 : ℂ) r) from inferInstance)
theorem exists_smooth_circle_lift_near_jordan_disk
    (H : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : IsClosed S)
    (havoid : Disjoint (closure (jordanInterior H)) S)
    (f : ℂ → UnitAddCircle) (hf : ContinuousOn f Sᶜ) (hfs : SmoothCircleOn f Sᶜ) :
    ∃ (V : Set ℂ) (u : ℂ → ℝ), IsOpen V ∧ closure (jordanInterior H) ⊆ V ∧
      V ⊆ Sᶜ ∧ ContDiffOn ℝ ∞ u V ∧ ∀ x ∈ V, (u x : UnitAddCircle) = f x := by
  classical
  have hsub : closure (jordanInterior H) ⊆ Sᶜ :=
    fun x hx => Set.disjoint_left.mp havoid hx
  have hp : Pairwise (Disjoint on fun _ : Unit => closure (jordanInterior H)) := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨r, hr, hrsub, _⟩ := exists_disjoint_jordan_enlargements (fun _ : Unit => H)
    hp (fun _ => Sᶜ) (fun _ => hS.isOpen_compl) (fun _ => hsub)
  let V := H '' ball (0 : ℂ) (r ())
  have hVo : IsOpen V := H.isOpenMap _ isOpen_ball
  have hDV : closure (jordanInterior H) ⊆ V := by
    rw [closure_jordanInterior]
    exact image_mono (closedBall_subset_ball (hr ()))
  have hVS : V ⊆ Sᶜ :=
    (image_mono ball_subset_closedBall).trans (hrsub ())
  let : SimplyConnectedSpace V := isSimplyConnected_homeomorph_ball H (by linarith [hr ()])
  let : LocallyPathConnectedSpace V := hVo.locallyPathConnectedSpace
  have hx : H 0 ∈ V := ⟨0, mem_ball_self (by linarith [hr ()]), rfl⟩
  obtain ⟨r₀, _, hr₀⟩ := AddCircle.eq_coe_Ico (f (H 0))
  obtain ⟨u, hu, _, hlift⟩ := exists_smooth_circle_lift hVo f (hf.mono hVS)
    (fun x hx a ha => hfs x (hVS hx) a ha) hx r₀ hr₀
  exact ⟨V, u, hVo, hDV, hVS, hu, hlift⟩
theorem exists_simultaneous_smooth_circle_lifts
    {I L : Type*} [Fintype L]
    (H : I → ℂ ≃ₜ ℂ) (S : L → Set ℂ) (hS : ∀ l, IsClosed (S l))
    (havoid : ∀ i l, Disjoint (closure (jordanInterior (H i))) (S l))
    (f : L → ℂ → UnitAddCircle)
    (hf : ∀ l, ContinuousOn (f l) (S l)ᶜ) (hfs : ∀ l, SmoothCircleOn (f l) (S l)ᶜ) :
    ∃ (O : I → Set ℂ) (u : I → L → ℂ → ℝ),
      (∀ i, IsOpen (O i) ∧ closure (jordanInterior (H i)) ⊆ O i) ∧
      ∀ i l, O i ⊆ (S l)ᶜ ∧ ContDiffOn ℝ ∞ (u i l) (O i) ∧
        ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x := by
  classical
  choose V u hVo hDV hVS hu hlift using fun i l =>
    exists_smooth_circle_lift_near_jordan_disk (H i) (hS l) (havoid i l) (f l) (hf l) (hfs l)
  let O : I → Set ℂ := fun i => ⋂ l, V i l
  refine ⟨O, u, ?_, ?_⟩
  · intro i
    exact ⟨isOpen_iInter_of_finite (hVo i), subset_iInter (hDV i)⟩
  · intro i l
    have hOV : O i ⊆ V i l := iInter_subset (V i) l
    exact ⟨hOV.trans (hVS i l), (hu i l).mono hOV, fun x hx => hlift i l x (hOV hx)⟩
theorem exists_smooth_circle_lift_of_projected_avoidance
    {X : Type*} [TopologicalSpace X] (q : ℂ → X) (hq : Continuous q)
    (H : ℂ ≃ₜ ℂ) {S : Set X} (hS : IsClosed S)
    (havoid : Disjoint (q '' closure (jordanInterior H)) S)
    (f : ℂ → UnitAddCircle) (hf : ContinuousOn f (q ⁻¹' S)ᶜ)
    (hfs : SmoothCircleOn f (q ⁻¹' S)ᶜ) :
    ∃ (V : Set ℂ) (u : ℂ → ℝ), IsOpen V ∧ closure (jordanInterior H) ⊆ V ∧
      V ⊆ q ⁻¹' Sᶜ ∧ ContDiffOn ℝ ∞ u V ∧ ∀ x ∈ V, (u x : UnitAddCircle) = f x := by
  apply exists_smooth_circle_lift_near_jordan_disk H (hS.preimage hq) _ f hf hfs
  exact Set.disjoint_left.mpr fun x hx hxS =>
    Set.disjoint_left.mp havoid ⟨x, hx, rfl⟩ hxS
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LiftDifferentials ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem eventually_lifts_differ_by_integer
    {X : Type*} [TopologicalSpace X] {u v : X → ℝ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (v y : UnitAddCircle)) :
    ∃ m : ℤ, ∀ᶠ y in 𝓝 x, u y = v y + (m : ℝ) := by
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 (u x) (v x)).mp hproj.self_of_nhds
  have hnear : ∀ᶠ y in 𝓝 x, u y - v y ∈ ball (u x - v x) 1 :=
    (hu.sub hv).eventually (ball_mem_nhds _ zero_lt_one)
  refine ⟨m, ?_⟩
  filter_upwards [hproj, hnear] with y hy hdist
  obtain ⟨n, hn⟩ := (addCircle_eq_iff_exists_int 1 (u y) (v y)).mp hy
  have hmx : u x - v x = (m : ℝ) := by linarith [hm]
  have hny : u y - v y = (n : ℝ) := by linarith [hn]
  have habs : |(n : ℝ) - (m : ℝ)| < 1 := by
    simpa only [mem_ball, Real.dist_eq, hmx, hny] using hdist
  have hlo : (-1 : ℤ) < n - m := by exact_mod_cast (abs_lt.mp habs).1
  have hhi : n - m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
  have hnm : n = m := by omega
  subst n
  simpa only [mul_one] using hn
theorem fderiv_lifts_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (v y : UnitAddCircle)) :
    fderiv ℝ u x = fderiv ℝ v x := by
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer hu hv hproj
  have heq : u =ᶠ[𝓝 x] fun y => v y + (m : ℝ) := hm
  rw [heq.fderiv_eq (𝕜 := ℝ), fderiv_add_const]
theorem planarGradient_lifts_eq
    {u v : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ} (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 z] fun y => (v y : UnitAddCircle)) :
    planarGradient u z = planarGradient v z := by
  simp only [planarGradient, fderiv_lifts_eq hu hv hproj]
theorem map_add_int_of_add_one {P : ℝ → ℝ} (hP : ∀ x, P (x + 1) = P x + 1)
    (x : ℝ) (m : ℤ) : P (x + (m : ℝ)) = P x + (m : ℝ) := by
  have hp : Periodic (fun x => P x - x) 1 := by
    intro y
    change P (y + 1) - (y + 1) = P y - y
    rw [hP]
    ring
  have hm := hp.int_mul m x
  simp only [mul_one] at hm
  linarith
theorem cutoffStaircase_add_int {X : Type*} (v χ : X → ℝ) {P : ℝ → ℝ}
    (hP : ∀ x, P (x + 1) = P x + 1) (m : ℤ) (x : X) :
    cutoffStaircase (fun y => v y + (m : ℝ)) χ P x = cutoffStaircase v χ P x + (m : ℝ) := by
  simp only [cutoffStaircase, map_add_int_of_add_one hP]
  ring
theorem eventually_cutoff_lifts_differ_by_integer
    {X : Type*} [TopologicalSpace X] {u v : X → ℝ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (v y : UnitAddCircle))
    (χ : X → ℝ) {P : ℝ → ℝ} (hP : ∀ r, P (r + 1) = P r + 1) :
    ∃ m : ℤ, cutoffStaircase u χ P =ᶠ[𝓝 x] fun y => cutoffStaircase v χ P y + (m : ℝ) := by
  obtain ⟨m, hm⟩ := eventually_lifts_differ_by_integer hu hv hproj
  refine ⟨m, hm.mono fun y hy => ?_⟩
  simp only [cutoffStaircase, hy, map_add_int_of_add_one hP]
  ring
theorem fderiv_cutoff_lifts_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] fun y => (v y : UnitAddCircle))
    (χ : E → ℝ) {P : ℝ → ℝ} (hP : ∀ r, P (r + 1) = P r + 1) :
    fderiv ℝ (cutoffStaircase u χ P) x = fderiv ℝ (cutoffStaircase v χ P) x := by
  obtain ⟨m, hm⟩ := eventually_cutoff_lifts_differ_by_integer hu hv hproj χ hP
  rw [hm.fderiv_eq (𝕜 := ℝ), fderiv_add_const]
theorem planarGradient_reciprocal_cutoff_lifts_eq
    {u v : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ} (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 z] fun y => (v y : UnitAddCircle))
    (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (δ θ : ℝ) :
    planarGradient (cutoffStaircase u χ (shiftedStaircase (reciprocalGridStep N) δ θ)) z =
      planarGradient (cutoffStaircase v χ (shiftedStaircase (reciprocalGridStep N) δ θ)) z := by
  have hP (x : ℝ) : shiftedStaircase (reciprocalGridStep N) δ θ (x + 1) =
      shiftedStaircase (reciprocalGridStep N) δ θ x + 1 := by
    simpa only [reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ θ x
  simp only [planarGradient, fderiv_cutoff_lifts_eq hu hv hproj χ hP]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleDifferential ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def circleRepresentative (t : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 t
public def circleBranch {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) : ℝ :=
  AddCircle.equivIco 1 a (f x)
@[simp] theorem coe_circleRepresentative (t : UnitAddCircle) :
    (circleRepresentative t : UnitAddCircle) = t := AddCircle.coe_equivIco
@[simp] theorem coe_circleBranch {X : Type*} (f : X → UnitAddCircle) (a : ℝ) (x : X) :
    (circleBranch f a x : UnitAddCircle) = f x := AddCircle.coe_equivIco
public def circleCut {X : Type*} (f : X → UnitAddCircle) (x : X) : ℝ :=
  circleRepresentative (f x) - 1 / 2
theorem circleCut_ne {X : Type*} (f : X → UnitAddCircle) (x : X) :
    f x ≠ (circleCut f x : UnitAddCircle) := by
  intro heq
  let r := circleRepresentative (f x)
  let a := circleCut f x
  have hr : r ∈ Ico a (a + 1) := by dsimp [r, a, circleCut]; constructor <;> linarith
  have ha : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  have h : (r : UnitAddCircle) = (a : UnitAddCircle) :=
    (coe_circleRepresentative (f x)).trans heq
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico hr ha).mp h
  dsimp [r, a, circleCut] at h'
  linarith
theorem smoothCircleAt_of_local_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x)
    (heq : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    ∀ a : ℝ, f x ≠ (a : UnitAddCircle) → ContDiffAt ℝ ∞ (circleBranch f a) x := by
  intro a ha
  have ha' : (u x : UnitAddCircle) ≠ (a : UnitAddCircle) := by
    have hx : (u x : UnitAddCircle) = f x := heq.self_of_nhds
    exact fun h => ha (hx.symm.trans h)
  have hmod : ¬ u x ≡ a [PMOD (1 : ℝ)] :=
    AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha'
  have hconst := (eventuallyEq_toIcoDiv_nhds (by norm_num : (0 : ℝ) < 1) a hmod).comp_tendsto
    hu.continuousAt
  have hloc : circleBranch f a =ᶠ[𝓝 x]
      (fun y => u y - (toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) : ℝ)) := by
    filter_upwards [heq, hconst] with y hy hc
    change toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u y) =
      toIcoDiv (by norm_num : (0 : ℝ) < 1) a (u x) at hc
    dsimp only [circleBranch]
    rw [← hy]
    change toIcoMod (by norm_num : (0 : ℝ) < 1) a (u y) = _
    simp only [toIcoMod, hc, zsmul_eq_mul, mul_one]
  exact (hu.sub contDiffAt_const).congr_of_eventuallyEq hloc
theorem smoothCircleOn_iff_local_lifts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} :
    SmoothCircleOn f U ↔ ∀ x ∈ U, ∃ u : E → ℝ,
      ContDiffAt ℝ ∞ u x ∧ (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f := by
  constructor
  · intro hf x hx
    exact ⟨circleBranch f (circleCut f x), hf x hx _ (circleCut_ne f x),
      Filter.Eventually.of_forall (coe_circleBranch f _)⟩
  · intro hf x hx
    obtain ⟨u, hu, heq⟩ := hf x hx
    exact smoothCircleAt_of_local_lift hu heq
theorem SmoothCircleOn.continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hf : SmoothCircleOn f U) : ContinuousOn f U := by
  intro x hx
  obtain ⟨u, hu, heq⟩ := smoothCircleOn_iff_local_lifts.mp hf x hx
  exact (((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hu.continuousAt).congr
    heq).continuousWithinAt
public def circleFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → UnitAddCircle) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (circleBranch f (circleCut f x)) x
theorem circleFDeriv_eq_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {u : E → ℝ} {x : E}
    (hf : ContinuousAt f x) (hu : ContinuousAt u x)
    (heq : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    circleFDeriv f x = fderiv ℝ u x := by
  have hc : ContinuousAt (circleBranch f (circleCut f x)) x :=
    continuous_subtype_val.continuousAt.comp
      ((AddCircle.continuousAt_equivIco _ _ (circleCut_ne f x)).comp hf)
  exact fderiv_lifts_eq hc hu (by
    filter_upwards [heq] with y hy
    exact (coe_circleBranch f _ y).trans hy.symm)
public def circleGradient (f : (ℝ × ℝ) → UnitAddCircle) (x : ℝ × ℝ) : ℝ × ℝ :=
  (circleFDeriv f x (1, 0), circleFDeriv f x (0, 1))
theorem circleGradient_eq_lift
    {f : (ℝ × ℝ) → UnitAddCircle} {u : (ℝ × ℝ) → ℝ} {x : ℝ × ℝ}
    (hf : ContinuousAt f x) (hu : ContinuousAt u x)
    (heq : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    circleGradient f x = planarGradient u x := by
  simp only [circleGradient, circleFDeriv_eq_lift hf hu heq, planarGradient]
public def circleCutoff {X : Type*} (f : X → UnitAddCircle) (χ : X → ℝ) (P : ℝ → ℝ)
    (x : X) : UnitAddCircle :=
  (cutoffStaircase (fun y => circleRepresentative (f y)) χ P x : UnitAddCircle)
theorem circleCutoff_eq_lift {X : Type*} (f : X → UnitAddCircle) (χ : X → ℝ)
    {P : ℝ → ℝ} (hP : ∀ r, P (r + 1) = P r + 1)
    {u : X → ℝ} {x : X} (hu : (u x : UnitAddCircle) = f x) :
    circleCutoff f χ P x = (cutoffStaircase u χ P x : UnitAddCircle) := by
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 (circleRepresentative (f x)) (u x)).mp
    ((coe_circleRepresentative (f x)).trans hu.symm)
  have hr : circleRepresentative (f x) = u x + (m : ℝ) := by simpa only [mul_one] using hm
  have hc : cutoffStaircase (fun y => circleRepresentative (f y)) χ P x =
      cutoffStaircase u χ P x + (m : ℝ) := by
    simp only [cutoffStaircase, hr, map_add_int_of_add_one hP]
    ring
  change (cutoffStaircase (fun y => circleRepresentative (f y)) χ P x : UnitAddCircle) = _
  rw [hc]
  apply (addCircle_eq_iff_exists_int 1 _ _).mpr
  exact ⟨m, by simp only [mul_one]⟩
theorem circleCutoff_eq_of_zero {X : Type*} (f : X → UnitAddCircle) (χ : X → ℝ)
    (P : ℝ → ℝ) {x : X} (hx : χ x = 0) : circleCutoff f χ P x = f x := by
  simp only [circleCutoff, cutoffStaircase, hx, zero_mul, add_zero, coe_circleRepresentative]
theorem smoothCircleOn_reciprocal_cutoff
    {f : (ℝ × ℝ) → UnitAddCircle} {U : Set (ℝ × ℝ)}
    (hf : SmoothCircleOn f U) (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : ℝ) :
    SmoothCircleOn (circleCutoff f χ (shiftedStaircase (reciprocalGridStep N) δ θ)) U := by
  have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ θ (r + 1) =
      shiftedStaircase (reciprocalGridStep N) δ θ r + 1 := by
    simpa only [reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ θ r
  apply smoothCircleOn_iff_local_lifts.mpr
  intro x hx
  obtain ⟨u, hu, heq⟩ := smoothCircleOn_iff_local_lifts.mp hf x hx
  refine ⟨cutoffStaircase u χ (shiftedStaircase (reciprocalGridStep N) δ θ), ?_, ?_⟩
  · exact hu.add (hχ.contDiffAt.mul
      (((contDiff_shiftedStaircase (reciprocalGridStep_pos N) hδ hδh θ).contDiffAt.comp x hu).sub hu))
  · filter_upwards [heq] with y hy
    exact (circleCutoff_eq_lift f χ hP hy).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleCovectors ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem circleFDeriv_eventuallyEq_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hu : ContDiffOn ℝ ∞ u U)
    (hproj : ∀ y ∈ U, (u y : UnitAddCircle) = f y) {x : E} (hx : x ∈ U) :
    circleFDeriv f =ᶠ[𝓝 x] fderiv ℝ u := by
  filter_upwards [hU.mem_nhds hx] with y hy
  apply circleFDeriv_eq_lift (hf.continuousAt (hU.mem_nhds hy))
    (hu.continuousOn.continuousAt (hU.mem_nhds hy))
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hproj z hz
theorem contDiffOn_circleFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → UnitAddCircle} {U : Set E} (hU : IsOpen U) (hf : SmoothCircleOn f U) :
    ContDiffOn ℝ ∞ (circleFDeriv f) U := by
  intro x hx
  let a := circleCut f x
  let V := U ∩ f ⁻¹' ({(a : UnitAddCircle)} : Set UnitAddCircle)ᶜ
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hxV : x ∈ V := ⟨hx, circleCut_ne f x⟩
  have hu : ContDiffOn ℝ ∞ (circleBranch f a) V := by
    intro y hy
    exact (hf y hy.1 a hy.2).contDiffWithinAt
  have heq := circleFDeriv_eventuallyEq_lift hV (hf.continuousOn.mono inter_subset_left)
    hu (fun y _ => coe_circleBranch f a y) hxV
  exact (((hu.fderiv_of_isOpen (m := ∞) hV (by simp)).contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
    heq).contDiffWithinAt
theorem contDiffOn_circleGradient
    {f : (ℝ × ℝ) → UnitAddCircle} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : SmoothCircleOn f U) : ContDiffOn ℝ ∞ (circleGradient f) U := by
  have hd := contDiffOn_circleFDeriv hU hf
  exact (hd.clm_apply contDiffOn_const).prodMk (hd.clm_apply contDiffOn_const)
theorem circleGradient_eventuallyEq_lift
    {f : (ℝ × ℝ) → UnitAddCircle} {u : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hu : ContDiffOn ℝ ∞ u U)
    (hproj : ∀ y ∈ U, (u y : UnitAddCircle) = f y) {x : ℝ × ℝ} (hx : x ∈ U) :
    circleGradient f =ᶠ[𝓝 x] planarGradient u := by
  filter_upwards [circleFDeriv_eventuallyEq_lift hU hf hu hproj hx] with y hy
  simp only [circleGradient, hy, planarGradient]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CovectorMetric ===
section
open Set Filter MeasureTheory Finset Metric
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def fieldEnergy (v : (ℝ × ℝ) → ℝ × ℝ) (g : (ℝ × ℝ) → PlanarMetric) (z : ℝ × ℝ) : ℝ :=
  covectorEnergy ![(v z).1, (v z).2] (g z)
public def fieldGram (v : ℕ → (ℝ × ℝ) → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : PlanarMetric :=
  gramTensor (fun i => (v i z).1) (fun i => (v i z).2) n
public def fieldWedges (v : ℕ → (ℝ × ℝ) → ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  covectorWedges (fun i => (v i z).1) (fun i => (v i z).2) n
theorem continuousOn_fieldEnergy
    {Ω : Set (ℝ × ℝ)} {v : (ℝ × ℝ) → ℝ × ℝ} (hv : ContinuousOn v Ω)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    ContinuousOn (fieldEnergy v g) Ω := by
  have hw : ContinuousOn (fun z => ![(v z).1, (v z).2]) Ω := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hv.fst
    · exact hv.snd
  have hA : ContinuousOn (fun z => Matrix.vecMulVec ![(v z).1, (v z).2]
      ![(v z).1, (v z).2]) Ω := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuousOn_pi.mp hw i).mul (continuousOn_pi.mp hw j)
  change ContinuousOn (fun z => covectorEnergy ![(v z).1, (v z).2] (g z)) Ω
  simpa only [covectorEnergy_eq_matrixEnergy] using
    continuousOn_matrixEnergy_local hA hg.continuousOn (fun z _ => hPD z)
theorem integral_fieldGram_eq_sum
    {Q K : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (v : ℕ → (ℝ × ℝ) → ℝ × ℝ) (hv : ∀ i, Continuous (v i)) (n : ℕ)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    (∫ z in Q \ K, matrixEnergy (fieldGram v n z) (g z)) =
      ∑ i ∈ range n, ∫ z in Q \ K, fieldEnergy (v i) g z := by
  simp only [fieldGram, gramEnergy_eq_sum_covectorEnergy]
  exact integral_finsetSum _ (fun i _ =>
    ((continuousOn_fieldEnergy (hv i).continuousOn hg hPD).integrableOn_compact hQ).mono_set sdiff_subset)
theorem exists_spherical_metric_for_covectors
    (v : ℕ → (ℝ × ℝ) → ℝ × ℝ) (n : ℕ) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    {Q K : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hK : IsClosed K) {ε : ℝ}
    (hε : (∫ z in Q \ K, 2 * fieldWedges v n z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∫ z in Q \ K, matrixEnergy (fieldGram v n z) (g z)) < ε := by
  obtain ⟨R, hR, hQR⟩ := hQ.isBounded.exists_pos_norm_lt
  have hQB : Q ⊆ ball 0 R := fun z hz => by
    simpa only [mem_ball, dist_zero_right] using hQR z hz
  let L := K ∩ closedBall 0 R
  have hL : IsCompact L := (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    (hK.inter isClosed_closedBall) inter_subset_right
  have hdiff : Q \ L = Q \ K := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, fun hzK => hz.2 ⟨hzK, ball_subset_closedBall (hQB hz.1)⟩⟩
    · exact fun hz => ⟨hz.1, fun hzL => hz.2 hzL.1⟩
  obtain ⟨τ, N, g₀, _, _, _, _, hg₀, hPD₀, hcore, _, henergy⟩ :=
    exists_smooth_core_gramMetric (fun i z => (v i z).1) (fun i z => (v i z).2) n
      (fun i => (hv i).fst) (fun i => (hv i).snd) hL hQ.isBounded
      hQ.isClosed.measurableSet isOpen_univ (subset_univ _) (hdiff.symm ▸ hε)
  obtain ⟨ψ, hzero, hone, hψrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) isOpen_ball.isClosed_compl hQ.isClosed
      (disjoint_compl_left_iff_subset.mpr hQB) (n := (⊤ : ℕ∞))
  have hψ : ContDiff ℝ ∞ (ψ : (ℝ × ℝ) → ℝ) := contMDiff_iff_contDiff.mp ψ.contMDiff
  let b : (ℝ × ℝ) → PlanarMetric := fun z => blendMetric (g₀ z) (ψ z)
  have hb : ContDiff ℝ ∞ b :=
    ((contDiff_const.sub hψ).smul contDiff_const).add (hψ.smul hg₀)
  have hbPD (z : ℝ × ℝ) : (b z).PosDef := blendMetric_posDef (hPD₀ z) (hψrange z)
  have heqQ {z : ℝ × ℝ} (hz : z ∈ Q) : b z = g₀ z := by
    dsimp only [b]
    rw [hone.self_of_nhdsSet z hz, blendMetric_one]
  have hbcore : ∀ᶠ z in 𝓝ˢ K, b z = 1 := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z hz
    by_cases hzB : z ∈ closedBall 0 R
    · filter_upwards [hcore.filter_mono (nhds_le_nhdsSet (show z ∈ L from ⟨hz, hzB⟩))]
        with w hw
      simp only [b, hw, blendMetric_identity]
    · have hzout : z ∈ (ball 0 R)ᶜ := fun hh => hzB (ball_subset_closedBall hh)
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hzout)] with w hw
      simp only [b, hw, blendMetric_zero]
  refine ⟨R, fun z => sphericalMetricFactor z • b z, hR,
    contDiff_sphericalMetricFactor.smul hb,
    fun z => (hbPD z).smul (sphericalMetricFactor_pos z), ?_, ?_, ?_⟩
  · filter_upwards [hbcore] with z hz
    rw [hz]
  · intro z hz
    have hzout : z ∈ (ball 0 R)ᶜ := fun hh => hz (ball_subset_closedBall hh)
    simp only [b, hzero.self_of_nhdsSet z hzout, blendMetric_zero]
  · rw [hdiff] at henergy
    have heq : (∫ z in Q \ K, matrixEnergy (fieldGram v n z)
        (sphericalMetricFactor z • b z)) =
        ∫ z in Q \ K, matrixEnergy (fieldGram v n z) (g₀ z) := by
      apply setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
      intro z hz
      change matrixEnergy (fieldGram v n z) (sphericalMetricFactor z • b z) =
        matrixEnergy (fieldGram v n z) (g₀ z)
      rw [matrixEnergy_pos_smul _ (hbPD z) (sphericalMetricFactor_pos z), heqQ hz.1]
    exact heq.trans_lt henergy
theorem exists_smooth_masked_covector
    {Ω Q K M : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hM : IsClosed M) (hboundary : frontier M ⊆ interior K)
    {v : (ℝ × ℝ) → ℝ × ℝ} (hv : ContDiffOn ℝ ∞ v (Ω ∩ interior M)) :
    ∃ V : (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ V ∧
      ∀ z ∈ Q \ K, V z = M.indicator v z := by
  let A := (Q ∩ (interior K)ᶜ) ∩ M
  have hA : IsClosed A := (hQ.isClosed.inter isOpen_interior.isClosed_compl).inter hM
  have hAU : A ⊆ Ω ∩ interior M := by
    intro z hz
    exact ⟨hQΩ hz.1.1, (mem_interior_iff_notMem_frontier hz.2).mpr
      (fun hb => hz.1.2 (hboundary hb))⟩
  obtain ⟨vx, hvx, hex, hzx⟩ := exists_smooth_collar_extension
    (hΩ.inter isOpen_interior) hA hAU hv.fst 0
  obtain ⟨vy, hvy, hey, hzy⟩ := exists_smooth_collar_extension
    (hΩ.inter isOpen_interior) hA hAU hv.snd 0
  refine ⟨fun z => (vx z, vy z), hvx.prodMk hvy, ?_⟩
  intro z hz
  change (vx z, vy z) = M.indicator v z
  by_cases hzM : z ∈ M
  · have hzA : z ∈ A := ⟨⟨hz.1, fun hi => hz.2 (interior_subset hi)⟩, hzM⟩
    rw [indicator_of_mem hzM, hex.self_of_nhdsSet hzA, hey.self_of_nhdsSet hzA]
  · have hzU : z ∉ Ω ∩ interior M := fun h => hzM (interior_subset h.2)
    simp only [indicator_of_notMem hzM, hzx z hzU, hzy z hzU, Prod.mk_zero_zero]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleEnergy ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem circleGradient_congr_of_eventuallyEq
    {f g : (ℝ × ℝ) → UnitAddCircle} {x : ℝ × ℝ} (hfg : f =ᶠ[𝓝 x] g) :
    circleGradient f x = circleGradient g x := by
  have hx : f x = g x := hfg.self_of_nhds
  have hcut : circleCut f x = circleCut g x := congrArg (fun t => circleRepresentative t - 1 / 2) hx
  have heq : circleBranch f (circleCut f x) =ᶠ[𝓝 x] circleBranch g (circleCut g x) := by
    filter_upwards [hfg] with y hy
    change (AddCircle.equivIco 1 (circleCut f x) (f y) : ℝ) =
      (AddCircle.equivIco 1 (circleCut g x) (g y) : ℝ)
    rw [hy]
    exact congrArg (fun a => (AddCircle.equivIco 1 a (g y) : ℝ)) hcut
  simp only [circleGradient, circleFDeriv, heq.fderiv_eq (𝕜 := ℝ)]
theorem fieldEnergy_spherical (v : (ℝ × ℝ) → ℝ × ℝ) (z : ℝ × ℝ) :
    fieldEnergy v (fun z => sphericalMetricFactor z • 1) z = (v z).1 ^ 2 + (v z).2 ^ 2 := by
  unfold fieldEnergy
  rw [covectorEnergy_eq_matrixEnergy,
    matrixEnergy_pos_smul _ Matrix.PosDef.one (sphericalMetricFactor_pos z),
    ← covectorEnergy_eq_matrixEnergy, covectorEnergy_identity]
theorem integrable_fieldEnergy_spherical_of_memLp
    {μ : Measure (ℝ × ℝ)} {v : (ℝ × ℝ) → ℝ × ℝ} (hv : MemLp v 2 μ) :
    Integrable (fieldEnergy v (fun z => sphericalMetricFactor z • 1)) μ := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_memLp' hv
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_memLp' hv
  have hxx : MemLp (fun z => (v z).1 * (v z).1) 1 μ := hx.mul hx
  have hyy : MemLp (fun z => (v z).2 * (v z).2) 1 μ := hy.mul hy
  have hi := (memLp_one_iff_integrable.mp hxx).add (memLp_one_iff_integrable.mp hyy)
  exact hi.congr (Eventually.of_forall fun z => by
    simpa only [pow_two, Pi.add_apply] using (fieldEnergy_spherical v z).symm)
theorem integrableOn_fieldEnergy_with_cofinite_core
    {Ω Q G K : Set (ℝ × ℝ)} (hQ : IsClosed Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    {v w : (ℝ × ℝ) → ℝ × ℝ} (hv : ContinuousOn v Ω)
    (hw : IntegrableOn (fieldEnergy w (fun z => sphericalMetricFactor z • 1)) G)
    (hretain : ∀ z ∈ K, v z = w z) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ z ∈ K, g z = sphericalMetricFactor z • 1) :
    IntegrableOn (fieldEnergy v g) Q := by
  obtain ⟨R, _, hQc, htail⟩ := exists_compact_tail_piece hQ hKc
  have ht : IntegrableOn (fieldEnergy v g) (Q \ K) := by
    rw [htail]
    exact (((continuousOn_fieldEnergy hv hg hPD).mono
      (fun z hz => hQΩ hz.1)).integrableOn_compact hQc).mono_set sdiff_subset
  have hc : IntegrableOn (fieldEnergy v g) (Q ∩ K) := by
    apply (hw.mono_set (fun z hz => hKG hz.2)).congr
    filter_upwards [ae_restrict_mem (hQ.measurableSet.inter hK.measurableSet)] with z hz
    simp only [fieldEnergy, hretain z hz.2, hmetric z hz.2]
  simpa only [inter_union_sdiff] using hc.union ht
theorem localized_circle_energy_lt
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hQΩ : Q ⊆ Ω)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    {f u : (ℝ × ℝ) → UnitAddCircle} (hf : SmoothCircleOn f Ω)
    (hu : MemLp (circleGradient u) 2 (volume.restrict G))
    (hretain : f =ᶠ[𝓝ˢ K] u) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {ε : ℝ} (henergy : (∫ z in Q \ K, fieldEnergy (circleGradient f) g z) < ε)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ K) :
    (∫ z in Q \ E, fieldEnergy (circleGradient f) g z) <
      (∫ z in G \ E, fieldEnergy (circleGradient u)
        (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have hgrad (z : ℝ × ℝ) (hz : z ∈ K) : circleGradient f z = circleGradient u z :=
    circleGradient_congr_of_eventuallyEq (hretain.filter_mono (nhds_le_nhdsSet hz))
  have hmi (z : ℝ × ℝ) (hz : z ∈ K) : g z = sphericalMetricFactor z • 1 :=
    hmetric.self_of_nhdsSet z hz
  have hfc := (contDiffOn_circleGradient hΩ hf).continuousOn
  have hui := integrable_fieldEnergy_spherical_of_memLp hu
  have hfi := integrableOn_fieldEnergy_with_cofinite_core hQ hQΩ hK hKc hKG
    hfc hui hgrad hg hPD hmi
  apply localized_energy_lt_source hQ.measurableSet hG hK.measurableSet hE hEK
    (fun z hz => hKG hz.2) hfi hui (hfi.mono_set sdiff_subset)
    (fun z _ => covectorEnergy_nonneg _ (Matrix.PosDef.one.smul (sphericalMetricFactor_pos z)))
    ?_ (fun _ _ => le_rfl) henergy
  intro z hz
  simp only [fieldEnergy, hgrad z hz.2, hmi z hz.2]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.EnergyChangeCoordinates ===
section
open Matrix
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem covectorEnergy_pos_smul (v : Fin 2 → ℝ) {g : PlanarMetric}
    (hg : g.PosDef) {c : ℝ} (hc : 0 < c) :
    covectorEnergy v (c • g) = covectorEnergy v g := by
  simp only [covectorEnergy_eq_matrixEnergy, matrixEnergy_pos_smul _ hg hc]
theorem covectorEnergy_pullback (v : Fin 2 → ℝ) (g B : PlanarMetric)
    (hB : B.det ≠ 0) :
    covectorEnergy (Bᵀ *ᵥ v) (Bᵀ * g * B) = |B.det| * covectorEnergy v g := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hunitT : IsUnit Bᵀ.det := by simpa only [det_transpose] using hunit
  have hcancel : (Bᵀ * g * B)⁻¹ * Bᵀ = B⁻¹ * g⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ hunitT, mul_one]
  have hquad : (Bᵀ *ᵥ v) ⬝ᵥ ((Bᵀ * g * B)⁻¹ *ᵥ (Bᵀ *ᵥ v)) =
      v ⬝ᵥ (g⁻¹ *ᵥ v) := by
    rw [mulVec_mulVec, hcancel, ← mulVec_mulVec]
    rw [dotProduct_comm, dotProduct_transpose_mulVec,
      mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hdet : (Bᵀ * g * B).det = B.det ^ 2 * g.det := by
    rw [det_mul, det_mul, det_transpose]
    ring
  unfold covectorEnergy
  rw [hquad, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ring
theorem pullback_metric_posDef {g B : PlanarMetric} (hg : g.PosDef) (hB : B.det ≠ 0) :
    (Bᵀ * g * B).PosDef := by
  have hunit : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hB)
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  simpa only [conjTranspose_eq_transpose_of_trivial] using hg.conjTranspose_mul_mul_same hi
theorem covectorEnergy_conformal_pullback (v : Fin 2 → ℝ) {g B : PlanarMetric}
    (hg : g.PosDef) (hB : B.det ≠ 0) {c : ℝ} (hc : 0 < c) :
    covectorEnergy (Bᵀ *ᵥ v) (c • (Bᵀ * g * B)) = |B.det| * covectorEnergy v g := by
  rw [covectorEnergy_pos_smul _ (pullback_metric_posDef hg hB) hc]
  exact covectorEnergy_pullback v g B hB
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlanarEnergyChange ===
section
open Set Matrix MeasureTheory
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def planeDerivativeMatrix (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : PlanarMetric :=
  LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) A.toLinearMap
theorem det_planeDerivativeMatrix (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (planeDerivativeMatrix A).det = A.det :=
  LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) A.toLinearMap
theorem integral_covectorEnergy_change_variables
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x) (hinj : InjOn f s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0)
    (v : (ℝ × ℝ) → Fin 2 → ℝ) (g : (ℝ × ℝ) → PlanarMetric)
    (hPD : ∀ x ∈ s, (g (f x)).PosDef)
    (c : (ℝ × ℝ) → ℝ) (hc : ∀ x ∈ s, 0 < c x) :
    (∫ y in f '' s, covectorEnergy (v y) (g y)) =
      ∫ x in s, covectorEnergy ((planeDerivativeMatrix (A x))ᵀ *ᵥ v (f x))
        (c x • ((planeDerivativeMatrix (A x))ᵀ * g (f x) * planeDerivativeMatrix (A x))) := by
  refine (integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hinj
    (fun y => covectorEnergy (v y) (g y))).trans ?_
  apply setIntegral_congr_fun hs
  intro x hx
  simp only [smul_eq_mul]
  have hB : (planeDerivativeMatrix (A x)).det ≠ 0 := by
    simpa only [det_planeDerivativeMatrix] using hdet x hx
  simpa only [det_planeDerivativeMatrix] using
    (covectorEnergy_conformal_pullback (v (f x)) (hPD x hx) hB (hc x hx)).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleChainRule ===
section
open Set Filter Matrix
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem circleFDeriv_comp
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : H → UnitAddCircle} {U : Set H} (hU : IsOpen U) (hu : SmoothCircleOn u U)
    {f : E → H} {x : E} (hf : DifferentiableAt ℝ f x) (hfx : f x ∈ U) :
    circleFDeriv (u ∘ f) x = (circleFDeriv u (f x)).comp (fderiv ℝ f x) := by
  let w := circleBranch u (circleCut u (f x))
  have hw : ContDiffAt ℝ ∞ w (f x) := hu (f x) hfx _ (circleCut_ne u (f x))
  have huc : ContinuousAt u (f x) := hu.continuousOn.continuousAt (hU.mem_nhds hfx)
  have hchain := (hw.differentiableAt (by simp)).hasFDerivAt.comp x hf.hasFDerivAt
  rw [circleFDeriv_eq_lift (huc.comp hf.continuousAt) (hw.continuousAt.comp hf.continuousAt)
    (u := w ∘ f) (Filter.Eventually.of_forall fun y => coe_circleBranch u _ (f y))]
  exact hchain.fderiv
theorem planeDerivativeMatrix_eq_columns (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    planeDerivativeMatrix A = !![(A (1, 0)).1, (A (0, 1)).1;
      (A (1, 0)).2, (A (0, 1)).2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeDerivativeMatrix, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
      Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
theorem real_covector_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  calc
    L z = L (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg L hz
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl
theorem circleGradient_comp_vector
    {u : (ℝ × ℝ) → UnitAddCircle} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : SmoothCircleOn u U)
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ∈ U) :
    ![(circleGradient (u ∘ f) x).1, (circleGradient (u ∘ f) x).2] =
      (planeDerivativeMatrix (fderiv ℝ f x))ᵀ *ᵥ
        ![(circleGradient u (f x)).1, (circleGradient u (f x)).2] := by
  rw [planeDerivativeMatrix_eq_columns]
  simp only [circleGradient, circleFDeriv_comp hU hu hf hfx, ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      real_covector_apply (circleFDeriv u (f x)) (fderiv ℝ f x (1, 0))
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      real_covector_apply (circleFDeriv u (f x)) (fderiv ℝ f x (0, 1))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleEnergyChange ===
section
open Set Filter Matrix MeasureTheory
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem integral_circleEnergy_change_variables
    {s U : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hU : IsOpen U)
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
    (hf : ∀ x ∈ s, HasFDerivAt f (A x) x) (hinj : InjOn f s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (hmap : MapsTo f s U)
    (u : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u U)
    (g : (ℝ × ℝ) → PlanarMetric) (c : (ℝ × ℝ) → ℝ)
    (hc : ∀ x ∈ s, 0 < c x)
    (hg : ∀ x ∈ s, g x = c x • ((planeDerivativeMatrix (A x))ᵀ * planeDerivativeMatrix (A x))) :
    (∫ y in f '' s, fieldEnergy (circleGradient u) (fun _ => 1) y) =
      ∫ x in s, fieldEnergy (circleGradient (u ∘ f)) g x := by
  have heq := integral_covectorEnergy_change_variables hs f A
    (fun x hx => (hf x hx).hasFDerivWithinAt) hinj hdet
    (fun y => ![(circleGradient u y).1, (circleGradient u y).2]) (fun _ => 1)
    (fun _ _ => Matrix.PosDef.one) c hc
  refine heq.trans ?_
  apply setIntegral_congr_fun hs
  intro x hx
  have hvec := circleGradient_comp_vector hU hu (hf x hx).differentiableAt (hmap hx)
  rw [(hf x hx).fderiv] at hvec
  simp only [mul_one]
  rw [← hg x hx, ← hvec]
  rfl
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MetricChartEnergy ===
section
open Matrix
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def complexRealMatrix (A : ℂ →L[ℝ] ℂ) : PlanarMetric :=
  !![(A 1).re, (A Complex.I).re; (A 1).im, (A Complex.I).im]
theorem det_complexRealMatrix (A : ℂ →L[ℝ] ℂ) :
    (complexRealMatrix A).det =
      (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  simp [complexRealMatrix, Matrix.det_fin_two]
theorem metric_eq_scaled_chart_gram
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {p : Sphere}
    (hf : IsMetricConformalAt g f p) (hg : (sphereChartMetric g p).IsSymm) :
    ∃ c : ℝ, 0 < c ∧ sphereChartMetric g p = c •
      ((complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p)))ᵀ *
        complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p))) := by
  obtain ⟨_, _, scale, hscale, hxx, hyy, hxy, _⟩ := hf
  refine ⟨scale⁻¹, inv_pos.mpr hscale, ?_⟩
  have hsym : sphereChartMetric g p 1 0 = sphereChartMetric g p 0 1 := by
    exact congrFun (congrFun hg 0) 1
  have hgram :
      (complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p)))ᵀ *
        complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p)) =
      scale • sphereChartMetric g p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexRealMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      nlinarith [hxx, hyy, hxy, hsym]
  rw [hgram, smul_smul, inv_mul_cancel₀ hscale.ne', one_smul]
theorem IsMetricConformalAt.covectorEnergy
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {p : Sphere}
    (hf : IsMetricConformalAt g f p) (hg : (sphereChartMetric g p).IsSymm)
    (v : Fin 2 → ℝ) :
    covectorEnergy
      ((complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p)))ᵀ *ᵥ v)
      (sphereChartMetric g p) =
    (complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p))).det *
      covectorEnergy v 1 := by
  obtain ⟨c, hc, heq⟩ := metric_eq_scaled_chart_gram hf hg
  have hdet : 0 < (complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p))).det := by
    rw [det_complexRealMatrix]
    exact hf.2.2.choose_spec.2.2.2.2
  rw [heq]
  have henergy := covectorEnergy_conformal_pullback v Matrix.PosDef.one hdet.ne' hc
  simpa only [mul_one, abs_of_pos hdet] using henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphereRealDifferential ===
section
open Set Filter Matrix
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def sphereRealMap (f : Sphere → Sphere) (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (finiteCoord (f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere)))
public def complexToRealDerivative (A : ℂ →L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    (A.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap)
theorem planeMatrix_complexToRealDerivative (A : ℂ →L[ℝ] ℂ) :
    planeDerivativeMatrix (complexToRealDerivative A) = complexRealMatrix A := by
  rw [planeDerivativeMatrix_eq_columns]
  rfl
theorem sphereRealMap_hasFDerivAt
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {x : ℝ × ℝ}
    (hf : IsMetricConformalAt g f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere))
    (hfinite : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    HasFDerivAt (sphereRealMap f)
      (complexToRealDerivative (fderiv ℝ
        (sphereLocalMap f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere))
        (Complex.equivRealProdCLM.symm x))) x := by
  let p : Sphere := ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere)
  have hd : HasFDerivAt (sphereLocalMap f p)
      (fderiv ℝ (sphereLocalMap f p) (Complex.equivRealProdCLM.symm x))
      (Complex.equivRealProdCLM.symm x) := by
    simpa only [p, chart, OnePoint.coe_ne_infty, ite_false, finiteCoord,
      OnePoint.elim_some, id_eq] using hf.2.1.hasFDerivAt
  have hc := Complex.equivRealProdCLM.hasFDerivAt.comp x
    (hd.comp x Complex.equivRealProdCLM.symm.hasFDerivAt)
  have heq : sphereRealMap f =
      Complex.equivRealProdCLM ∘ sphereLocalMap f p ∘ Complex.equivRealProdCLM.symm := by
    funext y
    simp only [sphereRealMap, sphereLocalMap, p, chart, chartSymm,
      OnePoint.coe_ne_infty, ite_false, hfinite, Function.comp_apply]
  simpa only [heq, complexToRealDerivative] using hc
theorem metric_conformal_real_chart
    {g : (ℝ × ℝ) → PlanarMetric} {f : Sphere → Sphere} {x : ℝ × ℝ}
    (hf : IsMetricConformalAt g f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere))
    (hg : (g x).PosDef)
    (hfinite : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    DifferentiableAt ℝ (sphereRealMap f) x ∧
      0 < (fderiv ℝ (sphereRealMap f) x).det ∧
      ∃ c : ℝ, 0 < c ∧ g x = c •
        ((planeDerivativeMatrix (fderiv ℝ (sphereRealMap f) x))ᵀ *
          planeDerivativeMatrix (fderiv ℝ (sphereRealMap f) x)) := by
  let p : Sphere := ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere)
  have hmetric : sphereChartMetric g p = g x := by
    simp only [p, sphereChartMetric, OnePoint.coe_ne_infty, ite_false, finiteCoord,
      OnePoint.elim_some, id_eq, ContinuousLinearEquiv.apply_symm_apply]
  have hcenter : chart p p = Complex.equivRealProdCLM.symm x := by
    simp only [p, chart, OnePoint.coe_ne_infty, ite_false, finiteCoord, OnePoint.elim_some, id_eq]
  have hd := sphereRealMap_hasFDerivAt hf hfinite
  have hmat : planeDerivativeMatrix (fderiv ℝ (sphereRealMap f) x) =
      complexRealMatrix (fderiv ℝ (sphereLocalMap f p) (chart p p)) := by
    rw [hd.fderiv, planeMatrix_complexToRealDerivative, hcenter]
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [← det_planeDerivativeMatrix, hmat, det_complexRealMatrix]
    exact hf.2.2.choose_spec.2.2.2.2
  · have hsym : (sphereChartMetric g p).IsSymm := by
      rw [hmetric]
      ext i j; simpa [Matrix.transpose_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hg.isHermitian i) j
    obtain ⟨c, hc, heq⟩ := metric_eq_scaled_chart_gram hf hsym
    change sphereChartMetric g p = _ at heq
    rw [hmetric] at heq
    refine ⟨c, hc, ?_⟩
    rw [hmat]
    exact heq
theorem sphereRealMap_injOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : InjOn f U)
    {s : Set (ℝ × ℝ)}
    (hs : ∀ x ∈ s, ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U)
    (hfinite : ∀ x ∈ s, f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    InjOn (sphereRealMap f) s := by
  intro x hx y hy hxy
  have hcoord := Complex.equivRealProdCLM.injective hxy
  have hvalues : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) =
      f ((Complex.equivRealProdCLM.symm y : ℂ) : Sphere) := by
    have hc := congrArg ((↑) : ℂ → Sphere) hcoord
    exact (CannonMobius.coe_coordinate (hfinite x hx)).symm.trans
      (hc.trans (CannonMobius.coe_coordinate (hfinite y hy)))
  exact Complex.equivRealProdCLM.symm.injective
    (OnePoint.coe_injective (hf (hs x hx) (hs y hy) hvalues))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphereCircleEnergy ===
section
open Set Filter Matrix MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem integral_circleEnergy_metric_sphere_map
    {s W : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hW : IsOpen W)
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hsU : ∀ x ∈ s, ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef)
    (hfinite : ∀ x ∈ s, f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty)
    (hmap : MapsTo (sphereRealMap f) s W)
    (u : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u W) :
    (∫ y in sphereRealMap f '' s, fieldEnergy (circleGradient u) (fun _ => 1) y) =
      ∫ x in s, fieldEnergy (circleGradient (u ∘ sphereRealMap f)) g x := by
  classical
  have hdata (x : ℝ × ℝ) (hx : x ∈ s) :=
    metric_conformal_real_chart (hf _ (hsU x hx)) (hg x hx) (hfinite x hx)
  let c (x : ℝ × ℝ) : ℝ := if hx : x ∈ s then (hdata x hx).2.2.choose else 1
  apply integral_circleEnergy_change_variables hs hW (sphereRealMap f)
    (fun x => fderiv ℝ (sphereRealMap f) x)
    (fun x hx => (hdata x hx).1.hasFDerivAt)
    (sphereRealMap_injOn hinj hsU hfinite)
    (fun x hx => (hdata x hx).2.1.ne') hmap u hu g c
  · intro x hx
    simpa only [c, dif_pos hx] using (hdata x hx).2.2.choose_spec.1
  · intro x hx
    simpa only [c, dif_pos hx] using (hdata x hx).2.2.choose_spec.2
theorem integral_filled_circleEnergy_metric_sphere_map
    {s W : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hW : IsOpen W)
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hsU : ∀ x ∈ s, ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef)
    (hfinite : ∀ x ∈ s, f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty)
    (hmap : MapsTo (sphereRealMap f) s W)
    (u F : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u W)
    (hcoordinate : ∀ x ∈ s, (u ∘ sphereRealMap f) =ᶠ[𝓝 x] F) :
    (∫ y in sphereRealMap f '' s, fieldEnergy (circleGradient u) (fun _ => 1) y) =
      ∫ x in s, fieldEnergy (circleGradient F) g x := by
  refine (integral_circleEnergy_metric_sphere_map hs hW hinj hsU hf hg hfinite hmap u hu).trans ?_
  apply setIntegral_congr_fun hs
  intro x hx
  simp only [fieldEnergy, circleGradient_congr_of_eventuallyEq (hcoordinate x hx)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.NormalizedCircleEnergy ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem integral_filled_circleEnergy_normalized_sphere_map
    {s W : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hW : IsOpen W)
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hU : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hsU : ∀ x ∈ s, ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef)
    (hmap : MapsTo (sphereRealMap f) s W)
    (u F : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u W)
    (hcoordinate : ∀ x ∈ s, (u ∘ sphereRealMap f) =ᶠ[𝓝 x] F) :
    (∫ y in sphereRealMap f '' s, fieldEnergy (circleGradient u) (fun _ => 1) y) =
      ∫ x in s, fieldEnergy (circleGradient F) g x :=
  integral_filled_circleEnergy_metric_sphere_map hs hW hinj hsU hf hg
    (fun x hx => finite_image_of_fixes_infty hinj hU hfix (hsU x hx)) hmap u F hu hcoordinate
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothSphereEquivalence ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
public structure IsSmoothSphereEquivalence (f fi : Sphere → Sphere) (U V : Set Sphere) : Prop where
  smooth : IsSmoothSphereOn f U
  mapsTo : MapsTo f U V
  smooth_inv : IsSmoothSphereOn fi V
  mapsTo_inv : MapsTo fi V U
  left_inv : ∀ p ∈ U, fi (f p) = p
  right_inv : ∀ p ∈ V, f (fi p) = p
theorem IsSmoothSphereEquivalence.bijOn
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V) :
    BijOn f U V := by
  refine ⟨h.mapsTo, ?_, ?_⟩
  · intro x hx y hy heq
    simpa only [h.left_inv x hx, h.left_inv y hy] using congrArg fi heq
  · intro y hy
    exact ⟨fi y, h.mapsTo_inv hy, h.right_inv y hy⟩
theorem IsSmoothSphereEquivalence.symm
    {f fi : Sphere → Sphere} {U V : Set Sphere} (h : IsSmoothSphereEquivalence f fi U V) :
    IsSmoothSphereEquivalence fi f V U :=
  ⟨h.smooth_inv, h.mapsTo_inv, h.smooth, h.mapsTo, h.right_inv, h.left_inv⟩
theorem IsSmoothSphereEquivalence.trans
    {f fi g gi : Sphere → Sphere} {U V W : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi U V) (hg : IsSmoothSphereEquivalence g gi V W) :
    IsSmoothSphereEquivalence (g ∘ f) (fi ∘ gi) U W := by
  refine ⟨fun p hp => (hg.smooth _ (hf.mapsTo hp)).comp (hf.smooth p hp),
    hg.mapsTo.comp hf.mapsTo,
    fun p hp => (hf.smooth_inv _ (hg.mapsTo_inv hp)).comp (hg.smooth_inv p hp),
    hf.mapsTo_inv.comp hg.mapsTo_inv, ?_, ?_⟩
  · intro p hp
    simp only [Function.comp_apply, hg.left_inv _ (hf.mapsTo hp), hf.left_inv p hp]
  · intro p hp
    simp only [Function.comp_apply, hf.right_inv _ (hg.mapsTo_inv hp), hg.right_inv p hp]
theorem IsConformalEquivalence.exists_smooth_inverse
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : IsConformalEquivalence f U V)
    (hU : IsOpen U) (hV : IsOpen V) :
    ∃ fi, IsSmoothSphereEquivalence f fi U V := by
  obtain ⟨hfc, hmap, fi, hfic, himap, hl, hr⟩ := hf
  exact ⟨fi, fun p hp => hfc.isSmoothSphereAt hU hp, hmap,
    fun p hp => hfic.isSmoothSphereAt hV hp, himap, hl, hr⟩
theorem smoothSphereEquivalence_pointToInfinity (p : Sphere) (U : Set Sphere) :
    IsSmoothSphereEquivalence (pointToInfinity p) (pointToInfinity p).symm U
      (pointToInfinity p '' U) := by
  refine ⟨fun q _ => (show IsConformalOn (pointToInfinity p) univ from
    fun r _ => isConformalAt_pointToInfinity p r).isSmoothSphereAt isOpen_univ (mem_univ q),
    mapsTo_image _ _, fun q _ => ?_, ?_, fun q _ => (pointToInfinity p).symm_apply_apply q,
    fun q _ => (pointToInfinity p).apply_symm_apply q⟩
  · exact (show IsConformalOn (pointToInfinity p).symm univ from
      fun r _ => isConformalAt_pointToInfinity_symm p r).isSmoothSphereAt isOpen_univ (mem_univ q)
  · rintro _ ⟨q, hq, rfl⟩
    simpa only [(pointToInfinity p).symm_apply_apply] using hq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CutoffCore ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def realChartDomain (G : Set Sphere) : Set (ℝ × ℝ) :=
  (fun z : ℝ × ℝ => ((Complex.equivRealProdCLM.symm z : ℂ) : Sphere)) ⁻¹' G
theorem isOpen_realChartDomain {G : Set Sphere} (hG : IsOpen G) : IsOpen (realChartDomain G) :=
  hG.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
theorem isCompact_compl_realChartDomain {G : Set Sphere} (hG : IsOpen G)
    (hinfty : OnePoint.infty ∈ G) : IsCompact (realChartDomain G)ᶜ := by
  have hc := ((OnePoint.isOpen_iff_of_mem hinfty).mp hG).2
  exact Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.mpr hc
theorem sphericalCore_mono {A B : Set (ℝ × ℝ)} (hAB : A ⊆ B) :
    sphericalCore A ⊆ sphericalCore B := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact infty_mem_sphericalCore B
  | coe z => exact (coe_mem_sphericalCore B z).mpr (hAB ((coe_mem_sphericalCore A z).mp hx))
public def cutoffCore (χ : (ℝ × ℝ) → ℝ) : Set Sphere :=
  sphericalCore (interior {z | χ z = 1})ᶜ
theorem isCompact_cutoffCore (χ : (ℝ × ℝ) → ℝ) : IsCompact (cutoffCore χ) :=
  isCompact_sphericalCore isOpen_interior.isClosed_compl
@[simp] theorem infty_mem_cutoffCore (χ : (ℝ × ℝ) → ℝ) : OnePoint.infty ∈ cutoffCore χ :=
  infty_mem_sphericalCore _
theorem cutoffCore_subset_domain {G : Set Sphere} (hinfty : OnePoint.infty ∈ G)
    (χ : (ℝ × ℝ) → ℝ) (hone : ∀ᶠ z in 𝓝ˢ (realChartDomain G)ᶜ, χ z = 1) :
    cutoffCore χ ⊆ G := by
  apply sphericalCore_subset_domain hinfty
  intro z hz
  by_contra hzG
  have hx : Complex.equivRealProdCLM z ∈ (realChartDomain G)ᶜ := by
    simpa only [realChartDomain, mem_compl_iff, mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply] using hzG
  have hlocal : {x | χ x = 1} ∈ 𝓝 (Complex.equivRealProdCLM z) :=
    hone.filter_mono (nhds_le_nhdsSet hx)
  exact hz (mem_interior_iff_mem_nhds.mpr hlocal)
theorem sphericalCore_subset_cutoffCore {K : Set (ℝ × ℝ)} (χ : (ℝ × ℝ) → ℝ)
    (hzero : ∀ᶠ z in 𝓝ˢ K, χ z = 0) : sphericalCore K ⊆ cutoffCore χ := by
  apply sphericalCore_mono
  intro z hz hzplateau
  have h1 : χ z = 1 := (interior_subset : interior {x | χ x = 1} ⊆ {x | χ x = 1}) hzplateau
  have h0 := hzero.self_of_nhdsSet z hz
  linarith
theorem boundary_in_one_plateau_of_disjoint_cutoffCore
    (H : ℂ ≃ₜ ℂ) (χ : (ℝ × ℝ) → ℝ)
    (hdisj : Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior H)) (cutoffCore χ)) :
    ∀ z ∈ frontier (jordanInterior H), Complex.equivRealProdCLM z ∈ interior {x | χ x = 1} := by
  intro z hz
  by_contra hnot
  exact Set.disjoint_left.mp hdisj ⟨z, frontier_subset_closure hz, rfl⟩
    ((coe_mem_sphericalCore _ z).mpr hnot)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientDiskTopology ===
section
open Set Function
open scoped Topology
namespace CircleDomainRigidity
theorem isConnected_sphere_compl_jordanInterior (H : ℂ ≃ₜ ℂ) :
    IsConnected ((((↑) : ℂ → Sphere) '' jordanInterior H)ᶜ) := by
  have heq : H.onePointCongr '' (((↑) : ℂ → Sphere) '' Metric.ball (0 : ℂ) 1) =
      ((↑) : ℂ → Sphere) '' jordanInterior H := by
    rw [image_image, jordanInterior, image_image]
    rfl
  rw [← heq, ← H.onePointCongr.image_compl]
  exact (isConnected_sphere_exterior_ball (0 : ℂ) zero_lt_one).image _
    H.onePointCongr.continuous.continuousOn
theorem preimage_image_closure_of_singleton_boundary_fibers
    {X Y : Type*} [TopologicalSpace X]
    (π : X → Y) (hfibers : ∀ y, IsPreconnected (π ⁻¹' {y}))
    {U : Set X} (hU : IsOpen U)
    (hsing : ∀ p ∈ frontier U, ∀ q, π q = π p → q = p) :
    π ⁻¹' (π '' closure U) = closure U := by
  have hsat := preimage_image_open_of_singleton_boundary_fibers π hfibers hU hsing
  apply Set.Subset.antisymm
  · rintro q ⟨p, hp, hpq⟩
    by_cases hpU : p ∈ U
    · apply subset_closure
      rw [← hsat]
      exact ⟨p, hpU, hpq⟩
    · have hpfront : p ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hp, hpU⟩
      have hqp : q = p := hsing p hpfront q hpq.symm
      simpa only [hqp] using hp
  · exact subset_preimage_image π (closure U)
theorem preimage_image_closed_jordanInterior_of_component_collapse
    {Y : Type*} (G : Set Sphere) (π : Sphere → Y) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    π ⁻¹' (π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior H))) =
      ((↑) : ℂ → Sphere) '' closure (jordanInterior H) := by
  rw [← closure_sphere_image_jordanInterior]
  apply preimage_image_closure_of_singleton_boundary_fibers π
    (fun y => (connected_fibers_of_component_collapse G π hsurj hr y).isPreconnected)
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H))
  intro p hp q hqp
  rw [frontier_sphere_image_jordanInterior] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  rcases (hr (z : Sphere) q).mp hqp.symm with heq | ⟨hznot, _⟩
  · exact heq.symm
  · exact (hznot (hboundary z hz)).elim
theorem image_compl_of_saturated {X Y : Type*} (π : X → Y) (hsurj : Surjective π)
    {U : Set X} (hsat : π ⁻¹' (π '' U) = U) : π '' Uᶜ = (π '' U)ᶜ := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩ hy
    apply hp
    rw [← hsat]
    exact hy
  · intro hy
    obtain ⟨p, rfl⟩ := hsurj y
    refine ⟨p, ?_, rfl⟩
    exact fun hp => hy (mem_image_of_mem _ hp)
theorem isConnected_compl_image_jordanInterior_of_component_collapse
    {Y : Type*} [TopologicalSpace Y]
    (G : Set Sphere) (π : Sphere → Y) (hπ : Continuous π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    IsConnected (π '' (((↑) : ℂ → Sphere) '' jordanInterior H))ᶜ := by
  rw [← image_compl_of_saturated π hsurj
    (preimage_image_jordanInterior_of_component_collapse G π hsurj hr H hboundary)]
  exact (isConnected_sphere_compl_jordanInterior H).image π hπ.continuousOn
theorem disjoint_images_of_saturated {X Y : Type*} (π : X → Y) {A B : Set X}
    (hsat : π ⁻¹' (π '' A) = A) (hd : Disjoint A B) :
    Disjoint (π '' A) (π '' B) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨b, hb, hby⟩
  have hbA : b ∈ A := by
    rw [← hsat]
    change π b ∈ π '' A
    exact hby.symm ▸ hy
  exact Set.disjoint_left.mp hd hbA hb
theorem physical_preimage_image_jordanInterior
    {Y : Type*} (G : Set Sphere) (π : Sphere → Y) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    (fun z : ℂ => π (z : Sphere)) ⁻¹'
      (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) = jordanInterior H := by
  change ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹'
    (π '' (((↑) : ℂ → Sphere) '' jordanInterior H))) = _
  rw [preimage_image_jordanInterior_of_component_collapse G π hsurj hr H hboundary,
    Set.preimage_image_eq _ OnePoint.coe_injective]
theorem closure_image_jordanInterior
    {Y : Type*} [TopologicalSpace Y] (π : Sphere → Y)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (H : ℂ ≃ₜ ℂ) :
    closure (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior H)) := by
  rw [hclosed.closure_image_eq_of_continuous hπ, closure_sphere_image_jordanInterior]
theorem infty_notMem_closure_image_jordanInterior
    {Y : Type*} [TopologicalSpace Y]
    (G : Set Sphere) (π : Sphere → Y) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G) :
    π OnePoint.infty ∉ closure (π '' (((↑) : ℂ → Sphere) '' jordanInterior H)) := by
  rw [closure_image_jordanInterior π hπ hclosed H]
  intro h
  have hmem : OnePoint.infty ∈ ((↑) : ℂ → Sphere) '' closure (jordanInterior H) := by
    rw [← preimage_image_closed_jordanInterior_of_component_collapse
      G π hsurj hr H hboundary]
    exact h
  obtain ⟨z, _, hz⟩ := hmem
  exact (OnePoint.coe_ne_infty z) hz
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskRemainder ===
section
open Set Function
open scoped Topology
namespace CircleDomainRigidity
theorem quotient_cover_of_physical_cover
    {I X : Type*} (π : Sphere → X) (hsurj : Surjective π)
    (U : I → Set ℂ) {A : Set X} (hinfty : π OnePoint.infty ∉ A)
    (hcover : (fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, U i) :
    A ⊆ ⋃ i, π '' (((↑) : ℂ → Sphere) '' U i) := by
  intro x hx
  obtain ⟨p, rfl⟩ := hsurj x
  cases p using OnePoint.rec with
  | infty => exact (hinfty hx).elim
  | coe z =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, _, ⟨z, hi, rfl⟩, rfl⟩
theorem dust_inter_closed_fills_eq_inter_interiors
    {I X : Type*} (π : Sphere → X) (H : I → ℂ ≃ₜ ℂ) {B : Set X}
    (hboundary : ∀ i z, z ∈ frontier (jordanInterior (H i)) → π (z : Sphere) ∉ B) :
    B ∩ (⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (H i)))) =
      B ∩ (⋃ i, π '' (((↑) : ℂ → Sphere) '' jordanInterior (H i))) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxB, hx⟩
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := hp
    have hzU : z ∈ jordanInterior (H i) := by
      by_contra hzU
      have hzfront : z ∈ frontier (jordanInterior (H i)) := by
        rw [(jordanInterior_isOpen (H i)).frontier_eq]
        exact ⟨hz, hzU⟩
      exact hboundary i z hzfront (hpx.symm ▸ hxB)
    exact ⟨hxB, mem_iUnion.mpr ⟨i, _, ⟨z, hzU, rfl⟩, hpx⟩⟩
  · exact inter_subset_inter_right _ (iUnion_mono fun _ => image_mono (image_mono subset_closure))
theorem compact_clopen_dust_remainder
    {I : Type*} [Finite I]
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H : I → ℂ ≃ₜ ℂ) {B A : Set Sphere} (hB : IsClosed B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hboundary : ∀ i z, z ∈ frontier (jordanInterior (H i)) →
      (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) :
    let U := ⋃ i, π '' (((↑) : ℂ → Sphere) '' jordanInterior (H i))
    let C := ⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (H i)))
    IsCompact (A \ U) ∧ (A \ U) ⊆ B ∧ IsClosed (B \ (A \ U)) ∧ Disjoint (A \ U) C := by
  dsimp only
  let U := ⋃ i, π '' (((↑) : ℂ → Sphere) '' jordanInterior (H i))
  let C := ⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (H i)))
  have hU : IsOpen U := isOpen_iUnion fun i =>
    isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed hsurj hr (H i)
      (fun z hz => (hboundary i z hz).1)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (((isCompact_closure_jordanInterior (H i)).image OnePoint.continuous_coe).image hπ).isClosed
  have heq : B ∩ C = B ∩ U :=
    dust_inter_closed_fills_eq_inter_interiors π H (fun i z hz => (hboundary i z hz).2)
  have hdiff : B \ (A \ U) = (B \ A) ∪ (B ∩ C) := by
    rw [heq]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  refine ⟨hA.diff hU, (fun _ hx => hAB hx.1), ?_, ?_⟩
  · rw [hdiff]
    exact hBA.union (hB.inter hC)
  · apply Set.disjoint_left.mpr
    intro x hx hxC
    have hxU : x ∈ B ∩ U := heq ▸ ⟨hAB hx.1, hxC⟩
    exact hx.2 hxU.2
theorem remainder_avoids_covered_set
    {X : Type*} {A J U : Set X} (hcover : A ∩ J ⊆ U) :
    Disjoint (A \ U) J := by
  exact Set.disjoint_left.mpr fun _ hx hxJ => hx.2 (hcover ⟨hx.1, hxJ⟩)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TerminalRemainder ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def terminalRemainder {I : Type*} (π : Sphere → Sphere) (B : Set Sphere)
    (T : I → ℂ ≃ₜ ℂ) : Set Sphere := B \ (π '' sphericalDiskUnion T)
public def closedTerminalImages {I : Type*} (π : Sphere → Sphere) (T : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  ⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (T i)))
theorem terminal_remainder_safe_region
    {I : Type*} [Fintype I] {G B C : Set Sphere} {π : Sphere → Sphere}
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hB : IsClosed B) (hBC : B ⊆ (π '' C)ᶜ) (hC : IsCompact C)
    (hinfty : OnePoint.infty ∈ C)
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O) :
    let A := terminalRemainder π B D.H
    let W := (π '' C)ᶜ ∩ (closedTerminalImages π D.H)ᶜ
    IsCompact A ∧ A ⊆ B ∧ IsClosed (B \ A) ∧ IsOpen W ∧ A ⊆ W ∧
      π OnePoint.infty ∉ A := by
  have hrem := compact_clopen_dust_remainder G π hπ hclosed hsurj hr D.H hB
    hB.isCompact (Subset.refl B) (by simp) D.frontier_good
  have hrem' : IsCompact (terminalRemainder π B D.H) ∧ terminalRemainder π B D.H ⊆ B ∧
      IsClosed (B \ terminalRemainder π B D.H) ∧
      Disjoint (terminalRemainder π B D.H) (closedTerminalImages π D.H) := by
    simpa only [terminalRemainder, sphericalDiskUnion, Set.image_iUnion, closedTerminalImages] using hrem
  have hclosedT : IsClosed (closedTerminalImages π D.H) :=
    isClosed_iUnion_of_finite (fun i =>
      (((isCompact_closure_jordanInterior (D.H i)).image OnePoint.continuous_coe).image hπ).isClosed)
  refine ⟨hrem'.1, hrem'.2.1, hrem'.2.2.1,
    (hC.image hπ).isClosed.isOpen_compl.inter hclosedT.isOpen_compl, ?_, ?_⟩
  · intro x hx
    exact ⟨hBC (hrem'.2.1 hx), Set.disjoint_left.mp hrem'.2.2.2 hx⟩
  · intro hx
    exact hBC (hrem'.2.1 hx) ⟨OnePoint.infty, hinfty, rfl⟩
theorem PhysicalTerminalDisks.index_mem_quotient_union
    {I : Type*} {G B : Set Sphere} {π : Sphere → Sphere} (hsurj : Surjective π)
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O)
    {i : I} (hi : p i ≠ π OnePoint.infty) : p i ∈ π '' sphericalDiskUnion D.H := by
  obtain ⟨x, hx⟩ := hsurj (p i)
  cases x using OnePoint.rec with
  | infty => exact (hi hx.symm).elim
  | coe z =>
    exact ⟨(z : Sphere), (coe_mem_sphericalDiskUnion D.H z).mpr
      ⟨i, D.fiber_subset i hx⟩, hx⟩
theorem PhysicalTerminalDisks.remainder_avoids_indices
    {I : Type*} {G B : Set Sphere} {π : Sphere → Sphere} (hsurj : Surjective π)
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O)
    (hp : ∀ i, p i ≠ π OnePoint.infty) :
    Disjoint (terminalRemainder π B D.H) (range p) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨i, rfl⟩
  exact hx.2 (D.index_mem_quotient_union hsurj (hp i))
theorem filling_closures_avoid_core_and_terminals
    {I J : Type*} {C : Set Sphere} {π : Sphere → Sphere}
    (T : I → ℂ ≃ₜ ℂ) (F : J → ℂ ≃ₜ ℂ)
    (hF : ∀ j, closure (jordanInterior (F j)) ⊆
      (fun z : ℂ => π (z : Sphere)) ⁻¹' ((π '' C)ᶜ ∩ (closedTerminalImages π T)ᶜ)) :
    (∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (F j))) C) ∧
      ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (F j))) := by
  constructor
  · intro j
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hc
    exact (hF j hz).1 ⟨(z : Sphere), hc, rfl⟩
  · intro i j
    apply Set.disjoint_left.mpr
    intro z hzT hzF
    exact (hF j hzF).2 (mem_iUnion.mpr ⟨i, (z : Sphere), ⟨z, hzT, rfl⟩, rfl⟩)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DisjointDustContours ===
section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_disjoint_dust_contours
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Finite I] (A V : I → Set ℂ) (F : Set ℂ)
    (hAc : ∀ i, IsCompact (A i)) (hAd : Pairwise (Disjoint on A))
    (hAF : ∀ i, A i ⊆ F) (hFA : ∀ i, IsClosed (F \ A i))
    (hVo : ∀ i, IsOpen (V i)) (hAV : ∀ i, A i ⊆ V i)
    (hVc : ∀ i, IsPreconnected (V i)ᶜ)
    (hVu : ∀ i, ¬ Bornology.IsBounded (V i)ᶜ) :
    ∃ (f : I → ℂ → ℝ) (t : I → ℝ)
      (γ : (Σ i, ConnectedComponents {z // f i z = t i}) → Circle → ℂ)
      (H : (Σ i, ConnectedComponents {z // f i z = t i}) → ℂ ≃ₜ ℂ)
      (s : Set (Σ i, ConnectedComponents {z // f i z = t i})),
      s.Finite ∧ ((⋃ i, A i) ⊆ ⋃ p ∈ s, jordanInterior (H p)) ∧
      s.Pairwise (fun p q => Disjoint (closure (jordanInterior (H p)))
        (closure (jordanInterior (H q)))) ∧
      ∀ p ∈ s, closure (jordanInterior (H p)) ⊆ V p.1 ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ p) ∧ Topology.IsEmbedding (γ p) ∧
        frontier (jordanInterior (H p)) = range (γ p) ∧
        Disjoint (frontier (jordanInterior (H p))) F := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (A i)) := by
    intro i j hij
    exact disjoint_nhdsSet_nhdsSet (hAc i).isClosed (hAc j).isClosed (hAd hij)
  obtain ⟨W, hW, hWd⟩ := hn.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (A i))
  let O : I → Set ℂ := fun i => W i ∩ V i
  have hOo (i) : IsOpen (O i) := (hW i).1.inter (hVo i)
  have hAO (i) : A i ⊆ O i := subset_inter (hW i).2 (hAV i)
  choose f t hf ht hUo hAU hUc hUO hUF hlevel hreg havoid hfrontavoid using
    fun i => exists_regular_superlevel_isolating_obstacle hsard (hAc i) (hAF i)
      (hFA i) (hOo i) (hAO i)
  have hdata (i) := compact_regular_level_circle_contours
    (hf i) (hreg i) (hlevel i)
  have : ∀ i, Finite (ConnectedComponents {z // f i z = t i}) := fun i => (hdata i).1
  choose γ₀ hγ₀ hγd hγcover using fun i => (hdata i).2
  let γ : (Σ i, ConnectedComponents {z // f i z = t i}) → Circle → ℂ :=
    fun p => γ₀ p.1 p.2
  have hfrontU (i) : frontier {z | t i < f i z} = {z | f i z = t i} :=
    frontier_superlevel_eq_regular_level (hf i).continuous (hreg i)
  have hγO (p : Σ i, ConnectedComponents {z // f i z = t i}) : range (γ p) ⊆ O p.1 := by
    intro z hz
    apply hUO p.1
    apply frontier_subset_closure
    rw [hfrontU, ← hγcover p.1]
    exact mem_iUnion.mpr ⟨p.2, hz⟩
  have hpair : Pairwise (fun p q => Disjoint (range (γ p)) (range (γ q))) := by
    intro p q hpq
    by_cases hi : p.1 = q.1
    · obtain ⟨i, c⟩ := p
      obtain ⟨j, d⟩ := q
      dsimp at hi
      subst j
      exact hγd i (fun h => hpq (Sigma.ext rfl (heq_of_eq h)))
    · exact (hWd hi).mono (fun z hz => (hγO p hz).1) (fun z hz => (hγO q hz).1)
  choose H hH using fun p => hschoenflies (γ p) (hγ₀ p.1 p.2).2.continuous
    (hγ₀ p.1 p.2).2.injective
  have hfront (p) : frontier (jordanInterior (H p)) = range (γ p) :=
    frontier_jordanInterior_eq_circle_range (H p) (γ p) (hH p)
  have hHpair : Pairwise (fun p q => Disjoint (frontier (jordanInterior (H p)))
      (frontier (jordanInterior (H q)))) := by
    intro p q hpq
    simpa only [hfront] using hpair hpq
  obtain ⟨s, hs, hsd, hdom, _⟩ := exists_outer_jordanInteriors H hHpair
  let : Finite s := hs.to_subtype
  let U : Set ℂ := ⋃ i, {z | t i < f i z}
  have hUopen : IsOpen U := isOpen_iUnion hUo
  have hUbdd : Bornology.IsBounded U :=
    (isCompact_iUnion hUc).isBounded.subset (iUnion_mono fun _ => subset_closure)
  have hselected (p : s) : frontier (jordanInterior (H p)) ⊆ frontier U := by
    intro z hz
    have hzo : z ∈ O p.val.1 := hγO p (hfront p ▸ hz)
    have hzlevel : f p.val.1 z = t p.val.1 := by
      change z ∈ {w | f p.val.1 w = t p.val.1}
      rw [← hγcover p.val.1]
      exact mem_iUnion.mpr ⟨p.val.2, hfront p ▸ hz⟩
    rw [hUopen.frontier_eq]
    refine ⟨?_, ?_⟩
    · apply closure_mono (subset_iUnion (fun i => {z | t i < f i z}) p.val.1)
      apply frontier_subset_closure
      rwa [hfrontU]
    · intro hzU
      obtain ⟨j, hzj⟩ := mem_iUnion.mp hzU
      by_cases hij : p.val.1 = j
      · subst j
        change t p.val.1 < f p.val.1 z at hzj
        linarith [hzlevel]
      · have hzjO := hUO j (subset_closure hzj)
        exact Set.disjoint_left.mp (hWd hij) hzo.1 hzjO.1
  have hcover : frontier U ⊆ ⋃ p : s, closure (jordanInterior (H p)) := by
    intro z hz
    have hfin' : frontier U ⊆ ⋃ i, frontier {z | t i < f i z} := by
      intro x ⟨hxcl, hxint⟩
      have hxcl' : x ∈ ⋃ i, closure {z | t i < f i z} :=
        closure_minimal (iUnion_mono fun i => subset_closure)
          (by simpa only [mem_univ, iUnion_true] using
            (Set.toFinite (univ : Set I)).isClosed_biUnion (fun i _ => isClosed_closure)) hxcl
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxcl'
      exact mem_iUnion.mpr ⟨i, hi, fun hxi => hxint (interior_mono (subset_iUnion (fun i => {z | t i < f i z}) i) hxi)⟩
    have hzi : z ∈ ⋃ i, frontier {z | t i < f i z} := by
      exact hfin' hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzi
    rw [hfrontU, ← hγcover i] at hi
    obtain ⟨c, hc⟩ := mem_iUnion.mp hi
    let p : Σ i, ConnectedComponents {z // f i z = t i} := ⟨i, c⟩
    have hp : z ∈ closure (jordanInterior (H p)) := by
      apply frontier_subset_closure
      rw [hfront p]
      exact hc
    obtain ⟨q, hq, hpq⟩ := hdom p
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hpq hp⟩
  have hsd' : Pairwise (Disjoint on fun p : s => closure (jordanInterior (H p))) := by
    intro p q hpq
    exact hsd p.property q.property (fun h => hpq (Subtype.ext h))
  have hUcover := open_subset_finite_jordanInteriors_of_frontier_subset
    (fun p : s => H p) hsd' hUopen hUbdd hcover hselected
  refine ⟨f, t, γ, H, s, hs, ?_, hsd, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hUcover (mem_iUnion.mpr ⟨i, hAU i hi⟩))
    exact mem_iUnion₂.mpr ⟨p, p.property, hp⟩
  · intro p _
    refine ⟨closed_jordanInterior_subset_of_unbounded_connected_compl (H p)
      (hVc p.1) (hVu p.1) ?_, (hγ₀ p.1 p.2).1, (hγ₀ p.1 p.2).2, hfront p, ?_⟩
    · exact fun z hz => (hγO p (hfront p ▸ hz)).2
    · apply (havoid p.1).mono_left
      intro z hz
      rw [← hγcover p.1]
      exact mem_iUnion.mpr ⟨p.2, hfront p ▸ hz⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactClopenRefinement ===
section
open Set Function TopologicalSpace
namespace CircleDomainRigidity
theorem exists_compact_clopen_refinement
    {X : Type*} [TopologicalSpace X] [T2Space X] {B : Set X}
    (hB : IsCompact B) (hTD : IsTotallyDisconnected B)
    (V : B → Set X) (hV : ∀ b, IsOpen (V b)) (hbV : ∀ b, b.val ∈ V b) :
    ∃ (n : ℕ) (A : Fin n → Set X) (b : Fin n → B),
      (∀ i, IsCompact (A i) ∧ A i ⊆ B ∧ A i ⊆ V (b i) ∧ IsClosed (B \ A i)) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = B := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_subtype_iff.mpr hTD
  let O : B → Opens B := fun b => ⟨Subtype.val ⁻¹' V b,
    (hV b).preimage continuous_subtype_val⟩
  have hO : IsOpenCover O := by
    apply IsOpenCover.of_sets
    apply Set.eq_univ_of_forall
    intro b
    exact mem_iUnion.mpr ⟨b, hbV b⟩
  obtain ⟨n, C, hC, hcover, hdisj⟩ := hO.exists_finite_nonempty_disjoint_clopen_cover
  choose b hb using fun i => (hC i).2
  let A : Fin n → Set X := fun i => Subtype.val '' (C i : Set B)
  have hAB (i) : A i ⊆ B := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hdiff (i) : B \ A i = Subtype.val '' ((C i : Set B)ᶜ) := by
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      exact ⟨⟨x, hx⟩, fun h => hxA ⟨⟨x, hx⟩, h, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, ?_⟩
      rintro ⟨y, hy, hyx⟩
      exact hx (Subtype.ext hyx ▸ hy)
  refine ⟨n, A, b, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(C i).isClosed.isCompact.image continuous_subtype_val, hAB i, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hb i hx
    · rw [hdiff]
      exact hB.isClosed.isClosedMap_subtype_val _ (C i).isOpen.isClosed_compl
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hvu' : v = u := Subtype.ext hvu
    subst v
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hdisj hij)) hu hv
  · apply Set.Subset.antisymm (iUnion_subset hAB)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (⟨x, hx⟩ : B)))
    exact mem_iUnion.mpr ⟨i, ⟨x, hx⟩, hi, rfl⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteDustCover ===
section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_finite_smooth_physical_dust_cover
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B A W : Set Sphere} (_hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        ∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B := by
  classical
  have hlocal (a : A) : ∃ V : Set Sphere, IsOpen V ∧ a.val ∈ V ∧
      closure V ⊆ W ∩ {π OnePoint.infty}ᶜ ∧ IsConnected Vᶜ := by
    apply exists_sphere_neighborhood_connected_compl
      (hW.inter isClosed_singleton.isOpen_compl)
    exact ⟨hAW a.property, fun heq => hinfty (heq ▸ a.property)⟩
  choose V hVo haV hVW hVc using hlocal
  obtain ⟨m, C, a, hC, hCd, hCcover⟩ := exists_compact_clopen_refinement hA
    (fun T hT hconn => hTD T (hT.trans hAB) hconn) V hVo haV
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hCpi (i : Fin m) : π OnePoint.infty ∉ C i := by
    intro h
    exact (hVW (a i) (subset_closure ((hC i).2.2.1 h))).2 rfl
  have hCp (i : Fin m) : IsCompact (q ⁻¹' C i) :=
    isCompact_finite_preimage ((hC i).1.isClosed.preimage hπ) (hCpi i)
  have hCpd : Pairwise (Disjoint on fun i => q ⁻¹' C i) := by
    intro i j hij
    exact (hCd hij).preimage q
  have hCsub (i : Fin m) : q ⁻¹' C i ⊆ q ⁻¹' B :=
    preimage_mono ((hC i).2.1.trans hAB)
  have hdiff (i : Fin m) : IsClosed ((q ⁻¹' B) \ (q ⁻¹' C i)) := by
    have heq : B \ C i = (B \ A) ∪ (A \ C i) := by
      apply Set.Subset.antisymm
      · rintro z ⟨hzB, hzC⟩
        by_cases hzA : z ∈ A
        · exact Or.inr ⟨hzA, hzC⟩
        · exact Or.inl ⟨hzB, hzA⟩
      · rintro z (hz | hz)
        · exact ⟨hz.1, fun hzC => hz.2 ((hC i).2.1 hzC)⟩
        · exact ⟨hAB hz.1, hz.2⟩
    have hc : IsClosed (B \ C i) := by
      rw [heq]
      exact hBA.union (hC i).2.2.2
    simpa only [preimage_sdiff] using hc.preimage hq
  have hVpu (i : Fin m) : IsPreconnected (q ⁻¹' V (a i))ᶜ ∧
      ¬ Bornology.IsBounded (q ⁻¹' V (a i))ᶜ := by
    apply physical_exterior_connected_unbounded_of_component_collapse
      G π hπ hclosed hsurj hr (hVo (a i)) (hVc (a i))
    exact fun h => (hVW (a i) h).2 rfl
  obtain ⟨f, t, γ, H, s, hs, hcover, hpair, hcurves⟩ :=
    exists_disjoint_dust_contours hsard hschoenflies (fun i => q ⁻¹' C i)
      (fun i => q ⁻¹' V (a i)) (q ⁻¹' B) hCp hCpd hCsub hdiff
      (fun i => (hVo (a i)).preimage hq) (fun i => preimage_mono (hC i).2.2.1)
      (fun i => (hVpu i).1) (fun i => (hVpu i).2)
  let : Fintype s := hs.fintype
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, (fun i => H (e.symm i)), (fun i => γ (e.symm i)), ?_, ?_, ?_⟩
  · intro z hz
    have hzC : q z ∈ ⋃ i, C i := hCcover.symm ▸ hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hcover (mem_iUnion.mpr ⟨i, hi⟩))
    refine mem_iUnion.mpr ⟨e ⟨p, hp⟩, ?_⟩
    simpa only [e.symm_apply_apply] using hzp
  · intro i j hij
    exact hpair (e.symm i).property (e.symm j).property
      (fun h => hij (e.symm.injective (Subtype.ext h)))
  · intro i
    let p := e.symm i
    obtain ⟨hinside, hsmooth, hemb, hfront, havoid⟩ := hcurves p p.property
    refine ⟨?_, hsmooth, hemb, hfront, ?_⟩
    · exact hinside.trans (preimage_mono (subset_closure.trans
        (fun z hz => (hVW (a p.val.1) hz).1)))
    · intro z hz
      have hnotB : π (z : Sphere) ∉ B := fun h => Set.disjoint_left.mp havoid hz h
      refine ⟨?_, hnotB⟩
      by_contra h
      exact hnotB (hbad _ h)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactComponentContours ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_compact_piece_cover_of_singleton_components
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F T V : Set X} (hF : IsClosed F) (hT : IsCompact T) (hTF : T ⊆ F)
    (hcomponents : ∀ x ∈ T, connectedComponentIn F x = {x})
    (hV : IsOpen V) (hTV : T ⊆ V) :
    ∃ A : Set X, IsCompact A ∧ T ⊆ A ∧ A ⊆ F ∧ A ⊆ V ∧ IsClosed (F \ A) := by
  classical
  choose C hCc hxC hCF hCV hFC using fun x : T =>
    exists_compact_piece_of_singleton_component hF (hTF x.property)
      (hcomponents x x.property) hV (hTV x.property)
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover (fun x : T => (F \ C x)ᶜ)
    (fun x => (hFC x).isOpen_compl) (by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      exact fun h => h.2 (hxC ⟨x, hx⟩))
  let A := ⋃ x ∈ s, C x
  have hdiff : F \ A = F ∩ ⋂ x ∈ s, (F \ C x) := by
    ext z
    simp only [A, mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, not_exists]
    constructor
    · rintro ⟨hzF, hzC⟩
      exact ⟨hzF, fun x hx => ⟨hzF, hzC x hx⟩⟩
    · rintro ⟨hzF, hzC⟩
      exact ⟨hzF, fun x hx => (hzC x hx).2⟩
  refine ⟨A, s.isCompact_biUnion (fun x _ => hCc x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    have hxyC : x ∈ C y := by
      by_contra h
      exact hxy ⟨hTF hx, h⟩
    exact mem_iUnion₂.mpr ⟨y, hy, hxyC⟩
  · exact iUnion₂_subset fun x _ => hCF x
  · exact iUnion₂_subset fun x _ => hCV x
  · rw [hdiff]
    exact hF.inter (isClosed_biInter (fun x _ => hFC x))
theorem exists_physical_contours_for_compact_singleton_target
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (π : Sphere → X) (hπ : Continuous π) {F T V : Set X}
    (hF : IsClosed F) (hT : IsCompact T) (hTF : T ⊆ F)
    (hcomponents : ∀ x ∈ T, connectedComponentIn F x = {x})
    (hV : IsOpen V) (hTV : T ⊆ V) (hinfty : π OnePoint.infty ∉ V)
    (hVconn : IsPreconnected ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    (hVunbounded : ¬ Bornology.IsBounded ((fun z : ℂ => π (z : Sphere)) ⁻¹' V)ᶜ)
    {G : Set Sphere} (hbad : ∀ p ∈ Gᶜ, π p ∈ F) :
    ∃ (f : ℂ → ℝ) (t : ℝ)
      (γ : ConnectedComponents {z // f z = t} → Circle → ℂ)
      (H : ConnectedComponents {z // f z = t} → ℂ ≃ₜ ℂ)
      (s : Set (ConnectedComponents {z // f z = t})),
      s.Finite ∧ ((fun z : ℂ => π (z : Sphere)) ⁻¹' T ⊆ ⋃ i ∈ s, jordanInterior (H i)) ∧
      s.Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      (∀ i ∈ s, closure (jordanInterior (H i)) ⊆
        (fun z : ℂ => π (z : Sphere)) ⁻¹' V) ∧
      ∀ i ∈ s, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧
        Topology.IsEmbedding (γ i) ∧ frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F) := by
  obtain ⟨A, hAc, hTA, hAF, hAV, hFA⟩ :=
    exists_compact_piece_cover_of_singleton_components hF hT hTF hcomponents hV hTV
  let q : ℂ → X := fun z => π (z : Sphere)
  have hq : Continuous q := hπ.comp OnePoint.continuous_coe
  have hAp : IsCompact (q ⁻¹' A) :=
    isCompact_finite_preimage (hAc.isClosed.preimage hπ) (fun h => hinfty (hAV h))
  have hFp : IsClosed ((q ⁻¹' F) \ (q ⁻¹' A)) := by
    simpa only [preimage_sdiff] using hFA.preimage hq
  obtain ⟨f, t, γ, H, s, hs, hcov, hd, hinside, hcurves⟩ :=
    exists_finite_smooth_jordan_cover hsard hschoenflies hAp
      (preimage_mono hAF) hFp (hV.preimage hq) (preimage_mono hAV) hVconn hVunbounded
  refine ⟨f, t, γ, H, s, hs, (preimage_mono hTA).trans hcov, hd, hinside, ?_⟩
  intro i hi
  obtain ⟨hsmooth, hemb, hfront, havoid⟩ := hcurves i hi
  refine ⟨hsmooth, hemb, hfront, ?_⟩
  intro z hz
  have hnotF : π (z : Sphere) ∉ F := fun h => Set.disjoint_left.mp havoid hz h
  refine ⟨?_, hnotF⟩
  by_contra h
  exact hnotF (hbad _ h)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridStageContours ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_grid_stage_contours
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B A W J F : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hJ : IsClosed J) (hF : IsClosed F) (hBF : B ⊆ F)
    (hsingle : ∀ x ∈ A ∩ J, connectedComponentIn F x = {x})
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' (A ∩ J) ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        ∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ F := by
  classical
  obtain ⟨m, D, _, hcover, hdisj, hD⟩ :=
    exists_finite_smooth_physical_dust_cover hsard hschoenflies G π hπ
      hclosed hsurj hr hB hTD hA hAB hBA hW hAW hinfty hbad
  let q : ℂ → Sphere := fun z => π (z : Sphere)
  let V : Fin m → Set Sphere := fun i => π '' (((↑) : ℂ → Sphere) '' jordanInterior (D i))
  let Q : Fin m → Set Sphere := fun i =>
    π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (D i)))
  let T : Fin m → Set Sphere := fun i => (A ∩ J) ∩ Q i
  have hboundary (i : Fin m) (z : ℂ) (hz : z ∈ frontier (jordanInterior (D i))) :
      (z : Sphere) ∈ G := ((hD i).2.2.2.2 z hz).1
  have hVo (i : Fin m) : IsOpen (V i) :=
    isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed hsurj hr
      (D i) (hboundary i)
  have hqV (i : Fin m) : q ⁻¹' V i = jordanInterior (D i) :=
    physical_preimage_image_jordanInterior G π hsurj hr (D i) (hboundary i)
  have hTc (i : Fin m) : IsCompact (T i) :=
    (hA.inter_right hJ).inter_right
      ((((isCompact_closure_jordanInterior (D i)).image OnePoint.continuous_coe).image hπ).isClosed)
  have hTV (i : Fin m) : T i ⊆ V i := by
    rintro x ⟨hx, z, hz, hzx⟩
    obtain ⟨w, hw, rfl⟩ := hz
    by_cases hwU : w ∈ jordanInterior (D i)
    · exact ⟨(w : Sphere), ⟨w, hwU, rfl⟩, hzx⟩
    · have hwfront : w ∈ frontier (jordanInterior (D i)) := by
        rw [(jordanInterior_isOpen (D i)).frontier_eq]
        exact ⟨hw, hwU⟩
      exact (((hD i).2.2.2.2 w hwfront).2 (hzx.symm ▸ hAB hx.1)).elim
  have hVphys (i : Fin m) : IsPreconnected (q ⁻¹' V i)ᶜ ∧
      ¬ Bornology.IsBounded (q ⁻¹' V i)ᶜ :=
    physical_exterior_connected_unbounded_of_component_collapse G π hπ hclosed hsurj hr
      (hVo i)
      (isConnected_compl_image_jordanInterior_of_component_collapse
        G π hπ hsurj hr (D i) (hboundary i))
      (infty_notMem_closure_image_jordanInterior G π hπ hclosed hsurj hr
        (D i) (hboundary i))
  have hlocal (i : Fin m) := exists_physical_contours_for_compact_singleton_target
    hsard hschoenflies π hπ hF (hTc i)
      (fun _ hx => hBF (hAB hx.1.1))
      (fun x hx => hsingle x hx.1) (hVo i) (hTV i)
      (fun h => infty_notMem_closure_image_jordanInterior G π hπ hclosed hsurj hr
        (D i) (hboundary i) (subset_closure h))
      (hVphys i).1 (hVphys i).2 (fun p hp => hBF (hbad p hp))
  choose f t γ H s hs hc hd hi hcurves using hlocal
  let : ∀ i : Fin m, Fintype (s i) := fun i => (hs i).fintype
  let P := Σ i : Fin m, s i
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let K : P → ℂ ≃ₜ ℂ := fun p => H p.1 p.2
  have hKinside (p : P) : closure (jordanInterior (K p)) ⊆ jordanInterior (D p.1) := by
    rw [← hqV p.1]
    exact hi p.1 p.2 p.2.property
  have hKdisj : Pairwise (Disjoint on fun p => closure (jordanInterior (K p))) := by
    intro p r hpr
    by_cases heq : p.1 = r.1
    · obtain ⟨i, p⟩ := p
      obtain ⟨j, r⟩ := r
      dsimp at heq
      subst j
      apply hd i p.property r.property
      intro h
      apply hpr
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · exact (hdisj heq).mono ((hKinside p).trans subset_closure)
        ((hKinside r).trans subset_closure)
  refine ⟨Fintype.card P, (fun k => K (e.symm k)),
    (fun k => γ (e.symm k).1 (e.symm k).2), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcover hz.1)
    have hzT : q z ∈ T i :=
      ⟨hz, (mem_image_of_mem π (mem_image_of_mem ((↑) : ℂ → Sphere) (subset_closure hzi)))⟩
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hc i hzT)
    refine mem_iUnion.mpr ⟨e ⟨i, ⟨j, hj⟩⟩, ?_⟩
    simpa only [e.symm_apply_apply] using hzj
  · intro i j hij
    exact hKdisj (fun h => hij (e.symm.injective h))
  · intro i
    let p := e.symm i
    obtain ⟨hsm, hemb, hfront, hav⟩ := hcurves p.1 p.2 p.2.property
    exact ⟨(hKinside p).trans (subset_closure.trans (hD p.1).1),
      hsm, hemb, hfront, hav⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FillingDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity
theorem exists_finite_filling_disks
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (J : ℕ → Set Sphere) (hJ : ∀ j, IsClosed (J j))
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (n : ℕ) {A W : Set Sphere}
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hsingle : ∀ j < n, ∀ x ∈ A ∩ J j,
      connectedComponentIn (B ∪ ⋃ k ∈ Finset.range j, J k) x = {x}) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ j < n, j ≠ k →
          Disjoint (frontier (jordanInterior (H i))) ((fun z : ℂ => π (z : Sphere)) ⁻¹' J j) := by
  classical
  induction n generalizing A W with
  | zero =>
    obtain ⟨m, H, γ, hc, hd, hcurves⟩ :=
      exists_finite_smooth_physical_dust_cover hsard hschoenflies G π hπ
        hclosed hsurj hr hB hTD hA hAB hBA hW hAW hinfty hbad
    refine ⟨m, H, γ, hc, hd, ?_⟩
    intro i
    exact ⟨(hcurves i).1, (hcurves i).2.1, (hcurves i).2.2.1,
      (hcurves i).2.2.2.1, (hcurves i).2.2.2.2, 0, by simp⟩
  | succ n ih =>
    let q : ℂ → Sphere := fun z => π (z : Sphere)
    let F : Set Sphere := B ∪ ⋃ k ∈ Finset.range n, J k
    have hF : IsClosed F := hB.union (isClosed_biUnion_finset fun k _ => hJ k)
    obtain ⟨m, H, γ, hcover, hd, hcurves⟩ :=
      exists_grid_stage_contours hsard hschoenflies G π hπ hclosed hsurj hr
        hB hTD hA hAB hBA hW hAW hinfty (hJ n) hF subset_union_left
        (hsingle n (Nat.lt_succ_self n)) hbad
    let U : Set Sphere := ⋃ i, π '' (((↑) : ℂ → Sphere) '' jordanInterior (H i))
    let C : Set Sphere := ⋃ i, π '' (((↑) : ℂ → Sphere) '' closure (jordanInterior (H i)))
    let A' := A \ U
    let W' := W \ (C ∪ J n)
    have hb (i : Fin m) (z : ℂ) (hz : z ∈ frontier (jordanInterior (H i))) :
        (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B :=
      ⟨((hcurves i).2.2.2.2 z hz).1,
        fun h => ((hcurves i).2.2.2.2 z hz).2 (Or.inl h)⟩
    obtain ⟨hA'c, hA'B, hBA', hA'C⟩ :=
      compact_clopen_dust_remainder G π hπ hclosed hsurj hr H hB hA hAB hBA hb
    have hcovered : A ∩ J n ⊆ U :=
      quotient_cover_of_physical_cover π hsurj (fun i => jordanInterior (H i))
        (fun h => hinfty h.1) hcover
    have hA'Jn : Disjoint A' (J n) := remainder_avoids_covered_set hcovered
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (((isCompact_closure_jordanInterior (H i)).image OnePoint.continuous_coe).image hπ).isClosed
    have hW' : IsOpen W' := hW.sdiff (hC.union (hJ n))
    have hA'W' : A' ⊆ W' := by
      intro x hx
      refine ⟨hAW hx.1, ?_⟩
      rintro (hxC | hxJ)
      · exact Set.disjoint_left.mp hA'C hx hxC
      · exact Set.disjoint_left.mp hA'Jn hx hxJ
    obtain ⟨r, K, δ, hcK, hdK, hK⟩ := ih hA'c hA'B hBA' hW' hA'W'
      (fun h => hinfty h.1) (fun j hj x hx => hsingle j (Nat.lt_succ_of_lt hj) x ⟨hx.1.1, hx.2⟩)
    let P := Sum (Fin m) (Fin r)
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    let D : P → ℂ ≃ₜ ℂ := Sum.elim H K
    let η : P → Circle → ℂ := Sum.elim γ δ
    have hDpair : Pairwise (Disjoint on fun p => closure (jordanInterior (D p))) := by
      intro p t hpt
      cases p with
      | inl i =>
        cases t with
        | inl j => exact hd (fun h => hpt (congrArg Sum.inl h))
        | inr j =>
          apply Set.disjoint_left.mpr
          intro z hzi hzj
          have hqC : q z ∈ C := mem_iUnion.mpr ⟨i, _, ⟨z, hzi, rfl⟩, rfl⟩
          exact ((hK j).1 hzj).2 (Or.inl hqC)
      | inr i =>
        cases t with
        | inl j =>
          apply Set.disjoint_left.mpr
          intro z hzi hzj
          have hqC : q z ∈ C := mem_iUnion.mpr ⟨j, _, ⟨z, hzj, rfl⟩, rfl⟩
          exact ((hK i).1 hzi).2 (Or.inl hqC)
        | inr j => exact hdK (fun h => hpt (congrArg Sum.inr h))
    refine ⟨Fintype.card P, (fun i => D (e.symm i)), (fun i => η (e.symm i)), ?_, ?_, ?_⟩
    · intro z hz
      by_cases hzU : q z ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
        have hzi : z ∈ jordanInterior (H i) := by
          rw [← physical_preimage_image_jordanInterior G π hsurj hr (H i)
            (fun w hw => (hb i w hw).1)]
          exact hi
        refine mem_iUnion.mpr ⟨e (Sum.inl i), ?_⟩
        simpa only [e.symm_apply_apply, D, Sum.elim_inl] using hzi
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcK ⟨hz, hzU⟩)
        refine mem_iUnion.mpr ⟨e (Sum.inr i), ?_⟩
        simpa only [e.symm_apply_apply, D, Sum.elim_inr] using hi
    · intro i j hij
      exact hDpair (fun h => hij (e.symm.injective h))
    · intro i
      change closure (jordanInterior (D (e.symm i))) ⊆ q ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (η (e.symm i)) ∧
        Topology.IsEmbedding (η (e.symm i)) ∧
        frontier (jordanInterior (D (e.symm i))) = range (η (e.symm i)) ∧
        (∀ z ∈ frontier (jordanInterior (D (e.symm i))),
          (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ j < n + 1, j ≠ k →
          Disjoint (frontier (jordanInterior (D (e.symm i)))) (q ⁻¹' J j)
      generalize e.symm i = p
      cases p with
      | inl j =>
        dsimp only [D, η, Sum.elim_inl]
        refine ⟨(hcurves j).1, (hcurves j).2.1, (hcurves j).2.2.1,
          (hcurves j).2.2.2.1, hb j, n, ?_⟩
        intro k hk hkn
        apply Set.disjoint_left.mpr
        intro z hz hzk
        apply ((hcurves j).2.2.2.2 z hz).2
        exact Or.inr (mem_iUnion₂.mpr ⟨k,
          Finset.mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn), hzk⟩)
      | inr j =>
        dsimp only [D, η, Sum.elim_inr]
        obtain ⟨hinside, hsm, hemb, hfront, hav, k, hk⟩ := hK j
        refine ⟨(fun z hz => (hinside hz).1), hsm, hemb, hfront, hav, k, ?_⟩
        intro t ht htk
        by_cases htn : t < n
        · exact hk t htn htk
        · have hteq : t = n := by omega
          subst t
          apply Set.disjoint_left.mpr
          intro z hz hzn
          exact (hinside (frontier_subset_closure hz)).2 (Or.inr hzn)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridObstacles ===
section
open Set Function
namespace CircleDomainRigidity
theorem component_finite_grid_eq_singleton
    {X I J : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Fintype I] [Fintype J] [Nonempty J]
    (H : I → J → Set X) (hH : ∀ i j, IsClosed (H i j)) {x : X}
    (hx : x ∈ ⋃ i, ⋃ j, H i j)
    (hunique : ∀ i j k, x ∈ H i j → x ∈ H i k → j = k)
    (hcompat : ∀ (A : Finset I) (k : I → J),
      ¬ (connectedComponentIn (⋃ i ∈ A, H i (k i)) x).Nontrivial) :
    connectedComponentIn (⋃ i, ⋃ j, H i j) x = {x} := by
  classical
  let A : Finset I := Finset.univ.filter (fun i => ∃ j, x ∈ H i j)
  let k : I → J := fun i =>
    if hi : ∃ j, x ∈ H i j then Classical.choose hi else Classical.choice inferInstance
  have hk (i : I) (hi : i ∈ A) : x ∈ H i (k i) := by
    have hi' : ∃ j, x ∈ H i j := (Finset.mem_filter.mp hi).2
    simpa only [k, dif_pos hi'] using Classical.choose_spec hi'
  have hpresent : (⋃ p ∈ (Finset.univ : Finset (I × J)),
      ⋃ (_ : x ∈ H p.1 p.2), H p.1 p.2) = ⋃ i ∈ A, H i (k i) := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨i, j⟩, _, hxij, hyij⟩ := by
        simpa only [mem_iUnion, exists_prop] using hy
      have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hxij⟩⟩
      have heq : j = k i := hunique i j (k i) hxij (hk i hi)
      exact mem_iUnion₂.mpr ⟨i, hi, heq ▸ hyij⟩
    · intro hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨(i, k i), Finset.mem_univ _, mem_iUnion.mpr ⟨hk i hi, hyi⟩⟩
  have hxA : x ∈ ⋃ i ∈ A, H i (k i) := by
    obtain ⟨i, j, hxij⟩ := by simpa only [mem_iUnion] using hx
    have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hxij⟩⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hk i hi⟩
  have hsingle : connectedComponentIn (⋃ i ∈ A, H i (k i)) x = {x} :=
    (Set.not_nontrivial_iff.mp (hcompat A k)).eq_singleton_of_mem
      (mem_connectedComponentIn hxA)
  have hfull : (⋃ p ∈ (Finset.univ : Finset (I × J)), H p.1 p.2) =
      ⋃ i, ⋃ j, H i j := by
    ext y
    simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and, Prod.exists]
  rw [← hfull]
  apply component_finite_union_eq_singleton Finset.univ (fun p : I × J => H p.1 p.2)
    (fun p _ => hH p.1 p.2)
  · rwa [hfull]
  · rwa [hpresent]
theorem component_lower_grid_union_dust_eq_singleton
    {X I J : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Fintype I] [Fintype J] [Nonempty J]
    (H : I → J → Set X) (hH : ∀ i j, IsClosed (H i j))
    {B : Set X} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    {x : X} (hxB : x ∈ B)
    (hunique : ∀ i j k, x ∈ H i j → x ∈ H i k → j = k)
    (hcompat : ∀ (A : Finset I) (k : I → J),
      ¬ (connectedComponentIn (⋃ i ∈ A, H i (k i)) x).Nontrivial) :
    connectedComponentIn ((⋃ i, ⋃ j, H i j) ∪ B) x = {x} := by
  apply component_union_dust_eq_singleton
    (isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite (hH i)))
    hB hTD (Or.inr hxB)
  intro hx
  exact component_finite_grid_eq_singleton H hH hx hunique hcompat
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompatibleFillingDisks ===
section
open Set Function
open scoped Topology Manifold ContDiff
namespace CircleDomainRigidity.FiniteTransfer
public def reciprocalBandLevel {X : Type*} [TopologicalSpace X]
    (G : Set X) (f : X → ℝ) (θ : ℝ) (N : ℕ) (k : Fin (N + 1)) : Set X :=
  {x | (x, ((θ + (k.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) ∈
    circleBandGraph G f}
public def OrderedBandGridCompatibility {X S : Type*} [TopologicalSpace X] {n : ℕ}
    (G : Set X) (f : Fin n → X → ℝ) (θ : Fin n → ℝ) (N : ℕ)
    (A : Set X) (σ : S → X) : Prop :=
  ∀ x ∈ A, x ∉ range σ → ∀ j : Fin n,
    x ∈ ⋃ k, reciprocalBandLevel G (f j) (θ j) N k →
    ∀ I : Finset (Fin n), (∀ i ∈ I, i.val < j.val) → ∀ k : Fin n → Fin (N + 1),
      ¬ (connectedComponentIn
        (⋃ i ∈ I, reciprocalBandLevel G (f i) (θ i) N (k i)) x).Nontrivial
theorem isClosed_reciprocalBandLevel
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {G : Set X} {f : X → ℝ} {M : ℝ} (hf : ∀ x ∈ G, |f x| ≤ M)
    (θ : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    IsClosed (reciprocalBandLevel G f θ N k) :=
  (isCompact_circleBandLevel hf _).isClosed
theorem reciprocal_circle_levels_injective (θ : ℝ) (N : ℕ) :
    Injective (fun k : Fin (N + 1) =>
      ((θ + (k.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) := by
  intro k l hkl
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 _ _).mp hkl
  have hh := reciprocalGridStep_pos N
  have hden := reciprocalGridStep_mul_denominator N
  have hbound (i : Fin (N + 1)) : 0 ≤ (i.val : ℝ) * reciprocalGridStep N ∧
      (i.val : ℝ) * reciprocalGridStep N < 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, ?_⟩
    have hi : (i.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast i.isLt
    nlinarith [mul_pos (sub_pos.mpr hi) hh]
  have hmlo : (-1 : ℤ) < m := by
    have : (-1 : ℝ) < (m : ℝ) := by linarith [(hbound k).1, (hbound l).2]
    exact_mod_cast this
  have hmhi : m < (1 : ℤ) := by
    have : (m : ℝ) < 1 := by linarith [(hbound k).2, (hbound l).1]
    exact_mod_cast this
  have hm0 : m = 0 := by omega
  subst m
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  apply Fin.ext
  have hk : (k.val : ℝ) = (l.val : ℝ) := by nlinarith
  exact_mod_cast hk
theorem reciprocalBandLevel_unique_of_singleton_fiber
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ}
    {θ : ℝ} {N : ℕ} {x : X} {v : ℝ}
    (htrace : {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph G f)} = {v})
    {k l : Fin (N + 1)} (hk : x ∈ reciprocalBandLevel G f θ N k)
    (hl : x ∈ reciprocalBandLevel G f θ N l) : k = l := by
  have hlevel (i : Fin (N + 1)) (hi : x ∈ reciprocalBandLevel G f θ N i) :
      (v : UnitAddCircle) = ((θ + (i.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle) := by
    have hi' : ((θ + (i.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle) ∈
        ((↑) : ℝ → UnitAddCircle) '' {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph G f)} := by
      rw [← circleBandGraph_fiber_eq_image_realFiber]
      exact hi
    rw [htrace] at hi'
    have heq : ((θ + (i.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle) =
        (v : UnitAddCircle) := by
      simpa only [image_singleton, mem_singleton_iff] using hi'
    exact heq.symm
  exact reciprocal_circle_levels_injective θ N ((hlevel k hk).symm.trans (hlevel l hl))
theorem latticeBandIncidence_of_reciprocalBandLevel
    {X : Type*} [TopologicalSpace X] {G : Set X} {f : X → ℝ}
    {θ a b : ℝ} {N : ℕ} {x : X}
    (hband : {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph G f)} = Icc a b)
    {k : Fin (N + 1)} (hk : x ∈ reciprocalBandLevel G f θ N k) :
    θ ∈ latticeBandIncidence (reciprocalGridStep N) a b := by
  have hk' : ((θ + (k.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle) ∈
      ((↑) : ℝ → UnitAddCircle) '' Icc a b := by
    rw [← hband, ← circleBandGraph_fiber_eq_image_realFiber]
    exact hk
  obtain ⟨r, hr, heq⟩ := hk'
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 _ _).mp heq
  refine ⟨(k.val : ℤ) + m * (N + 1), ?_⟩
  have hden : ((N : ℝ) + 1) * reciprocalGridStep N = 1 := by
    simpa only [mul_comm] using reciprocalGridStep_mul_denominator N
  have hval : θ + (((k.val : ℤ) + m * (N + 1) : ℤ) : ℝ) * reciprocalGridStep N = r := by
    push_cast
    calc
      _ = θ + (k.val : ℝ) * reciprocalGridStep N +
          (m : ℝ) * (((N : ℝ) + 1) * reciprocalGridStep N) := by ring
      _ = r := by rw [hden]; simpa only [mul_one] using hm.symm
  exact hval.symm ▸ hr
theorem no_two_flagged_grids_outside_terminals
    {n N : ℕ} {P S X : Type*} [TopologicalSpace X]
    (G : Set X) (f : Fin n → X → ℝ) (σ : S → X)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {r : ℝ | (σ s, r) ∈ intervalFiberHull (clusterGraph G (f i))} =
      Icc (a i s) (b i s))
    {s : S} (hs : s ∉ gridTerminalIndices F (reciprocalGridStep N) pairs a b θ)
    {i j : Fin n} (hij : i ≠ j)
    (hi : σ s ∈ ⋃ k, reciprocalBandLevel G (f i) (θ i) N k)
    (hj : σ s ∈ ⋃ k, reciprocalBandLevel G (f j) (θ j) N k) : False := by
  obtain ⟨p, hp⟩ := hpairs i j hij
  obtain ⟨k, hk⟩ := mem_iUnion.mp hi
  obtain ⟨l, hl⟩ := mem_iUnion.mp hj
  apply hs
  right
  refine ⟨p, ?_⟩
  change θ (pairs p).1 ∈ latticeBandIncidence _ _ _ ∧
    θ (pairs p).2 ∈ latticeBandIncidence _ _ _
  rcases hp with hp | hp
  · rw [hp]
    exact ⟨latticeBandIncidence_of_reciprocalBandLevel (hband i s) hk,
      latticeBandIncidence_of_reciprocalBandLevel (hband j s) hl⟩
  · rw [hp]
    exact ⟨latticeBandIncidence_of_reciprocalBandLevel (hband j s) hl,
      latticeBandIncidence_of_reciprocalBandLevel (hband i s) hk⟩
theorem lower_obstacle_singleton_of_compatible_bands
    {n N : ℕ} {P S X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Set X) (f : Fin n → X → ℝ) (M : Fin n → ℝ)
    (hbounded : ∀ i x, x ∈ G → |f i x| ≤ M i)
    (σ : S → X) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {r : ℝ | (σ s, r) ∈ intervalFiberHull (clusterGraph G (f i))} =
      Icc (a i s) (b i s))
    {B A : Set X} (hB : IsClosed B) (hTD : IsTotallyDisconnected B) (hAB : A ⊆ B)
    (hnoterm : Disjoint A (σ '' gridTerminalIndices F (reciprocalGridStep N) pairs a b θ))
    (hfree : ∀ x ∈ A, x ∉ range σ → ∀ i,
      ∃ v : ℝ, {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph G (f i))} = {v})
    (hcompat : OrderedBandGridCompatibility G f θ N A σ)
    (j : Fin n) {x : X}
    (hx : x ∈ A ∩ ⋃ k, reciprocalBandLevel G (f j) (θ j) N k) :
    connectedComponentIn
      (B ∪ ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k,
        reciprocalBandLevel G (f i) (θ i) N k) x = {x} := by
  let L : Fin n → Fin (N + 1) → Set X := fun i k =>
    reciprocalBandLevel G (f i) (θ i) N k
  have hL (i : Fin n) (k : Fin (N + 1)) : IsClosed (L i k) :=
    isClosed_reciprocalBandLevel (hbounded i) (θ i) N k
  by_cases hflag : x ∈ range σ
  · obtain ⟨s, rfl⟩ := hflag
    have hs : s ∉ gridTerminalIndices F (reciprocalGridStep N) pairs a b θ := by
      intro hs
      exact Set.disjoint_left.mp hnoterm hx.1 ⟨s, hs, rfl⟩
    have hlower : σ s ∉ ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k, L i k := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨hij, hi⟩ := mem_iUnion.mp hi
      exact no_two_flagged_grids_outside_terminals G f σ a b θ pairs hpairs F hband hs
        (fun heq => (ne_of_lt hij) (congrArg Fin.val heq)) hi hx.2
    rw [union_comm]
    apply component_union_dust_eq_singleton
      (isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite
        (fun _ => isClosed_iUnion_of_finite (hL i)))) hB hTD (Or.inr (hAB hx.1))
    exact fun h => (hlower h).elim
  · let e : Fin j.val → Fin n := fun i => ⟨i.val, i.isLt.trans j.isLt⟩
    have heq : (⋃ i : Fin j.val, ⋃ k, L (e i) k) =
        ⋃ i : Fin n, ⋃ (_ : i.val < j.val), ⋃ k, L i k := by
      ext y
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hy⟩
        exact mem_iUnion₂.mpr ⟨e i, i.isLt, hy⟩
      · intro hy
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
        exact mem_iUnion.mpr ⟨⟨i.val, hi⟩, hy⟩
    have hwhole : connectedComponentIn ((⋃ i : Fin j.val, ⋃ k, L (e i) k) ∪ B) x = {x} := by
      apply component_lower_grid_union_dust_eq_singleton (fun i k => L (e i) k)
        (fun i k => hL (e i) k) hB hTD (hAB hx.1)
      · intro i k l hk hl
        obtain ⟨v, hv⟩ := hfree x hx.1 hflag (e i)
        exact reciprocalBandLevel_unique_of_singleton_fiber hv hk hl
      · intro I k hnon
        let k' : Fin n → Fin (N + 1) := fun i => if hi : i.val < j.val then k ⟨i.val, hi⟩ else 0
        have hsmall : ∀ i ∈ I.image e, i.val < j.val := by
          intro i hi
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
          exact r.isLt
        apply hcompat x hx.1 hflag j hx.2 (I.image e) hsmall k'
        apply hnon.mono (connectedComponentIn_mono x ?_)
        intro y hy
        obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
        apply mem_iUnion₂.mpr
        refine ⟨e i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
        simpa only [k', e, dif_pos i.isLt] using hy
    rw [union_comm, ← heq]
    exact hwhole
theorem exists_filling_disks_of_compatible_bands
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {n N : ℕ} {P S : Type*} (U : Set Sphere) (f : Fin n → Sphere → ℝ)
    (M : Fin n → ℝ) (hbounded : ∀ i x, x ∈ U → |f i x| ≤ M i)
    (σ : S → Sphere) (a b : Fin n → S → ℝ) (θ : Fin n → ℝ)
    (pairs : P → Fin n × Fin n)
    (hpairs : ∀ i j : Fin n, i ≠ j → ∃ p, pairs p = (i, j) ∨ pairs p = (j, i))
    (F : Set S)
    (hband : ∀ i s, {r : ℝ | (σ s, r) ∈ intervalFiberHull (clusterGraph U (f i))} =
      Icc (a i s) (b i s))
    {B A W : Set Sphere} (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hA : IsCompact A) (hAB : A ⊆ B) (hBA : IsClosed (B \ A))
    (hW : IsOpen W) (hAW : A ⊆ W) (hinfty : π OnePoint.infty ∉ A)
    (hbad : ∀ p ∈ Gᶜ, π p ∈ B)
    (hnoterm : Disjoint A (σ '' gridTerminalIndices F (reciprocalGridStep N) pairs a b θ))
    (hfree : ∀ x ∈ A, x ∉ range σ → ∀ i,
      ∃ v : ℝ, {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph U (f i))} = {v})
    (hcompat : OrderedBandGridCompatibility U f θ N A σ) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      ((fun z : ℂ => π (z : Sphere)) ⁻¹' A ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      ∀ i, closure (jordanInterior (H i)) ⊆ (fun z : ℂ => π (z : Sphere)) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (H i)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ j : Fin n, j.val ≠ k →
          Disjoint (frontier (jordanInterior (H i)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalBandLevel U (f j) (θ j) N l)) := by
  classical
  let L : Fin n → Set Sphere := fun j => ⋃ k, reciprocalBandLevel U (f j) (θ j) N k
  let J : ℕ → Set Sphere := fun j => if hj : j < n then L ⟨j, hj⟩ else ∅
  have hJ (j : ℕ) : IsClosed (J j) := by
    by_cases hj : j < n
    · simpa only [J, dif_pos hj] using
        (isClosed_iUnion_of_finite (fun k =>
          isClosed_reciprocalBandLevel (hbounded ⟨j, hj⟩) (θ ⟨j, hj⟩) N k))
    · simp only [J, dif_neg hj, isClosed_empty]
  have hlower (j : Fin n) : (⋃ k ∈ Finset.range j.val, J k) =
      ⋃ i : Fin n, ⋃ (_ : i.val < j.val), L i := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      have hkj := Finset.mem_range.mp hk
      have hkn := hkj.trans j.isLt
      exact mem_iUnion₂.mpr ⟨⟨k, hkn⟩, hkj, by simpa only [J, dif_pos hkn] using hx⟩
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr hi,
        by simpa only [J, dif_pos i.isLt] using hx⟩
  have hsingle (j : ℕ) (hj : j < n) (x : Sphere) (hx : x ∈ A ∩ J j) :
      connectedComponentIn (B ∪ ⋃ k ∈ Finset.range j, J k) x = {x} := by
    rw [hlower ⟨j, hj⟩]
    apply lower_obstacle_singleton_of_compatible_bands U f M hbounded σ a b θ pairs
      hpairs F hband hB hTD hAB hnoterm hfree hcompat ⟨j, hj⟩
    simpa only [J, dif_pos hj] using hx
  obtain ⟨m, H, γ, hc, hd, hcurves⟩ := exists_finite_filling_disks hsard hschoenflies
    G π hπ hclosed hsurj hr hB hTD J hJ hbad n hA hAB hBA hW hAW hinfty hsingle
  refine ⟨m, H, γ, hc, hd, ?_⟩
  intro i
  obtain ⟨hi, hsm, hemb, hfront, hb, k, hk⟩ := hcurves i
  refine ⟨hi, hsm, hemb, hfront, hb, k, ?_⟩
  intro j hj
  simpa only [J, dif_pos j.isLt] using hk j.val j.isLt hj
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GeometricCompletion ===
section
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_geometric_completion_for_grid
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    {B C : Set Sphere} (hB : IsClosed B) (hBdef : B = π '' Gᶜ)
    (hTD : IsTotallyDisconnected B) (hC : IsCompact C) (hCG : C ⊆ G)
    (hinfty : OnePoint.infty ∈ C)
    {n N : ℕ} {S : Type*} (U : Set Sphere) (f : Fin n → Sphere → ℝ)
    (M : Fin n → ℝ) (hbounded : ∀ i x, x ∈ U → |f i x| ≤ M i)
    (σ : S → Sphere) (hσB : ∀ s, σ s ∈ B)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ) (F : Set S)
    (hband : ∀ i s, {r : ℝ | (σ s, r) ∈ intervalFiberHull (clusterGraph U (f i))} =
      Icc (a i s) (b i s))
    (hfin : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite)
    (O : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) → Set Sphere)
    (D : PhysicalTerminalDisks G π B (fun s : gridTerminalIndices F (reciprocalGridStep N)
      upperPair a b θ => σ s) O)
    (hDcore : ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (D.H i))) C)
    (hfree : ∀ x ∈ terminalRemainder π B D.H, x ∉ range σ → ∀ i,
      ∃ v : ℝ, {r : ℝ | (x, r) ∈ intervalFiberHull (clusterGraph U (f i))} = {v})
    (hcompat : OrderedBandGridCompatibility U f θ N (terminalRemainder π B D.H) σ) :
    ∃ (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ i j, Disjoint (closure (jordanInterior (D.H i))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) C) ∧
      π ⁻¹' B ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ B) ∧
        ∃ k : ℕ, ∀ i : Fin n, i.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ l, reciprocalBandLevel U (f i) (θ i) N l))) := by
  classical
  let : Fintype (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := hfin.fintype
  have hBC : B ⊆ (π '' C)ᶜ := by
    rw [hBdef]
    exact (quotient_core_safe_open π hπ hC hCG hr).2.1
  obtain ⟨hA, hAB, hBA, hW, hAW, hAinf⟩ :=
    terminal_remainder_safe_region hπ hclosed hsurj hr hB hBC hC hinfty D
  have hpinf (s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) :
      σ s ≠ π OnePoint.infty := by
    intro heq
    exact hBC (hσB s) (heq ▸ (show π OnePoint.infty ∈ π '' C from
      ⟨OnePoint.infty, hinfty, rfl⟩))
  have hnoterm : Disjoint (terminalRemainder π B D.H)
      (σ '' gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨s, hs, hσ⟩
    exact Set.disjoint_left.mp (D.remainder_avoids_indices hsurj hpinf) hx ⟨⟨s, hs⟩, hσ⟩
  obtain ⟨m, H, γ, hcover, hdisj, hcurves⟩ := exists_filling_disks_of_compatible_bands
    hsard hschoenflies G π hπ hclosed hsurj hr U f M hbounded σ a b θ
    upperPair upperPair_covers F hband hB hTD hA hAB hBA hW hAW hAinf
    (fun x hx => hBdef.symm ▸ (show π x ∈ π '' Gᶜ from ⟨x, hx, rfl⟩))
    hnoterm hfree hcompat
  have hsafe := filling_closures_avoid_core_and_terminals D.H H
    (fun j => (hcurves j).1)
  have hfill := spherical_remainder_cover_of_physical_cover D.H H B π hAinf hcover
  have htotal := dust_preimage_covered_of_remainder_cover D.H H G B π hsurj hr
    (fun i z hz => (D.frontier_good i z hz).1) hfill
  refine ⟨m, H, γ, hdisj, hsafe.2, hsafe.1, htotal, ?_,
    completionCore_subset_domain D.H H G B π
      (fun x hx => hBdef.symm ▸ (show π x ∈ π '' Gᶜ from ⟨x, hx, rfl⟩)) htotal, ?_⟩
  · intro x hx hbad
    rcases hbad with ht | hf
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp ht
      exact Set.disjoint_left.mp (hDcore i) ⟨z, subset_closure hz, rfl⟩ hx
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hf
      exact Set.disjoint_left.mp (hsafe.1 j) ⟨z, subset_closure hz, rfl⟩ hx
  · intro j
    exact (hcurves j).2
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.CompletedChart ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem isClosed_realChartDomain {Q : Set Sphere} (hQ : IsClosed Q) :
    IsClosed (realChartDomain Q) :=
  hQ.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
@[simp] theorem realChartDomain_union (G H : Set Sphere) :
    realChartDomain (G ∪ H) = realChartDomain G ∪ realChartDomain H := rfl
@[simp] theorem realChartDomain_sphericalCore (K : Set (ℝ × ℝ)) :
    realChartDomain (sphericalCore K) = K := by
  ext x
  change ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ sphericalCore K ↔ x ∈ K
  simp only [coe_mem_sphericalCore, ContinuousLinearEquiv.apply_symm_apply]
@[simp] theorem realChartDomain_sphericalDiskUnion {I : Type*} (H : I → ℂ ≃ₜ ℂ) :
    realChartDomain (sphericalDiskUnion H) = ⋃ i, realJordanInterior (H i) := by
  ext x
  change ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ sphericalDiskUnion H ↔ _
  rw [coe_mem_sphericalDiskUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, Complex.equivRealProdCLM.symm x, hi,
      Complex.equivRealProdCLM.apply_symm_apply x⟩
  · intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
    refine ⟨i, ?_⟩
    simpa only [← hzx, ContinuousLinearEquiv.symm_apply_apply] using hz
theorem isClosed_real_completedRegion {I : Type*} (T : I → ℂ ≃ₜ ℂ) :
    IsClosed (realChartDomain (completedRegion T)) :=
  isClosed_realChartDomain (isOpen_sphericalDiskUnion T).isClosed_compl
theorem real_completedRegion_subset_extension
    {I J : Type*} (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (G B : Set Sphere) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion H) :
    realChartDomain (completedRegion T) ⊆ realChartDomain G ∪ ⋃ j, realJordanInterior (H j) := by
  have hsub : realChartDomain (completedRegion T) ⊆ realChartDomain (G ∪ sphericalDiskUnion H) :=
    preimage_mono (completedRegion_subset_extension_domain T H G B π hbad hcover)
  simpa only [realChartDomain_union, realChartDomain_sphericalDiskUnion] using hsub
theorem real_core_avoids_filling
    {J : Type*} {K : Set (ℝ × ℝ)} {C : Set Sphere} (H : J → ℂ ≃ₜ ℂ)
    (hKC : sphericalCore K ⊆ C)
    (hHC : ∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) C) :
    ∀ x ∈ K, ∀ j, x ∉ realJordanInterior (H j) := by
  intro x hx j hj
  obtain ⟨z, hz, rfl⟩ := hj
  exact Set.disjoint_left.mp (hHC j) ⟨z, subset_closure hz, rfl⟩
    (hKC ((coe_mem_sphericalCore K z).mpr hx))
theorem real_boundary_in_domain_and_plateau
    {J : Type*} {G : Set Sphere} (H : J → ℂ ≃ₜ ℂ) (χ : (ℝ × ℝ) → ℝ)
    (hG : ∀ j z, z ∈ frontier (jordanInterior (H j)) → (z : Sphere) ∈ G)
    (hHC : ∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) (cutoffCore χ)) :
    ∀ j z, z ∈ frontier (jordanInterior (H j)) →
      Complex.equivRealProdCLM z ∈ realChartDomain G ∩ interior {x | χ x = 1} := by
  intro j z hz
  refine ⟨?_, boundary_in_one_plateau_of_disjoint_cutoffCore (H j) χ (hHC j) z hz⟩
  simpa only [realChartDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hG j z hz
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothRealSphereMaps ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem IsSmoothSphereAt.contDiffAt_sphereRealMap
    {f : Sphere → Sphere} {x : ℝ × ℝ}
    (hf : IsSmoothSphereAt f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere))
    (hfinite : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    ContDiffAt ℝ ∞ (sphereRealMap f) x := by
  let p : Sphere := ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere)
  have hd : ContDiffAt ℝ ∞ (sphereLocalMap f p) (Complex.equivRealProdCLM.symm x) := by
    simpa only [p, chart_coe_self] using hf.2
  have hc := Complex.equivRealProdCLM.contDiff.contDiffAt.comp x
    (hd.comp x Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
  have heq : sphereRealMap f =
      Complex.equivRealProdCLM ∘ sphereLocalMap f p ∘ Complex.equivRealProdCLM.symm := by
    funext y
    simp only [sphereRealMap, sphereLocalMap, p, chart, chartSymm,
      OnePoint.coe_ne_infty, ite_false, hfinite, Function.comp_apply]
  simpa only [heq] using hc
theorem coe_finiteCoord {p : Sphere} (hp : p ≠ OnePoint.infty) :
    ((finiteCoord p : ℂ) : Sphere) = p := CannonMobius.coe_coordinate hp
theorem sphereRealMap_mem
    {f : Sphere → Sphere} {U V : Set Sphere} (hf : MapsTo f U V)
    {x : ℝ × ℝ} (hx : x ∈ realChartDomain U)
    (hfinite : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    sphereRealMap f x ∈ realChartDomain V := by
  change ((Complex.equivRealProdCLM.symm (sphereRealMap f x) : ℂ) : Sphere) ∈ V
  simpa only [sphereRealMap, ContinuousLinearEquiv.symm_apply_apply,
    coe_finiteCoord hfinite] using hf hx
theorem sphereRealMap_left_inverse
    {f fi : Sphere → Sphere} {U : Set Sphere}
    (hl : ∀ p ∈ U, fi (f p) = p)
    {x : ℝ × ℝ} (hx : x ∈ realChartDomain U)
    (hfinite : f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty) :
    sphereRealMap fi (sphereRealMap f x) = x := by
  simp only [sphereRealMap, ContinuousLinearEquiv.symm_apply_apply,
    coe_finiteCoord hfinite, hl _ hx, finiteCoord_coe,
    ContinuousLinearEquiv.apply_symm_apply]
theorem isOpen_realChartDomain {U : Set Sphere} (hU : IsOpen U) : IsOpen (realChartDomain U) :=
  hU.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
namespace IsSmoothSphereEquivalence
variable {f fi : Sphere → Sphere} {U V : Set Sphere}
variable (h : IsSmoothSphereEquivalence f fi U V)
variable (hU : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
include h hU hfix
theorem inverse_fixes_infty : fi OnePoint.infty = OnePoint.infty := by
  simpa only [hfix] using h.left_inv OnePoint.infty hU
theorem infty_mem_target : OnePoint.infty ∈ V := hfix ▸ h.mapsTo hU
theorem finite_inv {z : ℂ} (hz : (z : Sphere) ∈ V) : fi (z : Sphere) ≠ OnePoint.infty :=
  finite_image_of_fixes_infty h.symm.bijOn.injOn (h.infty_mem_target hU hfix)
    (h.inverse_fixes_infty hU hfix) hz
theorem finite_forward {z : ℂ} (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ OnePoint.infty :=
  finite_image_of_fixes_infty h.bijOn.injOn hU hfix hz
theorem real_bijOn : BijOn (sphereRealMap f) (realChartDomain U) (realChartDomain V) := by
  refine ⟨fun x hx => sphereRealMap_mem h.mapsTo hx (h.finite_forward hU hfix hx),
    sphereRealMap_injOn h.bijOn.injOn (fun _ hx => hx)
      (fun _ hx => h.finite_forward hU hfix hx), ?_⟩
  intro y hy
  have hyfin := h.finite_inv hU hfix hy
  exact ⟨sphereRealMap fi y, sphereRealMap_mem h.mapsTo_inv hy hyfin,
    sphereRealMap_left_inverse h.right_inv hy hyfin⟩
theorem real_left_inv {x : ℝ × ℝ} (hx : x ∈ realChartDomain U) :
    sphereRealMap fi (sphereRealMap f x) = x :=
  sphereRealMap_left_inverse h.left_inv hx (h.finite_forward hU hfix hx)
theorem real_right_inv {y : ℝ × ℝ} (hy : y ∈ realChartDomain V) :
    sphereRealMap f (sphereRealMap fi y) = y :=
  sphereRealMap_left_inverse h.right_inv hy (h.finite_inv hU hfix hy)
theorem real_smooth {x : ℝ × ℝ} (hx : x ∈ realChartDomain U) :
    ContDiffAt ℝ ∞ (sphereRealMap f) x :=
  (h.smooth _ hx).contDiffAt_sphereRealMap (h.finite_forward hU hfix hx)
theorem real_smooth_inv {y : ℝ × ℝ} (hy : y ∈ realChartDomain V) :
    ContDiffAt ℝ ∞ (sphereRealMap fi) y :=
  (h.smooth_inv _ hy).contDiffAt_sphereRealMap (h.finite_inv hU hfix hy)
theorem real_image_eq {O : Set (ℝ × ℝ)} (hO : O ⊆ realChartDomain U) :
    sphereRealMap f '' O = realChartDomain V ∩ (sphereRealMap fi) ⁻¹' O := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h.real_bijOn hU hfix).mapsTo (hO hx), by
      change sphereRealMap fi (sphereRealMap f x) ∈ O
      rwa [h.real_left_inv hU hfix (hO hx)]⟩
  · rintro ⟨hy, hiy⟩
    exact ⟨sphereRealMap fi y, hiy, h.real_right_inv hU hfix hy⟩
theorem isOpen_real_image (hV : IsOpen V) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOU : O ⊆ realChartDomain U) : IsOpen (sphereRealMap f '' O) := by
  rw [h.real_image_eq hU hfix hOU]
  exact (show ContinuousOn (sphereRealMap fi) (realChartDomain V) from
    fun y hy => (h.real_smooth_inv hU hfix hy).continuousAt.continuousWithinAt).isOpen_inter_preimage
      (isOpen_realChartDomain hV) hO
end IsSmoothSphereEquivalence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ExteriorSeparation ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem IsSmoothSphereEquivalence.isOpen_image
    {f fi : Sphere → Sphere} {U V : Set Sphere} (hf : IsSmoothSphereEquivalence f fi U V)
    (hV : IsOpen V) {S : Set Sphere} (hS : IsOpen S) (hSU : S ⊆ U) : IsOpen (f '' S) := by
  have heq : f '' S = V ∩ fi ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hf.mapsTo (hSU hx), ?_⟩
      change fi (f x) ∈ S
      rwa [hf.left_inv x (hSU hx)]
    · rintro ⟨hy, hiy⟩
      exact ⟨fi y, hiy, hf.right_inv y hy⟩
  rw [heq]
  have hc : ContinuousOn fi V := fun y hy => (hf.smooth_inv y hy).1.continuousWithinAt
  exact hc.isOpen_inter_preimage hV hS
theorem connected_set_subset_image_of_boundary_avoidance
    {f fi : Sphere → Sphere} {U V E S A : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hE : IsCompact E) (hEU : E ⊆ U) (hS : IsOpen S) (hSE : S ⊆ E)
    (hA : IsPreconnected A) (hmeet : (A ∩ f '' S).Nonempty)
    (havoid : Disjoint A (f '' (E \ S))) : A ⊆ f '' S := by
  have hES : f '' S ⊆ f '' E := image_mono hSE
  have hclosed : IsClosed (f '' E) := (hE.image_of_continuousOn
    (fun x hx => (hf.smooth x (hEU hx)).1.continuousWithinAt)).isClosed
  have hcover : A ⊆ f '' S ∪ (f '' E)ᶜ := by
    intro y hy
    by_cases he : y ∈ f '' E
    · obtain ⟨x, hx, rfl⟩ := he
      by_cases hs : x ∈ S
      · exact Or.inl ⟨x, hs, rfl⟩
      · exact (Set.disjoint_left.mp havoid hy ⟨x, ⟨hx, hs⟩, rfl⟩).elim
    · exact Or.inr he
  have hdisj : Disjoint (f '' S) (f '' E)ᶜ := by
    exact disjoint_compl_right.mono_left hES
  exact hA.subset_left_of_subset_union (hf.isOpen_image hV hS (hSE.trans hEU))
    hclosed.isOpen_compl hdisj hcover hmeet
theorem sphere_exterior_subset_image
    {f fi : Sphere → Sphere} {U V : Set Sphere} (hf : IsSmoothSphereEquivalence f fi U V)
    (hV : IsOpen V) {r L : ℝ} (_hr : 0 < r) (hL : 0 ≤ L)
    (hEU : ((((↑) : ℂ → Sphere) '' Metric.ball 0 r)ᶜ) ⊆ U)
    (hfix : f OnePoint.infty = OnePoint.infty)
    (hboundary : ∀ z : ℂ, ‖z‖ = r → f (z : Sphere) ∈
      ((↑) : ℂ → Sphere) '' Metric.closedBall 0 L) :
    ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 L)ᶜ) ⊆
      f '' ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 r)ᶜ) := by
  let E : Set Sphere := (((↑) : ℂ → Sphere) '' Metric.ball 0 r)ᶜ
  let S : Set Sphere := (((↑) : ℂ → Sphere) '' Metric.closedBall 0 r)ᶜ
  let A : Set Sphere := (((↑) : ℂ → Sphere) '' Metric.closedBall 0 L)ᶜ
  have hE : IsCompact E := (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl.isCompact
  have hS : IsOpen S := ((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hSE : S ⊆ E := compl_subset_compl.mpr (image_mono Metric.ball_subset_closedBall)
  have hinfS : OnePoint.infty ∈ S := by simp [S]
  have hmeet : (A ∩ f '' S).Nonempty := by
    refine ⟨OnePoint.infty, ?_, OnePoint.infty, hinfS, hfix⟩
    simp [A]
  apply connected_set_subset_image_of_boundary_avoidance hf hV hE hEU hS hSE
    (isConnected_sphere_exterior_closedBall (0 : ℂ) hL).isPreconnected hmeet
  apply Set.disjoint_left.mpr
  rintro y hy ⟨x, hx, rfl⟩
  cases x using OnePoint.rec with
  | infty => exact hx.2 hinfS
  | coe z =>
    have hnlo : r ≤ ‖z‖ := by
      have hz : z ∉ Metric.ball (0 : ℂ) r := by
        intro hz
        exact hx.1 ⟨z, hz, rfl⟩
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    have hnhi : ‖z‖ ≤ r := by
      have hz : (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 r :=
        not_not.mp hx.2
      obtain ⟨w, hw, hwz⟩ := hz
      have heq : w = z := OnePoint.coe_injective hwz
      simpa only [heq, Metric.mem_closedBall, dist_zero_right] using hw
    exact hy (hboundary z (le_antisymm hnhi hnlo))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedUniformBounds ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem normalized_model_uniform_bound
    (harea : ExteriorCoefficientAreaTheorem)
    {f fi : Sphere → Sphere} {U V : Set Sphere} (heq : IsSmoothSphereEquivalence f fi U V)
    (hV : IsOpen V) {R : ℝ} (hR : 0 < R)
    (hsource : ((((↑) : ℂ → Sphere) '' Metric.ball 0 R)ᶜ) ⊆ U)
    (hf : IsConformalOn f ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 R)ᶜ))
    (hnorm : IsPrincipalNormalized f) :
    (∀ p ∈ Vᶜ, p ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 (3 * R)) ∧
      ∀ z : ℂ, (z : Sphere) ∈ U → ‖z‖ ≤ 4 * R →
        f (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 (5 * R) := by
  have hinf : OnePoint.infty ∈ U := hsource (by simp)
  have hfinite (z : ℂ) (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ OnePoint.infty :=
    heq.finite_forward hinf hnorm.1 hz
  let F : ℂ → ℂ := fun z => finiteCoord (f (z : Sphere))
  have hF : DifferentiableOn ℂ F {z | R < ‖z‖} := by
    intro z hz
    change R < ‖z‖ at hz
    have hzExt : (z : Sphere) ∈ ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 R)ᶜ) := by
      simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall,
        dist_zero_right, mem_compl_iff, not_le] using hz
    obtain ⟨_, d, _, hd⟩ := hf z hzExt
    have hzU : (z : Sphere) ∈ U := hsource (by
      simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
        dist_zero_right, mem_compl_iff, not_lt] using hz.le)
    have he : (fun w => chart (f (z : Sphere)) (f (chartSymm (z : Sphere) w))) = F := by
      funext w
      simp only [chart, hfinite z hzU, ite_false, chartSymm_coe_apply, F]
    rw [he, chart_coe_self] at hd
    exact hd.differentiableAt.differentiableWithinAt
  have hFi : InjOn F {z | R < ‖z‖} := by
    intro z hz w hw he
    have hzU : (z : Sphere) ∈ U := hsource (by
      simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
        dist_zero_right, mem_compl_iff, not_lt] using hz.le)
    have hwU : (w : Sphere) ∈ U := hsource (by
      simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
        dist_zero_right, mem_compl_iff, not_lt] using hw.le)
    apply OnePoint.coe_injective
    apply heq.bijOn.injOn hzU hwU
    calc
      f (z : Sphere) = ((F z : ℂ) : Sphere) := (coe_finiteCoord (hfinite z hzU)).symm
      _ = ((F w : ℂ) : Sphere) := congrArg ((↑) : ℂ → Sphere) he
      _ = f (w : Sphere) := coe_finiteCoord (hfinite w hwU)
  have hb : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ R :=
    harea.scaled_exterior_bound hR hF hFi hnorm.2
  have hEU : ((((↑) : ℂ → Sphere) '' Metric.ball 0 (2 * R))ᶜ) ⊆ U := by
    apply Subset.trans _ hsource
    exact compl_subset_compl.mpr (image_mono (Metric.ball_subset_ball (by linarith)))
  have hboundary : ∀ z : ℂ, ‖z‖ = 2 * R →
      f (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 (3 * R) := by
    intro z hz
    have hzU : (z : Sphere) ∈ U := hEU (by
      simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
        dist_zero_right, mem_compl_iff, not_lt] using hz.ge)
    refine ⟨F z, ?_, coe_finiteCoord (hfinite z hzU)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖F z‖ ≤ ‖F z - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
      _ ≤ 3 * R := by linarith [hb z hz.ge]
  have hexterior := sphere_exterior_subset_image heq hV (by linarith : 0 < 2 * R)
    (by positivity : 0 ≤ 3 * R) hEU hnorm.1 hboundary
  constructor
  · intro p hp
    by_contra houtside
    obtain ⟨x, hx, rfl⟩ := hexterior houtside
    exact hp (heq.mapsTo (hEU (compl_subset_compl.mpr
      (image_mono Metric.ball_subset_closedBall) hx)))
  · intro z hzU hzn
    refine ⟨F z, ?_, coe_finiteCoord (hfinite z hzU)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : 2 * R ≤ ‖z‖
    · calc
        ‖F z‖ ≤ ‖F z - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
        _ ≤ 5 * R := by linarith [hb z hz]
    · have hsmall : f (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 (3 * R) := by
        by_contra hout
        obtain ⟨x, hx, hfx⟩ := hexterior hout
        have hxU : x ∈ U := hEU (compl_subset_compl.mpr
          (image_mono Metric.ball_subset_closedBall) hx)
        have hxeq : x = (z : Sphere) := heq.bijOn.injOn hxU hzU hfx
        rw [hxeq] at hx
        have hn : 2 * R < ‖z‖ := by
          simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall,
            dist_zero_right, mem_compl_iff, not_le] using hx
        exact hz hn.le
      obtain ⟨w, hw, hwz⟩ := hsmall
      have he : w = F z := by
        apply OnePoint.coe_injective
        exact hwz.trans (coe_finiteCoord (hfinite z hzU)).symm
      rw [Metric.mem_closedBall, dist_zero_right, he] at hw
      linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MarkedDiskLimits ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_marked_disk_parameter_limits
    {B : Type*} [Countable B] {L : ℝ}
    (c : ℕ → B → ℂ) (r : ℕ → B → ℝ)
    (hc : ∀ n b, ‖c n b‖ ≤ L) (hr : ∀ n b, r n b ∈ Icc 0 L) :
    ∃ (s : ℕ → ℕ) (c₀ : B → ℂ) (r₀ : B → ℝ),
      StrictMono s ∧ (∀ b, ‖c₀ b‖ ≤ L ∧ r₀ b ∈ Icc 0 L) ∧
      (∀ b, Tendsto (fun n => c (s n) b) atTop (𝓝 (c₀ b))) ∧
      (∀ b, Tendsto (fun n => r (s n) b) atTop (𝓝 (r₀ b))) := by
  let P : Set (B → ℂ × ℝ) := pi univ (fun _ => closedBall (0 : ℂ) L ×ˢ Icc 0 L)
  have hP : IsCompact P := isCompact_univ_pi fun _ => (isCompact_closedBall 0 L).prod isCompact_Icc
  let v : ℕ → B → ℂ × ℝ := fun n b => (c n b, r n b)
  have hv : ∀ n, v n ∈ P := by
    intro n b _
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hc n b, hr n b⟩
  obtain ⟨v₀, hv₀, s, hs, hlim⟩ := hP.tendsto_subseq hv
  refine ⟨s, fun b => (v₀ b).1, fun b => (v₀ b).2, hs, ?_, ?_, ?_⟩
  · intro b
    have hb := hv₀ b (mem_univ b)
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hb.1, hb.2⟩
  · intro b
    exact (continuous_fst.tendsto (v₀ b)).comp (tendsto_pi_nhds.mp hlim b)
  · intro b
    exact (continuous_snd.tendsto (v₀ b)).comp (tendsto_pi_nhds.mp hlim b)
theorem closedBall_eq_affine_image {r : ℝ} (hr : 0 ≤ r) (c : ℂ) :
    closedBall c r = (fun u : ℂ => c + r • u) '' closedBall 0 1 := by
  rw [← affinity_unitClosedBall hr c]
  change (fun z : ℂ => c + z) '' ((fun u : ℂ => r • u) '' closedBall 0 1) = _
  rw [image_image]
theorem exists_closedBall_point_dist_le
    {c d x : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x ∈ closedBall c r) :
    ∃ y ∈ closedBall d s, dist x y ≤ dist c d + |r - s| := by
  rw [closedBall_eq_affine_image hr c] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨d + s • u, ?_, ?_⟩
  · rw [closedBall_eq_affine_image hs d]
    exact mem_image_of_mem _ hu
  · have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have heq : c + r • u - (d + s • u) = (c - d) + (r - s) • u := by
      rw [sub_smul]
      abel
    calc
      dist (c + r • u) (d + s • u) = ‖(c - d) + (r - s) • u‖ := by
        rw [dist_eq_norm, heq]
      _ ≤ ‖c - d‖ + ‖(r - s) • u‖ := norm_add_le _ _
      _ ≤ dist c d + |r - s| := by
        rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
        nlinarith [abs_nonneg (r - s)]
theorem hausdorffDist_closedBall_le_parameters
    {c d : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    hausdorffDist (closedBall c r) (closedBall d s) ≤ dist c d + |r - s| := by
  refine hausdorffDist_le_of_mem_dist (by positivity)
    (fun _ hx => exists_closedBall_point_dist_le hr hs hx) ?_
  intro y hy
  simpa only [dist_comm d c, abs_sub_comm s r] using
    exists_closedBall_point_dist_le (d := c) hs hr hy
theorem tendsto_hausdorffDist_closedBall
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hlim : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n => hausdorffDist (closedBall (c n) (r n)) (closedBall c₀ r₀))
      atTop (𝓝 0) := by
  have hb : Tendsto (fun n => dist (c n) c₀ + |r n - r₀|) atTop (𝓝 0) := by
    simpa only [dist_self, sub_self, abs_zero, add_zero] using
      (hc.dist (tendsto_const_nhds (x := c₀))).add
        ((hlim.sub (tendsto_const_nhds (x := r₀))).abs)
  exact squeeze_zero (fun _ => hausdorffDist_nonneg)
    (fun n => hausdorffDist_closedBall_le_parameters (hr n) hr₀) hb
theorem exists_marked_disk_hausdorff_limits
    {B : Type*} [Countable B] {L : ℝ}
    (c : ℕ → B → ℂ) (r : ℕ → B → ℝ)
    (hc : ∀ n b, ‖c n b‖ ≤ L) (hr : ∀ n b, r n b ∈ Icc 0 L) :
    ∃ (s : ℕ → ℕ) (c₀ : B → ℂ) (r₀ : B → ℝ),
      StrictMono s ∧ (∀ b, ‖c₀ b‖ ≤ L ∧ r₀ b ∈ Icc 0 L) ∧
      ∀ b, Tendsto (fun n => hausdorffDist (closedBall (c (s n) b) (r (s n) b))
        (closedBall (c₀ b) (r₀ b))) atTop (𝓝 0) := by
  obtain ⟨s, c₀, r₀, hs, hb, hclim, hrlim⟩ :=
    exists_marked_disk_parameter_limits c r hc hr
  exact ⟨s, c₀, r₀, hs, hb, fun b => tendsto_hausdorffDist_closedBall
    (fun n => (hr (s n) b).1) (hb b).2.1 (hclim b) (hrlim b)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskCoordinates ===
section
open Set Function
open scoped ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
theorem fractional_norm_square_identity (a b c d z : ℂ) :
    ‖((Complex.normSq a - Complex.normSq c : ℝ) : ℂ) * z + (conj a * b - conj c * d)‖ ^ 2 -
      ‖a * d - b * c‖ ^ 2 =
      (Complex.normSq a - Complex.normSq c) * (‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem fractional_norm_region_eq_closedBall
    (a b c d : ℂ) (hA : 0 < Complex.normSq a - Complex.normSq c) :
    {z : ℂ | ‖a * z + b‖ ≤ ‖c * z + d‖} =
      Metric.closedBall (-(conj a * b - conj c * d) / ((Complex.normSq a - Complex.normSq c : ℝ) : ℂ))
        (‖a * d - b * c‖ / (Complex.normSq a - Complex.normSq c)) := by
  let A : ℝ := Complex.normSq a - Complex.normSq c
  let B : ℂ := conj a * b - conj c * d
  have hA' : 0 < A := hA
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hnA : ‖(A : ℂ)‖ = A := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA']
  ext z
  change ‖a * z + b‖ ≤ ‖c * z + d‖ ↔ dist z (-B / (A : ℂ)) ≤ ‖a * d - b * c‖ / A
  have he : (A : ℂ) * z + B = (A : ℂ) * (z - -B / (A : ℂ)) := by field_simp; ring
  have hid := fractional_norm_square_identity a b c d z
  change ‖(A : ℂ) * z + B‖ ^ 2 - ‖a * d - b * c‖ ^ 2 =
    A * (‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2) at hid
  have hnorm : ‖(A : ℂ) * z + B‖ = A * dist z (-B / (A : ℂ)) := by
    rw [he, norm_mul, hnA, dist_eq_norm]
  rw [le_div_iff₀ hA, mul_comm (dist z (-B / (A : ℂ))) A, ← hnorm]
  constructor
  · intro h
    have hsq : ‖a * z + b‖ ^ 2 ≤ ‖c * z + d‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hp := mul_nonpos_of_nonneg_of_nonpos hA'.le (sub_nonpos.mpr hsq)
    linarith
  · intro h
    have hsq : ‖(A : ℂ) * z + B‖ ^ 2 ≤ ‖a * d - b * c‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    have hdif : ‖a * z + b‖ ^ 2 ≤ ‖c * z + d‖ ^ 2 := by nlinarith [hA']
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdif
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m8 : Prop := Continuous OAI.CannonMobius.inv
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m8
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 => h a0 a1 a2 a3 a4 a5 a6 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
