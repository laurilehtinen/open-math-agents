import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R3_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Summable ===
section
section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
lemma FinPlace.summable_absNorm {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).mul_left (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (fun v => Real.rpow_nonneg (by positivity) _) fun S =>
    le_trans ?_ (h.sum_le_tsum (S.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-s)) ?_) ?_
  · intro v hv
    rw [← (Finset.mem_filter.mp hv).2, v.absNorm_eq]
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr v.resPrime.property.pos)
      (Nat.cast_le.mpr (Nat.le_self_pow v.f_pos.ne' _)) (neg_nonpos.mpr (zero_le_one.trans hs.le))
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
        (card_pPlaces_le K (p w)))) (by positivity)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Integration ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.RProd
open scoped RestrictedProduct ENNReal
variable {ι : Type*} {X : ι → Type*}
lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  have hf : {i | ¬ P i}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS i hi
  by_contra h'
  exact hi (hS (hf.mem_toFinset.mpr h'))
variable [∀ i, MeasurableSpace (X i)]
section Projective
variable {A : ∀ i, Set (X i)}
def block (S : Finset ι) (x : Πʳ i, [X i, A i]) : (i : S) → X i := fun i => x i
def slice (S : Finset ι) : Set (Πʳ i, [X i, A i]) := {x | ∀ i ∉ S, x i ∈ A i}
variable [MeasurableSpace (Πʳ i, [X i, A i])]
structure Projective (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop where
  slice (S : Finset ι) : MeasurableSet (slice (A := A) S)
  eventually : ∀ᶠ S in atTop,
    MeasurePreserving (block S) (μ.restrict (RProd.slice S)) (.pi (fun i => ν i))
variable {μ : Measure (Πʳ i, [X i, A i])} {ν : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (ν i)] {k : Type*} [RCLike k]
lemma Projective.integral [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k)
    (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hp : Multipliable (fun i => ∫ x, ‖f i x‖ ∂ν i)) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    HasProd (fun i => ∫ x, f i x ∂ν i) (∫ x, F x ∂μ) ∧
    HasProd (fun i => ∫ x, ‖f i x‖ ∂ν i) (∫ x, ‖F x‖ ∂μ) := by
  intro F
  have e : ∀ᶠ S in atTop,
      IntegrableOn F (RProd.slice S) μ ∧
      (∫ x in RProd.slice S, F x ∂μ) = (∏ i ∈ S, ∫ x, f i x ∂ν i) ∧
      (∫ x in RProd.slice S, ‖F x‖ ∂μ) = ∏ i ∈ S, ∫ x, ‖f i x‖ ∂ν i := by
    filter_upwards [h.eventually, eventually_outside he] with S hm he'
    let g (x : (i : S) → X i) := ∏ i : S, f i (x i)
    have hg : Integrable g (.pi fun i => ν i) :=
      .fintype_prod_dep fun i => hf i
    have eq : F =ᵐ[μ.restrict (RProd.slice S)] fun x => g (block S x) := by
      filter_upwards [ae_restrict_mem (h.slice S)] with x hx
      refine Eq.trans ?_ (S.prod_attach fun i => f i (x i)).symm
      refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
      by_contra hi'
      exact hi (he' i hi' _ (hx i hi'))
    refine ⟨((hm.integrable_comp hg.1).mpr hg).congr eq.symm, ?_, ?_⟩
    · rw [integral_congr_ae eq, ← integral_map hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.1), hm.map_eq]
      exact (integral_fintype_prod_eq_prod fun i : S => f i).trans
        (S.prod_attach fun i => ∫ x, f i x ∂ν i)
    · have eq' : (fun x => ‖F x‖) =ᵐ[μ.restrict (RProd.slice S)] fun x => ‖g (block S x)‖ :=
        eq.mono fun _ h' => congrArg norm h'
      rw [integral_congr_ae eq', ← integral_map (f := fun y => ‖g y‖) hm.measurable.aemeasurable
        (hm.map_eq.symm ▸ hg.norm.1), hm.map_eq]
      simp_rw [g, norm_prod]
      exact (integral_fintype_prod_eq_prod fun (i : S) x => ‖f i x‖).trans
        (S.prod_attach fun i => ∫ x, ‖f i x‖ ∂ν i)
  have hc : AECover μ atTop RProd.slice :=
    ⟨.of_forall fun x => eventually_outside x.2, h.slice⟩
  have hfi : Integrable F μ := by
    obtain ⟨I, hI⟩ := hp
    refine hc.integrable_of_integral_norm_tendsto I (fun S => ?_) ?_
    · obtain ⟨T, hT, hST⟩ := (e.and (eventually_ge_atTop S)).exists
      exact hT.1.mono_set fun _ hx i hi => hx i (mt (@hST i) hi)
    · exact hI.congr' (e.mono fun _ hS => hS.2.2.symm)
  exact ⟨hfi,
    (hc.integral_tendsto_of_countably_generated hfi).congr' (e.mono fun _ hS => hS.2.1),
    (hc.integral_tendsto_of_countably_generated hfi.norm).congr' (e.mono fun _ hS => hS.2.2)⟩
lemma Projective.integral_basic [Countable ι] (h : Projective μ ν)
    (f : ∀ i, X i → k) (hf : ∀ i, Integrable (f i) (ν i))
    (he : ∀ᶠ i in cofinite, MeasurableSet (A i) ∧ ν i (A i) = 1 ∧
        f i = (A i).indicator fun _ => 1) :
    let F (x : Πʳ i, [X i, A i]) := ∏ᶠ i, f i (x i)
    Integrable F μ ∧
    (∫ x, F x ∂μ) = (∏ᶠ i, ∫ x, f i x ∂ν i) ∧
    (∫ x, ‖F x‖ ∂μ) = ∏ᶠ i, ∫ x, ‖f i x‖ ∂ν i := by
  have hn : ∀ᶠ i in cofinite, (∫ x, ‖f i x‖ ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, norm_indicator_eq_indicator_norm, integral_indicator ha, Measure.real, hv]
  have hp : ∀ᶠ i in cofinite, (∫ x, f i x ∂ν i) = 1 := by
    filter_upwards [he] with i ⟨ha, hv, hi⟩
    simp [hi, integral_indicator ha, Measure.real, hv]
  obtain ⟨hi, h1, h2⟩ := h.integral f hf
    (he.mono fun i he x hx => by rw [he.2.2, indicator_of_mem hx])
    (multipliable_of_hasFiniteMulSupport hn)
  exact ⟨hi, h1.tprod_eq.symm.trans (tprod_eq_finprod hp),
    h2.tprod_eq.symm.trans (tprod_eq_finprod hn)⟩
end Projective
section Haar
lemma invariant_eq_haar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 1) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.haarMeasure_unique k).trans
    ((congrArg (· • Measure.haarMeasure k) he).trans (ν.haarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, Group (X i)] [∀ i, IsTopologicalGroup (X i)]
  {A : ∀ i, Subgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
def Normalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 1) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_haar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsHaarMeasure ∧ Normalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 1 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).one_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (1 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (1 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.haarMeasure k, Measure.IsHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.haarMeasure k k = r
    rw [Measure.haarMeasure_self, mul_one]
lemma slice_mul_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsMulLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 1, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).one_mem⟩
  have he : (y * ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i * z i ∈ _ ↔ _
    rw [show y i = 1 from dif_neg hi, one_mul]
  have he' : (x * ·) ∘ block S = block S ∘ (y * ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_mul_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_mul x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_haar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsMulLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : Normalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_mul_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_haar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end Haar
section AddHaar
lemma invariant_eq_addHaar {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (μ ν : Measure G) [μ.IsAddLeftInvariant] [ν.IsAddHaarMeasure]
    (B : Set G) (hc : IsCompact B) (hn : B ∈ 𝓝 0) (he : μ B = ν B) : μ = ν := by
  have hi : (interior B).Nonempty := ⟨_, mem_interior_iff_mem_nhds.mpr hn⟩
  have := μ.isAddHaarMeasure_of_isCompact_nonempty_interior B hc hi
    (he.symm ▸ (ν.measure_pos_of_mem_nhds hn).ne')
    (he.symm ▸ hc.measure_lt_top (μ := ν) |>.ne)
  let k : TopologicalSpace.PositiveCompacts G := ⟨⟨B, hc⟩, hi⟩
  exact (μ.addHaarMeasure_unique k).trans
    ((congrArg (· • Measure.addHaarMeasure k) he).trans (ν.addHaarMeasure_unique k).symm)
variable [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, AddGroup (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  {A : ∀ i, AddSubgroup (X i)}
  [Fact (∀ i, IsOpen (A i : Set (X i)))]
  [MeasurableSpace (Πʳ i, [X i, A i])] [BorelSpace (Πʳ i, [X i, A i])]
def AddNormalized (μ : Measure (Πʳ i, [X i, A i])) (ν : ∀ i, Measure (X i)) : Prop :=
  ∃ B : ∀ i, Set (X i), (∀ i, IsCompact (B i)) ∧ (∀ i, B i ∈ 𝓝 0) ∧
    (∀ᶠ i in cofinite, B i = A i) ∧ μ (RProd.pi B) = ∏ᶠ i, ν i (B i)
omit [∀ i, BorelSpace (X i)] in
lemma exists_normalized_addHaar [∀ i, LocallyCompactSpace (X i)]
    (hc : ∀ᶠ i in cofinite, IsCompact (A i : Set (X i)))
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure] :
    ∃ μ : Measure (Πʳ i, [X i, A i]), μ.IsAddHaarMeasure ∧ AddNormalized μ ν := by
  have ho : ∀ i, IsOpen (A i : Set (X i)) := Fact.out
  have this (i) : ∃ B : Set (X i), IsCompact B ∧ B ∈ 𝓝 0 ∧
      (IsCompact (A i : Set (X i)) → B = A i) := by
    by_cases hi : IsCompact (A i : Set (X i))
    · exact ⟨_, hi, (ho i).mem_nhds (A i).zero_mem, fun _ => rfl⟩
    obtain ⟨B, hB, hn⟩ := exists_compact_mem_nhds (0 : X i)
    exact ⟨_, hB, hn, fun h => (hi h).elim⟩
  choose B hcB hn he using this
  have he' : ∀ᶠ i in cofinite, B i = A i := hc.mono he
  have hg : RProd.pi B ∈ 𝓝 (0 : Πʳ i, [X i, A i]) :=
    RProd.mem_nhds_pi ho hn (he'.mono fun _ h => h.ge)
  let k : TopologicalSpace.PositiveCompacts (Πʳ i, [X i, A i]) :=
    ⟨⟨_, RProd.isCompact_pi ho hcB (he'.mono fun _ h => h.le)⟩,
      ⟨_, mem_interior_iff_mem_nhds.mpr hg⟩⟩
  let r := ∏ᶠ i, ν i (B i)
  refine ⟨r • Measure.addHaarMeasure k, Measure.IsAddHaarMeasure.smul _ ?_ ?_, B, hcB, hn, he', ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => ((ν i).measure_pos_of_mem_nhds (hn i)).ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => (hcB i).measure_lt_top.ne)
  · change r * Measure.addHaarMeasure k k = r
    rw [Measure.addHaarMeasure_self, mul_one]
lemma slice_add_invariant (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (S : Finset ι) :
    ((μ.restrict (slice S)).map (block S)).IsAddLeftInvariant := by
  have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
    measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
  have hs : MeasurableSet (slice (A := fun i => (A i : Set (X i))) S) :=
    (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  refine ⟨fun x => ?_⟩
  let y : Πʳ i, [X i, A i] :=
    ⟨fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0, by
      filter_upwards [show (S : Set ι)ᶜ ∈ cofinite by simp] with i hi
      rw [dif_neg (show i ∉ S from hi)]
      exact (A i).zero_mem⟩
  have he : (y + ·) ⁻¹' slice S = slice S := by
    ext z
    apply forall₂_congr
    intro i hi
    change y i + z i ∈ _ ↔ _
    rw [show y i = 0 from dif_neg hi, zero_add]
  have he' : (x + ·) ∘ block S = block S ∘ (y + ·) := by
    have : x = block S y := Eq.symm (funext fun i => dif_pos i.property)
    rw [this]; rfl
  have h := (measurePreserving_add_left μ y).restrict_preimage hs
  rw [he] at h
  rw [Measure.map_map (measurable_const_add x) hm, he',
    ← Measure.map_map hm h.measurable, h.map_eq]
variable [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
  [∀ i, LocallyCompactSpace (X i)]
lemma projective_of_addHaar (μ : Measure (Πʳ i, [X i, A i])) [μ.IsAddLeftInvariant]
    (ν : ∀ i, Measure (X i)) [∀ i, (ν i).IsAddHaarMeasure]
    (hν : ∀ᶠ i in cofinite, ν i (A i) = 1) (h : AddNormalized μ ν) :
    Projective μ ν where
  slice _ := (RestrictedProduct.isOpen_forall_imp_mem Fact.out).measurableSet
  eventually := by
    obtain ⟨B, hc, hn, he, hB⟩ := h
    filter_upwards [eventually_outside hν, eventually_outside he] with S hv hs
    have hm : Measurable (block (A := fun i => (A i : Set (X i))) S) :=
      measurable_pi_iff.mpr fun i => (RestrictedProduct.continuous_eval _).measurable
    have := slice_add_invariant μ S
    have hC := isCompact_univ_pi (s := fun i : S => B i) (fun i => hc _)
    refine ⟨hm, invariant_eq_addHaar _ _ _ hC ?_ ?_⟩
    · rw [nhds_pi]
      exact pi_mem_pi (finite_univ) (fun i _ => hn _)
    have hpre : (block S) ⁻¹' (univ.pi fun i : S => B i) ∩ slice S =
        RProd.pi (A := fun i => (A i : Set (X i))) B := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩ i
        by_cases hi : i ∈ S
        · exact hx ⟨i, hi⟩ trivial
        rw [hs i hi]; exact hx' i hi
      · intro hx
        refine ⟨fun i _ => hx _, fun i hi => ?_⟩
        exact (hs i hi).le (hx _)
    rw [Measure.map_apply hm hC.measurableSet,
      Measure.restrict_apply (hm hC.measurableSet), hpre, hB, Measure.pi_pi]
    refine Eq.trans ?_ (S.prod_attach fun i => ν i (B i)).symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
    by_contra h'
    exact hi (by dsimp only; rw [hs i h', hv i h'])
end AddHaar
end OAI.NumberTheory.Transcendence.Arith.RProd
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mero ===
section
section
open Filter Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {f g : ℂ → ℂ} {x : ℂ}
lemma mero_eq_on {U : Set ℂ} (hc : IsPreconnected U) (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hx : x ∈ U) (h : f =ᶠ[𝓝[≠] x] g)
    {y} (hy : y ∈ U) : f =ᶠ[𝓝[≠] y] g := by
  suffices e : meromorphicOrderAt (f-g) y = ⊤ by
    simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using meromorphicOrderAt_eq_top_iff.mp e
  by_contra n
  exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hc hy hx n
    (meromorphicOrderAt_eq_top_iff.mpr (by simpa only [Pi.sub_apply, sub_eq_zero, EventuallyEq] using h))
lemma mero_eq (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g :=
  mero_eq_on isPreconnected_univ hf hg (mem_univ _) h (mem_univ _)
lemma mero_eval (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (h : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  ((hf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp h).eq_of_nhds
lemma meroNF_ext (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f = g := by
  funext y
  exact mero_eval (hf (mem_univ y)) (hg (mem_univ y))
    (mero_eq hf.meromorphicOn hg.meromorphicOn h y)
lemma mero_analytic (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
    (h : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ f x :=
  hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((meromorphicOrderAt_congr h).symm ▸ hg.meromorphicOrderAt_nonneg)
lemma codiscrete_iff (p : ℂ → Prop) :
    (∀ᶠ z in codiscrete ℂ, p z) ↔ ∀ x, ∀ᶠ z in 𝓝[≠] x, p z := by
  change {z | p z} ∈ codiscreteWithin univ ↔ ∀ x, {z | p z} ∈ 𝓝[≠] x
  simp [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
lemma mero_extend (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[codiscrete ℂ] g :=
  (codiscrete_iff _).mpr (mero_eq hf hg h)
lemma mero_at (h : f =ᶠ[codiscrete ℂ] g) (x) : f =ᶠ[𝓝[≠] x] g :=
  (codiscrete_iff _).mp h x
lemma mero_nonzero (hf : MeromorphicOn f univ) (h : meromorphicOrderAt f x ≠ ⊤) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_iff _).mpr fun y =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf _ (mem_univ y))).mp
      (hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ y) h)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Positive ===
section
noncomputable section
open Set Filter
open scoped ComplexOrder Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
abbrev Ray := Ioi (1:ℝ)
def term (c : ℂ) (q : ℝ) : Ray → ℂ :=
  fun x => c * (q ^ (-(x:ℝ)) : ℝ)
def cone : AddSubmonoid (Ray → ℂ) :=
  (AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}).topologicalClosure
variable {f g : Ray → ℂ}
lemma cone_closed : IsClosed (cone : Set (Ray → ℂ)) :=
  AddSubmonoid.isClosed_topologicalClosure _
lemma term_mem {c : ℂ} {q : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) : term c q ∈ cone := by
  apply AddSubmonoid.le_topologicalClosure
  exact AddSubmonoid.subset_closure ⟨_,_,hc,hq,rfl⟩
lemma cone_induction (P : (Ray → ℂ) → Prop) (hc : IsClosed {f | P f}) (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (ht : ∀ c q, 0 ≤ c → 1 ≤ q → P (term c q)) (hf : f ∈ cone) : P f := by
  let S := AddSubmonoid.closure {f | ∃ c q, 0 ≤ c ∧ 1 ≤ q ∧ term c q = f}
  change f ∈ closure (S : Set (Ray → ℂ)) at hf
  refine closure_minimal ?_ hc hf
  intro g hg
  refine AddSubmonoid.closure_induction (motive := fun x _ => P x)
    ?_ hz (fun x y _ _ => ha x y) hg
  rintro _ ⟨c,q,hc,hq,rfl⟩
  exact ht _ _ hc hq
lemma cone_nonneg (hf : f ∈ cone) (x) : 0 ≤ f x := by
  refine cone_induction (fun f => 0 ≤ f x) (isClosed_le continuous_const (continuous_apply x))
    le_rfl (fun _ _ => add_nonneg) ?_ hf
  intro c q hc hq
  exact mul_nonneg hc (by positivity)
lemma cone_const {c : ℂ} (hc : 0 ≤ c) : (fun _ => c) ∈ cone := by
  rw [show (fun _ => c) = term c 1 by ext x; simp [term]]
  exact term_mem hc le_rfl
lemma cone_mul (hf : f ∈ cone) (hg : g ∈ cone) : f * g ∈ cone := by
  refine cone_induction (fun f => f * g ∈ cone)
    (cone_closed.preimage (continuous_id.mul continuous_const)) (by simp)
    (fun x y hx hy => by rw [add_mul]; exact cone.add_mem hx hy) ?_ hf
  intro c q hc hq
  refine cone_induction (fun g => term c q * g ∈ cone)
    (cone_closed.preimage (continuous_const.mul continuous_id)) (by simp)
    (fun x y hx hy => by rw [mul_add]; exact cone.add_mem hx hy) ?_ hg
  intro d p hd hp
  convert term_mem (mul_nonneg hc hd) (one_le_mul_of_one_le_of_one_le hq hp) using 1
  ext x
  simp only [Pi.mul_apply, term, Real.mul_rpow (by positivity : 0 ≤ q) (by positivity : 0 ≤ p),
    Complex.ofReal_mul]
  ring
def ringCone : Subsemiring (Ray → ℂ) where
  toAddSubmonoid := cone
  one_mem' := cone_const zero_le_one
  mul_mem' := cone_mul
lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Ray → ℂ}
    (ht : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hf : ∀ᶠ i in l, F i ∈ ringCone) :
    f ∈ ringCone :=
  cone_closed.mem_of_tendsto (tendsto_pi_nhds.mpr ht) hf
lemma geometric (hf : f ∈ ringCone) (hn : ∀ x, ‖f x‖ < 1) :
    (fun x => (1 - f x)⁻¹) ∈ ringCone := by
  refine limit (F := fun S => ∑ n ∈ S, f ^ n) (l := (atTop : Filter (Finset ℕ))) ?_
    (Eventually.of_forall fun S => ringCone.sum_mem fun n _ => ringCone.pow_mem hf n)
  intro x
  simp only [Finset.sum_apply, Pi.pow_apply]
  exact hasSum_geometric_of_norm_lt_one (hn x)
lemma difference (hf : f ∈ cone) {h : ℝ} (hh : 0 ≤ h) (g : Ray → Ray)
    (hg : ∀ x, (g x:ℝ) = x + h) : (fun x => f x - f (g x)) ∈ cone := by
  refine cone_induction (fun f => (fun x => f x - f (g x)) ∈ cone) ?_ ?_ ?_ ?_ hf
  · exact cone_closed.preimage (f := fun (f : Ray → ℂ) x => f x - f (g x)) (by fun_prop)
  · simpa only [Pi.zero_apply, sub_self] using! cone.zero_mem
  · intro a b ha hb
    convert cone.add_mem ha hb using 1
    ext x; simp only [Pi.add_apply]; ring
  · intro c q hc hq
    have hn : 0 ≤ c * (1 - (q ^ (-h) : ℝ)) :=
      mul_nonneg hc (sub_nonneg.mpr (by
        exact_mod_cast Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hh)))
    convert term_mem hn hq using 1
    ext x
    simp only [term, hg, neg_add, Real.rpow_add (by positivity : 0 < q), Complex.ofReal_mul]
    ring
variable {F : ℂ → ℂ}
lemma neg_deriv (hF : (fun x : Ray => F x) ∈ cone) (hd : Differentiable ℂ F) :
    (fun x : Ray => -deriv F x) ∈ cone := by
  refine limit (l := 𝓝[>] (0:ℝ)) (F := fun h x => h⁻¹ • (F x - F ((x:ℝ) + h : ℝ))) ?_ ?_
  · intro x
    simpa only [← smul_neg, neg_sub] using
      (hd x).hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact cone_mul (cone_const (by positivity))
      (difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))
lemma alternating (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (n : ℕ) :
    (fun x : Ray => (-1)^n * iteratedDeriv n F x) ∈ cone := by
  have ha (n) : Differentiable ℂ (iteratedDeriv n F) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => simpa using! hF
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using neg_deriv (F := fun x => (-1)^n * iteratedDeriv n F x) ih ((ha n).const_mul _)
lemma zero_ne (hF : (fun x : Ray => F x) ∈ ringCone) (hd : Differentiable ℂ F) (hn : F 2 ≠ 0) :
    F 0 ≠ 0 := by
  let two : Ray := ⟨2,show (1:ℝ) < 2 by norm_num⟩
  have ha (n) : 0 ≤ (-1)^n * iteratedDeriv n F 2 := by
    simpa [two] using cone_nonneg (alternating hF hd n) two
  have hpos : 0 < F 2 := lt_of_le_of_ne (by simpa using ha 0) (Ne.symm hn)
  exact (hpos.trans_le (hd.apply_le_of_iteratedDeriv_alternating
    (fun n _ => ha n) (show (0:ℂ) ≤ 2 by norm_num))).ne'
end OAI.NumberTheory.Transcendence.Arith.Thesis.Landau
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Dual ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter Topology NumberField
section Algebraic
variable {A B : Type*} [CommGroup A] [Finite A] [Group B]
lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩
lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this
lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩
end Algebraic
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def ann (U : Subgroup G) : Subgroup (Char G) where
  carrier := {χ | U ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    rintro χ ψ (h : U ≤ χ.ker) (k : U ≤ ψ.ker) g hg
    rw [mem_ker, mul_apply, mem_ker _ |>.mp (h hg), mem_ker _ |>.mp (k hg), mul_one]
  inv_mem' := by
    rintro χ (h : U ≤ χ.ker) g hg
    rw [mem_ker, inv_apply, mem_ker _ |>.mp (h hg), inv_one]
lemma mem_ann {U : Subgroup G} {χ : Char G} : χ ∈ ann U ↔ U ≤ χ.ker := Iff.rfl
variable {U : Subgroup G} [U.Normal]
def dualIncl (h : IsOpen (U : Set G)) (ψ : G ⧸ U →* (↥qbar)ˣ) : ann U :=
  let φ := (Units.coeHom _).comp (ψ.comp (QuotientGroup.mk' U))
  have hle : U ≤ φ.ker := fun g hg => by
    change ((ψ g : (↥qbar)ˣ) : qbar) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, Units.val_one]
  ⟨⟨φ, Subgroup.isOpen_mono hle h⟩, hle⟩
def dualEquiv (h : IsOpen (U : Set G)) : (G ⧸ U →* (↥qbar)ˣ) ≃* ann U where
  toFun := dualIncl h
  map_mul' _ _ := Subtype.ext (Char.ext fun _ => rfl)
  invFun χ := QuotientGroup.lift U χ.val.toUnits
    (by rw [ker_toUnits]; exact χ.prop)
  left_inv ψ := MonoidHom.ext fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Units.ext rfl
  right_inv _ := Subtype.ext (Char.ext fun _ => rfl)
variable [IsMulCommutative (G ⧸ U)] [U.FiniteIndex]
open scoped IsMulCommutative
lemma card_ann (h : IsOpen (U : Set G)) : Nat.card (ann U) = U.index := by
  rw [← Nat.card_congr (dualEquiv h).toEquiv]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ U) qbar
lemma separates (h : IsOpen (U : Set G)) {g : G} (hg : g ∉ U) :
    ∃ χ : Char G, U ≤ χ.ker ∧ χ g ≠ 1 := by
  have hg' : (g : G ⧸ U) ≠ 1 := mt (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar hg'
  exact ⟨(dualIncl h ψ).val, (dualIncl h ψ).prop, fun he => hψ (Units.ext he)⟩
end Char
namespace Char
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
lemma pow_of_ker_le {χ ψ : Char G} (h : χ.ker.FiniteIndex) (hle : χ.ker ≤ ψ.ker) :
    ∃ n : ℕ, χ ^ n = ψ := by
  have hc : IsCyclic (G ⧸ χ.ker) := χ.isCyclic_quotient h
  let A := ann χ.ker
  let a : A := ⟨χ,mem_ann.mpr le_rfl⟩
  have ha : orderOf a = Nat.card A := by
    rw [← orderOf_injective A.subtype A.subtype_injective]
    exact (χ.orderOf_eq h).trans (card_ann χ.isOpen_ker).symm
  have hpos : 0 < Nat.card A := by rw [card_ann χ.isOpen_ker]; exact Nat.pos_of_ne_zero h.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hall : Subgroup.zpowers a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ha])
  have hb : (⟨ψ,hle⟩ : A) ∈ Subgroup.zpowers a := hall.ge (Subgroup.mem_top _)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr hb
  exact ⟨n, congrArg Subtype.val hn⟩
end Char
namespace Char
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {U : Subgroup A} [U.FiniteIndex]
lemma card_ann' (h : IsOpen (U : Set A)) : Nat.card (ann U) = U.index := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact card_ann h
lemma separates' (h : IsOpen (U : Set A)) {x : A} (hx : x ∉ U) :
    ∃ χ : Char A, U ≤ χ.ker ∧ χ x ≠ 1 := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact separates h hx
end Char
namespace Hecke
variable {K : Type*} [Field K] [NumberField K]
def ann (U : Subgroup (Idele K)) : Subgroup (Hecke K) :=
  (Char.ann U).comap toCharHom
lemma mem_ann {U : Subgroup (Idele K)} {ψ : Hecke K} :
    ψ ∈ ann U ↔ U ≤ ψ.ker := Iff.rfl
variable {U : Subgroup (Idele K)}
def annEquiv (hd : Idele.diag.range ≤ U) : ann U ≃* Char.ann U where
  toFun ψ := ⟨ψ.val.toChar, ψ.prop⟩
  invFun χ := ⟨⟨χ.val, fun x => (Char.mem_ann.mp χ.prop) (hd ⟨x,rfl⟩)⟩, χ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
variable [U.FiniteIndex]
lemma card_ann (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U) :
    Nat.card (ann U) = U.index :=
  (Nat.card_congr (annEquiv hd).toEquiv).trans (Char.card_ann' h)
lemma separates (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U)
    {x : Idele K} (hne : x ∉ U) :
    ∃ ψ : Hecke K, U ≤ ψ.ker ∧ ψ x ≠ 1 := by
  obtain ⟨χ,hχ,hx⟩ := Char.separates' h hne
  exact ⟨((annEquiv hd).symm ⟨χ,hχ⟩).val, hχ, hx⟩
end Hecke
namespace Char
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable [CompactSpace A] [TotallyDisconnectedSpace A]
lemma mem_of_chars {S : Subgroup A} (hS : IsClosed (S : Set A))
    {x : A} (hx : ∀ χ : Char A, S ≤ χ.ker → χ x = 1) :
    x ∈ S := by
  have he : S = sInf {N : Subgroup A | IsOpen (N : Set A) ∧ S ≤ N} :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨S,hS⟩
  rw [he, Subgroup.mem_sInf]
  rintro U ⟨hU,hle⟩
  by_contra hn
  have := QuotientGroup.discreteTopology_iff.mpr hU
  have : Finite (A ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨χ,hχ,hx'⟩ := separates' hU hn
  exact hx' (hx χ (hle.trans hχ))
lemma eq_of_chars {x y : A} (h : ∀ χ : Char A, χ x = χ y) : x = y := by
  rw [← div_eq_one, ← Subgroup.mem_bot]
  apply mem_of_chars
  · exact isClosed_singleton
  · intro χ _
    rw [map_div, h, div_self (χ.ne_zero _)]
end Char
section Simultaneous
variable {A G : Type*} [CommGroup A] [Group G]
lemma simultaneous_finite [Finite A] (e : G →* A →* (↥qbar)ˣ)
    (y : A →* (↥qbar)ˣ) (hy : ∀ a, (∀ x, e x a = 1) → y a = 1) : y ∈ e.range := by
  have : Finite (A →* (↥qbar)ˣ) := by
    apply (Nat.card_pos_iff.mp _).2
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos
  have : HasEnoughRootsOfUnity (↥qbar) (Monoid.exponent (A →* (↥qbar)ˣ)) := by
    rw [Monoid.exponent_eq_of_mulEquiv (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A qbar).some]
    infer_instance
  rw [← CommGroup.forall_monoidHom_apply_eq_one_iff qbar]
  intro φ hφ
  rw [← CommGroup.apply_monoidHomMonoidHomEquiv]
  exact hy _ fun x => by rw [CommGroup.apply_monoidHomMonoidHomEquiv]; exact hφ _ ⟨x,rfl⟩
variable [TopologicalSpace G] [IsTopologicalGroup G]
lemma simultaneous (hA : ∀ a : A, 0 < orderOf a) (e : A →* Char G)
    (hk : ∃ s : Set G, IsCompact s ∧ ∀ x, ∃ x' ∈ s, ∀ a, e a x' = e a x)
    (y : A →* qbar) (hy : ∀ a, (∀ x, e a x = 1) → y a = 1) :
    ∃ x, ∀ a, e a x = y a := by
  obtain ⟨s,hs,hk⟩ := hk
  suffices (s ∩ ⋂ a, {x | e a x = y a}).Nonempty by
    obtain ⟨x,-,hx⟩ := this
    exact ⟨x, Set.mem_iInter.mp hx⟩
  apply hs.inter_iInter_nonempty _ fun a => isClosed_eq (e a).continuous continuous_const
  intro i
  let T := Subgroup.closure (i : Set A)
  have : Finite T := CommGroup.finite_of_fg_isMulTorsion _ (fun t => orderOf_pos_iff.mp (by
    rw [← orderOf_injective T.subtype T.subtype_injective]
    exact hA _))
  let φ : G →* T →* (↥qbar)ˣ :=
    MonoidHom.flip
      { toFun := fun a => (e a).toUnits
        map_one' := MonoidHom.ext fun _ => Units.ext (by simp)
        map_mul' := fun a b => MonoidHom.ext fun _ => Units.ext (by simp) }
  obtain ⟨x,hx⟩ := simultaneous_finite φ (y.toHomUnits.domRestrict T)
    (fun a ha => Units.ext (hy a (fun x => congrArg Units.val (ha x))))
  obtain ⟨z,hz,hzx⟩ := hk x
  refine ⟨z, hz, Set.mem_iInter₂.mpr (fun a ha => ?_)⟩
  let t : T := ⟨a, Subgroup.subset_closure ha⟩
  have ht := congrArg Units.val (DFunLike.congr_fun hx t)
  exact (hzx a).trans ht
end Simultaneous
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Density ===
section
noncomputable section
open Filter Topology Set NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith.PrimeDensity
open CFT
universe u
variable {K : Type u} [Field K] [NumberField K]
def weight (s : ℝ) (v : FinPlace K) : ℝ :=
  (v.asIdeal.absNorm : ℝ) ^ (-s)
structure HasMean (f : FinPlace K → ℂ) (x : ℂ) : Prop where
  summable {s : ℝ} : 1 < s → Summable (fun v => f v * weight s v)
  tendsto : Tendsto (fun s => (∑' v, f v * weight s v) / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 x)
lemma summable_weight {s : ℝ} (hs : 1 < s) :
    Summable (weight (K := K) s) :=
  FinPlace.summable_absNorm K hs
private lemma q_ge (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)
private lemma q_pos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) :=
  lt_of_lt_of_le (by norm_num) (q_ge v)
lemma weight_pos (s : ℝ) (v : FinPlace K) : 0 < weight s v :=
  Real.rpow_pos_of_pos (q_pos v) _
lemma weight_anti (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    weight s v ≤ weight t v :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v)) (neg_le_neg h)
private lemma weight_cont (v : FinPlace K) :
    Continuous (weight · v) :=
  continuous_const.rpow continuous_id'.neg (fun _ => Or.inl (q_pos v).ne')
namespace HasMean
variable {f g : FinPlace K → ℂ} {x y : ℂ}
lemma unique (hf : HasMean f x) (hg : HasMean f y) : x = y :=
  tendsto_nhds_unique hf.tendsto hg.tendsto
lemma zero : HasMean (fun _ : FinPlace K => (0 : ℂ)) 0 := by
  constructor
  · simp
  · simp
lemma add (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun v => f v + g v) (x + y) := by
  constructor
  · intro s hs
    simp_rw [add_mul]
    exact (hf.summable hs).add (hg.summable hs)
  · refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [add_mul, (hf.summable hs).tsum_add (hg.summable hs), add_div]
lemma const_mul (hf : HasMean f x) (c : ℂ) :
    HasMean (fun v => c * f v) (c * x) := by
  constructor
  · intro s hs
    simp_rw [mul_assoc]
    exact (hf.summable hs).mul_left _
  · simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using hf.tendsto.const_mul c
lemma sum {ι : Type*} (t : Finset ι)
    {F : ι → FinPlace K → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ t, HasMean (F i) (L i)) :
    HasMean (fun v => ∑ i ∈ t, F i v) (∑ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end HasMean
private lemma approach_one : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
lemma scale_tendsto : Tendsto (fun s : ℝ => - Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approach_one.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (sub_pos.mpr (show 1 < s from hs) : 0 < s - 1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)
private lemma div_scale {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using h.mul (tendsto_inv_atTop_zero.comp scale_tendsto).ofReal
private lemma weight_bound (z : ℂ) (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖z * weight s v‖ ≤ ‖z * weight t v‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ v).le]
  exact mul_le_mul_of_nonneg_left (weight_anti _ h) (norm_nonneg _)
lemma hasMean_zero {f : FinPlace K → ℂ}
    (h : Summable (fun v => f v * weight 1 v)) :
    HasMean f 0 := by
  constructor
  · intro s hs
    exact h.norm.of_norm_bounded fun v => weight_bound _ _ hs.le
  · refine div_scale (c := ∑' v, f v * weight 1 v) ?_
    refine tendsto_tsum_of_dominated_convergence h.norm (fun v => ?_) ?_
    · exact tendsto_const_nhds.mul (((weight_cont v).tendsto 1).comp approach_one).ofReal
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun _ => weight_bound _ _ (le_of_lt hs)
lemma HasMean.of_sub {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : Summable (fun v => (g v - f v) * weight 1 v)) :
    HasMean g x := by
  simpa using (hasMean_zero (f := fun v => g v - f v) h').add h
lemma HasMean.congr {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : f =ᶠ[cofinite] g) :
    HasMean g x := by
  apply h.of_sub
  apply summable_zero.of_norm_bounded_eventually
  filter_upwards [h'] with _ hv
  simp [hv]
lemma HasMean.frequently {f : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x) (hx : x ≠ 0) :
    ∃ᶠ v in cofinite, f v ≠ 0 := by
  by_contra! hf
  exact hx ((h.congr hf).unique HasMean.zero)
lemma pullback_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {f : FinPlace K → ℝ} (hn : ∀ v, 0 ≤ f v) (hf : Summable f) :
    let g := f ∘ FinPlace.comap (algebraMap K L)
    Summable g ∧ ∑' w, g w ≤ Module.finrank K L * ∑' v, f v := by
  intro g
  let i := algebraMap K L
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap i)
  let F v := ∑' w : FinPlace.Above i v, g w
  have h (v : FinPlace K) : F v ≤ Module.finrank K L * f v := by
    unfold F
    simp_rw [show ∀ w : FinPlace.Above i v, g w = f v from fun w => congrArg f w.prop]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    rw [Nat.cast_le, Fintype.card_congr (FinPlace.aboveEquiv i v),
      ← Place.sum_relDeg K L (Place.fin v), ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Place.relDeg_pos ..
  have hs : Summable F :=
    (hf.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) h
  have hg : Summable (fun x => g (e x)) :=
    (summable_sigma_of_nonneg (fun _ => hn _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq g, hg.tsum_sigma, ← tsum_mul_left]
  exact hs.tsum_le_tsum h (hf.mul_left _)
lemma HasMean.degreeOne {f : FinPlace K → ℂ} {x : ℂ}
    (h : HasMean f x) (hb : ∀ w, ‖f w‖ ≤ 1) :
    HasMean (fun w => if w.deg = 1 then f w else 0) x := by
  let i := algebraMap ℚ K
  apply h.of_sub
  refine (pullback_bound K (K := ℚ) (fun v => (weight_pos 2 v).le)
    (summable_weight (by norm_num))).1.of_norm_bounded_eventually ?_
  filter_upwards [FinPlace.eventually_relE i] with w he
  let v := w.comap i
  change _ ≤ weight 2 v
  split_ifs with hd
  · simpa using (weight_pos 2 v).le
  rw [zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  refine le_trans (mul_le_of_le_one_left (weight_pos _ _).le (hb _)) ?_
  have hdeg : w.deg = w.relF i := by
    change (Place.fin w).deg = _
    rw [Place.deg_eq (FinPlace.over_ (i := i) rfl), Place.rat_deg, one_mul,
      FinPlace.relDeg_fin, he, one_mul]
  have hl : 2 ≤ w.relF i := by
    rw [← hdeg]
    exact lt_of_le_of_ne (show 1 ≤ w.deg from w.deg_pos) (Ne.symm hd)
  rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl), Nat.cast_pow,
    ← Real.rpow_natCast_mul (q_pos v).le, mul_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v))
    (neg_le_neg (by exact_mod_cast hl))
open Complex in
private lemma log_limit {F : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn F (Ioi a)) {z : ℂ}
    (hz : z ≠ 0) (h : Tendsto (fun s => exp (F s)) (𝓝[>] a) (𝓝 z)) :
    ∃ c, Tendsto F (𝓝[>] a) (𝓝 c) := by
  let u s := exp (F s) / z
  have h1 : Tendsto u (𝓝[>] a) (𝓝 1) := by simpa [hz] using h.div_const z
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  let g s := F s - log (u s)
  have cg : ContinuousOn g (Ioo a b) :=
    let fc := hc.mono (Ioo_subset_Ioi_self : Ioo a b ⊆ _)
    fc.sub ((fc.cexp.div_const _).clog fun _ hs => hb hs)
  have sub : g '' Ioo a b ⊆ exp ⁻¹' {z} := by
    rintro _ ⟨s, -, rfl⟩
    change exp (F s - log (exp (F s) / z)) = z
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hz), div_div_cancel₀ (exp_ne_zero _)]
  have singleton := (countable_singleton z).preimage_cexp.isTotallyDisconnected _
    sub (isPreconnected_Ioo.image _ cg)
  change a < b at hab
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  refine ⟨_, ((h1.clog one_mem_slitPlane).add_const (g s₀)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  rw [singleton (mem_image_of_mem _ hs₀) (mem_image_of_mem _ hs)]
  simp [g]
open Complex in
private lemma log_order_limit {F E : ℝ → ℂ} (hc : ContinuousOn F (Ioi 1))
    {c : ℂ} (he : Tendsto E (𝓝[>] 1) (𝓝 c)) {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = ↑(-m))
    (h : ∀ s : ℝ, 1 < s → exp (F s) = L s * exp (E s)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  obtain ⟨g, cg, nz, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G s := F s + m * (Real.log (s - 1) : ℂ)
  have cG : ContinuousOn G (Ioi 1) :=
    hc.add (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_id.sub continuousOn_const).log
        fun _ hs => (sub_pos.mpr hs).ne')))
  have hG : Tendsto (fun s => exp (G s)) (𝓝[>] 1) (𝓝 (g 1 * exp c)) := by
    have t : Tendsto (ofReal) (𝓝[>] 1) (𝓝 1) := by simpa using approach_one.ofReal
    have u : Tendsto (ofReal) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
    refine ((cg.continuousAt.tendsto.comp t).mul he.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin, u.eventually hg] with s (hs : 1 < s) hgs
    dsimp [G]
    rw [exp_add, h s hs, hgs, smul_eq_mul, exp_int_mul,
      ← ofReal_exp, Real.exp_log (sub_pos.mpr hs), ofReal_sub, ofReal_one, zpow_neg]
    have nzs : ((s : ℂ) - 1) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (sub_pos.mpr hs).ne')
    field_simp
  obtain ⟨_, lim⟩ := log_limit cG (mul_ne_zero nz (exp_ne_zero _)) hG
  rw [← zero_add (m : ℂ)]
  refine ((div_scale lim).add_const _).congr' ?_
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with s hs
  have nne : ((- Real.log (s - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [div_add' _ _ _ nne, ofReal_neg]
  unfold G
  ring
section
open Complex
variable (ψ : Hecke K)
private def term (s : ℝ) (v : FinPlace K) : ℂ :=
  (ψ.euler v : ℂ) * weight s v
private def error (s : ℝ) (v : FinPlace K) : ℂ :=
  log (1 - term ψ s v) + term ψ s v
private lemma term_bound (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖term ψ s v‖ ≤ weight t v := by
  rw [term, norm_mul, norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact (mul_le_of_le_one_left (weight_pos _ _).le (ψ.norm_euler_le v)).trans (weight_anti _ h)
private lemma term_bound_half (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖term ψ s v‖ ≤ 1 / 2 := by
  refine (term_bound ψ v hs).trans ?_
  rw [weight, Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (q_ge v)
private lemma term_cont (v : FinPlace K) : Continuous (term ψ · v) :=
  continuous_const.mul (continuous_ofReal.comp (weight_cont v))
private lemma sum_term_cont : ContinuousOn (fun s => ∑' v, term ψ s v) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  exact tendsto_tsum_of_dominated_convergence (summable_weight ht)
    (fun v => (term_cont ψ v).tendsto s)
    ((eventually_ge_nhds hts).mono fun _ h v => term_bound ψ v h)
private lemma error_bound (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖error ψ s v‖ ≤ weight 2 v := by
  have h := term_bound_half ψ v hs
  have hlog := norm_log_one_add_sub_self_le (z := -(term ψ s v)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ weight 1 v ^ 2 * (1 / 2 : ℝ)⁻¹ / 2 := by
      have h1 := term_bound ψ v hs
      have hw := weight_pos 1 v
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖term ψ s v‖ := by linarith
      gcongr
    _ = _ := by
      rw [weight, weight, ← Real.rpow_mul_natCast (q_pos v).le]
      norm_num
private lemma slit (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    1 - term ψ s v ∈ slitPlane := by
  left
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt ((re_le_norm _).trans (term_bound_half ψ v hs)) (by norm_num)
private lemma sum_error_tendsto :
    Tendsto (fun s => ∑' v, error ψ s v) (𝓝[>] 1) (𝓝 (∑' v, error ψ 1 v)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_weight (show (1 : ℝ) < 2 by norm_num))
    (fun v => ?_) ?_
  · have h := ((term_cont ψ v).tendsto 1).comp approach_one
    exact ((tendsto_const_nhds.sub h).clog (slit ψ v le_rfl)).add h
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) v using error_bound ψ v hs.le
variable [Thesis.LTheory.{u}]
lemma hasMean_euler :
    HasMean (fun v => (ψ.euler v : ℂ)) (if ψ = 1 then 1 else 0) := by
  have ht {s : ℝ} (hs : 1 < s) : Summable (term ψ s) :=
    (summable_weight hs).of_norm_bounded fun v => term_bound ψ v le_rfl
  refine ⟨ht, ?_⟩
  let m : ℤ := if ψ = 1 then 1 else 0
  have hm : meromorphicOrderAt (ψ.L ∅) 1 = ↑(-m) := by
    rw [ψ.L_order_one]; unfold m; split <;> simp
  rw [show (if ψ = 1 then (1 : ℂ) else 0) = m by simp [m]]
  refine log_order_limit (sum_term_cont ψ) (sum_error_tendsto ψ)
    (ψ.L_meromorphicAt _ _) hm ?_
  intro s hs
  have he : Summable (error ψ s) :=
    (summable_weight (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded fun v =>
      error_bound ψ v hs.le
  refine (ht hs).hasSum.cexp.unique ?_
  have euler := ψ.L_empty_hasProd (show 1 < (s : ℂ).re from hs)
  convert! euler.mul he.hasSum.cexp using 1
  funext v
  simp only [Function.comp_apply, error]
  have heq : ψ.eulerDen v s = 1 - term ψ s v := by
    rw [Hecke.eulerDen, term, weight, ofReal_cpow (q_pos v).le,
      ofReal_natCast, ofReal_neg]
  have hn := slitPlane_ne_zero (slit ψ v hs.le)
  rw [heq, exp_add, exp_log hn, inv_mul_cancel_left₀ hn]
end
private lemma avg_char {A : Type*} [Group A] [Fintype A] (t u : A →* qbar) :
    (Fintype.card A : qbar)⁻¹ * ∑ a, (t a)⁻¹ * u a =
      if ∀ a, u a = t a then 1 else 0 := by
  have hn (a : A) : t a ≠ 0 := (t.toHomUnits a).ne_zero
  split_ifs with h
  · simp [h, hn]
  obtain ⟨b, hb⟩ := not_forall.mp h
  suffices ∑ a, (t a)⁻¹ * u a = 0 by rw [this, mul_zero]
  by_contra hne
  have eq : (t b)⁻¹ * u b = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b) (fun a => (t a)⁻¹ * u a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv_rev]
    ring
  exact hb ((inv_mul_eq_one₀ (hn b)).mp eq).symm
def varpi (v : FinPlace K) : Idele K :=
  Idele.single (Place.fin v) v.uniformizer
variable [Thesis.LTheory.{u}]
lemma hasMean_one : HasMean (fun _ : FinPlace K => 1) 1 := by
  simpa [Hecke.euler_one] using hasMean_euler (1 : Hecke K)
lemma hasMean_varpi (ψ : Hecke K) :
    HasMean (fun v => (ψ (varpi v) : ℂ)) (if ψ = 1 then 1 else 0) := by
  apply (hasMean_euler ψ).congr
  filter_upwards [ψ.eventually_unramified] with _ hv
  rw [hv.euler_eq]
  rfl
theorem orthogonality {A : Type*} [Group A] [Finite A] (ψ : A →* Hecke K)
    (hinj : Function.Injective ψ) (t : A →* qbar) :
    HasMean (fun v => if ∀ a, ψ a (varpi v) = t a then 1 else 0)
      (Nat.card A : ℂ)⁻¹ := by
  let := Fintype.ofFinite A
  have hone (a : A) : ψ a = 1 ↔ a = 1 := by rw [← map_one ψ, hinj.eq_iff]
  have hm := HasMean.sum Finset.univ (fun a _ =>
    (hasMean_varpi (ψ a)).const_mul (t a : ℂ)⁻¹)
  simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_one, IntermediateField.coe_one, inv_one] at hm
  rw [Nat.card_eq_fintype_card, ← mul_one ((Fintype.card A : ℂ)⁻¹)]
  refine (hm.const_mul _).congr (Eventually.of_forall fun v => ?_)
  have h := congrArg (fun z : qbar => (z : ℂ)) (avg_char t ((Hecke.eval (varpi v)).comp ψ))
  by_cases hh : ∀ a, ψ a (varpi v) = t a <;> simpa [hh] using h
end OAI.NumberTheory.Transcendence.Arith.PrimeDensity
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open scoped ModularForm
open MeasureTheory
structure SiegelDomain (Γ : Subgroup SL(2, ℤ)) where
  carrier : Set ℍ
  measurableSet : MeasurableSet carrier
  unique : ∀ z : ℍ, ∃! g : Γ, (g : SL(2, ℤ)) • z ∈ carrier
  covered : ∃ S : Finset SL(2, ℤ),
    carrier ⊆ ⋃ g ∈ S, (fun z : ℍ => g • z) '' ModularGroup.fd
  finite : volume carrier < ⊤
  pos : 0 < volume.real carrier
class DomainSpec : Prop where
  nonempty (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {M : ℕ} (hM : 5 ≤ M)
    (h : Γ ≤ Gamma1 M) : Nonempty (SiegelDomain Γ)
structure BoundedAutomorphic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ * z.im ≤ C
  invariant : ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ ∀ g ∈ Γ, f ∣[(2:ℤ)] g = f
class BoundedSpec : Prop where
  zero : BoundedAutomorphic 0
  add {f g} : BoundedAutomorphic f → BoundedAutomorphic g → BoundedAutomorphic (f + g)
  smul {f} (c : ℂ) : BoundedAutomorphic f → BoundedAutomorphic (c • f)
  slash {f} (g : GL (Fin 2) ℚ) :
    BoundedAutomorphic f → BoundedAutomorphic (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) g))
  cusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2) :
    BoundedAutomorphic f
def ExtendsMean (L : (ℍ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (h : ℍ → ℂ), Continuous h → (∃ C, ∀ z, ‖h z‖ ≤ C) →
    (∀ g ∈ Γ, ∀ z, h (g • z) = h z) →
    L h = (∫ z in F.carrier, h z) / volume.real F.carrier
def complexMean : (ℍ → ℂ) →ₗ[ℂ] ℂ := Classical.epsilon ExtendsMean
def symmetricMean : (ℍ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := (complexMean h + conj (complexMean (star h))) / 2
  map_add' f g := by simp; ring
  map_smul' c f := by simp; ring
lemma symmetricMean_star (h : ℍ → ℂ) : symmetricMean (star h) = conj (symmetricMean h) := by
  simp [symmetricMean, add_comm, map_ofNat]
def petr : (ℍ → ℂ) →ₗ⋆[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂'ₛₗ _ _ (fun f g => symmetricMean (petersson 2 f g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg
    ext z : 1
    simp [petersson]
    ring
lemma petr_apply (f g : ℍ → ℂ) : petr f g = symmetricMean (petersson 2 f g) := rfl
lemma conj_petr (f g : ℍ → ℂ) : conj (petr f g) = petr g f := by
  rw [petr_apply, ← symmetricMean_star, petr_apply]
  apply congrArg
  exact funext fun _ => (petersson_symm ..).symm
open scoped ComplexOrder in
class PetrSpec : Prop where
  extendsMean : ExtendsMean symmetricMean
  pos {f} : BoundedAutomorphic f → f ≠ 0 → 0 < petr f f
  nonneg {f} : BoundedAutomorphic f → 0 ≤ petr f f
  slash {f g} : BoundedAutomorphic f → BoundedAutomorphic g →
    ∀ A : GL (Fin 2) ℚ, petr (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) (g ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) =
      σ ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A) (petr f g)
  cusp_eq {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
      (h : H ≤ Γ) (F : SiegelDomain H) (f g : CuspForm Γ 2) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open MeasureTheory Set
open scoped NNReal Pointwise
section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℍ}
private abbrev wt (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2
private lemma wt_measurable : Measurable wt :=
  have h : Measurable (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
    (continuous_im.subtype_mk _).measurable
  (measurable_const.div h).pow_const 2
private lemma wt_cancel (z : ℍ) (a : E) : wt z • z.im ^ 2 • a = a := by
  rw [NNReal.smul_def, smul_smul]
  simp [wt, z.im_ne_zero]
lemma coe_preserving (s : Set ℍ) : MeasurePreserving UpperHalfPlane.coe
    ((volume.comap UpperHalfPlane.coe).restrict s)
    (volume.restrict (UpperHalfPlane.coe '' s)) := by
  have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  simpa only [Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
      inter_eq_self_of_subset_left (image_subset_range ..)] using
    h.restrict_image_emb measurableEmbedding_coe s
lemma coe_integrableOn_iff (hs : MeasurableSet s) (f : ℂ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f z) s ↔ IntegrableOn f (UpperHalfPlane.coe '' s) := by
  rw [IntegrableOn, volume_def, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integrable_comp_emb measurableEmbedding_coe
lemma coe_setIntegral (hs : MeasurableSet s) (f : ℂ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f z = ∫ z in UpperHalfPlane.coe '' s, f z := by
  rw [volume_def, restrict_withDensity hs,
    integral_withDensity_eq_integral_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integral_comp measurableEmbedding_coe f
def xy (z : ℍ) : ℝ × ℝ := (z.re, z.im)
lemma xy_integrableOn_iff (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f (xy z)) s ↔ IntegrableOn f (xy '' s) := by
  refine (coe_integrableOn_iff hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integrable_comp_emb h
lemma xy_setIntegral (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f (xy z) = ∫ p in xy '' s, f p := by
  refine (coe_setIntegral hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integral_comp h f
end Coordinates
open ModularGroup
lemma volume_fd_lt_top : volume fd < ⊤ := by
  have sy : xy '' fd ⊆ Icc (-1/2) (1/2) ×ˢ Ioi (1/2) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,?_⟩
    · rw [neg_div]
      exact abs_le.mp hz.2
    · change 1/2 < z.im
      nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  have hy : IntegrableOn (fun y : ℝ => (y^2)⁻¹) (Ioi (1/2)) := by
    simpa only [Real.rpow_intCast, zpow_neg, zpow_ofNat] using
      integrableOn_Ioi_rpow_of_lt (a := ↑(-2:ℤ)) (c := 1/2) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun p : ℝ × ℝ => (p.2^2)⁻¹) (Icc (-1/2) (1/2) ×ˢ Ioi (1/2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hy.comp_snd _
  have := (xy_integrableOn_iff isClosed_fd.measurableSet _).mpr (h.mono_set sy)
  simpa [xy, mul_inv_cancel₀, im_ne_zero, integrableOn_const] using this
scoped instance : (volume : Measure ℍ).IsOpenPosMeasure := by
  have : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure := by
    refine ⟨fun U hU hn => ?_⟩
    rw [measurableEmbedding_coe.comap_apply]
    exact ((isOpenEmbedding_coe.isOpenMap _ hU).measure_pos volume (hn.image _)).ne'
  have h : volume.comap UpperHalfPlane.coe ≪ volume := by
    refine withDensity_absolutelyContinuous' wt_measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun z => ?_)
    have t : NNReal.mk z.im z.im_pos.le ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero t))
  exact h.isOpenPosMeasure
scoped instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun g _ hs =>
    SMulInvariantMeasure.measure_preimage_smul (g : GL (Fin 2) ℝ) hs⟩
scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (g : GL (Fin 2) ℝ)⟩
scoped instance : Countable SL(2, ℤ) := by
  unfold Matrix.SpecialLinearGroup Matrix
  infer_instance
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg
lemma sl_mul_denom (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) * denom g z = g 0 0 * z + g 0 1 := by
  rw [← eq_div_iff (denom_ne_zero g z), denom_apply, coe_specialLinearGroup_apply]
  simp
lemma gamma1_free {M : ℕ} (hM : 5 ≤ M) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    have hd : (M : ℤ) ∣ 2 - t := by
      obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp hg
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simp [t, ha, hb]; ring
    by_contra hne
    have := Int.le_of_dvd (show 0 < 2-t by omega) hd
    omega
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption
open Matrix
scoped instance : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  have h : ProperlyDiscontinuousSMul 𝒮ℒ ℍ := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at h
  constructor
  intro K L hK hL
  have hi := SpecialLinearGroup.mapGL_injective (n := Fin 2) (R := ℤ) (S := ℝ)
  exact ((h hK hL).preimage hi.injOn).subset fun g hg => ⟨⟨_,rfl⟩, hg⟩
scoped instance (Γ : Subgroup SL(2, ℤ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩
lemma SiegelDomain.fundamental {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ) :
    IsFundamentalDomain Γ F.carrier volume :=
  .mk' F.measurableSet.nullMeasurableSet F.unique
theorem exists_domain (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (free : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1) : Nonempty (SiegelDomain Γ) := by
  classical
  let S := Set.range (fun q : SL(2, ℤ) ⧸ Γ => q.out⁻¹)
  have hs : S.Finite := finite_range _
  let U := ⋃ g ∈ hs.toFinset, g • fd
  have meet (z : ℍ) : ∃ g : Γ, g • z ∈ U := by
    obtain ⟨g,hg⟩ := exists_smul_mem_fd z
    let q : SL(2, ℤ) ⧸ Γ := g
    refine ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩, ?_⟩
    exact mem_iUnion₂.mpr ⟨_, hs.mem_toFinset.mpr ⟨q,rfl⟩, _, hg, (mul_smul ..).symm⟩
  have mU : MeasurableSet U :=
    .iUnion fun g => .iUnion fun _ => isClosed_fd.measurableSet.const_smul g
  obtain ⟨t,ht,mt,ut⟩ := exact_tile Γ ℍ
    (fun g z e => Subtype.ext (free g g.property z e)) U mU meet
  have fin : volume t < ⊤ := by
    apply (measure_mono ht).trans_lt
    exact measure_biUnion_lt_top hs.toFinset.finite_toSet
      fun g _ => (measure_smul volume g fd).trans_lt volume_fd_lt_top
  have fund : IsFundamentalDomain Γ t volume := .mk' mt.nullMeasurableSet ut
  exact ⟨t, mt, ut, ⟨_, ht⟩, fin,
    ENNReal.toReal_pos (fund.measure_ne_zero (NeZero.ne _)) fin.ne⟩
theorem domainSpec : DomainSpec where
  nonempty Γ _ _ hM h := exists_domain Γ fun _ hg _ hz => gamma1_free hM (h hg) hz
section Unfolding
theorem unfold_tile
    (H : Subgroup SL(2, ℤ)) {s t : Set ℍ} (hs : MeasurableSet s)
    (ht : IsFundamentalDomain H t volume)
    {ι : Type*} [Countable ι] (g : ι → SL(2, ℤ))
    (tile : ∀ z : ℍ, ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ s)
    (f : ℍ → ℂ) (inv : ∀ h : H, ∀ z, f (h • z) = f z)
    (hi : ∀ i, IntegrableOn (fun z => f (g i • z)) s)
    (hsum : Summable (fun i => ∫ z in s, ‖f (g i • z)‖)) :
    IntegrableOn f t ∧ HasSum (fun i => ∫ z in s, f (g i • z)) (∫ z in t, f z) := by
  let S i := g i • s
  have em (i z) : z ∈ S i ↔ (g i)⁻¹ • z ∈ s := by
    unfold S
    rw [← mem_inv_smul_set_iff, inv_inv]
  have ms (i) : MeasurableSet (S i) := hs.const_smul _
  have dj : Pairwise (Function.onFun Disjoint S) := by
    refine fun i j hij => disjoint_left.mpr fun z hi hj => hij ?_
    have e : (i, (1:H)) = (j,1) := (tile z).unique
      (by simpa only [one_smul, ← em])
      (by simpa only [one_smul, ← em])
    exact congr_arg Prod.fst e
  have hf : IsFundamentalDomain H (⋃ i, S i) volume := by
    refine .mk' (MeasurableSet.iUnion ms).nullMeasurableSet (fun z => ?_)
    obtain ⟨⟨i,h⟩,he,hu⟩ := tile z
    refine ⟨h, mem_iUnion.mpr ⟨_, (em ..).mpr he⟩, fun h' hh => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact congr_arg Prod.snd (hu (j,h') ((em ..).mp hj))
  have mp (i) := (measurePreserving_smul (g i) volume).restrict_image_emb
    (measurableEmbedding_const_smul _) s
  have hfint : IntegrableOn f (⋃ i, S i) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun i => ((mp i).integrable_comp_emb (measurableEmbedding_const_smul _)).mp (hi i)
    · exact hsum.congr fun i =>
        (mp i).integral_comp (measurableEmbedding_const_smul _) (fun z => ‖f z‖)
  refine ⟨(hf.integrableOn_iff ht inv).mp hfint, ?_⟩
  rw [ht.setIntegral_eq hf inv]
  exact (hasSum_integral_iUnion ms dj hfint).congr_fun fun i =>
    (mp i).integral_comp (measurableEmbedding_const_smul _) f
theorem tile_criterion {Γ H : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ)
    {ι : Type*} (g : ι → SL(2, ℤ)) (a : SL(2, ℤ))
    (close : ∀ i, ∀ h ∈ H, (g i)⁻¹ * h * a ∈ Γ)
    (cosets : ∀ b ∈ Γ, ∃! i, g i * b * a⁻¹ ∈ H)
    (z : ℍ) : ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ F.carrier := by
  obtain ⟨⟨b,hb⟩,hbz,hub⟩ := F.unique (a⁻¹ • z)
  obtain ⟨i,hi,hui⟩ := cosets b hb
  refine ⟨(i, ⟨_, hi⟩), ?_, ?_⟩
  · change (g i)⁻¹ • ((g i * b * a⁻¹) • z) ∈ _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hbz
  · rintro ⟨j, h, hh⟩ hj
    have be : (g j)⁻¹ * h * a = b := by
      refine congr_arg Subtype.val (hub ⟨_, close j h hh⟩ ?_)
      change ((g j)⁻¹ * h * a) • _ ∈ _
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact hj
    have he : g j * b * a⁻¹ = h := by rw [← be]; group
    have ji := hui j (show g j * b * a⁻¹ ∈ H from he.symm ▸ hh)
    subst j
    exact Prod.ext rfl (Subtype.ext he.symm)
end Unfolding
namespace SiegelDomain
variable {Γ H : Subgroup SL(2, ℤ)}
theorem integral_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    IntegrableOn f T.carrier ∧
    (∫ z in T.carrier, f z) = H.relIndex Γ * (∫ z in F.carrier, f z) := by
  let g (q : Γ ⧸ H.subgroupOf Γ) : SL(2, ℤ) := (q.out : Γ)⁻¹
  have hg (q) : g q ∈ Γ := q.out.property |> Γ.inv_mem
  have u := unfold_tile H F.measurableSet T.fundamental g
    (tile_criterion F g 1 (by
      intro q x hx; rw [mul_one]; exact Γ.mul_mem (Γ.inv_mem (hg q)) (h hx)) (by
      intro b hb; simp only [inv_one, mul_one]
      let q : Γ ⧸ H.subgroupOf Γ := (⟨b,hb⟩ : Γ)
      refine ⟨q, ?_, fun r hr => ?_⟩
      · exact show q.out⁻¹ * ⟨b,hb⟩ ∈ H.subgroupOf Γ from QuotientGroup.eq.mp (Quotient.out_eq q)
      exact (Quotient.out_eq r).symm.trans (QuotientGroup.eq.mpr hr)))
    f (fun x => inv x (h x.property))
  simp_rw [fun q => inv (g q) (hg q)] at u
  let := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  obtain ⟨ht,sum⟩ := u (fun _ => hint) (hasSum_fintype _).summable
  exact ⟨ht, by simpa [tsum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index]
    using sum.tsum_eq.symm⟩
instance (F : SiegelDomain Γ) : IsFiniteMeasure (volume.restrict F.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact F.finite⟩
theorem average_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    (∫ z in T.carrier, f z) / volume.real T.carrier =
      (∫ z in F.carrier, f z) / volume.real F.carrier := by
  have e := (F.integral_subgroup h T (fun _ => 1) (fun _ _ _ => rfl)
    (integrable_const _)).2
  simp only [setIntegral_const, Complex.real_smul, mul_one] at e
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr T.pos.ne')
      (Complex.ofReal_ne_zero.mpr F.pos.ne'),
    e, (F.integral_subgroup h T f inv hint).2]
  ring
end SiegelDomain
section Mean
theorem exists_refinement (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ H ≤ Γ, H.FiniteIndex ∧ Nonempty (SiegelDomain H) := by
  let := domainSpec
  exact ⟨Γ ⊓ Gamma1 5, inf_le_left, inferInstance, DomainSpec.nonempty _ le_rfl inf_le_right⟩
private def MeanGraph (f : ℍ → ℂ) (a : ℂ) : Prop :=
  ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧
    ∀ H : Subgroup SL(2, ℤ), ∀ [H.FiniteIndex], H ≤ Γ → ∀ T : SiegelDomain H,
      IntegrableOn f T.carrier ∧ (∫ z in T.carrier, f z) / volume.real T.carrier = a
private lemma MeanGraph.add {f g a b} (h : MeanGraph f a) (k : MeanGraph g b) :
    MeanGraph (f+g) (a+b) := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  refine ⟨Γ ⊓ Γ', inferInstance, fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H (l.trans inf_le_left) T
  obtain ⟨hg,rfl⟩ := k H (l.trans inf_le_right) T
  exact ⟨hf.add hg, by rw [integral_add' hf hg, add_div]⟩
private lemma MeanGraph.smul {f a} (c : ℂ) (h : MeanGraph f a) : MeanGraph (c • f) (c • a) := by
  obtain ⟨Γ,i,h⟩ := h
  refine ⟨Γ,i,fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H l T
  exact ⟨hf.smul c, by simp [integral_const_mul, mul_div_assoc]⟩
private lemma MeanGraph.unique {f a b} (h : MeanGraph f a) (k : MeanGraph f b) : a = b := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  obtain ⟨H,l,j,⟨T⟩⟩ := exists_refinement (Γ ⊓ Γ')
  exact (h H (l.trans inf_le_left) T).2.symm.trans (k H (l.trans inf_le_right) T).2
lemma complexMean_spec : ExtendsMean complexMean := by
  apply Classical.epsilon_spec
  let P : Submodule ℂ (ℍ → ℂ) := {
    carrier := {f | ∃ a, MeanGraph f a}
    zero_mem' := ⟨0, ⊤, inferInstance, fun _ _ _ _ => by simp [IntegrableOn]⟩
    add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, MeanGraph.add h k⟩
    smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_, MeanGraph.smul c h⟩ }
  choose L h using (fun f : P => show ∃ a, MeanGraph f a from f.property)
  let l : P →ₗ[ℂ] ℂ := ⟨⟨L, fun f g => (h _).unique ((h f).add (h g))⟩,
    fun c f => (h _).unique ((h f).smul c)⟩
  obtain ⟨A,e⟩ := l.exists_extend
  refine ⟨A, ?_⟩
  rintro Γ _ F f hf ⟨C,hC⟩ hi
  have hint : IntegrableOn f F.carrier :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hv : MeanGraph f ((∫ z in F.carrier, f z) / volume.real F.carrier) :=
    ⟨Γ, inferInstance, fun _ _ le T =>
      ⟨(F.integral_subgroup le T f hi hint).1, F.average_subgroup le T f hi hint⟩⟩
  exact (LinearMap.congr_fun e ⟨f,_,hv⟩).trans ((h _).unique hv)
lemma symmetricMean_spec : ExtendsMean symmetricMean := by
  intro Γ _ F f hf hb hi
  have hc := complexMean_spec Γ F f hf hb hi
  have hc' := complexMean_spec Γ F (star f) hf.star (by simpa) (fun g hg z => congrArg star (hi g hg z))
  simp only [symmetricMean, LinearMap.coe_mk, AddHom.coe_mk, hc,hc', map_div₀,
    ← integral_conj, Pi.star_apply, Complex.conj_ofReal, Complex.star_def,
    starRingEnd_self_apply]
  ring
end Mean
section Conjugate
lemma index_conjGL (A : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) A)).FiniteIndex := by
  have h := Subgroup.IsArithmetic.conj (Γ : Subgroup (GL (Fin 2) ℝ)) A⁻¹
  rw [map_inv] at h
  exact Subgroup.IsArithmetic.finiteIndex_comap _
private lemma conj_domain {A : (GL (Fin 2) ℝ)} {Γ Δ : Subgroup SL(2, ℤ)}
    (F : SiegelDomain (Γ ⊓ conjGL Δ A)) :
    IsFundamentalDomain (↥(Δ ⊓ conjGL Γ A⁻¹)) (A • F.carrier) volume := by
  refine .mk' (F.measurableSet.const_smul A).nullMeasurableSet (fun z => ?_)
  obtain ⟨⟨x,hx⟩,hxz,hu⟩ := F.unique (A⁻¹ • z)
  obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx.2
  have hy' : y ∈ conjGL Γ A⁻¹ :=
    mem_conjGL.mpr ⟨x,hx.1,by rw [e]; group⟩
  refine ⟨⟨y,hy,hy'⟩, ⟨_,hxz, ?_⟩, ?_⟩
  · change A • ((x : (GL (Fin 2) ℝ)) • _) = (y : (GL (Fin 2) ℝ)) • z
    rw [e,mul_smul,mul_smul]
  rintro ⟨y',hy'⟩ ⟨w,hw,ew⟩
  change A • w = (y' : (GL (Fin 2) ℝ)) • z at ew
  obtain ⟨x',hx',e'⟩ := mem_conjGL.mp hy'.2
  have e'' : (y' : (GL (Fin 2) ℝ)) = A * x' * A⁻¹ := by rw [e']; group
  have xx : x' = x := by
    refine congr_arg Subtype.val (hu ⟨x',hx', mem_conjGL.mpr ⟨_,hy'.1,e''⟩⟩ ?_)
    change (x' : (GL (Fin 2) ℝ)) • (A⁻¹ • z) ∈ F.carrier
    rw [e', mul_smul, inv_smul_smul, mul_smul, ← ew, inv_smul_smul]
    exact hw
  apply Subtype.ext
  exact SpecialLinearGroup.mapGL_injective (S := ℝ) (e''.trans (xx.symm ▸ e.symm))
lemma symmetricMean_comp (a : GL (Fin 2) ℚ) (G : Subgroup SL(2, ℤ)) [G.FiniteIndex]
    (f : ℍ → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (inv : ∀ g ∈ G, ∀ z, f (g • z) = f z) :
    symmetricMean (fun z => f ((GeneralLinearGroup.map (Rat.castHom ℝ)) a • z)) = symmetricMean f := by
  let A := (GeneralLinearGroup.map (Rat.castHom ℝ)) a
  let Γ := Gamma1 5
  let Δ := Γ ⊓ G
  let H := Γ ⊓ conjGL Δ A
  let K := Δ ⊓ conjGL Γ A⁻¹
  have : (conjGL Δ A).FiniteIndex := index_conjGL a Δ
  have : (conjGL Γ A⁻¹).FiniteIndex := by
    simpa only [map_inv] using index_conjGL a⁻¹ Γ
  let := domainSpec
  obtain ⟨F⟩ := DomainSpec.nonempty H le_rfl inf_le_left
  obtain ⟨T⟩ := DomainSpec.nonempty K le_rfl (inf_le_left.trans inf_le_left)
  have invK : ∀ g ∈ K, ∀ z, f (g • z) = f z := fun _ hg => inv _ hg.1.2
  have invH : ∀ g ∈ H, ∀ z, f (A • (g • z)) = f (A • z) := by
    intro g hg z
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hg.2
    convert inv y hy.2 (A • z) using 2
    change A • ((g : (GL (Fin 2) ℝ)) • z) = (y : (GL (Fin 2) ℝ)) • (A • z)
    rw [e,mul_smul,inv_smul_smul,mul_smul]
  obtain ⟨C,hC⟩ := hb
  rw [symmetricMean_spec K T f hc ⟨_,hC⟩ invK,
      symmetricMean_spec H F (fun z => f (A • z)) (hc.comp (continuous_const_smul _))
        ⟨C,fun _ => hC _⟩ invH]
  have ht : IsFundamentalDomain K (A • F.carrier) volume := conj_domain F
  have mp := (measurePreserving_smul A volume).restrict_image_emb
    (measurableEmbedding_const_smul _) F.carrier
  rw [T.fundamental.setIntegral_eq ht (fun g => invK _ g.property)]
  unfold Measure.real
  rw [T.fundamental.measure_eq ht,measure_smul]
  exact congrArg (· / _) (mp.integral_comp (measurableEmbedding_const_smul _) f)
end Conjugate
open ModularForm
lemma petersson_two_norm (f g : ℍ → ℂ) (z : ℍ) :
    ‖petersson 2 f g z‖ = ‖f z‖ * z.im * (‖g z‖ * z.im) := by
  simp [petersson, zpow_ofNat, abs_of_pos z.im_pos]
  ring
lemma petersson_two_self (f : ℍ → ℂ) (z : ℍ) :
    petersson 2 f f z = (((‖f z‖ * z.im)^2 : ℝ) : ℂ) := by
  simp [petersson, zpow_ofNat, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_pow]
lemma slash_two_norm (f : ℍ → ℂ) (a : (GL (Fin 2) ℝ)) (z : ℍ) :
    ‖(f ∣[(2:ℤ)] a) z‖ * z.im = ‖f (a • z)‖ * (a • z).im := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq, sq, ← petersson_two_norm, petersson_slash]
  simp [petersson_two_norm]
lemma slash_two_cont {f : ℍ → ℂ} (hf : Continuous f) (a : (GL (Fin 2) ℝ)) :
    Continuous (f ∣[(2:ℤ)] a) := by
  change Continuous (fun z => (f ∣[(2:ℤ)] a) z)
  simp_rw [slash_def]
  fun_prop (disch := simp [denom_ne_zero])
theorem boundedSpec : BoundedSpec where
  zero := ⟨continuous_zero, ⟨0, by simp⟩, ⊤, inferInstance, fun _ _ => SlashAction.zero_slash ..⟩
  add := by
    rintro f g ⟨cf,⟨C,hC⟩,Γ,i,hf⟩ ⟨cg,⟨D,hD⟩,Δ,j,hg⟩
    refine ⟨cf.add cg, ⟨C+D, fun z => ?_⟩, Γ ⊓ Δ, inferInstance, fun x hx => ?_⟩
    · exact (mul_le_mul_of_nonneg_right (norm_add_le ..) z.im_pos.le).trans
        ((add_mul ..).le.trans (add_le_add (hC z) (hD z)))
    · rw [SlashAction.add_slash, hf x hx.1, hg x hx.2]
  smul := by
    rintro f c ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨continuous_const.smul cf, ⟨‖c‖*C, fun z => ?_⟩, Γ,i,fun x hx => ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
    · rw [SL_smul_slash, hf x hx]
  slash := by
    rintro f a ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨slash_two_cont cf _, ⟨C, fun z => (slash_two_norm ..).trans_le (hC _)⟩,
      conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) a), index_conjGL .., fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx
    rw [SL_slash, ← SlashAction.slash_mul, ← eq_mul_inv_iff_mul_eq.mp e,
        SlashAction.slash_mul, ← SL_slash, hf y hy]
  cusp := by
    intro Γ _ f
    obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
    refine ⟨(ModularFormClass.holo f).continuous, ⟨C,fun z => ?_⟩,
      Γ.comap (SpecialLinearGroup.mapGL ℝ), inferInstance, fun x hx => ?_⟩
    · apply (le_div_iff₀ z.im_pos).mp
      simpa using hC z
    · exact SlashInvariantFormClass.slash_action_eq f x hx
lemma petersson_bound {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g) :
    ∃ C, ∀ z, ‖petersson 2 f g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨C*D, fun z => ?_⟩
  rw [petersson_two_norm]
  exact mul_le_mul (hC z) (hD z) (by positivity) ((by positivity : 0 ≤ ‖f z‖ * z.im).trans (hC z))
lemma petr_eq_integral {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g)
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (inv : ∀ x ∈ Γ, ∀ z, petersson 2 f g (x • z) = petersson 2 f g z) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier := by
  have c := petersson_continuous 2 hf.continuous hg.continuous
  obtain ⟨C,hC⟩ := petersson_bound hf hg
  exact ⟨Integrable.of_bound c.aestronglyMeasurable C (.of_forall hC),
    symmetricMean_spec Γ F _ c ⟨C,hC⟩ inv⟩
open scoped ComplexOrder
lemma petr_pos {f} (hf : BoundedAutomorphic f) (hn : f ≠ 0) : 0 < petr f f := by
  obtain ⟨G,i,iv⟩ := hf.invariant
  obtain ⟨Γ,l,j,⟨F⟩⟩ := exists_refinement G
  have inv : ∀ x ∈ Γ, ∀ z, petersson 2 f f (x • z) = petersson 2 f f z := by
    intro x hx z; rw [← petersson_slash_SL, iv x (l hx)]
  obtain ⟨hi,e⟩ := petr_eq_integral hf hf F inv
  let p z := (‖f z‖ * z.im)^2
  have eq : petersson 2 f f = (fun z => (p z : ℂ)) := funext (petersson_two_self f)
  rw [eq] at inv hi
  rw [e, eq, integral_complex_ofReal, ← Complex.ofReal_div]
  suffices h : 0 < ∫ z in F.carrier, p z from by exact_mod_cast div_pos h F.pos
  have hint : IntegrableOn p F.carrier := hi.re
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => sq_nonneg _) hint).mpr
  have cp : Continuous p := (hf.continuous.norm.mul continuous_im).pow 2
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have zp : z ∈ Function.support p := pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hz) z.im_ne_zero)
  have pos := cp.isOpen_support.measure_pos volume ⟨z,zp⟩
  refine pos_iff_ne_zero.mpr (fun h => pos.ne' (F.fundamental.measure_zero_of_invariant _ ?_ h))
  intro g
  ext y
  rw [← inv_inv g, mem_inv_smul_set_iff, Function.mem_support, Function.mem_support,
      show p (g⁻¹ • y) = p y from Complex.ofReal_injective (inv _ (g⁻¹).property y)]
private lemma symmetricMean_sigma (A : (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    symmetricMean (fun z => σ A (f z)) = σ A (symmetricMean f) := by
  unfold σ
  split
  · rfl
  · exact symmetricMean_star f
theorem petrSpec : PetrSpec where
  extendsMean := symmetricMean_spec
  pos := petr_pos
  nonneg := by
    intro f hf
    rcases eq_or_ne f 0 with rfl|hn
    · simp
    · exact (petr_pos hf hn).le
  slash := by
    intro f g hf hg a
    obtain ⟨Γ,i,if'⟩ := hf.invariant
    obtain ⟨Δ,j,ig⟩ := hg.invariant
    have h := symmetricMean_comp a (Γ ⊓ Δ) (petersson 2 f g)
      (petersson_continuous 2 hf.continuous hg.continuous) (petersson_bound hf hg) (by
        intro x hx z; rw [← petersson_slash_SL, if' _ hx.1, ig _ hx.2])
    rw [petr_apply, petr_apply, ← h, ← symmetricMean_sigma]
    exact congr_arg _ (funext fun z => by simp [petersson_slash])
  cusp_eq := by
    intro Γ H i j le F f g
    let := boundedSpec
    apply petr_eq_integral (BoundedSpec.cusp f) (BoundedSpec.cusp g) F
    intro x hx z
    rw [← petersson_slash_SL, SL_slash, SL_slash]
    have xG : (x : (GL (Fin 2) ℝ)) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) := ⟨_,le hx,rfl⟩
    rw [SlashInvariantFormClass.slash_action_eq f x xG, SlashInvariantFormClass.slash_action_eq g x xG]
theorem PetrSpec.assemblyStep : PetrSpec := petrSpec
theorem DomainSpec.assemblyStep : DomainSpec := domainSpec
theorem BoundedSpec.assemblyStep : BoundedSpec := boundedSpec
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Unfold ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm
lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
lemma unfold_periodize_add {G X E Γ : Type*} [AddGroup G] [Countable G] [AddAction G X]
    [MeasurableSpace X] [MeasurableConstVAdd G X]
    {μ : Measure X} [VAddInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsAddFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ +ᵥ x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ +ᵥ x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ +ᵥ x)) ν :=
    ((measurePreserving_vadd (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g +ᵥ x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g +ᵥ x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩
end
section
variable {G E : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant]
  {H : AddSubgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift_add (hs : IsAddFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h +ᵥ x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g + x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g + x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g + ·) := (MeasurableEquiv.addLeft g).measurableEmbedding
  have m := (measurePreserving_add_left μ g).restrict_image_emb e s
  have h : IsAddFundamentalDomain H ((g + ·) '' s) μ := hs.vadd_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
end
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.FourierSeries ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section Series
variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]
lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩
variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace
lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]
end Series
section Quotient
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}
private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}
private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]
variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]
lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq
end Quotient
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Measure ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Adele
variable (K)
lemma exists_dx : ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ Place.dx := by
  let A (v : Place K) := v.subring.toAddSubgroup
  obtain ⟨μ, hμ, h⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v => v.isCompact_subring) Place.dx
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ _ Place.eventually_dx_subring h⟩
def dx : Measure (Adele K) := (exists_dx K).choose
instance : (dx K).IsAddHaarMeasure := (exists_dx K).choose_spec.1
lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2
def principalEquiv : K ≃ principal K :=
  Equiv.ofInjective _ (algebraMap K (Adele K)).injective
instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete
lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩
lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩
end Adele
lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)
namespace Idele
variable (K)
lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim
lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)
def principalEquiv : Kˣ ≃ (diag (K := K)).range :=
  Equiv.ofInjective _ diag_injective
instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete
lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)
variable {K}
lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩
def Periodic {E : Type*} (F : Idele K → E) : Prop :=
  ∀ (t : Idele K) (x : Kˣ), F (t * diag x) = F t
lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]
lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a
lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul
end Idele
namespace Thesis
lemma tensorMul_integrals (f : ∀ v : Place K, v.Completionˣ → ℂ)
    (hi : ∀ v, Integrable (f v) v.dmul)
    (he : ∀ᶠ v in cofinite,
      f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul :=
  (Idele.projective K).integral_basic f hi (by
    filter_upwards [he, Place.eventually_dmul_one] with v hv hm
    exact ⟨v.isOpen_subgroup.measurableSet, hm, hv⟩)
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Functional ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
namespace Tate
open CFT Idele
def twist (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) (t : Idele K) : ℂ :=
  f t * ψ.zetaTwist s t
def zeta (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) : ℂ :=
  ∫ t, twist f ψ s t ∂classSlice K
structure Regular (f : Idele K → ℂ) : Prop where
  periodic : Periodic f
  int (ψ : Hecke K) {s : ℂ} : 1 < s.re → Integrable (twist f ψ s) (classSlice K)
def Pair (f g : Idele K → ℂ) (u v : ℂ) : Prop :=
  ∀ t, f t + u = (moduleCharacter t : ℂ)⁻¹ * (g t⁻¹ + v)
variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)
lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]
lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'
lemma Pair.symm (hp : Pair f g u v) : Pair g f v u := by
  intro t
  rw [hp, inv_inv, map_inv, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀ (mc_ne _)]
lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring
lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring
lemma Pair.center_zeta (hp : Pair f g 0 0) (hg : Regular g) (s) :
    zeta f ψ s = zeta g ψ⁻¹ (1-s) := by
  rw [zeta, hp.center_twist]
  exact (hg.periodic_twist ψ⁻¹ _).invert.2
lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)
lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u
def diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (t) := f t - k * f (a*t)
lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha
lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..
lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)
lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl
def centered (f : Idele K → ℂ) (a : Idele K) :=
  diff (diff f a 1) a (moduleCharacter a)
lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _
lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring
lemma exists_exp (x : ℝ) :
    ∃ a, moduleCharacter a = Real.exp x ∧ ψ a = 1 := by
  let w : InfinitePlace K := Classical.ofNonempty
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y) (by
    exact ((map_ne_zero _).mpr (Real.exp_pos _).ne'))
  refine ⟨single v (z ^ 2), ?_, ?_⟩
  · rw [moduleCharacter_single, Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
    have : ‖z.val‖ = y :=
      (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [this, show y = _ from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
    congr 1
    push_cast
    field_simp
  · change ψ.component (Place.inf w) (z ^ 2) = _
    rw [Hecke.component_inf, if_pos (Place.Infinity.sign_sq w _)]
variable (K) in
lemma exists_mc_ne : ∃ a : Idele K, moduleCharacter a ≠ 1 := by
  obtain ⟨a, ha, -⟩ := exists_exp (1 : Hecke K) 1
  exact ⟨a, by simp [ha]⟩
def delta (a : Idele K) (s : ℂ) : ℂ :=
  1 - ψ.zetaTwist s a⁻¹
def denom (a : Idele K) (s : ℂ) : ℂ :=
  delta ψ a s * delta ψ a (s-1)
lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl
lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h
lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))
lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩
lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop
lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))
lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp
lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]
lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring
lemma denom_dual (a : Idele K) (s) :
    denom ψ⁻¹ a⁻¹ (1-s) = denom ψ a s := by
  rw [denom, denom, delta_shift, delta_shift]
  simp only [delta]
  rw [show ψ⁻¹.zetaTwist (1-s) a⁻¹⁻¹ = _ from twist_invert ψ s a⁻¹, map_inv, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ (mc_ne _), mul_comm]
lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]
def raw (f : Idele K → ℂ) (ψ : Hecke K) (a : Idele K) : ℂ → ℂ :=
  zeta (centered f a) ψ / denom ψ a
def completed (f : Idele K → ℂ) (ψ : Hecke K) : ℂ → ℂ :=
  toMeromorphicNFOn (raw f ψ (exists_mc_ne K).choose) univ
lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..
lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]
structure ZetaPair (f g : Idele K → ℂ) : Prop where
  left : Regular f
  right : Regular g
  pair : ∃ u v, Pair f g u v
namespace ZetaPair
lemma symm (h : ZetaPair f g) : ZetaPair g f := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact ⟨h.right, h.left, _, _, hp.symm⟩
lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _
lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt
lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm
lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)
lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)
lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)
lemma completed_fe (h : ZetaPair f g) (s : ℂ) :
    completed f ψ s = completed g ψ⁻¹ (1-s) := by
  let j := fun t : ℂ => 1-t
  have hj : AnalyticAt ℂ j s := analyticAt_const.sub analyticAt_id
  have ht : Tendsto j (𝓝[≠] s) (𝓝[≠] (j s)) :=
    hj.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun t h => mt (sub_right_inj.mp) h)
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have ha' : moduleCharacter a⁻¹ ≠ 1 := by rwa [map_inv, Ne, inv_eq_one]
  refine mero_eval (completed_nf f ψ (mem_univ _))
    ((completed_nf g ψ⁻¹ (mem_univ _)).comp_analyticAt hj) ?_
  obtain ⟨_, _, hp⟩ := h.pair
  filter_upwards [h.completed_eq_raw ψ ha s,
    ht.eventually (h.symm.completed_eq_raw ψ⁻¹ ha' (j s))] with t h₁ h₂
  rw [h₁, Function.comp_apply, h₂]
  dsimp only [j, raw, Pi.div_apply]
  rw [denom_dual, (hp.centered a).center_zeta ψ (h.right.centered _)]
end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Growth ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable
namespace Adele
open Place
def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹
lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)
lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl
lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))
lemma height_mul (x y : Adele K) : (x*y).height ≤ x.height * y.height := by
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine finprod_le_finprod (x*y).finite_height (by intro; positivity)
    (x.finite_height.mul y.finite_height) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  · change v.moduleCharacter (x v * y v) ≤ _
    rw [map_mul]
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (v.moduleCharacter_nonneg _) (by positivity)
lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]
variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _
variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh
end Adele
namespace Thesis
variable {f : Tests K}
lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => if_pos hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply]; positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _
lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x
lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _
lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Poisson ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩
lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv
def traceSum (f : Tests K) : ℂ := ∑' x : K, tensor f (algebraMap K (Adele K) x)
lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2
lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))
lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]
lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Zeta ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
open CFT Idele
def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))
lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))
variable {f : Tests K}
lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (if_pos rfl)
  exact ⟨Units.mk0 x hx', rfl⟩
lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t
variable (ψ : Hecke K)
lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩
lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩
lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩
lemma thetaZeta_hasProd (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s) := by
  simp_rw [Hecke.thetaZeta, ← hf.thetaStar_add, h₀, add_zero]
  exact (hf.unfolded ψ hs).2
lemma thetaZeta_centered (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K) ∧
    AnalyticAt ℂ (ψ.thetaZeta f) s := by
  have hp := hf.thetaStar_pair
  rw [h₀, h₁] at hp
  unfold Hecke.thetaZeta
  simp_rw [← hf.thetaStar_add, h₀, add_zero]
  exact ⟨hp.center_integrable ψ hf.regular hf.hat.regular s,
    hp.center_analytic ψ hf.regular hf.hat.regular s⟩
def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ
lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..
lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs
lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs
lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2
lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Continuation ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
variable {K : Type*} [Field K] [NumberField K]
open Thesis
variable (ψ : Hecke K)
private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn
lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dif_pos he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)
private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩
lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)
lemma L_eq_arch_mul_Z {s} (h : ψ.invArch s ≠ 0) :
    ψ.L ∅ s = ψ.invArch s * Z ψ.standard ψ s :=
  mero_eval (ψ.isL_empty_and_eq.1.nf (mem_univ s))
    ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch s) h).mpr
      (Z_nf _ ψ (mem_univ s))) (ψ.isL_empty_and_eq.2 s)
lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))
private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg
variable (S : Finset (FinPlace K))
private def cut : ℂ → ℂ :=
  fun s => ∏ v ∈ S, ψ.eulerDen v s
private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)
private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs
private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (if_pos hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => if_neg hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]
lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S
lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s
lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)
lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))
lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]
lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
variable {K : Type*} [Field K] [NumberField K]
open Thesis Landau
open scoped ComplexOrder
open Polynomial in
private lemma prod_root {z : ℂ} (hz : 0 < orderOf z) (m : ℕ) (y : ℂ) :
    ∏ i ∈ Finset.range (orderOf z * m), (1 - z ^ i * y) = (1 - y ^ orderOf z) ^ m := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (α := y) (IsPrimitiveRoot.orderOf z) hz rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,one_pow] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp_rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← h]
private lemma cone_prod_roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    {f : Ray → ℂ} (hf : f ∈ ringCone) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∏ i ∈ Finset.range n, (1 - z ^ i * f x)⁻¹) ∈ ringCone := by
  obtain ⟨m,rfl⟩ := orderOf_dvd_of_pow_eq_one hz
  have hd := Nat.pos_of_mul_pos_right hn
  simp_rw [Finset.prod_inv_distrib, prod_root hd, ← inv_pow]
  exact ringCone.pow_mem (Landau.geometric (ringCone.pow_mem hf _) (fun x => by
    rw [Pi.pow_apply, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h x) hd.ne')) m
variable (ψ : Hecke K) (S : Finset (FinPlace K))
private lemma local_cone {v} (hv : ψ.Unramified v) :
    (fun x : Ray => ∏ i ∈ Finset.range (orderOf ψ), ((ψ ^ i).eulerDen v x)⁻¹) ∈ ringCone := by
  have hz : (ψ.euler v : ℂ) ^ orderOf ψ = 1 := by
    have h := hv.euler_pow (orderOf ψ)
    rw [pow_orderOf_eq_one, euler_one] at h
    exact_mod_cast h.symm
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  simp_rw [eulerDen, hv.euler_pow, IntermediateField.coe_pow]
  refine cone_prod_roots ψ.orderOf_pos hz (f := fun x => _ ^ (-(x:ℂ))) ?_ ?_
  · change _ ∈ cone
    convert term_mem zero_le_one hq.le using 1
    funext x
    rw [term, one_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro x
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans x.2))
private def cycleL : ℂ → ℂ :=
  ∏ i ∈ Finset.range (orderOf ψ), (ψ ^ i).L S
private lemma cycle_cone (hS : ∀ v ∉ S, ψ.Unramified v) :
    (fun x : Ray => ψ.cycleL S x) ∈ ringCone := by
  let f (v : FinPlace K) (x : Ray) :=
    ∏ i ∈ Finset.range (orderOf ψ), if v ∈ S then 1 else ((ψ ^ i).eulerDen v x)⁻¹
  refine Landau.limit (l := atTop) (F := fun T => ∏ v ∈ T, f v) ?_ ?_
  · intro x
    simp only [Finset.prod_apply, f, cycleL]
    simp_rw [Finset.prod_comm (t := Finset.range (orderOf ψ))]
    exact tendsto_finsetProd _ (fun i _ =>
      ((ψ ^ i).isL_proof S).euler x (by simpa using (show 1 < (x:ℝ) from x.2)))
  · refine Eventually.of_forall fun T => ringCone.prod_mem fun v _ => ?_
    unfold f
    by_cases hv : v ∈ S
    · simpa only [if_pos hv, Finset.prod_const_one] using! ringCone.one_mem
    · simp only [if_neg hv]
      exact ψ.local_cone (hS v hv)
private lemma cycle_order (hS : ∀ v ∉ S, ψ.Unramified v) (hne : S.Nonempty) :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  have hm (s) : ∀ i ∈ Finset.range (orderOf ψ), MeromorphicAt ((ψ ^ i).L S) s :=
    fun i _ => (((ψ ^ i).isL_proof S).nf (mem_univ s)).meromorphicAt
  rw [← meromorphicOrderAt_prod (hm 1)]
  change meromorphicOrderAt (ψ.cycleL S) 1 < 0
  by_contra! h
  have ha {s} (hs : s ≠ 1) : AnalyticAt ℂ (ψ.cycleL S) s :=
    Finset.analyticAt_prod _ (fun _ _ => L_analytic_proof _ _ _ (fun _ => hs))
  let F := toMeromorphicNFOn (ψ.cycleL S) univ
  have hn : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn ..
  have hg (s) : F =ᶠ[𝓝[≠] s] ψ.cycleL S :=
    MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (fun t _ => MeromorphicAt.prod (hm t)) (mem_univ _)
  have he {s} (hs : s ≠ 1) : F s = ψ.cycleL S s :=
    mero_eval (hn (mem_univ s)) (ha hs).meromorphicNFAt (hg s)
  have hd : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    apply (hn (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hg s)]
    by_cases hs : s = 1
    · rwa [hs]
    exact (ha hs).meromorphicOrderAt_nonneg
  have hc : (fun x : Ray => F x) ∈ ringCone := by
    convert ψ.cycle_cone S hS using 1
    funext x
    exact he (by exact_mod_cast (show 1 < (x:ℝ) from x.2).ne')
  have h2 : F 2 ≠ 0 := by
    rw [he (by norm_num), cycleL, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => L_ne_proof _ _ _ (by norm_num)
  apply Landau.zero_ne hc hd h2
  rw [he zero_ne_one, cycleL, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr ψ.orderOf_pos)
  rw [pow_zero, L_excise_proof]
  obtain ⟨v,hv⟩ := hne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [eulerDen_zero]))
private lemma cycle_neg :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  obtain ⟨T,hT⟩ := outside_finset ψ.eventually_unramified
  let v := (Classical.arbitrary (PPlace K 2)).val
  have h := ψ.cycle_order (insert v T) (fun w hw => hT w
    (fun hw' => hw (Finset.mem_insert_of_mem hw'))) ⟨v,Finset.mem_insert_self ..⟩
  simp_rw [L_ord_one_eq_empty _ (insert v T)] at h
  simp_rw [L_ord_one_eq_empty _ S]
  exact h
lemma L_order_proof :
    meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  refine (L_ord_one_lower ψ S).eq_of_not_lt' ?_
  have h := ψ.cycle_neg S
  split
  · next he =>
    subst ψ
    simp at h
    intro hn
    exact h.not_ge (by simpa using wtInt_step hn)
  · next he =>
    intro hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ψ.orderOf_pos),pow_zero] at h
    have hm : 1 < orderOf ψ := lt_of_le_of_ne ψ.orderOf_pos (Ne.symm
      (orderOf_eq_one_iff.not.mpr he))
    refine h.not_ge (le_trans ?_ (add_le_add (L_ord_one_lower 1 S)
      (Finset.single_le_sum ?_ (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr hm⟩))))
    · rw [if_pos rfl,pow_one]
      exact le_trans (by norm_num) (add_le_add le_rfl (wtInt_step (k := 0) hn))
    · intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have hpow := pow_ne_one_of_lt_orderOf hne (Finset.mem_range.mp hmem)
      simpa only [if_neg hpow] using L_ord_one_lower (ψ ^ i) S
end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace CFT.Hecke
open Thesis
variable (ψ : Hecke K) [IsTotallyReal K]
private lemma dual_eq_zero {s : ℂ} (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1)
    (hz : Z ψ.standard ψ s = 0) : Z ψ⁻¹.standard ψ⁻¹ (1-s) = 0 := by
  obtain ⟨F,ha,h⟩ := ψ.dual_product
  let f := hat ψ⁻¹.standard
  have hf := ψ⁻¹.test_standard.hat
  have hloc : Z f ψ =ᶠ[𝓝[≠] (2:ℂ)] Z ψ.standard ψ * F := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with z hx
    exact h z _ _ (zero_lt_one.trans hx) (ψ.test_standard.Z_hasProd ψ hx) (hf.Z_hasProd ψ hx)
  have he := mero_eq (Z_nf f ψ).meromorphicOn
    ((Z_nf _ ψ).meromorphicOn.mul (fun z _ => (ha z).meromorphicAt)) hloc s
  have he' := mero_eval (Z_nf f ψ (mem_univ s))
    (((ψ.test_standard.Z_analytic ψ s hs).mul (ha s)).meromorphicNFAt) he
  rw [ψ⁻¹.test_standard.Z_fe, inv_inv, sub_sub_cancel]
  exact he'.trans (by rw [Pi.mul_apply,hz,zero_mul])
private lemma special_ne (n : ℤ) (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 := by
  have ha := ψ.invArch_ne_int n h
  have hs : ψ = 1 → (n:ℂ) ≠ 0 ∧ (n:ℂ) ≠ 1 := by
    rintro rfl
    exact ⟨fun he => ha (by rw [he,invArch_one_zero]),
      by exact_mod_cast (hn.trans_lt zero_lt_one).ne⟩
  rw [L_eq_arch_mul_Z _ ha]
  refine mul_ne_zero ha ?_
  intro hz
  have hd : (ψ⁻¹).L ∅ (1-n) = 0 := by
    have ha' := (ψ⁻¹).invArch_ne (s := 1-n)
      (by simpa using (show (n:ℝ) < 1 by exact_mod_cast hn.trans_lt zero_lt_one))
    rw [L_eq_arch_mul_Z _ ha', ψ.dual_eq_zero hs hz, mul_zero]
  rcases hn.lt_or_eq with hlt | rfl
  · exact L_ne_proof _ _ _ (by simp; exact_mod_cast (show 1 < 1 - n by omega)) hd
  · have he : ψ⁻¹ ≠ 1 := fun he => (hs (by simpa using he)).1 (by simp)
    have hord := L_order_proof (ψ⁻¹) ∅
    rw [if_neg he] at hord
    exact ((isL_proof _ _).nf (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mp hord
      (by simpa using hd)
end CFT.Hecke
theorem Thesis.assemblyStepLTheory : Thesis.LTheory where
  properties ψ := {
    isL := ψ.isL_proof
    excise := ψ.L_excise_proof
    analytic := ψ.L_analytic_proof
    ne := ψ.L_ne_proof
    order := ψ.L_order_proof
    ne_special := ψ.special_ne
    den_ne := fun v _ h => ψ.den_ne v h
  }
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Principal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter OAI.NumberTheory.Transcendence.Arith PrimeDensity CFT
variable {K : Type} [Field K] [NumberField K]
private lemma frequently_varpi_mem (U : Subgroup (Idele K)) (hu : IsOpen (U : Set (Idele K)))
    (hd : Idele.diag.range ≤ U) :
    ∃ᶠ v : FinPlace K in cofinite, v.deg = 1 ∧ varpi v ∈ U := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : U.FiniteIndex := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hpos : 0 < Nat.card A := by
    have hc : Nat.card A = U.index := Hecke.card_ann hu hd
    rw [hc]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hm := orthogonality A.subtype A.subtype_injective 1
  have hne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ((hm.degreeOne (by intro; split <;> simp)).frequently (inv_ne_zero hne)).mono ?_
  intro v hv
  simp only [ite_ne_right_iff] at hv
  refine ⟨hv.1, ?_⟩
  by_contra h
  obtain ⟨ψ, hψ, hne⟩ := Hecke.separates hu hd h
  exact hne (hv.2.1 ⟨ψ, Hecke.mem_ann.mpr hψ⟩)
theorem hasPrincipalPrimes : HasPrincipalPrimes := by
  intro K _ _ n
  have h := frequently_varpi_mem (K := K) Idele.classMap.ker
    (by rw [Idele.ker_classMap]; exact Subgroup.isOpen_mono le_sup_left (Idele.isOpen_level ∅))
    (by rw [Idele.ker_classMap]; exact le_sup_right)
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨v, ⟨hd, hv⟩, hn⟩ := (h.and_eventually (ht.eventually (eventually_gt_atTop n))).exists
  have hdeg : v.e = 1 ∧ v.f = 1 := mul_eq_one.mp hd
  refine ⟨v, ?_, hdeg.1, ?_⟩
  · rw [MonoidHom.mem_ker, varpi, Idele.classMap_single,
      v.ord_uniformizer, zpow_one, ClassGroup.mk0_eq_one_iff] at hv
    exact hv
  · rw [v.absNorm_eq, hdeg.2, pow_one]
    exact ⟨v.resPrime.property, hn⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis
end


theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R3_H2_R1.H1 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.hasPrincipalPrimes
