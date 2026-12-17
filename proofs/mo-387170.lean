import OMAStatements.S_mo_387170

namespace MO387170

open MeasureTheory Filter Topology

noncomputable section

def poissonKernel (s ε t : ℝ) : ℝ :=
  ε / ((t - s) ^ 2 + ε ^ 2)

lemma poissonKernel_nonneg {s ε t : ℝ} (hε : 0 < ε) : 0 ≤ poissonKernel s ε t := by
  unfold poissonKernel
  positivity

lemma poissonKernel_le {s ε t : ℝ} (hε : 0 < ε) : poissonKernel s ε t ≤ ε⁻¹ := by
  unfold poissonKernel
  rw [div_le_iff₀ (by positivity)]
  have h1 : ε ^ 2 ≤ (t - s) ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (t - s)]
  have h2 : ε ≤ ε⁻¹ * ε ^ 2 := by
    have : ε⁻¹ * ε ^ 2 = ε := by field_simp
    linarith
  nlinarith [inv_pos.2 hε]

lemma poissonKernel_measurable (s ε : ℝ) : Measurable (fun t : ℝ => poissonKernel s ε t) := by
  unfold poissonKernel
  fun_prop

lemma poissonKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : ℝ => poissonKernel s ε t) μ := by
  refine Integrable.of_bound (poissonKernel_measurable s ε).aestronglyMeasurable (ε⁻¹) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (poissonKernel_nonneg hε)]
  exact poissonKernel_le hε

private lemma hasDerivAt_arctan_sub_div (t : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.arctan ((x - t) / ε)) (poissonKernel s ε t) s := by
  have hlin : HasDerivAt (fun x : ℝ => (x - t) / ε) (1 / ε) s := by
    have h1 : HasDerivAt (fun x : ℝ => x - t) 1 s := (hasDerivAt_id s).sub_const t
    simpa [one_div] using h1.div_const ε
  have hcomp := (Real.hasDerivAt_arctan ((s - t) / ε)).comp s hlin
  have heq : 1 / (1 + ((s - t) / ε) ^ 2) * (1 / ε) = poissonKernel s ε t := by
    unfold poissonKernel
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hden : (t - s) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [← heq]
  exact hcomp

private lemma setIntegral_Ioc_poissonKernel (a b t : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Set.Ioc a b, poissonKernel s ε t =
      Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε) := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_arctan_sub_div t hε s) ?_
  refine Continuous.intervalIntegrable ?_ a b
  unfold poissonKernel
  refine continuous_const.div ?_ (fun s => by positivity)
  fun_prop

private def halfIndicator (a b t : ℝ) : ℝ :=
  if a < t ∧ t < b then Real.pi
  else if t = a ∨ t = b then Real.pi / 2
  else 0

private lemma tendsto_arctan_diff (a b t : ℝ) (hab : a < b) :
    Tendsto (fun n : ℕ =>
      Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹) - Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (halfIndicator a b t)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpos : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => Real.arctan (c / ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.pi / 2)) := by
    intro c hc
    have h1 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hc hnat
    have h2 : Tendsto (fun n : ℕ => Real.arctan (c * ((n : ℝ) + 1))) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
    exact h2.congr fun n => by simp [div_inv_eq_mul]
  have hneg : ∀ c : ℝ, c < 0 →
      Tendsto (fun n : ℕ => Real.arctan (c / ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (-(Real.pi / 2))) := by
    intro c hc
    have h1 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hc hnat
    have h2 : Tendsto (fun n : ℕ => Real.arctan (c * ((n : ℝ) + 1))) atTop (𝓝 (-(Real.pi / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h1
    exact h2.congr fun n => by simp [div_inv_eq_mul]
  unfold halfIndicator
  by_cases h1 : a < t ∧ t < b
  · rw [if_pos h1]
    have h := (hpos (b - t) (sub_pos.2 h1.2)).sub (hneg (a - t) (sub_neg.2 h1.1))
    simpa [sub_neg_eq_add, add_halves] using h
  · rw [if_neg h1]
    by_cases h2 : t = a ∨ t = b
    · rw [if_pos h2]
      rcases h2 with hta | htb
      · rw [hta]
        have h := (hpos (b - a) (sub_pos.2 hab)).sub
          (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [sub_self, zero_div, Real.arctan_zero] using h
      · rw [htb]
        have h := (tendsto_const_nhds (x := (0 : ℝ))).sub
          (hneg (a - b) (sub_neg.2 hab))
        simpa [sub_self, zero_div, Real.arctan_zero] using h
    · rw [if_neg h2]
      push Not at h2
      have hcases : t < a ∨ b < t := by
        rcases lt_trichotomy t a with hlt | rfl | hgt
        · exact Or.inl hlt
        · exact absurd rfl h2.1
        · rcases lt_trichotomy t b with hlt2 | rfl | hgt2
          · exact absurd ⟨hgt, hlt2⟩ h1
          · exact absurd rfl h2.2
          · exact Or.inr hgt2
      rcases hcases with hlt | hgt
      · have h := (hpos (b - t) (by linarith)).sub (hpos (a - t) (by linarith))
        simpa [sub_self] using h
      · have h := (hneg (b - t) (by linarith)).sub (hneg (a - t) (by linarith))
        simpa [sub_self] using h

private lemma integral_halfIndicator_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hP : ∀ s : ℝ, ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, poissonKernel s ε t ∂μ = ∫ t : ℝ, poissonKernel s ε t ∂ν)
    {a b : ℝ} (hab : a < b) :
    ∫ t : ℝ, halfIndicator a b t ∂μ = ∫ t : ℝ, halfIndicator a b t ∂ν := by
  have hstep : ∀ n : ℕ,
      ∫ t : ℝ, (Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹) -
        Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹)) ∂μ =
      ∫ t : ℝ, (Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹) -
        Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹)) ∂ν := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hswap : ∀ ρ : Measure ℝ, [IsFiniteMeasure ρ] →
        ∫ t : ℝ, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂ρ =
        ∫ s in Set.Ioc a b, (∫ t : ℝ, poissonKernel s ε t ∂ρ) := by
      intro ρ _
      have heq : (fun t : ℝ => Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) =
          fun t => ∫ s in Set.Ioc a b, poissonKernel s ε t := by
        ext t
        exact (setIntegral_Ioc_poissonKernel a b t hab.le hε).symm
      rw [heq]
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun t s : ℝ => poissonKernel s ε t)
          (ρ.prod (volume.restrict (Set.Ioc a b))) := by
        refine Continuous.aestronglyMeasurable ?_
        change Continuous (fun p : ℝ × ℝ => ε / ((p.1 - p.2) ^ 2 + ε ^ 2))
        refine continuous_const.div ?_ (fun p => by positivity)
        fun_prop
      have hint : Integrable
          (Function.uncurry fun t s : ℝ => poissonKernel s ε t)
          (ρ.prod (volume.restrict (Set.Ioc a b))) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
          isFiniteMeasure_restrict.2 (by simp)
        refine Integrable.of_bound hmeas (ε⁻¹) ?_
        filter_upwards with p
        rw [Function.uncurry, Real.norm_of_nonneg (poissonKernel_nonneg hε)]
        exact poissonKernel_le hε
      exact integral_integral_swap hint
    rw [hswap μ, hswap ν]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => hP s ε hε
  have hlim : ∀ ρ : Measure ℝ, [IsFiniteMeasure ρ] →
      Tendsto (fun n : ℕ => ∫ t : ℝ, (Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹) -
        Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹)) ∂ρ)
        atTop (𝓝 (∫ t : ℝ, halfIndicator a b t ∂ρ)) := by
    intro ρ _
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi) ?_
      (integrable_const Real.pi) ?_ ?_
    · intro n
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · intro n
      filter_upwards with t
      rw [Real.norm_eq_abs]
      have h1 : |Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹)| ≤ Real.pi / 2 :=
        abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have h2 : |Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹)| ≤ Real.pi / 2 :=
        abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have htri := abs_sub (Real.arctan ((b - t) / ((n : ℝ) + 1)⁻¹))
        (Real.arctan ((a - t) / ((n : ℝ) + 1)⁻¹))
      linarith
    · filter_upwards with t
      exact tendsto_arctan_diff a b t hab
  exact tendsto_nhds_unique (hlim μ) ((hlim ν).congr fun n => (hstep n).symm)

theorem measure_eq_of_poisson_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hP : ∀ s : ℝ, ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, poissonKernel s ε t ∂μ = ∫ t : ℝ, poissonKernel s ε t ∂ν) :
    μ = ν := by
  refine Measure.ext_of_Ioc μ ν fun a b hab => ?_
  let f : ℕ → ℝ → ℝ := fun n t =>
    halfIndicator (a + ((n : ℝ) + 1)⁻¹) (b + ((n : ℝ) + 1)⁻¹) t
  have hf_eq : ∀ n : ℕ, ∫ t : ℝ, f n t ∂μ = ∫ t : ℝ, f n t ∂ν := fun n =>
    integral_halfIndicator_eq μ ν hP (by linarith)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    unfold f halfIndicator
    refine Measurable.ite (measurableSet_Ioo) measurable_const ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton _).union (measurableSet_singleton _)
  have hf_meas' : ∀ n : ℕ, AEStronglyMeasurable (f n) ν := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    unfold f halfIndicator
    refine Measurable.ite (measurableSet_Ioo) measurable_const ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_singleton _).union (measurableSet_singleton _)
  have hf_lim : ∀ t : ℝ, Tendsto (fun n : ℕ => f n t) atTop
      (𝓝 ((Set.Ioc a b).indicator (fun _ => Real.pi) t)) := by
    intro t
    by_cases h1 : t ≤ a
    · have hconst : ∀ n : ℕ, f n t = 0 := by
        intro n
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        unfold f halfIndicator
        rw [if_neg (by intro h; linarith), if_neg (by rintro (h | h) <;> linarith)]
      have hind : (Set.Ioc a b).indicator (fun _ => Real.pi) t = 0 :=
        Set.indicator_of_notMem (fun h => not_lt.2 h1 h.1) _
      rw [hind]
      exact tendsto_const_nhds.congr fun n => (hconst n).symm
    · push Not at h1
      by_cases h2 : t ≤ b
      · have hev : ∀ᶠ n : ℕ in atTop, f n t = Real.pi := by
          rcases exists_nat_one_div_lt (sub_pos.2 h1) with ⟨N, hN⟩
          rw [eventually_atTop]
          refine ⟨N, fun n hn => ?_⟩
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          have hlt : ((n : ℝ) + 1)⁻¹ < t - a := by
            have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
              apply inv_anti₀ (by positivity)
              have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            linarith [show ((N : ℝ) + 1)⁻¹ = 1 / ((N : ℝ) + 1) by rw [one_div]]
          unfold f halfIndicator
          rw [if_pos ⟨by linarith, by linarith⟩]
        have hind : (Set.Ioc a b).indicator (fun _ => Real.pi) t = Real.pi :=
          Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨h1, h2⟩) _
        rw [hind]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · push Not at h2
        have hev : ∀ᶠ n : ℕ in atTop, f n t = 0 := by
          rcases exists_nat_one_div_lt (sub_pos.2 h2) with ⟨N, hN⟩
          rw [eventually_atTop]
          refine ⟨N, fun n hn => ?_⟩
          have hlt : ((n : ℝ) + 1)⁻¹ < t - b := by
            have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
              apply inv_anti₀ (by positivity)
              have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            linarith [show ((N : ℝ) + 1)⁻¹ = 1 / ((N : ℝ) + 1) by rw [one_div]]
          unfold f halfIndicator
          rw [if_neg (by intro h; linarith), if_neg (by rintro (h | h) <;> linarith)]
        have hind : (Set.Ioc a b).indicator (fun _ => Real.pi) t = 0 :=
          Set.indicator_of_notMem (fun h => not_le.2 h2 h.2) _
        rw [hind]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hf_bound : ∀ n t, ‖f n t‖ ≤ Real.pi := by
    intro n t
    unfold f halfIndicator
    split_ifs
    · rw [Real.norm_of_nonneg Real.pi_pos.le]
    · rw [Real.norm_of_nonneg (by positivity)]
      linarith [Real.pi_pos]
    · simp [Real.pi_pos.le]
  have hlim_μ := tendsto_integral_of_dominated_convergence (fun _ => Real.pi) hf_meas
    (integrable_const Real.pi) (fun n => Eventually.of_forall (hf_bound n))
    (Eventually.of_forall hf_lim)
  have hlim_ν := tendsto_integral_of_dominated_convergence (fun _ => Real.pi) hf_meas'
    (integrable_const Real.pi) (fun n => Eventually.of_forall (hf_bound n))
    (Eventually.of_forall hf_lim)
  have hint_eq : ∫ t : ℝ, (Set.Ioc a b).indicator (fun _ => Real.pi) t ∂μ =
      ∫ t : ℝ, (Set.Ioc a b).indicator (fun _ => Real.pi) t ∂ν :=
    tendsto_nhds_unique hlim_μ (hlim_ν.congr fun n => (hf_eq n).symm)
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hint_eq
  have hreal : (μ (Set.Ioc a b)).toReal = (ν (Set.Ioc a b)).toReal :=
    mul_right_cancel₀ Real.pi_ne_zero hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 hreal

end

end MO387170

namespace MO387170

open OMA.S_mo_387170 MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

section BasicSpectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Set ℝ → (H →L[ℂ] H)}

lemma E_idem (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    E S (E S x) = E S x := by
  have h := congrArg (· x) (hE.proj S hS).isIdempotentElem
  simpa [ContinuousLinearMap.mul_def] using h

lemma E_adjoint (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) :
    (E S).adjoint = E S :=
  (hE.proj S hS).isSelfAdjoint

lemma inner_E_left (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x y : H) :
    ⟪E S x, y⟫_ℂ = ⟪x, E S y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, E_adjoint hE hS]

lemma inner_E_self (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    ⟪x, E S x⟫_ℂ = ((‖E S x‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪x, E S x⟫_ℂ
      = ⟪x, E S (E S x)⟫_ℂ := by rw [E_idem hE hS]
    _ = ⟪E S x, E S x⟫_ℂ := by rw [← inner_E_left hE hS]
    _ = ((‖E S x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast

lemma spectralMeasure_apply (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    spectralMeasure hE x S = ENNReal.ofReal (‖E S x‖ ^ 2) :=
  Measure.ofMeasurable_apply S hS

lemma spectralMeasure_real_apply (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S)
    (x : H) : (spectralMeasure hE x).real S = ‖E S x‖ ^ 2 := by
  rw [Measure.real, spectralMeasure_apply hE hS, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma spectralMeasure_isFinite (hE : IsSpectralMeasure E) (x : H) :
    IsFiniteMeasure (spectralMeasure hE x) := by
  refine ⟨?_⟩
  rw [spectralMeasure_apply hE MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

lemma E_inter_apply (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (x : H) : E (S ∩ T) x = E S (E T x) := by
  have h := congrArg (· x) (hE.inter S T hS hT)
  simpa [ContinuousLinearMap.mul_def] using h

lemma E_disjoint_apply (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hd : Disjoint S T) (x : H) : E S (E T x) = 0 := by
  rw [← E_inter_apply hE hS hT, hd.inter_eq, hE.empty]
  rfl

lemma inner_E_disjoint (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hd : Disjoint S T) (x y : H) : ⟪E S x, E T y⟫_ℂ = 0 := by
  rw [inner_E_left hE hS, E_disjoint_apply hE hS hT hd, inner_zero_right]

lemma E_union_disjoint (hE : IsSpectralMeasure E) {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hd : Disjoint S T) (x : H) :
    E (S ∪ T) x = E S x + E T x := by
  let f : ℕ → Set ℝ
    | 0 => S
    | 1 => T
    | _ + 2 => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := by
    intro n
    rcases n with _ | _ | n <;> simp [f, hS, hT]
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [Function.onFun, f] at hij ⊢
    · exact hd
    · exact hd.symm
  have hunion : (⋃ n, f n) = S ∪ T := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      rcases n with _ | _ | n
      · exact Or.inl hn
      · exact Or.inr hn
      · exact absurd hn (Set.notMem_empty t)
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have hsum := hE.countAdd f hf_meas hf_disj x
  rw [hunion] at hsum
  have hfin : HasSum (fun n => E (f n) x) (E S x + E T x) := by
    have h0 : HasSum (fun n : ℕ => if n = 0 then E S x else 0) (E S x) := hasSum_ite_eq 0 (E S x)
    have h1 : HasSum (fun n : ℕ => if n = 1 then E T x else 0) (E T x) := hasSum_ite_eq 1 (E T x)
    refine (h0.add h1).congr_fun fun n => ?_
    rcases n with _ | _ | n <;> simp [f, hE.empty]
  exact hsum.unique hfin

lemma E_compl_apply (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    E Sᶜ x = x - E S x := by
  have h := E_union_disjoint hE hS hS.compl disjoint_compl_right x
  rw [Set.union_compl_self, hE.univ] at h
  change x = E S x + E Sᶜ x at h
  exact eq_sub_of_add_eq' h.symm

omit [CompleteSpace H] in
lemma norm_add_sq_of_inner_zero {u v : H} (h : ⟪u, v⟫_ℂ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  have hre : RCLike.re ⟪u, v⟫_ℂ = 0 := by rw [h]; simp
  linarith

lemma norm_sq_E_add_compl (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    ‖E S x‖ ^ 2 + ‖E Sᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : x = E S x + E Sᶜ x := by rw [E_compl_apply hE hS]; abel
  have horth : ⟪E S x, E Sᶜ x⟫_ℂ = 0 :=
    inner_E_disjoint hE hS hS.compl disjoint_compl_right x x
  have h1 := norm_add_sq_of_inner_zero horth
  rw [← hx] at h1
  exact h1.symm

lemma norm_E_le (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    ‖E S x‖ ≤ ‖x‖ := by
  have h := norm_sq_E_add_compl hE hS x
  nlinarith [norm_nonneg (E S x), norm_nonneg x, sq_nonneg ‖E Sᶜ x‖]

lemma E_finset_biUnion (hE : IsSpectralMeasure E) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Set ℝ) (hm : ∀ i ∈ s, MeasurableSet (P i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)) (x : H) :
    E (⋃ i ∈ s, P i) x = ∑ i ∈ s, E (P i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hE.empty]
  | insert a s ha ih =>
    have hm_a : MeasurableSet (P a) := hm a (Finset.mem_insert_self a s)
    have hm_s : ∀ i ∈ s, MeasurableSet (P i) := fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j) := fun i hi j hj =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hmsU : MeasurableSet (⋃ i ∈ s, P i) :=
      Finset.measurableSet_biUnion s hm_s
    have hda : Disjoint (P a) (⋃ i ∈ s, P i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hd a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, P i) = P a ∪ ⋃ i ∈ s, P i := by
      ext t
      simp
    rw [hunion, E_union_disjoint hE hm_a hmsU hda x, Finset.sum_insert ha, ih hm_s hd_s]

omit [CompleteSpace H] in
lemma norm_sq_sum_orth {ι : Type*} (s : Finset ι) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [norm_add_sq_of_inner_zero h0, ih (fun i hi j hj =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

lemma spectralMeasure_E (hE : IsSpectralMeasure E) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    spectralMeasure hE (E S x) = (spectralMeasure hE x).restrict S := by
  ext T hT
  rw [Measure.restrict_apply hT, spectralMeasure_apply hE hT,
    spectralMeasure_apply hE (hT.inter hS), E_inter_apply hE hT hS]

lemma spectralMeasure_add_disjoint (hE : IsSpectralMeasure E) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T) (x y : H) :
    spectralMeasure hE (E S x + E T y) =
      spectralMeasure hE (E S x) + spectralMeasure hE (E T y) := by
  ext U hU
  rw [Measure.add_apply, spectralMeasure_apply hE hU, spectralMeasure_apply hE hU,
    spectralMeasure_apply hE hU, map_add]
  have horth : ⟪E U (E S x), E U (E T y)⟫_ℂ = 0 := by
    rw [← E_inter_apply hE hU hS, ← E_inter_apply hE hU hT]
    exact inner_E_disjoint hE (hU.inter hS) (hU.inter hT)
      (hd.mono Set.inter_subset_right Set.inter_subset_right) x y
  rw [norm_add_sq_of_inner_zero horth, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

def boxSet (n : ℕ) : Set ℝ := Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

lemma boxSet_measurable (n : ℕ) : MeasurableSet (boxSet n) := measurableSet_Ioc

lemma boxSet_mono {m n : ℕ} (h : m ≤ n) : boxSet m ⊆ boxSet n := by
  intro t ht
  have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private def shellSet : ℕ → Set ℝ
  | 0 => boxSet 0
  | n + 1 => boxSet (n + 1) \ boxSet n

private lemma shellSet_measurable (n : ℕ) : MeasurableSet (shellSet n) := by
  cases n with
  | zero => exact boxSet_measurable 0
  | succ n => exact (boxSet_measurable (n + 1)).diff (boxSet_measurable n)

private lemma shellSet_disjoint : Pairwise (Function.onFun Disjoint shellSet) := by
  have hlt : ∀ m n : ℕ, m < n → Disjoint (shellSet m) (shellSet n) := by
    intro m n hmn
    cases n with
    | zero => omega
    | succ n =>
      rw [Set.disjoint_left]
      intro t hm hn
      have hsub : shellSet m ⊆ boxSet m := by
        cases m with
        | zero => exact Set.Subset.rfl
        | succ k => exact Set.sdiff_subset
      exact hn.2 (boxSet_mono (by omega) (hsub hm))
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt m n h
  · exact (hlt n m h).symm

private lemma iUnion_shellSet_range (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), shellSet k) = boxSet n := by
  induction n with
  | zero => simp [shellSet]
  | succ n ih =>
    ext t
    simp only [Finset.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, ht⟩
      by_cases hkn : k = n + 1
      · subst hkn; exact ht.1
      · have hmem : t ∈ ⋃ j ∈ Finset.range (n + 1), shellSet j :=
          Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ht⟩⟩
        rw [ih] at hmem
        exact boxSet_mono (Nat.le_succ n) hmem
    · intro ht
      by_cases hprev : t ∈ boxSet n
      · rw [← ih] at hprev
        rcases Set.mem_iUnion.1 hprev with ⟨k, hk⟩
        rcases Set.mem_iUnion.1 hk with ⟨hk', ht'⟩
        exact ⟨k, by have := Finset.mem_range.1 hk'; omega, ht'⟩
      · exact ⟨n + 1, Nat.lt_succ_self _, ⟨ht, hprev⟩⟩

private lemma iUnion_shellSet_univ : (⋃ n : ℕ, shellSet n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  have ht : t ∈ boxSet n := by
    have h1 := (abs_lt.1 hn).1
    have h2 := (abs_lt.1 hn).2
    exact ⟨by linarith, by linarith⟩
  rw [← iUnion_shellSet_range n] at ht
  rcases Set.mem_iUnion.1 ht with ⟨k, hk⟩
  rcases Set.mem_iUnion.1 hk with ⟨_, ht'⟩
  exact ⟨k, ht'⟩

lemma tendsto_E_boxSet (hE : IsSpectralMeasure E) (x : H) :
    Tendsto (fun n : ℕ => E (boxSet n) x) atTop (𝓝 x) := by
  have hsum := hE.countAdd shellSet shellSet_measurable shellSet_disjoint x
  rw [iUnion_shellSet_univ, hE.univ] at hsum
  have hlim := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun n => ?_
  have hbi := E_finset_biUnion hE (Finset.range (n + 1)) shellSet
    (fun k _ => shellSet_measurable k)
    (fun i _ j _ hij => shellSet_disjoint hij) x
  rw [iUnion_shellSet_range n] at hbi
  exact hbi.symm

end BasicSpectral

section Resolvent

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}

omit [CompleteSpace H] in
private lemma A_map_zero : A (0 : A.domain) = 0 := A.toFun.map_zero
omit [CompleteSpace H] in
private lemma A_map_add (x y : A.domain) : A (x + y) = A x + A y := A.toFun.map_add x y
omit [CompleteSpace H] in
private lemma A_map_sub (x y : A.domain) : A (x - y) = A x - A y := A.toFun.map_sub x y
omit [CompleteSpace H] in
private lemma A_map_smul (c : ℂ) (x : A.domain) : A (c • x) = c • A x := A.toFun.map_smul c x
omit [CompleteSpace H] in
private lemma A_map_sum {ι : Type*} (s : Finset ι) (f : ι → A.domain) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := map_sum A.toFun f s

private lemma inner_A_self_im (hRes : IsSpectralResolution E A) (x : A.domain) :
    (⟪(x : H), A x⟫_ℂ).im = 0 := by
  rw [hRes.inner_apply_eq x]
  have hint_sq : Integrable (fun t : ℝ => t ^ 2) (spectralMeasure hRes.measure (x : H)) :=
    (hRes.mem_domain_iff (x : H)).1 x.property
  have := spectralMeasure_isFinite hRes.measure (x : H)
  have hint : Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hRes.measure (x : H)) := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' (by fun_prop) ?_
    filter_upwards with t
    simp only [Pi.add_apply, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  simp

lemma A_symmetric (hRes : IsSpectralResolution E A) (x y : A.domain) :
    ⟪(x : H), A y⟫_ℂ = ⟪A x, (y : H)⟫_ℂ := by
  have hadd : (⟪((x + y : A.domain) : H), A (x + y)⟫_ℂ).im = 0 :=
    inner_A_self_im hRes (x + y)
  have hsmul : (⟪((x + Complex.I • y : A.domain) : H), A (x + Complex.I • y)⟫_ℂ).im = 0 :=
    inner_A_self_im hRes (x + Complex.I • y)
  have hx := inner_A_self_im hRes x
  have hy := inner_A_self_im hRes y
  have h1 : ⟪((x + y : A.domain) : H), A (x + y)⟫_ℂ =
      ⟪(x : H), A x⟫_ℂ + ⟪(x : H), A y⟫_ℂ + ⟪(y : H), A x⟫_ℂ + ⟪(y : H), A y⟫_ℂ := by
    rw [Submodule.coe_add, A_map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h2 : ⟪((x + Complex.I • y : A.domain) : H), A (x + Complex.I • y)⟫_ℂ =
      ⟪(x : H), A x⟫_ℂ + Complex.I * ⟪(x : H), A y⟫_ℂ -
      Complex.I * ⟪(y : H), A x⟫_ℂ + ⟪(y : H), A y⟫_ℂ := by
    rw [Submodule.coe_add, Submodule.coe_smul, A_map_add, A_map_smul,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h1] at hadd
  rw [h2] at hsmul
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, hx, hy, add_zero] at hadd hsmul
  have hconj : ⟪A x, (y : H)⟫_ℂ = starRingEnd ℂ ⟪(y : H), A x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj]
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

lemma E_mem_domain_of_subset_Icc (hRes : IsSpectralResolution E A) {S : Set ℝ}
    (hS : MeasurableSet S) {R : ℝ} (hR : S ⊆ Set.Icc (-R) R) (x : H) :
    E S x ∈ A.domain := by
  rw [hRes.mem_domain_iff, spectralMeasure_E hRes.measure hS]
  have := spectralMeasure_isFinite hRes.measure x
  refine Integrable.of_bound (by fun_prop) (R ^ 2) ?_
  rw [ae_restrict_iff' hS]
  filter_upwards with t ht
  have hbt := hR ht
  rw [Real.norm_of_nonneg (sq_nonneg t)]
  nlinarith [hbt.1, hbt.2]

private lemma A_E_orth_bounded (hRes : IsSpectralResolution E A) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {R₁ R₂ : ℝ}
    (hR₁ : S ⊆ Set.Icc (-R₁) R₁) (hR₂ : T ⊆ Set.Icc (-R₂) R₂)
    (hd : Disjoint S T) (x y : H) :
    ⟪E T y, A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR₁ x⟩⟫_ℂ = 0 := by
  have hre : ∀ y' : H,
      (⟪E T y', A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR₁ x⟩⟫_ℂ).re = 0 := by
    intro y'
    let u : A.domain := ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR₁ x⟩
    let v : A.domain := ⟨E T y', E_mem_domain_of_subset_Icc hRes hT hR₂ y'⟩
    have hμ := spectralMeasure_add_disjoint hRes.measure hS hT hd x y'
    have h1 : ⟪((u + v : A.domain) : H), A (u + v)⟫_ℂ =
        ⟪(u : H), A u⟫_ℂ + ⟪(v : H), A v⟫_ℂ := by
      rw [hRes.inner_apply_eq (u + v), hRes.inner_apply_eq u, hRes.inner_apply_eq v]
      change ∫ t : ℝ, (t : ℂ) ∂spectralMeasure hRes.measure (E S x + E T y') =
        (∫ t : ℝ, (t : ℂ) ∂spectralMeasure hRes.measure (E S x)) +
        (∫ t : ℝ, (t : ℂ) ∂spectralMeasure hRes.measure (E T y'))
      rw [hμ]
      have hint1 : Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hRes.measure (E S x)) := by
        rw [spectralMeasure_E hRes.measure hS]
        have := spectralMeasure_isFinite hRes.measure x
        refine Integrable.of_bound (by fun_prop) (max R₁ 0) ?_
        rw [ae_restrict_iff' hS]
        filter_upwards with t ht
        have hbt := hR₁ ht
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hbt.1, le_max_left R₁ 0], by linarith [hbt.2, le_max_left R₁ 0]⟩
      have hint2 : Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hRes.measure (E T y')) := by
        rw [spectralMeasure_E hRes.measure hT]
        have := spectralMeasure_isFinite hRes.measure y'
        refine Integrable.of_bound (by fun_prop) (max R₂ 0) ?_
        rw [ae_restrict_iff' hT]
        filter_upwards with t ht
        have hbt := hR₂ ht
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hbt.1, le_max_left R₂ 0], by linarith [hbt.2, le_max_left R₂ 0]⟩
      exact integral_add_measure hint1 hint2
    have h2 : ⟪((u + v : A.domain) : H), A (u + v)⟫_ℂ =
        ⟪(u : H), A u⟫_ℂ + ⟪(u : H), A v⟫_ℂ + ⟪(v : H), A u⟫_ℂ + ⟪(v : H), A v⟫_ℂ := by
      rw [Submodule.coe_add, A_map_add, inner_add_left, inner_add_right, inner_add_right]
      ring
    have hsum0 : ⟪(u : H), A v⟫_ℂ + ⟪(v : H), A u⟫_ℂ = 0 := by
      have := h2.symm.trans h1
      linear_combination this
    have hsym : ⟪(u : H), A v⟫_ℂ = starRingEnd ℂ ⟪(v : H), A u⟫_ℂ := by
      rw [A_symmetric hRes u v, inner_conj_symm]
    rw [hsym] at hsum0
    have hre0 := congrArg Complex.re hsum0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre0
    linarith
  apply Complex.ext
  · exact hre y
  · have hi := hre (Complex.I • y)
    rw [map_smul, inner_smul_left, Complex.conj_I] at hi
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, neg_mul, one_mul, neg_neg] at hi
    exact hi

lemma E_A_E_eq (hRes : IsSpectralResolution E A) {S : Set ℝ} (hS : MeasurableSet S)
    {R : ℝ} (hR : S ⊆ Set.Icc (-R) R) (x : H) :
    E S (A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR x⟩) =
      A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR x⟩ := by
  set w := A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR x⟩
  have hcompl : E Sᶜ w = 0 := by
    have horth : ∀ n : ℕ, ⟪E (boxSet n) (E Sᶜ w), w⟫_ℂ = 0 := by
      intro n
      rw [← E_inter_apply hRes.measure (boxSet_measurable n) hS.compl]
      have hsub : boxSet n ∩ Sᶜ ⊆ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun t ht =>
        ⟨ht.1.1.le, ht.1.2⟩
      have hd : Disjoint S (boxSet n ∩ Sᶜ) :=
        disjoint_compl_right.mono_right Set.inter_subset_right
      exact A_E_orth_bounded hRes hS ((boxSet_measurable n).inter hS.compl) hR hsub hd x w
    have hlim : Tendsto (fun n : ℕ => ⟪E (boxSet n) (E Sᶜ w), w⟫_ℂ) atTop
        (𝓝 ⟪E Sᶜ w, w⟫_ℂ) :=
      ((Continuous.inner continuous_id continuous_const).tendsto (E Sᶜ w)).comp
        (tendsto_E_boxSet hRes.measure (E Sᶜ w))
    have h0 : ⟪E Sᶜ w, w⟫_ℂ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (horth n).symm)
    rw [inner_E_left hRes.measure hS.compl, inner_E_self hRes.measure hS.compl] at h0
    have hsq : ‖E Sᶜ w‖ ^ 2 = 0 := by exact_mod_cast h0
    have hn0 : ‖E Sᶜ w‖ = 0 := sq_eq_zero_iff.1 hsq
    exact norm_eq_zero.1 hn0
  have hsub := E_compl_apply hRes.measure hS w
  rw [hcompl] at hsub
  exact (sub_eq_zero.1 hsub.symm).symm

lemma norm_A_E_sub_smul_le (hRes : IsSpectralResolution E A) {S : Set ℝ} (hS : MeasurableSet S)
    {c M : ℝ} (hM : 0 ≤ M) (hsub : S ⊆ Set.Icc (c - M) (c + M))
    {R : ℝ} (hR : S ⊆ Set.Icc (-R) R) (x : H) :
    ‖A ⟨E S x, E_mem_domain_of_subset_Icc hRes hS hR x⟩ - (c : ℂ) • E S x‖ ≤ M * ‖E S x‖ := by
  have hRc : S ⊆ Set.Icc (-(|c| + M)) (|c| + M) := fun t ht =>
    ⟨by linarith [(hsub ht).1, neg_abs_le c], by linarith [(hsub ht).2, le_abs_self c]⟩
  have hquad : ∀ (u : H) (hu : E S u = u) (hu_dom : u ∈ A.domain),
      ‖⟪u, A ⟨u, hu_dom⟩ - (c : ℂ) • u⟫_ℂ‖ ≤ M * ‖u‖ ^ 2 := by
    intro u hu hu_dom
    have := spectralMeasure_isFinite hRes.measure u
    have hμ : spectralMeasure hRes.measure u = (spectralMeasure hRes.measure u).restrict S := by
      conv_lhs => rw [← hu]
      exact spectralMeasure_E hRes.measure hS u
    have htot : (spectralMeasure hRes.measure u).real Set.univ = ‖u‖ ^ 2 := by
      rw [spectralMeasure_real_apply hRes.measure MeasurableSet.univ, hRes.measure.univ]
      rfl
    have hinner : ⟪u, A ⟨u, hu_dom⟩ - (c : ℂ) • u⟫_ℂ =
        ∫ t : ℝ, ((t - c : ℝ) : ℂ) ∂spectralMeasure hRes.measure u := by
      rw [inner_sub_right, inner_smul_right, hRes.inner_apply_eq ⟨u, hu_dom⟩,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      have hint1 : Integrable (fun t : ℝ => (t : ℂ)) (spectralMeasure hRes.measure u) := by
        rw [hμ]
        refine Integrable.of_bound (by fun_prop) (|c| + M) ?_
        rw [ae_restrict_iff' hS]
        filter_upwards with t ht
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.2 (hRc ht)
      have hint2 : Integrable (fun _ : ℝ => (c : ℂ)) (spectralMeasure hRes.measure u) :=
        integrable_const _
      have heq : (fun t : ℝ => ((t - c : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) - (c : ℂ) := by
        ext t; exact Complex.ofReal_sub t c
      rw [heq, integral_sub hint1 hint2, integral_const, htot]
      simp only [Complex.real_smul, Complex.ofReal_pow, mul_comm]
      rfl
    rw [hinner]
    have hbound : ∀ᵐ t ∂spectralMeasure hRes.measure u, ‖((t - c : ℝ) : ℂ)‖ ≤ M := by
      rw [hμ, ae_restrict_iff' hS]
      filter_upwards with t ht
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(hsub ht).1], by linarith [(hsub ht).2]⟩
    have hle := norm_integral_le_of_norm_le_const hbound
    simpa [htot, mul_comm] using hle
  set u := E S x
  have hu : E S u = u := E_idem hRes.measure hS x
  have hu_dom : u ∈ A.domain := E_mem_domain_of_subset_Icc hRes hS hR x
  set w := A ⟨u, hu_dom⟩ - (c : ℂ) • u
  have hw : E S w = w := by
    simp only [w, u, map_sub, map_smul, E_A_E_eq hRes hS hR x, E_idem hRes.measure hS x]
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; positivity
  by_cases hu0 : u = 0
  · exfalso
    have h0 : A ⟨u, hu_dom⟩ = 0 := by
      have : (⟨u, hu_dom⟩ : A.domain) = 0 := Subtype.ext hu0
      rw [this, A_map_zero]
    exact hw0 (by dsimp only [w]; rw [h0, hu0, smul_zero, sub_self])
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let u' : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  let v' : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu' : E S u' = u' := by simp [u', hu]
  have hv' : E S v' = v' := by simp [v', hw]
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hun.le),
      inv_mul_cancel₀ (ne_of_gt hun)]
  have hv'_norm : ‖v'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hwn.le),
      inv_mul_cancel₀ (ne_of_gt hwn)]
  have hu'_dom : u' ∈ A.domain := by rw [← hu']; exact E_mem_domain_of_subset_Icc hRes hS hR u'
  have hv'_dom : v' ∈ A.domain := by rw [← hv']; exact E_mem_domain_of_subset_Icc hRes hS hR v'
  let Tu : H := A ⟨u', hu'_dom⟩ - (c : ℂ) • u'
  let Tv : H := A ⟨v', hv'_dom⟩ - (c : ℂ) • v'
  have hTu : Tu = ((‖u‖⁻¹ : ℝ) : ℂ) • w := by
    have h1 : (⟨u', hu'_dom⟩ : A.domain) = ((‖u‖⁻¹ : ℝ) : ℂ) • (⟨u, hu_dom⟩ : A.domain) := rfl
    change A ⟨u', hu'_dom⟩ - (c : ℂ) • (((‖u‖⁻¹ : ℝ) : ℂ) • u) = ((‖u‖⁻¹ : ℝ) : ℂ) • (A ⟨u, hu_dom⟩ - (c : ℂ) • u)
    rw [h1, A_map_smul, smul_sub, smul_comm ((‖u‖⁻¹ : ℝ) : ℂ) (c : ℂ) u]
  have hinner_vu : ⟪v', Tu⟫_ℂ = ((‖w‖ / ‖u‖ : ℝ) : ℂ) := by
    rw [hTu, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    push_cast
    have hw_ne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hwn
    have hu_ne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hun
    field_simp
    rfl
  have hsym_uv : ⟪u', Tv⟫_ℂ = starRingEnd ℂ ⟪v', Tu⟫_ℂ := by
    have hs := A_symmetric hRes ⟨u', hu'_dom⟩ ⟨v', hv'_dom⟩
    simp only [Tu, Tv, inner_sub_right, inner_smul_right, map_sub, map_mul, Complex.conj_ofReal]
    rw [hs, inner_conj_symm, inner_conj_symm]
  have hpol : 4 * (‖w‖ / ‖u‖) =
      (⟪u' + v', (A ⟨u' + v', A.domain.add_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' + v'))⟫_ℂ).re -
      (⟪u' - v', (A ⟨u' - v', A.domain.sub_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' - v'))⟫_ℂ).re := by
    have hplus : A ⟨u' + v', A.domain.add_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' + v') = Tu + Tv := by
      have : (⟨u' + v', A.domain.add_mem hu'_dom hv'_dom⟩ : A.domain) =
          ⟨u', hu'_dom⟩ + ⟨v', hv'_dom⟩ := rfl
      rw [this, A_map_add, smul_add]
      simp only [Tu, Tv]
      abel
    have hminus : A ⟨u' - v', A.domain.sub_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' - v') = Tu - Tv := by
      have : (⟨u' - v', A.domain.sub_mem hu'_dom hv'_dom⟩ : A.domain) =
          ⟨u', hu'_dom⟩ - ⟨v', hv'_dom⟩ := rfl
      rw [this, A_map_sub, smul_sub]
      simp only [Tu, Tv]
      abel
    rw [hplus, hminus]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re, hsym_uv, Complex.conj_re, hinner_vu, Complex.ofReal_re]
    ring
  have hp_le : (⟪u' + v', (A ⟨u' + v', A.domain.add_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' + v'))⟫_ℂ).re ≤
      M * ‖u' + v'‖ ^ 2 := by
    have h := hquad (u' + v') (by simp [map_add, hu', hv']) (A.domain.add_mem hu'_dom hv'_dom)
    exact le_trans (Complex.re_le_norm _) h
  have hm_ge : -(M * ‖u' - v'‖ ^ 2) ≤
      (⟪u' - v', (A ⟨u' - v', A.domain.sub_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' - v'))⟫_ℂ).re := by
    have h := hquad (u' - v') (by simp [map_sub, hu', hv']) (A.domain.sub_mem hu'_dom hv'_dom)
    have := Complex.abs_re_le_norm (⟪u' - v',
      A ⟨u' - v', A.domain.sub_mem hu'_dom hv'_dom⟩ - (c : ℂ) • (u' - v')⟫_ℂ)
    linarith [(abs_le.1 (le_trans this h)).1]
  have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 2 * (‖u'‖ ^ 2 + ‖v'‖ ^ 2) :=
    parallelogram_law_with_norm ℂ u' v'
  have hdiv : ‖w‖ / ‖u‖ ≤ M := by
    rw [hu'_norm, hv'_norm] at hpar
    nlinarith
  exact (div_le_iff₀ hun).1 hdiv

lemma norm_A_sub_smul_sq (hRes : IsSpectralResolution E A) (z : ℂ) (u : A.domain) :
    ‖A u - z • (u : H)‖ ^ 2 =
      ‖A u - ((z.re : ℝ) : ℂ) • (u : H)‖ ^ 2 + z.im ^ 2 * ‖(u : H)‖ ^ 2 := by
  set v : H := A u - ((z.re : ℝ) : ℂ) • (u : H)
  have hrew : A u - z • (u : H) = v + (-(z.im : ℂ) * Complex.I) • (u : H) := by
    have hz : z = ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    rw [add_smul]
    simp only [v, neg_mul, neg_smul]
    abel
  rw [hrew, norm_add_sq (𝕜 := ℂ)]
  have hv_inner : (⟪v, (u : H)⟫_ℂ).im = 0 := by
    have h1 : ⟪v, (u : H)⟫_ℂ = starRingEnd ℂ ⟪(u : H), v⟫_ℂ := (inner_conj_symm _ _).symm
    rw [h1, Complex.conj_im]
    simp only [v, inner_sub_right, inner_smul_right, Complex.sub_im, inner_A_self_im hRes u,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    change -(0 - ((z.re : ℂ) * ((‖(u : H)‖ : ℂ) ^ 2)).im) = 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
    ring
  have hcross : RCLike.re ⟪v, (-(z.im : ℂ) * Complex.I) • (u : H)⟫_ℂ = 0 := by
    rw [inner_smul_right]
    change ((-(z.im : ℂ) * Complex.I) * ⟪v, (u : H)⟫_ℂ).re = 0
    simp [hv_inner]
  have hnorm2 : ‖(-(z.im : ℂ) * Complex.I) • (u : H)‖ ^ 2 = z.im ^ 2 * ‖(u : H)‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [hcross, hnorm2]
  ring

lemma abs_im_mul_norm_le (hRes : IsSpectralResolution E A) (z : ℂ) (u : A.domain) :
    |z.im| * ‖(u : H)‖ ≤ ‖A u - z • (u : H)‖ := by
  have hsq := norm_A_sub_smul_sq hRes z u
  have h1 : (|z.im| * ‖(u : H)‖) ^ 2 ≤ ‖A u - z • (u : H)‖ ^ 2 := by
    rw [mul_pow, sq_abs, hsq]
    nlinarith [sq_nonneg ‖A u - ((z.re : ℝ) : ℂ) • (u : H)‖]
  nlinarith [norm_nonneg (A u - z • (u : H)), mul_nonneg (abs_nonneg z.im) (norm_nonneg (u : H))]

private def subIoc (n k : ℕ) (j : Fin (k + 1)) : Set ℝ :=
  Set.Ioc (-((n : ℝ) + 1) + (j.val : ℝ) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)))
          (-((n : ℝ) + 1) + ((j.val : ℝ) + 1) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)))

private def subMid (n k : ℕ) (j : Fin (k + 1)) : ℝ :=
  -((n : ℝ) + 1) + ((j.val : ℝ) + 1 / 2) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1))

private lemma subIoc_measurable (n k : ℕ) (j : Fin (k + 1)) : MeasurableSet (subIoc n k j) :=
  measurableSet_Ioc

private lemma subIoc_subset_mid (n k : ℕ) (j : Fin (k + 1)) :
    subIoc n k j ⊆
      Set.Icc (subMid n k j - ((n : ℝ) + 1) / ((k : ℝ) + 1))
              (subMid n k j + ((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
  intro t ht
  simp only [subIoc, subMid, Set.mem_Ioc, Set.mem_Icc] at ht ⊢
  have hL : -((n : ℝ) + 1) + ((j.val : ℝ) + 1 / 2) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) -
      ((n : ℝ) + 1) / ((k : ℝ) + 1) =
      -((n : ℝ) + 1) + (j.val : ℝ) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) := by ring
  have hR : -((n : ℝ) + 1) + ((j.val : ℝ) + 1 / 2) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) +
      ((n : ℝ) + 1) / ((k : ℝ) + 1) =
      -((n : ℝ) + 1) + ((j.val : ℝ) + 1) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) := by ring
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma subIoc_subset_box (n k : ℕ) (j : Fin (k + 1)) :
    subIoc n k j ⊆ boxSet n := by
  intro t ht
  simp only [subIoc, boxSet, Set.mem_Ioc] at ht ⊢
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj1 : (j.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast j.isLt
  have hh : 0 < 2 * ((n : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
  have htop : ((j.val : ℝ) + 1) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) ≤ 2 * ((n : ℝ) + 1) := by
    calc ((j.val : ℝ) + 1) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1))
        ≤ ((k : ℝ) + 1) * (2 * ((n : ℝ) + 1) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hj1 hh.le
      _ = 2 * ((n : ℝ) + 1) := by field_simp
  exact ⟨by nlinarith, by linarith⟩

private lemma subIoc_disjoint (n k : ℕ) {i j : Fin (k + 1)} (hij : i ≠ j) :
    Disjoint (subIoc n k i) (subIoc n k j) := by
  have hstep : ∀ a b : Fin (k + 1), a.val < b.val → Disjoint (subIoc n k a) (subIoc n k b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro t ha hb
    simp only [subIoc, Set.mem_Ioc] at ha hb
    have hle : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
    have hh : 0 < 2 * ((n : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
    nlinarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hstep i j h
  · exact (hstep j i h).symm

private lemma iUnion_subIoc (n k : ℕ) :
    (⋃ j ∈ (Finset.univ : Finset (Fin (k + 1))), subIoc n k j) = boxSet n := by
  ext t
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact subIoc_subset_box n k j hj
  · intro ht
    simp only [boxSet, Set.mem_Ioc] at ht
    set M : ℝ := (n : ℝ) + 1
    set h : ℝ := 2 * M / ((k : ℝ) + 1)
    have hM : 0 < M := by positivity
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hh : 0 < h := by positivity
    have hpos : 0 < (t + M) / h := div_pos (by linarith [ht.1]) hh
    have hle : (t + M) / h ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hh]
      have hmul : ((k : ℝ) + 1) * h = 2 * M := by
        simp only [h]
        field_simp
      linarith [ht.2]
    let q : ℕ := Nat.ceil ((t + M) / h) - 1
    have hceil_pos : 1 ≤ Nat.ceil ((t + M) / h) := Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have := Nat.ceil_eq_zero.1 h0
      linarith)
    have hceil_le : Nat.ceil ((t + M) / h) ≤ k + 1 := Nat.ceil_le.2 (by exact_mod_cast hle)
    have hq_lt : q < k + 1 := by omega
    refine ⟨⟨q, hq_lt⟩, ?_⟩
    simp only [subIoc, Set.mem_Ioc]
    have hq_succ : (q : ℝ) + 1 = (Nat.ceil ((t + M) / h) : ℝ) := by
      have : q + 1 = Nat.ceil ((t + M) / h) := by omega
      exact_mod_cast this
    have hlt_q : (q : ℝ) < (t + M) / h := Nat.lt_ceil.1 (show q < Nat.ceil ((t + M) / h) by omega)
    have hle_q : (t + M) / h ≤ (q : ℝ) + 1 := by
      rw [hq_succ]
      exact Nat.le_ceil _
    rw [lt_div_iff₀ hh] at hlt_q
    rw [div_le_iff₀ hh] at hle_q
    exact ⟨by linarith, by linarith⟩

private lemma boxSet_subset_Icc (n : ℕ) :
    boxSet n ⊆ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
  fun _ ht => ⟨ht.1.le, ht.2⟩

private lemma E_box_comm_A (hRes : IsSpectralResolution E A) {m n : ℕ} (hmn : m ≤ n) (x : H) :
    E (boxSet m) (A ⟨E (boxSet n) x,
      E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) x⟩) =
    A ⟨E (boxSet m) x,
      E_mem_domain_of_subset_Icc hRes (boxSet_measurable m) (boxSet_subset_Icc m) x⟩ := by
  let D : Set ℝ := boxSet n \ boxSet m
  have hD : MeasurableSet D := (boxSet_measurable n).diff (boxSet_measurable m)
  have hDsub : D ⊆ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    Set.sdiff_subset.trans (boxSet_subset_Icc n)
  have hd : Disjoint (boxSet m) D := disjoint_sdiff_self_right
  have hunion : boxSet m ∪ D = boxSet n := Set.union_sdiff_cancel (boxSet_mono hmn)
  have hsplit : E (boxSet n) x = E (boxSet m) x + E D x := by
    rw [← hunion, E_union_disjoint hRes.measure (boxSet_measurable m) hD hd x]
  have hdom_split :
      (⟨E (boxSet n) x, E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) x⟩ : A.domain) =
      ⟨E (boxSet m) x, E_mem_domain_of_subset_Icc hRes (boxSet_measurable m) (boxSet_subset_Icc m) x⟩ +
      ⟨E D x, E_mem_domain_of_subset_Icc hRes hD hDsub x⟩ := Subtype.ext hsplit
  rw [hdom_split, A_map_add, map_add,
    E_A_E_eq hRes (boxSet_measurable m) (boxSet_subset_Icc m) x]
  have hkill : E (boxSet m) (A ⟨E D x, E_mem_domain_of_subset_Icc hRes hD hDsub x⟩) = 0 := by
    rw [← E_A_E_eq hRes hD hDsub x, E_disjoint_apply hRes.measure (boxSet_measurable m) hD hd]
  rw [hkill, add_zero]

private def approxBox (E : Set ℝ → (H →L[ℂ] H)) (z : ℂ) (n k : ℕ) (x : H) : H :=
  ∑ j : Fin (k + 1), ((subMid n k j : ℂ) - z)⁻¹ • E (subIoc n k j) x

private lemma approxBox_in_box (hE : IsSpectralMeasure E) (z : ℂ) (n k : ℕ) (x : H) :
    E (boxSet n) (approxBox E z n k x) = approxBox E z n k x := by
  unfold approxBox
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← E_inter_apply hE (boxSet_measurable n) (subIoc_measurable n k j),
    Set.inter_eq_right.2 (subIoc_subset_box n k j)]

private lemma approxBox_mem_domain (hRes : IsSpectralResolution E A) (z : ℂ) (n k : ℕ) (x : H) :
    approxBox E z n k x ∈ A.domain := by
  rw [← approxBox_in_box hRes.measure z n k x]
  exact E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) _

private lemma norm_A_sub_z_approxBox (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0)
    (n k : ℕ) (x : H) :
    ‖A ⟨approxBox E z n k x, approxBox_mem_domain hRes z n k x⟩ -
      z • approxBox E z n k x - E (boxSet n) x‖ ≤
      (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) * ‖x‖ := by
  have hsub_dom : ∀ j : Fin (k + 1), E (subIoc n k j) x ∈ A.domain := fun j =>
    E_mem_domain_of_subset_Icc hRes (subIoc_measurable n k j)
      ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) x
  have hbox_sum : E (boxSet n) x = ∑ j : Fin (k + 1), E (subIoc n k j) x := by
    rw [← iUnion_subIoc n k]
    exact E_finset_biUnion hRes.measure Finset.univ (subIoc n k)
      (fun j _ => subIoc_measurable n k j) (fun i _ j _ hij => subIoc_disjoint n k hij) x
  have hA_sum : A ⟨approxBox E z n k x, approxBox_mem_domain hRes z n k x⟩ =
      ∑ j : Fin (k + 1), ((subMid n k j : ℂ) - z)⁻¹ • A ⟨E (subIoc n k j) x, hsub_dom j⟩ := by
    have hdom : (⟨approxBox E z n k x, approxBox_mem_domain hRes z n k x⟩ : A.domain) =
        ∑ j : Fin (k + 1), ((subMid n k j : ℂ) - z)⁻¹ • ⟨E (subIoc n k j) x, hsub_dom j⟩ := by
      apply Subtype.ext
      simp [approxBox]
    rw [hdom, A_map_sum]
    refine Finset.sum_congr rfl fun j _ => A_map_smul _ _
  let term : Fin (k + 1) → H := fun j =>
    ((subMid n k j : ℂ) - z)⁻¹ •
      (A ⟨E (subIoc n k j) x, hsub_dom j⟩ - (subMid n k j : ℂ) • E (subIoc n k j) x)
  have hdiff : A ⟨approxBox E z n k x, approxBox_mem_domain hRes z n k x⟩ -
      z • approxBox E z n k x - E (boxSet n) x = ∑ j : Fin (k + 1), term j := by
    rw [hA_sum, hbox_sum]
    unfold approxBox
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (subMid n k j : ℂ) - z ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      exact hz him
    simp only [term, smul_sub, smul_smul]
    have hcoeff : ((subMid n k j : ℂ) - z)⁻¹ * (subMid n k j : ℂ) =
        z * ((subMid n k j : ℂ) - z)⁻¹ + 1 := by
      field_simp
      ring
    rw [hcoeff, add_smul, one_smul]
    abel
  have hterm_E : ∀ j : Fin (k + 1), E (subIoc n k j) (term j) = term j := by
    intro j
    simp only [term, map_smul, map_sub,
      E_A_E_eq hRes (subIoc_measurable n k j)
        ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) x,
      E_idem hRes.measure (subIoc_measurable n k j) x]
  have horth : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j → ⟪term i, term j⟫_ℂ = 0 := by
    intro i _ j _ hij
    rw [← hterm_E i, ← hterm_E j]
    exact inner_E_disjoint hRes.measure (subIoc_measurable n k i) (subIoc_measurable n k j)
      (subIoc_disjoint n k hij) _ _
  have hE_orth : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j →
      ⟪E (subIoc n k i) x, E (subIoc n k j) x⟫_ℂ = 0 := fun i _ j _ hij =>
    inner_E_disjoint hRes.measure (subIoc_measurable n k i) (subIoc_measurable n k j)
      (subIoc_disjoint n k hij) x x
  have hsq : ‖∑ j : Fin (k + 1), term j‖ ^ 2 ≤
      (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_sum_orth Finset.univ term horth]
    have hterm_le : ∀ j : Fin (k + 1),
        ‖term j‖ ^ 2 ≤ (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 * ‖E (subIoc n k j) x‖ ^ 2 := by
      intro j
      have hden : |z.im| ≤ ‖(subMid n k j : ℂ) - z‖ := by
        have h1 : |((subMid n k j : ℂ) - z).im| ≤ ‖(subMid n k j : ℂ) - z‖ :=
          Complex.abs_im_le_norm _
        simpa using h1
      have him_pos : 0 < |z.im| := abs_pos.2 hz
      have hinv_le : ‖((subMid n k j : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ him_pos hden
      have hloc := norm_A_E_sub_smul_le hRes (subIoc_measurable n k j)
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1)) (subIoc_subset_mid n k j)
        ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) x
      have hnorm : ‖term j‖ ≤ (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) * ‖E (subIoc n k j) x‖ := by
        calc ‖term j‖
            = ‖((subMid n k j : ℂ) - z)⁻¹‖ *
                ‖A ⟨E (subIoc n k j) x, hsub_dom j⟩ - (subMid n k j : ℂ) • E (subIoc n k j) x‖ :=
              norm_smul _ _
          _ ≤ |z.im|⁻¹ * (((n : ℝ) + 1) / ((k : ℝ) + 1) * ‖E (subIoc n k j) x‖) :=
              mul_le_mul hinv_le hloc (norm_nonneg _) (inv_nonneg.2 him_pos.le)
          _ = (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) * ‖E (subIoc n k j) x‖ := by
              field_simp
      nlinarith [norm_nonneg (term j),
        mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|))
          (norm_nonneg (E (subIoc n k j) x))]
    calc ∑ j : Fin (k + 1), ‖term j‖ ^ 2
        ≤ ∑ j : Fin (k + 1),
            (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 * ‖E (subIoc n k j) x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hterm_le j
      _ = (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 *
            ∑ j : Fin (k + 1), ‖E (subIoc n k j) x‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 * ‖E (boxSet n) x‖ ^ 2 := by
          rw [← norm_sq_sum_orth Finset.univ (fun j => E (subIoc n k j) x) hE_orth, ← hbox_sum]
      _ ≤ (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) ^ 2 * ‖x‖ ^ 2 := by
          gcongr
          exact norm_E_le hRes.measure (boxSet_measurable n) x
  rw [hdiff]
  have hrhs_nn : 0 ≤ (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) * ‖x‖ := by positivity
  rw [← mul_pow] at hsq
  nlinarith [norm_nonneg (∑ j : Fin (k + 1), term j)]

private lemma exists_box_resolvent (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0)
    (n : ℕ) (x : H) :
    ∃ u : H, E (boxSet n) u = u ∧
      (∃ hu : u ∈ A.domain, A ⟨u, hu⟩ - z • u = E (boxSet n) x) ∧
      ⟪x, u⟫_ℂ = ∫ t in boxSet n, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x := by
  have him_pos : 0 < |z.im| := abs_pos.2 hz
  let uSeq : ℕ → H := fun k => approxBox E z n k x
  have hres_lim : Tendsto (fun k =>
      A ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩ - z • uSeq k) atTop (𝓝 (E (boxSet n) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ => (((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im|)) * ‖x‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (((n : ℝ) + 1) * ‖x‖ / |z.im|) * ((k : ℝ) + 1)⁻¹)
          atTop (𝓝 ((((n : ℝ) + 1) * ‖x‖ / |z.im|) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_zero] at h1
      exact h1.congr fun k => by
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        have hz' : |z.im| ≠ 0 := ne_of_gt him_pos
        field_simp
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => norm_A_sub_z_approxBox hRes hz n k x) h0
  have hcauchy : CauchySeq uSeq := by
    have hcr := hres_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcr ⊢
    intro ε hε
    rcases hcr (|z.im| * ε) (mul_pos him_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    let dk : A.domain := ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩
    let dl : A.domain := ⟨uSeq l, approxBox_mem_domain hRes z n l x⟩
    have hlb := abs_im_mul_norm_le hRes z (dk - dl)
    have heq : A (dk - dl) - z • ((dk - dl : A.domain) : H) =
        (A dk - z • uSeq k) - (A dl - z • uSeq l) := by
      rw [A_map_sub, Submodule.coe_sub, smul_sub]
      abel
    rw [heq] at hlb
    have hlt := hN k hk l hl
    rw [dist_eq_norm] at hlt
    have h1 : |z.im| * ‖uSeq k - uSeq l‖ < |z.im| * ε := lt_of_le_of_lt hlb hlt
    exact lt_of_mul_lt_mul_left h1 him_pos.le
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨u, hu_lim⟩
  have hu_box : E (boxSet n) u = u := by
    have h1 := ((E (boxSet n)).continuous.tendsto u).comp hu_lim
    have h2 : Tendsto (fun k => E (boxSet n) (uSeq k)) atTop (𝓝 u) :=
      hu_lim.congr fun k => (approxBox_in_box hRes.measure z n k x).symm
    exact tendsto_nhds_unique h1 h2
  have hu_dom : u ∈ A.domain := by
    rw [← hu_box]
    exact E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) u
  have hA_lim : Tendsto (fun k => A ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩)
      atTop (𝓝 (A ⟨u, hu_dom⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖A ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩ - A ⟨u, hu_dom⟩‖ ≤
        ((n : ℝ) + 1) * ‖uSeq k - u‖ := by
      intro k
      have hdiff_eq : E (boxSet n) (uSeq k - u) = uSeq k - u := by
        rw [map_sub, approxBox_in_box hRes.measure z n k x, hu_box]
      have hloc := norm_A_E_sub_smul_le hRes (boxSet_measurable n) (c := 0)
        (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        (by simpa [zero_sub, zero_add] using boxSet_subset_Icc n)
        (boxSet_subset_Icc n) (uSeq k - u)
      have hdom_eq :
          A ⟨E (boxSet n) (uSeq k - u), E_mem_domain_of_subset_Icc hRes (boxSet_measurable n)
              (boxSet_subset_Icc n) (uSeq k - u)⟩ =
          A ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩ - A ⟨u, hu_dom⟩ := by
        have hs : (⟨E (boxSet n) (uSeq k - u), E_mem_domain_of_subset_Icc hRes (boxSet_measurable n)
            (boxSet_subset_Icc n) (uSeq k - u)⟩ : A.domain) =
            ⟨uSeq k, approxBox_mem_domain hRes z n k x⟩ - ⟨u, hu_dom⟩ := Subtype.ext hdiff_eq
        rw [hs, A_map_sub]
      rw [hdom_eq, hdiff_eq] at hloc
      simpa using hloc
    have h0 : Tendsto (fun k => ((n : ℝ) + 1) * ‖uSeq k - u‖) atTop (𝓝 (((n : ℝ) + 1) * 0)) :=
      tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hu_lim)
    rw [mul_zero] at h0
    exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
  have hres_eq : A ⟨u, hu_dom⟩ - z • u = E (boxSet n) x := by
    have hlim2 := hA_lim.sub ((tendsto_const_nhds (x := z)).smul hu_lim)
    exact tendsto_nhds_unique hlim2 hres_lim
  have hinner_eq : ⟪x, u⟫_ℂ = ∫ t in boxSet n, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x := by
    have := spectralMeasure_isFinite hRes.measure x
    have hlim_l : Tendsto (fun k => ⟪x, uSeq k⟫_ℂ) atTop (𝓝 ⟪x, u⟫_ℂ) :=
      ((Continuous.inner continuous_const continuous_id).tendsto u).comp hu_lim
    let stepFn : ℕ → ℝ → ℂ := fun k t =>
      ∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => ((subMid n k j : ℂ) - z)⁻¹) t
    have hstep_int : ∀ k, ⟪x, uSeq k⟫_ℂ = ∫ t in boxSet n, stepFn k t ∂spectralMeasure hRes.measure x := by
      intro k
      have h1 : ⟪x, uSeq k⟫_ℂ =
          ∑ j : Fin (k + 1), ((subMid n k j : ℂ) - z)⁻¹ * ((‖E (subIoc n k j) x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [uSeq, approxBox, inner_sum, inner_smul_right,
          inner_E_self hRes.measure (subIoc_measurable n k _)]
      rw [h1]
      have h2 : ∫ t in boxSet n, stepFn k t ∂spectralMeasure hRes.measure x =
          ∑ j : Fin (k + 1),
            ∫ t in boxSet n, (subIoc n k j).indicator (fun _ => ((subMid n k j : ℂ) - z)⁻¹) t
              ∂spectralMeasure hRes.measure x := by
        refine integral_finsetSum Finset.univ fun j _ => ?_
        exact (integrable_const _).indicator (subIoc_measurable n k j)
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (subIoc_measurable n k j), Measure.restrict_restrict (subIoc_measurable n k j),
        Set.inter_eq_left.2 (subIoc_subset_box n k j), setIntegral_const,
        spectralMeasure_real_apply hRes.measure (subIoc_measurable n k j)]
      simp [Complex.real_smul, mul_comm]
    have hlim_r : Tendsto (fun k => ∫ t in boxSet n, stepFn k t ∂spectralMeasure hRes.measure x)
        atTop (𝓝 (∫ t in boxSet n, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |z.im|⁻¹) ?_
        (integrable_const _) ?_ ?_
      · intro k
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        exact aestronglyMeasurable_const.indicator (subIoc_measurable n k j)
      · intro k
        rw [ae_restrict_iff' (boxSet_measurable n)]
        filter_upwards with t ht
        rw [← iUnion_subIoc n k] at ht
        rcases Set.mem_iUnion.1 ht with ⟨j0, hj0⟩
        rcases Set.mem_iUnion.1 hj0 with ⟨_, htj0⟩
        have hval : stepFn k t = ((subMid n k j0 : ℂ) - z)⁻¹ := by
          unfold stepFn
          rw [Finset.sum_eq_single j0]
          · exact Set.indicator_of_mem htj0 _
          · intro j _ hjj0
            have hnot : t ∉ subIoc n k j :=
              Set.disjoint_left.1 (subIoc_disjoint n k hjj0.symm) htj0
            exact Set.indicator_of_notMem hnot _
          · intro h; exact absurd (Finset.mem_univ j0) h
        rw [hval, norm_inv]
        exact inv_anti₀ him_pos (by simpa using Complex.abs_im_le_norm ((subMid n k j0 : ℂ) - z))
      · rw [ae_restrict_iff' (boxSet_measurable n)]
        filter_upwards with t ht
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hbound : ∀ k, ‖stepFn k t - ((t : ℂ) - z)⁻¹‖ ≤
            ((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im| ^ 2) := by
          intro k
          have ht' : t ∈ ⋃ j ∈ (Finset.univ : Finset (Fin (k + 1))), subIoc n k j := by
            rwa [iUnion_subIoc n k]
          rcases Set.mem_iUnion.1 ht' with ⟨j0, hj0⟩
          rcases Set.mem_iUnion.1 hj0 with ⟨_, htj0⟩
          have hval : stepFn k t = ((subMid n k j0 : ℂ) - z)⁻¹ := by
            unfold stepFn
            rw [Finset.sum_eq_single j0]
            · exact Set.indicator_of_mem htj0 _
            · intro j _ hjj0
              exact Set.indicator_of_notMem
                (Set.disjoint_left.1 (subIoc_disjoint n k hjj0.symm) htj0) _
            · intro h; exact absurd (Finset.mem_univ j0) h
          rw [hval]
          have hd1 : |z.im| ≤ ‖(subMid n k j0 : ℂ) - z‖ := by
            simpa using Complex.abs_im_le_norm ((subMid n k j0 : ℂ) - z)
          have hd2 : |z.im| ≤ ‖(t : ℂ) - z‖ := by
            simpa using Complex.abs_im_le_norm ((t : ℂ) - z)
          have hne1 : (subMid n k j0 : ℂ) - z ≠ 0 :=
            norm_pos_iff.1 (lt_of_lt_of_le him_pos hd1)
          have hne2 : (t : ℂ) - z ≠ 0 :=
            norm_pos_iff.1 (lt_of_lt_of_le him_pos hd2)
          have hsub_eq : ((subMid n k j0 : ℂ) - z)⁻¹ - ((t : ℂ) - z)⁻¹ =
              ((t - subMid n k j0 : ℝ) : ℂ) / (((subMid n k j0 : ℂ) - z) * ((t : ℂ) - z)) := by
            push_cast
            field_simp
            ring
          rw [hsub_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hmid := subIoc_subset_mid n k j0 htj0
          have hnum : |t - subMid n k j0| ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1) :=
            abs_le.2 ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
          have hden : |z.im| ^ 2 ≤ ‖(subMid n k j0 : ℂ) - z‖ * ‖(t : ℂ) - z‖ := by
            rw [sq]; exact mul_le_mul hd1 hd2 him_pos.le (norm_nonneg _)
          calc |t - subMid n k j0| / (‖(subMid n k j0 : ℂ) - z‖ * ‖(t : ℂ) - z‖)
              ≤ (((n : ℝ) + 1) / ((k : ℝ) + 1)) / (|z.im| ^ 2) :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos him_pos) hden
            _ = ((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im| ^ 2) := by rw [div_div]
        have h0 : Tendsto (fun k : ℕ => ((n : ℝ) + 1) / (((k : ℝ) + 1) * |z.im| ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ => (((n : ℝ) + 1) / |z.im| ^ 2) * ((k : ℝ) + 1)⁻¹)
              atTop (𝓝 ((((n : ℝ) + 1) / |z.im| ^ 2) * 0)) :=
            tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [mul_zero] at h1
          exact h1.congr fun k => by
            have hk : (k : ℝ) + 1 ≠ 0 := by positivity
            have hz' : |z.im| ≠ 0 := ne_of_gt him_pos
            field_simp
        exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
    exact tendsto_nhds_unique hlim_l (hlim_r.congr fun k => (hstep_int k).symm)
  exact ⟨u, hu_box, ⟨hu_dom, hres_eq⟩, hinner_eq⟩

private lemma setIntegral_sq_le_norm_A_sq (hRes : IsSpectralResolution E A) (n : ℕ) (u : H) :
    ∫ t in boxSet n, t ^ 2 ∂spectralMeasure hRes.measure u ≤
      ‖A ⟨E (boxSet n) u,
        E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) u⟩‖ ^ 2 := by
  have := spectralMeasure_isFinite hRes.measure u
  set w := A ⟨E (boxSet n) u,
    E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) u⟩
  have hsub_dom : ∀ k (j : Fin (k + 1)), E (subIoc n k j) u ∈ A.domain := fun k j =>
    E_mem_domain_of_subset_Icc hRes (subIoc_measurable n k j)
      ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) u
  have hbound_k : ∀ k : ℕ,
      ∫ t in boxSet n, (∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t)
        ∂spectralMeasure hRes.measure u ≤
      (‖w‖ + (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖) ^ 2 := by
    intro k
    let v : Fin (k + 1) → H := fun j =>
      A ⟨E (subIoc n k j) u, hsub_dom k j⟩
    let d : Fin (k + 1) → H := fun j =>
      (subMid n k j : ℂ) • E (subIoc n k j) u
    have hsum_v : ∑ j : Fin (k + 1), v j = w := by
      have hbox : E (boxSet n) u = ∑ j : Fin (k + 1), E (subIoc n k j) u := by
        rw [← iUnion_subIoc n k]
        exact E_finset_biUnion hRes.measure Finset.univ (subIoc n k)
          (fun j _ => subIoc_measurable n k j) (fun i _ j _ hij => subIoc_disjoint n k hij) u
      have hs : (⟨E (boxSet n) u, E_mem_domain_of_subset_Icc hRes (boxSet_measurable n)
          (boxSet_subset_Icc n) u⟩ : A.domain) =
          ∑ j : Fin (k + 1), ⟨E (subIoc n k j) u, hsub_dom k j⟩ := by
        apply Subtype.ext
        simpa using hbox
      rw [show w = A ⟨E (boxSet n) u, _⟩ from rfl, hs, A_map_sum]
    have hd_orth : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j → ⟪d i, d j⟫_ℂ = 0 := by
      intro i _ j _ hij
      simp only [d, inner_smul_left, inner_smul_right,
        inner_E_disjoint hRes.measure (subIoc_measurable n k i) (subIoc_measurable n k j)
          (subIoc_disjoint n k hij) u u, mul_zero]
    have hdiff_orth : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j → ⟪v i - d i, v j - d j⟫_ℂ = 0 := by
      intro i _ j _ hij
      have hEi : E (subIoc n k i) (v i - d i) = v i - d i := by
        simp only [v, d, map_sub, map_smul,
          E_A_E_eq hRes (subIoc_measurable n k i)
            ((subIoc_subset_box n k i).trans (boxSet_subset_Icc n)) u,
          E_idem hRes.measure (subIoc_measurable n k i) u]
      have hEj : E (subIoc n k j) (v j - d j) = v j - d j := by
        simp only [v, d, map_sub, map_smul,
          E_A_E_eq hRes (subIoc_measurable n k j)
            ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) u,
          E_idem hRes.measure (subIoc_measurable n k j) u]
      rw [← hEi, ← hEj]
      exact inner_E_disjoint hRes.measure (subIoc_measurable n k i) (subIoc_measurable n k j)
        (subIoc_disjoint n k hij) _ _
    have hdiff_norm : ‖∑ j : Fin (k + 1), (v j - d j)‖ ≤
        (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖ := by
      have hsq : ‖∑ j : Fin (k + 1), (v j - d j)‖ ^ 2 ≤
          ((((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖) ^ 2 := by
        rw [norm_sq_sum_orth Finset.univ _ hdiff_orth]
        have hE_orth : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
            ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j →
            ⟪E (subIoc n k i) u, E (subIoc n k j) u⟫_ℂ = 0 := fun i _ j _ hij =>
          inner_E_disjoint hRes.measure (subIoc_measurable n k i) (subIoc_measurable n k j)
            (subIoc_disjoint n k hij) u u
        have hbox : E (boxSet n) u = ∑ j : Fin (k + 1), E (subIoc n k j) u := by
          rw [← iUnion_subIoc n k]
          exact E_finset_biUnion hRes.measure Finset.univ (subIoc n k)
            (fun j _ => subIoc_measurable n k j) (fun i _ j _ hij => subIoc_disjoint n k hij) u
        calc ∑ j : Fin (k + 1), ‖v j - d j‖ ^ 2
            ≤ ∑ j : Fin (k + 1), (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * ‖E (subIoc n k j) u‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hloc := norm_A_E_sub_smul_le hRes (subIoc_measurable n k j)
                (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1)) (subIoc_subset_mid n k j)
                ((subIoc_subset_box n k j).trans (boxSet_subset_Icc n)) u
              have h1 : ‖v j - d j‖ ≤ (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖E (subIoc n k j) u‖ := hloc
              nlinarith [norm_nonneg (v j - d j),
                mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1))
                  (norm_nonneg (E (subIoc n k j) u))]
          _ = (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * ∑ j : Fin (k + 1), ‖E (subIoc n k j) u‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ = (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * ‖E (boxSet n) u‖ ^ 2 := by
              rw [← norm_sq_sum_orth Finset.univ _ hE_orth, ← hbox]
          _ ≤ (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 := by
              gcongr; exact norm_E_le hRes.measure (boxSet_measurable n) u
          _ = ((((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖) ^ 2 := by rw [mul_pow]
      nlinarith [norm_nonneg (∑ j : Fin (k + 1), (v j - d j)),
        mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1)) (norm_nonneg u)]
    have hd_norm : ‖∑ j : Fin (k + 1), d j‖ ≤ ‖w‖ + (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖ := by
      have heq : ∑ j : Fin (k + 1), d j = w - ∑ j : Fin (k + 1), (v j - d j) := by
        rw [← hsum_v, Finset.sum_sub_distrib]
        abel
      rw [heq]
      have htri := norm_sub_le w (∑ j : Fin (k + 1), (v j - d j))
      linarith
    have hint_eq :
        ∫ t in boxSet n, (∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t)
          ∂spectralMeasure hRes.measure u = ‖∑ j : Fin (k + 1), d j‖ ^ 2 := by
      rw [integral_finsetSum Finset.univ (fun j _ =>
            (integrable_const _).indicator (subIoc_measurable n k j)),
          norm_sq_sum_orth Finset.univ d hd_orth]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (subIoc_measurable n k j), Measure.restrict_restrict (subIoc_measurable n k j),
        Set.inter_eq_left.2 (subIoc_subset_box n k j), setIntegral_const, smul_eq_mul,
        spectralMeasure_real_apply hRes.measure (subIoc_measurable n k j)]
      simp only [d, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [hint_eq]
    nlinarith [norm_nonneg (∑ j : Fin (k + 1), d j), norm_nonneg w,
      mul_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1)) (norm_nonneg u)]
  have hmid_mem : ∀ k (j0 : Fin (k + 1)), subMid n k j0 ∈ subIoc n k j0 := by
    intro k j0
    simp only [subIoc, subMid, Set.mem_Ioc]
    have hh : 0 < 2 * ((n : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hlim_l : Tendsto (fun k : ℕ =>
      ∫ t in boxSet n, (∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t)
        ∂spectralMeasure hRes.measure u)
      atTop (𝓝 (∫ t in boxSet n, t ^ 2 ∂spectralMeasure hRes.measure u)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ((n : ℝ) + 1) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro k
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        aestronglyMeasurable_const.indicator (subIoc_measurable n k j)
    · intro k
      rw [ae_restrict_iff' (boxSet_measurable n)]
      filter_upwards with t ht
      rw [← iUnion_subIoc n k] at ht
      rcases Set.mem_iUnion.1 ht with ⟨j0, hj0⟩
      rcases Set.mem_iUnion.1 hj0 with ⟨_, htj0⟩
      have hval : (∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t) =
          subMid n k j0 ^ 2 := by
        rw [Finset.sum_eq_single j0]
        · exact Set.indicator_of_mem htj0 _
        · intro j _ hjj0
          exact Set.indicator_of_notMem
            (Set.disjoint_left.1 (subIoc_disjoint n k hjj0.symm) htj0) _
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [hval, Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := subIoc_subset_box n k j0 (hmid_mem k j0)
      nlinarith [h2.1, h2.2]
    · rw [ae_restrict_iff' (boxSet_measurable n)]
      filter_upwards with t ht
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ k, ‖(∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t) -
          t ^ 2‖ ≤ 2 * ((n : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) := by
        intro k
        have ht' : t ∈ ⋃ j ∈ (Finset.univ : Finset (Fin (k + 1))), subIoc n k j := by
          rwa [iUnion_subIoc n k]
        rcases Set.mem_iUnion.1 ht' with ⟨j0, hj0⟩
        rcases Set.mem_iUnion.1 hj0 with ⟨_, htj0⟩
        have hval : (∑ j : Fin (k + 1), (subIoc n k j).indicator (fun _ => subMid n k j ^ 2) t) =
            subMid n k j0 ^ 2 := by
          rw [Finset.sum_eq_single j0]
          · exact Set.indicator_of_mem htj0 _
          · intro j _ hjj0
            exact Set.indicator_of_notMem
              (Set.disjoint_left.1 (subIoc_disjoint n k hjj0.symm) htj0) _
          · intro h; exact absurd (Finset.mem_univ j0) h
        rw [hval, Real.norm_eq_abs]
        have hmid := subIoc_subset_mid n k j0 htj0
        have hd : |subMid n k j0 - t| ≤ ((n : ℝ) + 1) / ((k : ℝ) + 1) :=
          abs_le.2 ⟨by linarith [hmid.2], by linarith [hmid.1]⟩
        have ht_b : |t| ≤ (n : ℝ) + 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
        have hm_b : |subMid n k j0| ≤ (n : ℝ) + 1 := by
          have h2 := subIoc_subset_box n k j0 (hmid_mem k j0)
          exact abs_le.2 ⟨h2.1.le, h2.2⟩
        have hsum_b : |subMid n k j0 + t| ≤ 2 * ((n : ℝ) + 1) := by
          have := abs_add_le (subMid n k j0) t
          linarith
        have hfac : |subMid n k j0 ^ 2 - t ^ 2| = |subMid n k j0 - t| * |subMid n k j0 + t| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [hfac]
        calc |subMid n k j0 - t| * |subMid n k j0 + t|
            ≤ (((n : ℝ) + 1) / ((k : ℝ) + 1)) * (2 * ((n : ℝ) + 1)) :=
              mul_le_mul hd hsum_b (abs_nonneg _) (by positivity)
          _ = 2 * ((n : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) := by ring
      have h0 : Tendsto (fun k : ℕ => 2 * ((n : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (2 * ((n : ℝ) + 1) ^ 2) * ((k : ℝ) + 1)⁻¹)
            atTop (𝓝 ((2 * ((n : ℝ) + 1) ^ 2) * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [mul_zero] at h1
        exact h1.congr fun k => by rw [div_eq_mul_inv]
      exact squeeze_zero (fun _ => norm_nonneg _) hbound h0
  have hlim_r : Tendsto (fun k : ℕ => (‖w‖ + (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖) ^ 2)
      atTop (𝓝 (‖w‖ ^ 2)) := by
    have h0 : Tendsto (fun k : ℕ => (((n : ℝ) + 1) / ((k : ℝ) + 1)) * ‖u‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (((n : ℝ) + 1) * ‖u‖) * ((k : ℝ) + 1)⁻¹)
          atTop (𝓝 ((((n : ℝ) + 1) * ‖u‖) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_zero] at h1
      exact h1.congr fun k => by ring
    have hadd := (tendsto_const_nhds (x := ‖w‖)).add h0
    rw [add_zero] at hadd
    exact hadd.pow 2
  exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hbound_k)

theorem exists_resolvent (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    ∃ u : A.domain, A u - z • (u : H) = x ∧
      ⟪x, (u : H)⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x := by
  have him_pos : 0 < |z.im| := abs_pos.2 hz
  choose uBox huBox_in huBox_res huBox_int using fun n : ℕ => exists_box_resolvent hRes hz n x
  have huBox_dom : ∀ n, uBox n ∈ A.domain := fun n => (huBox_res n).choose
  have huBox_eq : ∀ n, A ⟨uBox n, huBox_dom n⟩ - z • uBox n = E (boxSet n) x :=
    fun n => (huBox_res n).choose_spec
  have hbox_lim : Tendsto (fun n => E (boxSet n) x) atTop (𝓝 x) :=
    tendsto_E_boxSet hRes.measure x
  have hcauchy : CauchySeq uBox := by
    have hcr := hbox_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcr ⊢
    intro ε hε
    rcases hcr (|z.im| * ε) (mul_pos him_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    let dm : A.domain := ⟨uBox m, huBox_dom m⟩
    let dn : A.domain := ⟨uBox n, huBox_dom n⟩
    have hlb := abs_im_mul_norm_le hRes z (dm - dn)
    have heq : A (dm - dn) - z • ((dm - dn : A.domain) : H) = E (boxSet m) x - E (boxSet n) x := by
      rw [A_map_sub, Submodule.coe_sub, smul_sub]
      have := congrArg₂ (· - ·) (huBox_eq m) (huBox_eq n)
      rw [← this]
      abel
    rw [heq] at hlb
    have hlt := hN m hm n hn
    rw [dist_eq_norm] at hlt
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hlb hlt) him_pos.le
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨u, hu_lim⟩
  have hproj : ∀ m n : ℕ, m ≤ n → E (boxSet m) (uBox n) = uBox m := by
    intro m n hmn
    have hdom_l : E (boxSet m) (uBox n) ∈ A.domain :=
      E_mem_domain_of_subset_Icc hRes (boxSet_measurable m) (boxSet_subset_Icc m) (uBox n)
    have hA_comm : A ⟨E (boxSet m) (uBox n), hdom_l⟩ =
        E (boxSet m) (A ⟨uBox n, huBox_dom n⟩) := by
      have h1 := E_box_comm_A hRes hmn (uBox n)
      have h2 : (⟨E (boxSet n) (uBox n),
          E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) (uBox n)⟩ : A.domain) =
          ⟨uBox n, huBox_dom n⟩ := Subtype.ext (huBox_in n)
      rw [h2] at h1
      exact h1.symm
    have heq_res : A ⟨E (boxSet m) (uBox n), hdom_l⟩ - z • E (boxSet m) (uBox n) =
        A ⟨uBox m, huBox_dom m⟩ - z • uBox m := by
      rw [hA_comm, huBox_eq m, ← map_smul, ← map_sub, huBox_eq n,
        ← E_inter_apply hRes.measure (boxSet_measurable m) (boxSet_measurable n),
        Set.inter_eq_left.2 (boxSet_mono hmn)]
    let diff : A.domain := ⟨E (boxSet m) (uBox n), hdom_l⟩ - ⟨uBox m, huBox_dom m⟩
    have hlb := abs_im_mul_norm_le hRes z diff
    have hzero : A diff - z • (diff : H) = 0 := by
      change A (⟨E (boxSet m) (uBox n), hdom_l⟩ - ⟨uBox m, huBox_dom m⟩) -
        z • (E (boxSet m) (uBox n) - uBox m) = 0
      rw [A_map_sub, smul_sub]
      have hre : A ⟨E (boxSet m) (uBox n), hdom_l⟩ - A ⟨uBox m, huBox_dom m⟩ -
          (z • E (boxSet m) (uBox n) - z • uBox m) =
          (A ⟨E (boxSet m) (uBox n), hdom_l⟩ - z • E (boxSet m) (uBox n)) -
          (A ⟨uBox m, huBox_dom m⟩ - z • uBox m) := by abel
      rw [hre, heq_res, sub_self]
    rw [hzero, norm_zero] at hlb
    have hnorm0 : ‖(diff : H)‖ = 0 := by
      have hle : ‖(diff : H)‖ ≤ 0 := nonpos_of_mul_nonpos_right hlb him_pos
      exact le_antisymm hle (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hEu : ∀ m : ℕ, E (boxSet m) u = uBox m := by
    intro m
    have h1 := ((E (boxSet m)).continuous.tendsto u).comp hu_lim
    have h2 : Tendsto (fun n => E (boxSet m) (uBox n)) atTop (𝓝 (uBox m)) := by
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, eventually_atTop]
      exact ⟨m, fun n hn => (hproj m n hn).symm⟩
    exact tendsto_nhds_unique h1 h2
  have hA_uBox_lim : Tendsto (fun n => A ⟨uBox n, huBox_dom n⟩) atTop (𝓝 (x + z • u)) := by
    have h1 := hbox_lim.add ((tendsto_const_nhds (x := z)).smul hu_lim)
    refine h1.congr fun n => ?_
    have := huBox_eq n
    exact (eq_add_of_sub_eq this).symm
  have hu_dom : u ∈ A.domain := by
    rw [hRes.mem_domain_iff]
    have := spectralMeasure_isFinite hRes.measure u
    have hnorm_lim : Tendsto (fun n => ‖A ⟨uBox n, huBox_dom n⟩‖) atTop (𝓝 ‖x + z • u‖) :=
      (continuous_norm.tendsto _).comp hA_uBox_lim
    rcases eventually_atTop.1
      ((tendsto_order.1 hnorm_lim).2 (‖x + z • u‖ + 1) (by linarith)) with ⟨N0, hN0⟩
    let C : ℝ := ‖x + z • u‖ + 1
    have hC0 : 0 ≤ C := by positivity
    have hbox_le : ∀ n ≥ N0, ∫ t in boxSet n, t ^ 2 ∂spectralMeasure hRes.measure u ≤ C ^ 2 := by
      intro n hn
      have h1 := setIntegral_sq_le_norm_A_sq hRes n u
      have h2 : (⟨E (boxSet n) u,
          E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) u⟩ : A.domain) =
          ⟨uBox n, huBox_dom n⟩ := Subtype.ext (hEu n)
      rw [h2] at h1
      have hlt := hN0 n hn
      exact le_trans h1 (by nlinarith [norm_nonneg (A ⟨uBox n, huBox_dom n⟩)])
    have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂spectralMeasure hRes.measure u ≤
        ENNReal.ofReal (C ^ 2) := by
      have hsup : (fun t : ℝ => ENNReal.ofReal (t ^ 2)) =
          fun t => ⨆ n : ℕ, (boxSet (n + N0)).indicator (fun s => ENNReal.ofReal (s ^ 2)) t := by
        ext t
        apply le_antisymm
        · obtain ⟨k, hk⟩ := exists_nat_gt |t|
          have ht : t ∈ boxSet (k + N0) := by
            have h1 := (abs_lt.1 hk).1
            have h2 := (abs_lt.1 hk).2
            have hN0_nn : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
            simp only [boxSet, Set.mem_Ioc, Nat.cast_add]
            exact ⟨by linarith, by linarith⟩
          have hval : (boxSet (k + N0)).indicator (fun s => ENNReal.ofReal (s ^ 2)) t =
              ENNReal.ofReal (t ^ 2) := Set.indicator_of_mem ht _
          rw [← hval]
          exact le_iSup (fun n => (boxSet (n + N0)).indicator (fun s => ENNReal.ofReal (s ^ 2)) t) k
        · refine iSup_le fun n => ?_
          by_cases ht : t ∈ boxSet (n + N0)
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht]; exact bot_le
      rw [hsup, lintegral_iSup]
      · refine iSup_le fun n => ?_
        rw [lintegral_indicator (boxSet_measurable (n + N0))]
        have hint : IntegrableOn (fun t : ℝ => t ^ 2) (boxSet (n + N0)) (spectralMeasure hRes.measure u) := by
          refine Integrable.of_bound (by fun_prop) ((((n + N0 : ℕ) : ℝ) + 1) ^ 2) ?_
          rw [ae_restrict_iff' (boxSet_measurable (n + N0))]
          filter_upwards with t ht
          rw [Real.norm_of_nonneg (sq_nonneg t)]
          have hb := boxSet_subset_Icc (n + N0) ht
          nlinarith [hb.1, hb.2]
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbox_le (n + N0) (Nat.le_add_left N0 n))
      · intro n
        exact (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const 2)).indicator
          (boxSet_measurable (n + N0))
      · intro m n hmn t
        dsimp only
        by_cases ht : t ∈ boxSet (m + N0)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (boxSet_mono (by omega) ht)]
        · rw [Set.indicator_of_notMem ht]; exact bot_le
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hres_eq : A ⟨u, hu_dom⟩ - z • u = x := by
    set diff : H := A ⟨u, hu_dom⟩ - z • u - x
    have hinner_dom : ∀ v : A.domain, ⟪(v : H), diff⟫_ℂ = 0 := by
      intro v
      have h1 : ⟪(v : H), A ⟨u, hu_dom⟩ - z • u⟫_ℂ = ⟪A v - (starRingEnd ℂ z) • (v : H), u⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right, A_symmetric hRes v ⟨u, hu_dom⟩,
          inner_sub_left, inner_smul_left, Complex.conj_conj]
      have h2 : ∀ n, ⟪A v - (starRingEnd ℂ z) • (v : H), uBox n⟫_ℂ = ⟪(v : H), E (boxSet n) x⟫_ℂ := by
        intro n
        rw [inner_sub_left, inner_smul_left, Complex.conj_conj,
          ← A_symmetric hRes v ⟨uBox n, huBox_dom n⟩, ← inner_smul_right, ← inner_sub_right,
          huBox_eq n]
      have hlim_l : Tendsto (fun n => ⟪A v - (starRingEnd ℂ z) • (v : H), uBox n⟫_ℂ) atTop
          (𝓝 ⟪A v - (starRingEnd ℂ z) • (v : H), u⟫_ℂ) :=
        ((Continuous.inner continuous_const continuous_id).tendsto u).comp hu_lim
      have hlim_r : Tendsto (fun n => ⟪(v : H), E (boxSet n) x⟫_ℂ) atTop (𝓝 ⟪(v : H), x⟫_ℂ) :=
        ((Continuous.inner continuous_const continuous_id).tendsto x).comp hbox_lim
      have heq : ⟪(v : H), A ⟨u, hu_dom⟩ - z • u⟫_ℂ = ⟪(v : H), x⟫_ℂ := by
        rw [h1]
        exact tendsto_nhds_unique hlim_l (hlim_r.congr fun n => (h2 n).symm)
      simp only [diff, inner_sub_right, heq, sub_self]
    have h0 : ⟪diff, diff⟫_ℂ = 0 := by
      have hlim : Tendsto (fun n => ⟪E (boxSet n) diff, diff⟫_ℂ) atTop (𝓝 ⟪diff, diff⟫_ℂ) :=
        ((Continuous.inner continuous_id continuous_const).tendsto diff).comp
          (tendsto_E_boxSet hRes.measure diff)
      have hz0 : ∀ n, ⟪E (boxSet n) diff, diff⟫_ℂ = 0 := fun n =>
        hinner_dom ⟨E (boxSet n) diff,
          E_mem_domain_of_subset_Icc hRes (boxSet_measurable n) (boxSet_subset_Icc n) diff⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hz0 n).symm)
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hinner_eq : ⟪x, u⟫_ℂ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x := by
    have := spectralMeasure_isFinite hRes.measure x
    have hlim_l : Tendsto (fun n => ⟪x, uBox n⟫_ℂ) atTop (𝓝 ⟪x, u⟫_ℂ) :=
      ((Continuous.inner continuous_const continuous_id).tendsto u).comp hu_lim
    have hlim_r : Tendsto (fun n => ∫ t in boxSet n, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x)
        atTop (𝓝 (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x)) := by
      have heq : ∀ n, ∫ t in boxSet n, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x =
          ∫ t : ℝ, (boxSet n).indicator (fun s : ℝ => ((s : ℂ) - z)⁻¹) t
            ∂spectralMeasure hRes.measure x :=
        fun n => (integral_indicator (boxSet_measurable n)).symm
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun _ => |z.im|⁻¹) ?_
        (integrable_const _) ?_ ?_
      · intro n
        have hcont : Continuous (fun s : ℝ => ((s : ℂ) - z)⁻¹) :=
          (Complex.continuous_ofReal.sub continuous_const).inv₀ fun s => by
            intro h0
            have := congrArg Complex.im h0
            simp at this
            exact hz this
        exact hcont.aestronglyMeasurable.indicator (boxSet_measurable n)
      · intro n
        filter_upwards with t
        by_cases ht : t ∈ boxSet n
        · rw [Set.indicator_of_mem ht, norm_inv]
          exact inv_anti₀ him_pos (by simpa using Complex.abs_im_le_norm ((t : ℂ) - z))
        · rw [Set.indicator_of_notMem ht, norm_zero]
          exact inv_nonneg.2 him_pos.le
      · filter_upwards with t
        obtain ⟨N, hN⟩ := exists_nat_gt |t|
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have ht : t ∈ boxSet n := ⟨by linarith [(abs_lt.1 hN).1], by linarith [(abs_lt.1 hN).2]⟩
        exact (Set.indicator_of_mem ht (fun s : ℝ => ((s : ℂ) - z)⁻¹)).symm
    exact tendsto_nhds_unique hlim_l (hlim_r.congr fun n => (huBox_int n).symm)
  exact ⟨⟨u, hu_dom⟩, hres_eq, hinner_eq⟩

end Resolvent

end

end MO387170

namespace MO387170

open OMA.S_mo_387170 MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

section Commutation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {E : Set ℝ → (H →L[ℂ] H)}

omit [CompleteSpace H] in
private lemma A_dom_add (x y : A.domain) : A (x + y) = A x + A y := A.toFun.map_add x y
omit [CompleteSpace H] in
private lemma A_dom_sub (x y : A.domain) : A (x - y) = A x - A y := A.toFun.map_sub x y
omit [CompleteSpace H] in
private lemma A_dom_smul (c : ℂ) (x : A.domain) : A (c • x) = c • A x := A.toFun.map_smul c x

private def resolvent (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    A.domain :=
  (exists_resolvent hRes hz x).choose

private lemma resolvent_eq (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    A (resolvent hRes hz x) - z • ((resolvent hRes hz x : A.domain) : H) = x :=
  (exists_resolvent hRes hz x).choose_spec.1

private lemma resolvent_inner (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    ⟪x, ((resolvent hRes hz x : A.domain) : H)⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂spectralMeasure hRes.measure x :=
  (exists_resolvent hRes hz x).choose_spec.2

private lemma resolvent_unique (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0)
    (x : H) (u : A.domain) (hu : A u - z • (u : H) = x) :
    (u : H) = ((resolvent hRes hz x : A.domain) : H) := by
  have him_pos : 0 < |z.im| := abs_pos.2 hz
  let diff : A.domain := u - resolvent hRes hz x
  have hlb := abs_im_mul_norm_le hRes z diff
  have hzero : A diff - z • (diff : H) = 0 := by
    change A (u - resolvent hRes hz x) - z • ((u : H) - (resolvent hRes hz x : H)) = 0
    rw [A_dom_sub, smul_sub]
    have hre : A u - A (resolvent hRes hz x) - (z • (u : H) - z • (resolvent hRes hz x : H)) =
        (A u - z • (u : H)) - (A (resolvent hRes hz x) - z • (resolvent hRes hz x : H)) := by
      abel
    rw [hre, hu, resolvent_eq hRes hz x, sub_self]
  rw [hzero, norm_zero] at hlb
  have hnorm0 : ‖(diff : H)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlb him_pos) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

private lemma resolvent_add (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0) (x y : H) :
    ((resolvent hRes hz (x + y) : A.domain) : H) =
      ((resolvent hRes hz x : A.domain) : H) + ((resolvent hRes hz y : A.domain) : H) := by
  symm
  refine resolvent_unique hRes hz (x + y) (resolvent hRes hz x + resolvent hRes hz y) ?_
  rw [A_dom_add, Submodule.coe_add, smul_add]
  have hre : A (resolvent hRes hz x) + A (resolvent hRes hz y) -
      (z • (resolvent hRes hz x : H) + z • (resolvent hRes hz y : H)) =
      (A (resolvent hRes hz x) - z • (resolvent hRes hz x : H)) +
      (A (resolvent hRes hz y) - z • (resolvent hRes hz y : H)) := by abel
  rw [hre, resolvent_eq hRes hz x, resolvent_eq hRes hz y]

private lemma resolvent_smul (hRes : IsSpectralResolution E A) {z : ℂ} (hz : z.im ≠ 0)
    (c : ℂ) (x : H) :
    ((resolvent hRes hz (c • x) : A.domain) : H) = c • ((resolvent hRes hz x : A.domain) : H) := by
  symm
  refine resolvent_unique hRes hz (c • x) (c • resolvent hRes hz x) ?_
  rw [A_dom_smul, Submodule.coe_smul, smul_comm z c, ← smul_sub, resolvent_eq hRes hz x]

private lemma B_comm_resolvent (hRes : IsSpectralResolution E A) {B : H →L[ℂ] H}
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    {z : ℂ} (hz : z.im ≠ 0) (x : H) :
    B ((resolvent hRes hz x : A.domain) : H) = ((resolvent hRes hz (B x) : A.domain) : H) := by
  rcases hcomm (resolvent hRes hz x) with ⟨hmem, hBA⟩
  refine resolvent_unique hRes hz (B x) ⟨B (resolvent hRes hz x : H), hmem⟩ ?_
  rw [← hBA, ← map_smul, ← map_sub, resolvent_eq hRes hz x]

omit [CompleteSpace H] in
private lemma complex_polarization {T : H → H}
    (hadd : ∀ a b, T (a + b) = T a + T b) (hsmul : ∀ (c : ℂ) a, T (c • a) = c • T a)
    (u v : H) :
    4 * ⟪u, T v⟫_ℂ =
      (⟪u + v, T (u + v)⟫_ℂ - ⟪u - v, T (u - v)⟫_ℂ) -
      Complex.I * (⟪u + Complex.I • v, T (u + Complex.I • v)⟫_ℂ -
        ⟪u - Complex.I • v, T (u - Complex.I • v)⟫_ℂ) := by
  have hsub : ∀ a b, T (a - b) = T a - T b := fun a b => by
    rw [sub_eq_add_neg, hadd, ← neg_one_smul ℂ b, hsmul, neg_one_smul, ← sub_eq_add_neg]
  rw [hadd u v, hsub u v, hadd u (Complex.I • v), hsub u (Complex.I • v), hsmul Complex.I v]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma resolvent_diff_inner (hRes : IsSpectralResolution E A) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : H) :
    let zp : ℂ := (s : ℂ) + (ε : ℂ) * Complex.I
    let zm : ℂ := (s : ℂ) - (ε : ℂ) * Complex.I
    have hzp : zp.im ≠ 0 := by simp [zp, ne_of_gt hε]
    have hzm : zm.im ≠ 0 := by simp [zm, ne_of_gt hε]
    ⟪w, ((resolvent hRes hzp w : A.domain) : H) - ((resolvent hRes hzm w : A.domain) : H)⟫_ℂ =
      (2 * Complex.I) * ((∫ t : ℝ, poissonKernel s ε t ∂spectralMeasure hRes.measure w : ℝ) : ℂ) := by
  intro zp zm hzp hzm
  have := spectralMeasure_isFinite hRes.measure w
  rw [inner_sub_right, resolvent_inner hRes hzp w, resolvent_inner hRes hzm w]
  have hint_fn : ∀ (z : ℂ), z.im ≠ 0 →
      Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) (spectralMeasure hRes.measure w) := by
    intro z hz
    have hcont : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 => by
        have := congrArg Complex.im h0
        simp at this
        exact hz this
    refine Integrable.of_bound hcont.aestronglyMeasurable |z.im|⁻¹ ?_
    filter_upwards with t
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.2 hz) (by simpa using Complex.abs_im_le_norm ((t : ℂ) - z))
  rw [← integral_sub (hint_fn zp hzp) (hint_fn zm hzm)]
  have hker : (fun t : ℝ => ((t : ℂ) - zp)⁻¹ - ((t : ℂ) - zm)⁻¹) =
      fun t : ℝ => (2 * Complex.I) * ((poissonKernel s ε t : ℝ) : ℂ) := by
    ext t
    have hp_ne : (t : ℂ) - zp ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp [zp] at this
      linarith
    have hm_ne : (t : ℂ) - zm ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp [zm] at this
      linarith
    have hden_pos : (0 : ℝ) < (t - s) ^ 2 + ε ^ 2 := by positivity
    have hden_ne : (((t - s) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
    have hprod : ((t : ℂ) - zp) * ((t : ℂ) - zm) = (((t - s) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      simp only [zp, zm]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    unfold poissonKernel
    push_cast
    rw [inv_sub_inv hp_ne hm_ne, hprod]
    simp only [zp, zm]
    push_cast at hden_ne ⊢
    field_simp
    ring
  rw [hker, integral_const_mul]
  congr 1
  simp_rw [← Complex.ofRealCLM_apply]
  exact Complex.ofRealCLM.integral_comp_comm
    (poissonKernel_integrable (spectralMeasure hRes.measure w) s hε)

theorem comm_spectral_proj (hRes : IsSpectralResolution E A) (B : H →L[ℂ] H)
    (hcomm : ∀ x : A.domain, ∃ hx : B (x : H) ∈ A.domain, B (A x) = A ⟨B (x : H), hx⟩)
    (S : Set ℝ) (hS : MeasurableSet S) :
    B * E S = E S * B := by
  ext x
  change B (E S x) = E S (B x)
  refine ext_inner_left ℂ fun y => ?_
  have hpair : ∀ (c : ℂ),
      spectralMeasure hRes.measure (B.adjoint y + c • x) +
        spectralMeasure hRes.measure (y - c • B x) =
      spectralMeasure hRes.measure (B.adjoint y - c • x) +
        spectralMeasure hRes.measure (y + c • B x) := by
    intro c
    have := spectralMeasure_isFinite hRes.measure (B.adjoint y + c • x)
    have := spectralMeasure_isFinite hRes.measure (y - c • B x)
    have := spectralMeasure_isFinite hRes.measure (B.adjoint y - c • x)
    have := spectralMeasure_isFinite hRes.measure (y + c • B x)
    refine measure_eq_of_poisson_eq fun s ε hε => ?_
    let zp : ℂ := (s : ℂ) + (ε : ℂ) * Complex.I
    let zm : ℂ := (s : ℂ) - (ε : ℂ) * Complex.I
    have hzp : zp.im ≠ 0 := by simp [zp, ne_of_gt hε]
    have hzm : zm.im ≠ 0 := by simp [zm, ne_of_gt hε]
    let T : H → H := fun w =>
      ((resolvent hRes hzp w : A.domain) : H) - ((resolvent hRes hzm w : A.domain) : H)
    have hT_add : ∀ a b, T (a + b) = T a + T b := fun a b => by
      simp only [T, resolvent_add hRes hzp, resolvent_add hRes hzm]
      abel
    have hT_smul : ∀ (a : ℂ) w, T (a • w) = a • T w := fun a w => by
      simp only [T, resolvent_smul hRes hzp, resolvent_smul hRes hzm, smul_sub]
    have hBT : ∀ w, B (T w) = T (B w) := fun w => by
      simp only [T, map_sub, B_comm_resolvent hRes hcomm hzp, B_comm_resolvent hRes hcomm hzm]
    have hP : ∀ w : H, ⟪w, T w⟫_ℂ =
        (2 * Complex.I) * ((∫ t : ℝ, poissonKernel s ε t ∂spectralMeasure hRes.measure w : ℝ) : ℂ) :=
      fun w => resolvent_diff_inner hRes s hε w
    have hinner_eq : ⟪B.adjoint y, T (c • x)⟫_ℂ = ⟪y, T (c • B x)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, hBT, map_smul]
    have hpol1 := complex_polarization hT_add hT_smul (B.adjoint y) (c • x)
    have hpol2 := complex_polarization hT_add hT_smul y (c • B x)
    have h4eq :
        (⟪B.adjoint y + c • x, T (B.adjoint y + c • x)⟫_ℂ -
          ⟪B.adjoint y - c • x, T (B.adjoint y - c • x)⟫_ℂ) -
        Complex.I * (⟪B.adjoint y + Complex.I • (c • x), T (B.adjoint y + Complex.I • (c • x))⟫_ℂ -
          ⟪B.adjoint y - Complex.I • (c • x), T (B.adjoint y - Complex.I • (c • x))⟫_ℂ) =
        (⟪y + c • B x, T (y + c • B x)⟫_ℂ -
          ⟪y - c • B x, T (y - c • B x)⟫_ℂ) -
        Complex.I * (⟪y + Complex.I • (c • B x), T (y + Complex.I • (c • B x))⟫_ℂ -
          ⟪y - Complex.I • (c • B x), T (y - Complex.I • (c • B x))⟫_ℂ) := by
      rw [← hpol1, ← hpol2, hinner_eq]
    rw [hP, hP, hP, hP, hP, hP, hP, hP] at h4eq
    have him := congrArg Complex.im h4eq
    simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    rw [integral_add_measure
          (poissonKernel_integrable _ s hε) (poissonKernel_integrable _ s hε),
        integral_add_measure
          (poissonKernel_integrable _ s hε) (poissonKernel_integrable _ s hε)]
    linarith
  have hreal_diff : ∀ (c : ℂ),
      ‖E S (B.adjoint y + c • x)‖ ^ 2 - ‖E S (B.adjoint y - c • x)‖ ^ 2 =
      ‖E S (y + c • B x)‖ ^ 2 - ‖E S (y - c • B x)‖ ^ 2 := by
    intro c
    have hmeas := congrArg (fun μ : Measure ℝ => (μ S).toReal) (hpair c)
    simp only [Measure.add_apply, spectralMeasure_apply hRes.measure hS] at hmeas
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hmeas
    linarith
  have hE_add : ∀ a b, E S (a + b) = E S a + E S b := fun a b => map_add (E S) a b
  have hE_smul : ∀ (a : ℂ) w, E S (a • w) = a • E S w := fun a w => map_smul (E S) a w
  have hpol1 := complex_polarization hE_add hE_smul (B.adjoint y) x
  have hpol2 := complex_polarization hE_add hE_smul y (B x)
  have h1 : ‖E S (B.adjoint y + x)‖ ^ 2 - ‖E S (B.adjoint y - x)‖ ^ 2 =
      ‖E S (y + B x)‖ ^ 2 - ‖E S (y - B x)‖ ^ 2 := by
    simpa using hreal_diff 1
  have hI : ‖E S (B.adjoint y + Complex.I • x)‖ ^ 2 - ‖E S (B.adjoint y - Complex.I • x)‖ ^ 2 =
      ‖E S (y + Complex.I • B x)‖ ^ 2 - ‖E S (y - Complex.I • B x)‖ ^ 2 :=
    hreal_diff Complex.I
  have h4 : 4 * ⟪B.adjoint y, E S x⟫_ℂ = 4 * ⟪y, E S (B x)⟫_ℂ := by
    rw [hpol1, hpol2]
    simp only [inner_E_self hRes.measure hS]
    have hc1 : ((‖E S (B.adjoint y + x)‖ ^ 2 : ℝ) : ℂ) - ((‖E S (B.adjoint y - x)‖ ^ 2 : ℝ) : ℂ) =
        ((‖E S (y + B x)‖ ^ 2 : ℝ) : ℂ) - ((‖E S (y - B x)‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast h1
    have hcI : ((‖E S (B.adjoint y + Complex.I • x)‖ ^ 2 : ℝ) : ℂ) -
        ((‖E S (B.adjoint y - Complex.I • x)‖ ^ 2 : ℝ) : ℂ) =
        ((‖E S (y + Complex.I • B x)‖ ^ 2 : ℝ) : ℂ) -
        ((‖E S (y - Complex.I • B x)‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hI
    rw [hc1, hcI]
  have heq : ⟪B.adjoint y, E S x⟫_ℂ = ⟪y, E S (B x)⟫_ℂ :=
    mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  rw [ContinuousLinearMap.adjoint_inner_left] at heq
  exact heq

end Commutation

end

end MO387170

theorem OMA.solution : type_of% @OMA.S_mo_387170.main := by
  intro H _ _ _ A E B _hSA hRes hcomm S hS
  exact MO387170.comm_spectral_proj hRes B hcomm S hS
