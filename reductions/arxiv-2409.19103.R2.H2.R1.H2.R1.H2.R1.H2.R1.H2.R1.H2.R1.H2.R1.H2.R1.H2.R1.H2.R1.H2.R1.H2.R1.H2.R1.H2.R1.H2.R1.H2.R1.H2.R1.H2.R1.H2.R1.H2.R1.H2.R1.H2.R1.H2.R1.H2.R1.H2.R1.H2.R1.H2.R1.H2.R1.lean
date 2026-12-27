import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DifferentiableCriticalPieces ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma differentiable_critical_pieces {f : ℂ → ℝ} {S : Set ℂ}
    (hS : MeasurableSet S) (hne : S.Nonempty)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ S, fderiv ℝ f x = 0) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ B : ℕ → Set ℂ, (∀ n, MeasurableSet (B n)) ∧
      Pairwise (Disjoint on B) ∧ (⋃ n, B n) = S ∧
      ∀ n, LipschitzOnWith ε f (B n) := by
  obtain ⟨t,A,hdj,ht,hcover,happrox,hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f S (fderiv ℝ f)
      (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) (fun _ => ε)
      (fun _ => hε.ne')
  have hAz (n : ℕ) : A n = 0 := by
    obtain ⟨x,hx,he⟩ := hA hne n
    rw [he, hz x hx]
  refine ⟨fun n => S ∩ t n, (fun n => hS.inter (ht n)), ?_, ?_, ?_⟩
  · exact fun i j hij => (hdj hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion, inter_eq_left.mpr hcover]
  · intro n
    have hh := (happrox n).lipschitz
    rw [hAz n] at hh
    simpa only [norm_zero, nnnorm_zero, zero_add] using lipschitzOnWith_iff_restrict.mpr hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ShrinkingLengthFibers ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma hausdorff_one_fiber_le_liminf_cover
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    (A : Set X) (f : X → Y) (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (T : ℕ → ℕ → Set X) (hT : ∀ n k, ediam (T n k) ≤ r n)
    (hcover : ∀ n, A ⊆ ⋃ k, T n k) (y : Y) :
    (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤
      liminf (fun n => ∑' k, if y ∈ closure (f '' T n k) then ediam (T n k) else 0) atTop := by
  let S (n k : ℕ) := A ∩ f ⁻¹' {y} ∩ T n k
  have hS : ∀ n k, ediam (S n k) ≤ r n := fun n k =>
    (ediam_mono inter_subset_right).trans (hT n k)
  have hcov : ∀ n, A ∩ f ⁻¹' {y} ⊆ ⋃ k, S n k := by
    intro n x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover n hx.1)
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  have h := Measure.hausdorffMeasure_le_liminf_tsum 1 (A ∩ f ⁻¹' {y}) r hr S
    (.of_forall hS) (.of_forall hcov)
  simp only [ENNReal.rpow_one] at h
  apply h.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  apply ENNReal.tsum_le_tsum
  intro k
  split_ifs with hy
  · exact ediam_mono inter_subset_right
  · have hempty : S n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxT⟩
      exact hy (subset_closure ⟨x, hxT, hx.2⟩)
    simp only [hempty, ediam_empty]
    exact le_rfl
lemma iSup_nonempty_ediam_sq {X : Type*} [EMetricSpace X] (S : Set X) :
    (⨆ _ : S.Nonempty, ediam S ^ (2 : ℝ)) = ediam S ^ (2 : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · simp only [iSup_pos hS]
lemma exists_small_quadratic_hausdorff_cover
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (r ε : ℝ≥0∞) (hr : 0 < r) (hε : 0 < ε) :
    ∃ T : ℕ → Set X, A ⊆ ⋃ k, T k ∧ (∀ k, ediam (T k) ≤ r) ∧
      (∑' k, ediam (T k) ^ (2 : ℕ)) < (μH[2] : Measure X) A + ε := by
  have hle : (⨅ (T : ℕ → Set X) (_ : A ⊆ ⋃ k, T k) (_ : ∀ k, ediam (T k) ≤ r),
      ∑' k, ⨆ _ : (T k).Nonempty, ediam (T k) ^ (2 : ℝ)) ≤ (μH[2] : Measure X) A := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hlt := hle.trans_lt (ENNReal.lt_add_right hA.ne hε.ne')
  simp only [iInf_lt_iff] at hlt
  obtain ⟨T, hc, hd, hcost⟩ := hlt
  refine ⟨T, hc, hd, ?_⟩
  simp_rw [iSup_nonempty_ediam_sq] at hcost
  simpa only [ENNReal.rpow_two] using hcost
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzLengthFiberMajorant ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma exists_lipschitz_length_fiber_majorant
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (L : ℝ≥0) (f : X → ℝ) (hf : LipschitzWith L f)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hε : ∀ n, 0 < ε n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose T hcover hdiam hcost using fun n =>
    exists_small_quadratic_hausdorff_cover A hA (ε n) δ (hε n) hδ
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y =>
    ∑' k, if y ∈ closure (f '' T n k) then ediam (T n k) else 0
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    apply Measurable.tsum
    intro k
    exact Measurable.ite isClosed_closure.measurableSet measurable_const measurable_const
  have hgint : ∀ n, (∫⁻ y, g n y) ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
    intro n
    calc
      (∫⁻ y, g n y) = ∑' k, ediam (T n k) * volume (closure (f '' T n k)) := by
        rw [show g n = fun y => ∑' k, (closure (f '' T n k)).indicator
          (fun _ => ediam (T n k)) y by rfl]
        rw [lintegral_tsum (fun k => measurable_const.indicator
          isClosed_closure.measurableSet |>.aemeasurable)]
        simp only [lintegral_indicator isClosed_closure.measurableSet, lintegral_const,
          Measure.restrict_apply_univ]
      _ ≤ ∑' k, ediam (T n k) * ((L : ℝ≥0∞) * ediam (T n k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        apply mul_le_mul' le_rfl
        exact (Real.volume_le_diam _).trans ((ediam_closure _).le.trans (hf.ediam_image_le _))
      _ = (L : ℝ≥0∞) * ∑' k, ediam (T n k) ^ (2 : ℕ) := by
        simp_rw [mul_left_comm (ediam _) (L : ℝ≥0∞), ← pow_two]
        exact ENNReal.tsum_mul_left
      _ ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
        exact mul_le_mul' le_rfl (hcost n).le
  refine ⟨fun y => liminf (fun n => g n y) atTop, Measurable.liminf hgm,
    hausdorff_one_fiber_le_liminf_cover A f ε hεlim T hdiam hcover, ?_⟩
  apply (lintegral_liminf_le hgm).trans
  have hm : liminf (fun n => ∫⁻ y, g n y) atTop ≤
      liminf (fun _ : ℕ => (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ)) atTop :=
    liminf_le_liminf (Eventually.of_forall hgint)
  simpa only [liminf_const] using hm
lemma exists_exact_lipschitz_length_fiber_majorant
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (L : ℝ≥0) (f : X → ℝ) (hf : LipschitzWith L f) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (L : ℝ≥0∞) * (μH[2] : Measure X) A := by
  let δ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hδ : ∀ n, 0 < δ n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose G hG hbound hint using fun n => exists_lipschitz_length_fiber_majorant A hA L f hf (δ n) (hδ n)
  refine ⟨fun y => ⨅ n, G n y, Measurable.iInf hG,
    (fun y => le_iInf (fun n => hbound n y)), ?_⟩
  have ht : Tendsto (fun n => (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ n)) atTop
      (𝓝 ((L : ℝ≥0∞) * (μH[2] : Measure X) A)) := by
    simpa only [add_zero] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hδlim) (Or.inr ENNReal.coe_ne_top)
  apply ge_of_tendsto' ht
  intro n
  exact (lintegral_mono (fun y => iInf_le (fun k => G k y) n)).trans (hint n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DifferentiableCriticalFibers ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma differentiable_critical_fiber_majorant
    {f : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A)
    (hAfin : (μH[2] : Measure ℂ) A < ∞)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hcrit : ∀ x ∈ A, fderiv ℝ f x = 0) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
  rcases A.eq_empty_or_nonempty with h0 | hn
  · subst A
    exact ⟨0, measurable_const, by simp, by simp⟩
  obtain ⟨P,hP,hdj,heqA,hLP⟩ := differentiable_critical_pieces hA hn hd hcrit ε hε
  have hPA (n : ℕ) : P n ⊆ A := by rw [← heqA]; exact subset_iUnion P n
  choose g hg heq using fun n => (hLP n).extend_real
  have hfin : ∀ n, (μH[2] : Measure ℂ) (P n) < ∞ := fun n =>
    (measure_mono (hPA n)).trans_lt hAfin
  choose G hG hbound hint using fun n =>
    exists_exact_lipschitz_length_fiber_majorant (P n) (hfin n) ε (g n) (hg n)
  have heqfiber : ∀ n y, P n ∩ (g n) ⁻¹' {y} = P n ∩ f ⁻¹' {y} := by
    intro n y
    ext x
    by_cases hx : x ∈ P n
    · simp only [mem_inter_iff, hx, true_and, mem_preimage, mem_singleton_iff, ← heq n hx]
    · simp only [mem_inter_iff, hx, false_and]
  refine ⟨fun y => ∑' n, G n y, Measurable.tsum hG, ?_, ?_⟩
  · intro y
    calc
      (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) =
          (μH[1] : Measure ℂ) (⋃ n, P n ∩ f ⁻¹' {y}) := by rw [← iUnion_inter, heqA]
      _ ≤ ∑' n, (μH[1] : Measure ℂ) (P n ∩ f ⁻¹' {y}) := measure_iUnion_le _
      _ ≤ ∑' n, G n y := ENNReal.tsum_le_tsum (fun n => by rw [← heqfiber]; exact hbound n y)
  · rw [lintegral_tsum (fun n => (hG n).aemeasurable)]
    calc
      (∑' n, ∫⁻ y, G n y) ≤ ∑' n, (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) (P n) :=
        ENNReal.tsum_le_tsum hint
      _ = (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdj hP, heqA]
lemma ae_zero_differentiable_critical_fiber_length
    {f : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A)
    (hAfin : (μH[2] : Measure ℂ) A < ∞)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hcrit : ∀ x ∈ A, fderiv ℝ f x = 0) :
    ∀ᵐ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) = 0 := by
  let ε : ℕ → ℝ≥0 := fun n => ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hε : ∀ n, 0 < ε n := fun n => by change (0 : ℝ) < 1 / (n + 1 : ℝ); positivity
  choose G hG hbound hint using fun n => differentiable_critical_fiber_majorant hA hAfin hd hcrit (ε n) (hε n)
  let H : ℝ → ℝ≥0∞ := fun y => ⨅ n, G n y
  have hH : Measurable H := Measurable.iInf hG
  have hεlim : Tendsto (fun n => (ε n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq : (fun n => (ε n : ℝ≥0∞)) = fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      funext n
      exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [heq]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using h
  have hintH : (∫⁻ y, H y) = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.Tendsto.mul_const hεlim (Or.inr hAfin.ne)
    simp only [zero_mul] at ht
    apply ge_of_tendsto' ht
    intro n
    exact (lintegral_mono (fun y => iInf_le (fun k => G k y) n)).trans (hint n)
  filter_upwards [(lintegral_eq_zero_iff hH).mp hintH] with y hy
  apply le_antisymm _ bot_le
  change H y = 0 at hy
  exact (le_iInf (fun n => hbound n y)).trans_eq hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CriticalFiberLength ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma critical_fiber_majorant
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hAfin : (μH[2] : Measure ℂ) A < ∞)
    (hcrit : ∀ x ∈ A, fderiv ℝ f x = 0) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
  obtain ⟨U, L, hU, hcover, hUD, hLip, hnorm⟩ :=
    exists_countable_derivative_cover hD hf (show (0 : ℝ) < ε from hε)
  let P : ℕ → Set ℂ := fun n => A ∩ disjointed U n
  have hP : ∀ n, MeasurableSet (P n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun j => (hU j).measurableSet) n)
  have hPA : ∀ n, P n ⊆ A := fun _ => inter_subset_left
  have hPU : ∀ n, P n ⊆ U n := fun n => inter_subset_right.trans (disjointed_subset U n)
  have hdj : Pairwise (Disjoint on P) := fun i j hij =>
    (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have heqA : (⋃ n, P n) = A := by
    dsimp only [P]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hAD.trans hcover)]
  have hLP : ∀ n, LipschitzOnWith ε f (P n) := by
    intro n
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    have hL : (L n : ℝ) ≤ ε := by
      have h := hnorm n a (hPU n ha)
      simpa only [hcrit a (hPA n ha), norm_zero, zero_add] using h
    exact ((hLip n).dist_le_mul a (hPU n ha) b (hPU n hb)).trans
      (mul_le_mul_of_nonneg_right hL (dist_nonneg))
  choose g hg heq using fun n => (hLP n).extend_real
  have hfin : ∀ n, (μH[2] : Measure ℂ) (P n) < ∞ := fun n =>
    (measure_mono (hPA n)).trans_lt hAfin
  choose G hG hbound hint using fun n =>
    exists_exact_lipschitz_length_fiber_majorant (P n) (hfin n) ε (g n) (hg n)
  have heqfiber : ∀ n y, P n ∩ (g n) ⁻¹' {y} = P n ∩ f ⁻¹' {y} := by
    intro n y
    ext x
    by_cases hx : x ∈ P n
    · simp only [mem_inter_iff, hx, true_and, mem_preimage, mem_singleton_iff, ← heq n hx]
    · simp only [mem_inter_iff, hx, false_and]
  refine ⟨fun y => ∑' n, G n y, Measurable.tsum hG, ?_, ?_⟩
  · intro y
    calc
      (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) =
          (μH[1] : Measure ℂ) (⋃ n, P n ∩ f ⁻¹' {y}) := by rw [← iUnion_inter, heqA]
      _ ≤ ∑' n, (μH[1] : Measure ℂ) (P n ∩ f ⁻¹' {y}) := measure_iUnion_le _
      _ ≤ ∑' n, G n y := ENNReal.tsum_le_tsum (fun n => by rw [← heqfiber]; exact hbound n y)
  · rw [lintegral_tsum (fun n => (hG n).aemeasurable)]
    calc
      (∑' n, ∫⁻ y, G n y) ≤ ∑' n, (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) (P n) :=
        ENNReal.tsum_le_tsum hint
      _ = (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdj hP, heqA]
lemma ae_zero_critical_fiber_length
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ D)
    (hAfin : (μH[2] : Measure ℂ) A < ∞)
    (hcrit : ∀ x ∈ A, fderiv ℝ f x = 0) :
    ∀ᵐ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) = 0 := by
  let ε : ℕ → ℝ≥0 := fun n => ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hε : ∀ n, 0 < ε n := fun n => by change (0 : ℝ) < 1 / (n + 1 : ℝ); positivity
  choose G hG hbound hint using fun n => critical_fiber_majorant hD hf hA hAD hAfin hcrit (ε n) (hε n)
  let H : ℝ → ℝ≥0∞ := fun y => ⨅ n, G n y
  have hH : Measurable H := Measurable.iInf hG
  have hεlim : Tendsto (fun n => (ε n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq : (fun n => (ε n : ℝ≥0∞)) = fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      funext n
      exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [heq]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using h
  have hintH : (∫⁻ y, H y) = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.Tendsto.mul_const hεlim (Or.inr hAfin.ne)
    simp only [zero_mul] at ht
    apply ge_of_tendsto' ht
    intro n
    exact (lintegral_mono (fun y => iInf_le (fun k => G k y) n)).trans (hint n)
  filter_upwards [(lintegral_eq_zero_iff hH).mp hintH] with y hy
  apply le_antisymm _ bot_le
  change H y = 0 at hy
  exact (le_iInf (fun n => hbound n y)).trans_eq hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlaneCriticalFibers ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma bounded_plane_hausdorff_two_lt_top {A : Set ℂ} (hA : IsBounded A) :
    (μH[2] : Measure ℂ) A < ∞ := by
  have h := Complex.antilipschitz_equivRealProd.le_hausdorffMeasure_image
    (by norm_num : (0 : ℝ) ≤ 2) A
  rw [MeasureTheory.hausdorffMeasure_prod_real] at h
  apply h.trans_lt
  apply ENNReal.mul_lt_top
  · finiteness
  · exact (Complex.lipschitz_equivRealProd.isBounded_image hA).measure_lt_top
lemma measurableSet_planar_critical {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    MeasurableSet (D ∩ {z | fderiv ℝ f z = 0}) := by
  let g : ℂ → ℝ := D.piecewise (fun z => ‖fderiv ℝ f z‖) (fun _ => 0)
  have hc := (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).norm
  have hg : Measurable g := hc.measurable_piecewise continuousOn_const hD.measurableSet
  have heq : D ∩ {z | fderiv ℝ f z = 0} = D ∩ g ⁻¹' {0} := by
    ext z
    by_cases hz : z ∈ D <;> simp [g, hz]
  rw [heq]
  exact hD.measurableSet.inter (hg (measurableSet_singleton _))
lemma ae_zero_planar_critical_fiber {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    ∀ᵐ y, (μH[1] : Measure ℂ) ((D ∩ {z | fderiv ℝ f z = 0}) ∩ f ⁻¹' {y}) = 0 := by
  let A : Set ℂ := D ∩ {z | fderiv ℝ f z = 0}
  have hA : MeasurableSet A := measurableSet_planar_critical hD hf
  let S : ℕ → Set ℂ := fun n => A ∩ closedBall 0 n
  have hS : ∀ n, MeasurableSet (S n) := fun _ => hA.inter isClosed_closedBall.measurableSet
  have hcover : (⋃ n, S n) = A := by
    simp only [S, ← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  have hn : ∀ n, ∀ᵐ y, (μH[1] : Measure ℂ) (S n ∩ f ⁻¹' {y}) = 0 := by
    intro n
    apply ae_zero_critical_fiber_length hD hf (hS n)
    · exact inter_subset_left.trans inter_subset_left
    · exact bounded_plane_hausdorff_two_lt_top (isBounded_closedBall.subset inter_subset_right)
    · exact fun z hz => hz.1.2
  filter_upwards [ae_all_iff.mpr hn] with y hy
  change (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) = 0
  apply le_antisymm _ bot_le
  calc
    (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) =
        (μH[1] : Measure ℂ) (⋃ n, S n ∩ f ⁻¹' {y}) := by rw [← iUnion_inter, hcover]
    _ ≤ ∑' n, (μH[1] : Measure ℂ) (S n ∩ f ⁻¹' {y}) := measure_iUnion_le _
    _ = 0 := by simp only [hy, tsum_zero]
lemma ae_zero_weighted_planar_critical_fiber {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) (q : ℂ → ℝ≥0∞) :
    ∀ᵐ y, (∫⁻ z in ((D ∩ {z | fderiv ℝ f z = 0}) ∩ f ⁻¹' {y}), q z ∂μH[1]) = 0 := by
  filter_upwards [ae_zero_planar_critical_fiber hD hf] with y hy
  rw [Measure.restrict_eq_zero.mpr hy]
  exact lintegral_zero_measure q
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzNullFibers ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma planar_hausdorff_two_zero_of_volume_zero {A : Set ℂ} (hA : volume A = 0) :
    (μH[2] : Measure ℂ) A = 0 := by
  have h := Complex.antilipschitz_equivRealProd.le_hausdorffMeasure_image
    (by norm_num : (0 : ℝ) ≤ 2) A
  rw [hausdorffMeasure_prod_real] at h
  have he : volume (Complex.measurableEquivRealProd '' A) = volume A := by
    rw [← Complex.volume_preserving_equiv_real_prod.map_eq,
      Complex.measurableEquivRealProd.map_apply,
      Complex.measurableEquivRealProd.injective.preimage_image]
  change volume (Complex.equivRealProd '' A) = volume A at he
  exact le_antisymm (by simpa only [he, hA, mul_zero] using h) bot_le
lemma lipschitz_null_fibers {f : ℂ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set ℂ} (hA : volume A = 0) :
    ∀ᵐ t, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {t}) = 0 := by
  have hz := planar_hausdorff_two_zero_of_volume_zero hA
  obtain ⟨G,hG,hbound,hint⟩ := exists_exact_lipschitz_length_fiber_majorant A
    (by rw [hz]; exact ENNReal.zero_lt_top) L f hf
  rw [hz, mul_zero] at hint
  have he : (∫⁻ t, G t) = 0 := le_antisymm hint bot_le
  filter_upwards [(lintegral_eq_zero_iff hG).mp he] with t ht
  exact le_antisymm ((hbound t).trans_eq ht) bot_le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurableLinearInverse ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma measurable_planar_linear_inverse :
    Measurable (ContinuousLinearMap.inverse : (ℂ →L[ℝ] ℂ) → (ℂ →L[ℝ] ℂ)) := by
  classical
  let U : Set (ℂ →L[ℝ] ℂ) := {A | A.IsInvertible}
  have hU : IsOpen U := by
    have hEq : U = {A : ℂ →L[ℝ] ℂ | IsUnit A} := by
      ext A; constructor
      · rintro ⟨e, rfl⟩
        exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
          by ext v; simp, by ext v; simp⟩, rfl⟩
      · rintro ⟨u, hu⟩
        have hcomp : A = u.val := hu.symm
        let eu : ℂ ≃L[ℝ] ℂ :=
          { toLinearEquiv := LinearEquiv.ofLinearMap u.val.toLinearMap u.inv.toLinearMap
              (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.val_inv)
              (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.inv_val)
            continuous_toFun := u.val.continuous
            continuous_invFun := u.inv.continuous }
        exact ⟨eu, hcomp.symm⟩
    rw [hEq]
    exact Units.isOpen
  have hc : ContinuousOn ContinuousLinearMap.inverse U := by
    intro A hA
    exact (hA.contDiffAt_map_inverse (n := 0)).continuousAt.continuousWithinAt
  have hm := hc.measurable_piecewise (g := fun _ => (0 : ℂ →L[ℝ] ℂ)) continuousOn_const hU.measurableSet
  have heq : U.piecewise ContinuousLinearMap.inverse (fun _ => (0 : ℂ →L[ℝ] ℂ)) =
      ContinuousLinearMap.inverse := by
    funext A
    by_cases hA : A ∈ U
    · exact piecewise_eq_of_mem U _ _ hA
    · rw [piecewise_eq_of_notMem U _ _ hA, ContinuousLinearMap.inverse_of_not_isInvertible hA]
  rwa [heq] at hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.MeasurablePieceInverse ===
section
open Set Function MeasureTheory
open scoped Topology NNReal Classical
noncomputable section
namespace CircleDomainRigidity
 public def inverseOnPiece (F : ℂ → ℂ) (S T : Set ℂ) : ℂ → ℂ :=
  T.piecewise (invFunOn F S) (fun _ => 0)
lemma measurable_inverseOnPiece {F : ℂ → ℂ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (hT : MeasurableSet T) (hTS : T ⊆ F '' S) :
    Measurable (inverseOnPiece F S T) :=
  ((inverseOn_lipschitz hF).continuousOn.mono hTS).measurable_piecewise continuousOn_const hT
lemma inverseOnPiece_eq {F : ℂ → ℂ} {S T : Set ℂ} {y : ℂ} (hy : y ∈ T) :
    inverseOnPiece F S T y = invFunOn F S y :=
  piecewise_eq_of_mem T _ _ hy
lemma measurable_inversePieceDifferential {F : ℂ → ℂ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (hT : MeasurableSet T) (hTS : T ⊆ F '' S) :
    Measurable (fun y => (fderiv ℝ F (inverseOnPiece F S T y)).inverse) :=
  measurable_planar_linear_inverse.comp ((measurable_fderiv ℝ F).comp (measurable_inverseOnPiece hF hT hTS))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InverseOnDerivativeField ===
section
open Set Function MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma inverseOn_derivative_field {F : ℂ → ℂ} {S : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F))
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    {y : ℂ} (hy : y ∈ F '' S) :
    HasFDerivWithinAt (invFunOn F S) (fderiv ℝ F (invFunOn F S y)).inverse (F '' S) y := by
  have hx : invFunOn F S y ∈ S := invFunOn_mem hy
  obtain ⟨A, hA⟩ := hi _ hx
  rw [← hA, ContinuousLinearMap.inverse_equiv]
  apply inverseOn_hasFDerivWithinAt hF hy A
  rw [hA]
  exact (hd _ hx).hasFDerivAt.hasFDerivWithinAt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedDifferentiableCurve ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
lemma differentiable_curve_length_map_measure {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hi : InjOn γ S)
    (hd : ∀ t ∈ S, HasFDerivWithinAt γ (d t) S t) :
    Measure.map (curveOnSet S γ)
      ((volume.restrict S).withDensity (fun t => ENNReal.ofReal ‖d t‖)) =
      (μH[1] : Measure ℂ).restrict (γ '' S) := by
  classical
  let g := curveOnSet S γ
  have hc : ContinuousOn γ S := fun t ht => (hd t ht).continuousWithinAt
  have hg : Measurable g := hc.measurable_piecewise continuousOn_const hS
  apply Measure.ext
  intro B hB
  have hT : MeasurableSet (S ∩ g ⁻¹' B) := hS.inter (hg hB)
  have him : γ '' (S ∩ g ⁻¹' B) = B ∩ γ '' S := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using htB,
        ⟨t, ht, rfl⟩⟩
    · rintro ⟨hz, t, ht, rfl⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      simpa only [mem_preimage, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht] using hz
  change Measure.map g _ B = _
  rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB),
    Measure.restrict_restrict (hg hB), Measure.restrict_apply hB]
  rw [inter_comm (g ⁻¹' B) S,
    ← differentiable_curve_hausdorff_eq hT (hb.subset inter_subset_left)
      (fun t ht => (hd t ht.1).mono inter_subset_left) (hi.mono inter_subset_left), him]
lemma weighted_differentiable_curve_length {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hi : InjOn γ S)
    (hd : ∀ t ∈ S, HasFDerivWithinAt γ (d t) S t)
    (hm : AEMeasurable (fun t => ENNReal.ofReal ‖d t‖) (volume.restrict S))
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in γ '' S, q z ∂μH[1]) =
      ∫⁻ t in S, q (γ t)*ENNReal.ofReal ‖d t‖ := by
  classical
  let g := curveOnSet S γ
  have hc : ContinuousOn γ S := fun t ht => (hd t ht).continuousWithinAt
  have hg : Measurable g := hc.measurable_piecewise continuousOn_const hS
  rw [← differentiable_curve_length_map_measure hS hb hi hd, lintegral_map hq hg,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun t => q (g t)) hm (hq.comp hg).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro t ht
  simp only [Pi.mul_apply, g, curveOnSet, piecewise_eq_of_mem S γ (fun _ => 0) ht, mul_comm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RegularC1Chart ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_c1_planar_level_chart {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {z : ℂ} (hzD : z ∈ D)
    (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧ e.source ⊆ D ∧
      (∀ w, (e w).1 = f w) ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target := by
  let L := fderiv ℝ f z
  have hL : L ≠ 0 := hz
  have hlin : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext w
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T w) h
  have hsurj : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hlin
  have hd : HasStrictFDerivAt f L z :=
    (hf.contDiffAt (hD.mem_nhds hzD)).hasStrictFDerivAt (by simp)
  let p := hd.implicitFunctionDataOfComplemented f L hsurj
    L.ker_closedComplemented_of_finiteDimensional_range
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_ker_planar_functional hL, Module.finrank_self])
  let c : (ℝ × L.ker) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) k
  let g : ℂ → ℝ × ℝ := c ∘ p.prodFun
  have hp : ContDiffOn ℝ 1 p.prodFun D := by
    apply hf.prodMk
    exact ((Classical.choose L.ker_closedComplemented_of_finiteDimensional_range).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  have hg : ContDiffOn ℝ 1 g D := c.contDiff.comp_contDiffOn hp
  let d : ℂ ≃L[ℝ] (ℝ × L.ker) :=
    p.leftDeriv.equivProdOfSurjectiveOfIsCompl p.rightDeriv
      p.range_leftDeriv p.range_rightDeriv p.isCompl_ker
  have hgd : HasFDerivAt g ((d.trans c : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] (ℝ × ℝ)) z :=
    c.hasFDerivAt.comp z p.hasStrictFDerivAt.hasFDerivAt
  have hgz := hg.contDiffAt (hD.mem_nhds hzD)
  let e₀ := hgz.toOpenPartialHomeomorph g hgd (by simp)
  have hinv : (fderiv ℝ g z).IsInvertible := by
    rw [hgd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  have hN : {w | w ∈ D ∧ (fderiv ℝ g w).IsInvertible} ∈ 𝓝 z := by
    apply inter_mem (hD.mem_nhds hzD)
    have hT_open : IsOpen {A : ℂ →L[ℝ] ℝ × ℝ | A.IsInvertible} := by
      let e0 : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
      have hEq : {A : ℂ →L[ℝ] ℝ × ℝ | A.IsInvertible} =
          {A : ℂ →L[ℝ] ℝ × ℝ | IsUnit (e0.toContinuousLinearMap.comp A)} := by
        ext A; constructor
        · rintro ⟨e, he⟩
          exact ⟨⟨(e.trans e0).toContinuousLinearMap, (e.trans e0).symm.toContinuousLinearMap,
            by ext v; simp, by ext v; simp⟩, by rw [← he]; rfl⟩
        · rintro ⟨u, hu⟩
          have hcomp : e0.toContinuousLinearMap.comp A = u.val := hu.symm
          let eu : ℂ ≃L[ℝ] ℂ :=
            { toLinearEquiv := LinearEquiv.ofLinearMap u.val.toLinearMap u.inv.toLinearMap
                (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.val_inv)
                (by ext v; exact congrArg (fun f : ℂ →L[ℝ] ℂ => f v) u.inv_val)
              continuous_toFun := u.val.continuous
              continuous_invFun := u.inv.continuous }
          exact ⟨eu.trans e0.symm, ContinuousLinearMap.ext fun v => by
            change e0.symm (u.val v) = A v; rw [← hcomp]; simp⟩
      rw [hEq]
      exact Units.isOpen.preimage (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℂ e0.toContinuousLinearMap).continuous
    exact (hgz.continuousAt_fderiv (by simp)).preimage_mem_nhds (hT_open.mem_nhds hinv)
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp hN
  let e := e₀.restrOpen U hUo
  have he : (e : ℂ → ℝ × ℝ) = g := rfl
  have heD : e.source ⊆ D := fun w hw => (hU hw.2).1
  refine ⟨e, ⟨hgz.mem_toOpenPartialHomeomorph_source hgd (by simp), hzU⟩, heD,
    (fun _ => rfl), he ▸ hg.mono heD, ?_⟩
  intro y hy
  obtain ⟨d', hd'⟩ := (hU (e.map_target hy).2).2
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm hy (f₀' := d')
  · rw [he, hd']
    exact (hg.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))).differentiableAt (by simp) |>.hasFDerivAt
  · rw [he]
    exact hg.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ComplexC1LevelChart ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_complex_c1_level_chart {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {z : ℂ} (hzD : z ∈ D)
    (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e.source ⊆ D ∧
      (∀ w, (e w).re = f w) ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target := by
  obtain ⟨e, hz, heD, he, heC, hiC⟩ := exists_c1_planar_level_chart hD hf hzD hz
  let g := e.transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨g, hz, heD, ?_, ?_, ?_⟩
  · intro w
    exact he w
  · change ContDiffOn ℝ 1 (Complex.equivRealProdCLM.symm ∘ e) e.source
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn heC
  · change ContDiffOn ℝ 1 (e.symm ∘ Complex.equivRealProdCLM) g.target
    apply hiC.comp Complex.equivRealProdCLM.contDiff.contDiffOn
    intro y hy
    exact hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.VerticalLevelCurve ===
section
open Set Function MeasureTheory Metric Bornology
open scoped ENNReal Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def coareaVerticalLine (t s : ℝ) : ℂ := (t : ℂ) + s • Complex.I
@[simp] lemma coareaVerticalLine_re (t s : ℝ) : (coareaVerticalLine t s).re = t := by
  simp [coareaVerticalLine, Complex.real_smul]
@[simp] lemma coareaVerticalLine_im (t s : ℝ) : (coareaVerticalLine t s).im = s := by
  simp [coareaVerticalLine, Complex.real_smul]
lemma coareaVerticalLine_contDiff (t : ℝ) : ContDiff ℝ 1 (coareaVerticalLine t) :=
  contDiff_const.add (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).contDiff
lemma coareaVerticalLine_hasFDerivAt (t s : ℝ) :
    HasFDerivAt (coareaVerticalLine t) (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) s := by
  simpa only [coareaVerticalLine] using!
    (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).hasFDerivAt.const_add (t : ℂ)
lemma coareaVerticalLine_injective (t : ℝ) : Injective (coareaVerticalLine t) := by
  intro a b h
  simpa only [coareaVerticalLine_im] using congrArg Complex.im h
lemma vertical_slice_bounded {T : Set ℂ} (hT : IsBounded T) (t : ℝ) :
    IsBounded ((coareaVerticalLine t) ⁻¹' T) := by
  apply (hT.isCompact_closure.image Complex.continuous_im).isBounded.subset
  intro s hs
  exact ⟨coareaVerticalLine t s, subset_closure hs, coareaVerticalLine_im t s⟩
lemma vertical_inverse_curve_fderiv_norm
    (e : OpenPartialHomeomorph ℂ ℂ) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {t s : ℝ} (hs : coareaVerticalLine t s ∈ e.target) :
    ‖fderiv ℝ (e.symm ∘ coareaVerticalLine t) s‖ =
      ‖fderiv ℝ e.symm (coareaVerticalLine t s) Complex.I‖ := by
  have hd := ((heI.contDiffAt (e.open_target.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  rw [(hd.comp s (coareaVerticalLine_hasFDerivAt t s)).fderiv]
  have hn := norm_real_clm_apply
    ((fderiv ℝ e.symm (coareaVerticalLine t s)).comp (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)) 1
  simpa only [abs_one, mul_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hn.symm
lemma weighted_vertical_inverse_curve
    (e : OpenPartialHomeomorph ℂ ℂ) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hb : IsBounded T) (hTe : T ⊆ e.target)
    (t : ℝ) {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in (e.symm ∘ coareaVerticalLine t) '' ((coareaVerticalLine t) ⁻¹' T), q z ∂μH[1]) =
      ∫⁻ s in (coareaVerticalLine t) ⁻¹' T,
        q (e.symm (coareaVerticalLine t s)) * ENNReal.ofReal ‖fderiv ℝ e.symm (coareaVerticalLine t s) Complex.I‖ := by
  let V := (coareaVerticalLine t) ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage (coareaVerticalLine_contDiff t).continuous
  have hcurve : ContDiffOn ℝ 1 (e.symm ∘ coareaVerticalLine t) V :=
    heI.comp (coareaVerticalLine_contDiff t).contDiffOn (fun _ h => h)
  have hd : ∀ s ∈ V, HasStrictFDerivAt (e.symm ∘ coareaVerticalLine t)
      (fderiv ℝ (e.symm ∘ coareaVerticalLine t) s) s := fun s hs =>
    (hcurve.contDiffAt (hV.mem_nhds hs)).hasStrictFDerivAt (by simp)
  have hc := hcurve.continuousOn_fderiv_of_isOpen hV (by simp)
  have hi : InjOn (e.symm ∘ coareaVerticalLine t) V := by
    intro a ha b hb heq
    exact coareaVerticalLine_injective t (e.symm.injOn ha hb heq)
  have hS : MeasurableSet ((coareaVerticalLine t) ⁻¹' T) := hT.preimage (coareaVerticalLine_contDiff t).continuous.measurable
  have hSV : (coareaVerticalLine t) ⁻¹' T ⊆ V := fun _ hs => hTe hs
  rw [weighted_curve_length hV hd hc hi hS (vertical_slice_bounded hb t) hSV hq]
  apply setLIntegral_congr_fun hS
  intro s hs
  dsimp only
  rw [vertical_inverse_curve_fderiv_norm e heI (hTe hs)]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.WeightedInversePieceCurve ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma inverse_piece_vertical_derivative_norm (B : ℂ →L[ℝ] ℂ) :
    ‖B.comp (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)‖ = ‖B Complex.I‖ := by
  have h := norm_real_clm_apply (B.comp (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)) 1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, abs_one, mul_one] using h.symm
lemma weighted_inverse_piece_vertical_curve {F : ℂ → ℂ} {S : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F))
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    {T : Set ℂ} (hT : MeasurableSet T) (hb : IsBounded T) (hTS : T ⊆ F '' S)
    (t : ℝ) {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in ((invFunOn F S) ∘ coareaVerticalLine t) '' ((coareaVerticalLine t) ⁻¹' T), q z ∂μH[1]) =
    ∫⁻ s in (coareaVerticalLine t) ⁻¹' T,
      q (invFunOn F S (coareaVerticalLine t s)) *
      ENNReal.ofReal ‖(fderiv ℝ F (invFunOn F S (coareaVerticalLine t s))).inverse Complex.I‖ := by
  let J := (coareaVerticalLine t) ⁻¹' T
  let D : ℝ → ℝ →L[ℝ] ℂ := fun s =>
    (fderiv ℝ F (invFunOn F S (coareaVerticalLine t s))).inverse.comp
      (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)
  have hJ : MeasurableSet J := hT.preimage (coareaVerticalLine_contDiff t).continuous.measurable
  have hder : ∀ s ∈ J, HasFDerivWithinAt ((invFunOn F S) ∘ coareaVerticalLine t) (D s) J s := by
    intro s hs
    exact ((inverseOn_derivative_field hF hd hi (hTS hs)).mono hTS).comp s
      (coareaVerticalLine_hasFDerivAt t s).hasFDerivWithinAt (fun _ hx => hx)
  have hinj : InjOn ((invFunOn F S) ∘ coareaVerticalLine t) J := by
    intro a ha b hb he
    exact coareaVerticalLine_injective t (inverseOn_injOn (hTS ha) (hTS hb) he)
  have hnorm (s : ℝ) : ‖D s‖ =
      ‖(fderiv ℝ F (invFunOn F S (coareaVerticalLine t s))).inverse Complex.I‖ :=
    inverse_piece_vertical_derivative_norm _
  have hBm := (ContinuousLinearMap.measurable_apply Complex.I).comp
    (measurable_inversePieceDifferential hF hT hTS)
  have hm : AEMeasurable (fun s => ENNReal.ofReal ‖D s‖) (volume.restrict J) := by
    apply (((hBm.comp (coareaVerticalLine_contDiff t).continuous.measurable).norm.ennreal_ofReal).aemeasurable).congr
    filter_upwards [ae_restrict_mem hJ] with s hs
    dsimp only [Function.comp_def]
    rw [hnorm, inverseOnPiece_eq hs]
  rw [weighted_differentiable_curve_length hJ (vertical_slice_bounded hb t) hinj hder hm hq]
  apply setLIntegral_congr_fun hJ
  intro s _
  dsimp only [Function.comp_def]
  rw [hnorm]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InversePieceJacobian ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma inverse_piece_jacobian {F : ℂ → ℂ} {f : ℂ → ℝ} {S : Set ℂ}
    (he : ∀ z, (F z).re = f z) (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    {y : ℂ} (hy : y ∈ F '' S) :
    ‖fderiv ℝ f (invFunOn F S y)‖ * |((fderiv ℝ F (invFunOn F S y)).inverse).det| =
      ‖(fderiv ℝ F (invFunOn F S y)).inverse Complex.I‖ := by
  let x := invFunOn F S y
  have hx : x ∈ S := invFunOn_mem hy
  have hf : HasFDerivAt f (Complex.reCLM.comp (fderiv ℝ F x)) x :=
    (Complex.reCLM.hasFDerivAt.comp x (hd x hx).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (he z).symm)
  have hdf : fderiv ℝ f x = Complex.reCLM.comp (fderiv ℝ F x) := hf.fderiv
  apply coarea_covector_jacobian
  · rw [hdf, ContinuousLinearMap.comp_apply, (hi x hx).self_apply_inverse]
    simp
  · rw [hdf, ContinuousLinearMap.comp_apply, (hi x hx).self_apply_inverse]
    simp
 public def inversePieceWeight (F : ℂ → ℂ) (S T : Set ℂ) (q : ℂ → ℝ≥0∞) : ℂ → ℝ≥0∞ :=
  T.indicator (fun y => q (invFunOn F S y) *
    ENNReal.ofReal ‖(fderiv ℝ F (invFunOn F S y)).inverse Complex.I‖)
lemma measurable_inversePieceWeight {F : ℂ → ℂ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (hT : MeasurableSet T) (hTS : T ⊆ F '' S)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : Measurable (inversePieceWeight F S T q) := by
  have hm := ((hq.comp (measurable_inverseOnPiece hF hT hTS)).mul
    (((ContinuousLinearMap.measurable_apply Complex.I).comp
      (measurable_inversePieceDifferential hF hT hTS)).norm.ennreal_ofReal)).indicator hT
  convert hm using 1
  funext y
  by_cases hy : y ∈ T
  · simp only [inversePieceWeight, indicator_of_mem hy, Pi.mul_apply, Function.comp_def, inverseOnPiece_eq hy]
  · simp only [inversePieceWeight, indicator_of_notMem hy]
lemma inverse_piece_energy_eq {F : ℂ → ℂ} {f : ℂ → ℝ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (he : ∀ z, (F z).re = f z)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    (hT : MeasurableSet T) (hTS : T ⊆ F '' S) (q : ℂ → ℝ≥0∞) :
    (∫⁻ z in (invFunOn F S) '' T, q z*ENNReal.ofReal ‖fderiv ℝ f z‖) =
      ∫⁻ y, inversePieceWeight F S T q y := by
  have hder : ∀ y ∈ T, HasFDerivWithinAt (invFunOn F S)
      (fderiv ℝ F (invFunOn F S y)).inverse T y :=
    fun y hy => (inverseOn_derivative_field hF hd hi (hTS hy)).mono hTS
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hder (inverseOn_injOn.mono hTS),
    inversePieceWeight, lintegral_indicator hT]
  apply setLIntegral_congr_fun hT
  intro y hy
  dsimp only
  calc
    ENNReal.ofReal |((fderiv ℝ F (invFunOn F S y)).inverse).det| *
        (q (invFunOn F S y)*ENNReal.ofReal ‖fderiv ℝ f (invFunOn F S y)‖) =
      q (invFunOn F S y)*ENNReal.ofReal
        (‖fderiv ℝ f (invFunOn F S y)‖*|((fderiv ℝ F (invFunOn F S y)).inverse).det|) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
          ac_rfl
    _ = _ := by rw [inverse_piece_jacobian he hd hi (hTS hy)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InversePieceCoarea ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma inverse_piece_fiber_eq {F : ℂ → ℂ} {f : ℂ → ℝ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (he : ∀ z, (F z).re = f z)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    (hT : MeasurableSet T) (hb : IsBounded T) (hTS : T ⊆ F '' S)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) (t : ℝ) :
    weightedScalarLevelLength ((invFunOn F S) '' T) f q t =
      ∫⁻ s, inversePieceWeight F S T q (coareaVerticalLine t s) := by
  have hset : ((invFunOn F S) '' T) ∩ {z | f z = t} =
      ((invFunOn F S) ∘ coareaVerticalLine t) '' ((coareaVerticalLine t) ⁻¹' T) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hfy⟩
      have hyr : y.re = t := by
        calc
          y.re = (F (invFunOn F S y)).re := congrArg Complex.re (invFunOn_eq (hTS hy)).symm
          _ = f (invFunOn F S y) := he _
          _ = t := hfy
      have hyline : coareaVerticalLine t y.im = y := by
        apply Complex.ext <;> simp [hyr]
      exact ⟨y.im, by rwa [mem_preimage, hyline], by simp only [comp_apply, hyline]⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨coareaVerticalLine t s, hs, rfl⟩, ?_⟩
      change f (invFunOn F S (coareaVerticalLine t s)) = t
      rw [← he, invFunOn_eq (hTS hs), coareaVerticalLine_re]
  rw [weightedScalarLevelLength, hset,
    weighted_inverse_piece_vertical_curve hF hd hi hT hb hTS t hq]
  rw [← lintegral_indicator (hT.preimage (coareaVerticalLine_contDiff t).continuous.measurable)]
  apply lintegral_congr
  intro s
  by_cases hs : coareaVerticalLine t s ∈ T <;> simp [inversePieceWeight, hs]
lemma inverse_piece_weighted_coarea {F : ℂ → ℂ} {f : ℂ → ℝ} {S T : Set ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K (S.domRestrict F)) (he : ∀ z, (F z).re = f z)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hi : ∀ x ∈ S, (fderiv ℝ F x).IsInvertible)
    (hT : MeasurableSet T) (hb : IsBounded T) (hTS : T ⊆ F '' S)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    WeightedScalarCoareaIdentity ((invFunOn F S) '' T) f q := by
  let W := inversePieceWeight F S T q
  have hW : Measurable W := measurable_inversePieceWeight hF hT hTS hq
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => W (Complex.measurableEquivRealProd.symm p)
  have hH : Measurable H := hW.comp Complex.measurableEquivRealProd.symm.measurable
  have hline (t s : ℝ) : coareaVerticalLine t s = Complex.measurableEquivRealProd.symm (t,s) := by
    apply Complex.ext <;> simp
  have hfun : weightedScalarLevelLength ((invFunOn F S) '' T) f q = fun t => ∫⁻ s, H (t,s) := by
    funext t
    rw [inverse_piece_fiber_eq hF he hd hi hT hb hTS hq]
    simp only [H, W, hline]
  refine ⟨by rw [hfun]; exact hH.lintegral_prod_right'.aemeasurable, ?_⟩
  rw [hfun, ← lintegral_prod H hH.aemeasurable, ← Measure.volume_eq_prod]
  have hm := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).lintegral_comp hW
  exact hm.trans (inverse_piece_energy_eq hF he hd hi hT hTS q).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedCoareaUnion ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma measurableSet_restricted_scalar_level {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) {A : Set ℂ} (hA : MeasurableSet A)
    (hAD : A ⊆ D) (t : ℝ) : MeasurableSet (A ∩ {z | f z = t}) := by
  have he : A ∩ {z | f z = t} = A ∩ (D ∩ {z | f z = t}) := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1, hAD hz.1, hz.2⟩
    · exact fun hz => ⟨hz.1, hz.2.2⟩
  rw [he]
  exact hA.inter (measurableSet_scalar_level hD hf t)
lemma weightedScalarLevelLength_iUnion {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (A : ℕ → Set ℂ)
    (hA : ∀ n, MeasurableSet (A n)) (hdj : Pairwise (Disjoint on A))
    (hAD : ∀ n, A n ⊆ D) (q : ℂ → ℝ≥0∞) (t : ℝ) :
    weightedScalarLevelLength (⋃ n, A n) f q t = ∑' n, weightedScalarLevelLength (A n) f q t := by
  simp only [weightedScalarLevelLength, iUnion_inter]
  apply lintegral_iUnion (fun n => measurableSet_restricted_scalar_level hD hf (hA n) (hAD n) t)
  exact fun i j hij => (hdj hij).mono inter_subset_left inter_subset_left
lemma weighted_coarea_iUnion {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (A : ℕ → Set ℂ)
    (hA : ∀ n, MeasurableSet (A n)) (hdj : Pairwise (Disjoint on A))
    (hAD : ∀ n, A n ⊆ D) (q : ℂ → ℝ≥0∞)
    (hlocal : ∀ n, WeightedScalarCoareaIdentity (A n) f q) :
    WeightedScalarCoareaIdentity (⋃ n, A n) f q := by
  have heq : weightedScalarLevelLength (⋃ n, A n) f q =
      fun t => ∑' n, weightedScalarLevelLength (A n) f q t :=
    funext (weightedScalarLevelLength_iUnion hD hf A hA hdj hAD q)
  refine ⟨by rw [heq]; exact AEMeasurable.tsum (fun n => (hlocal n).1), ?_⟩
  rw [heq, lintegral_tsum (fun n => (hlocal n).1)]
  calc
    (∑' n, ∫⁻ t, weightedScalarLevelLength (A n) f q t) =
        ∑' n, ∫⁻ z in A n, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ :=
      tsum_congr (fun n => (hlocal n).2)
    _ = _ := (lintegral_iUnion hA hdj (fun z => q z * ENNReal.ofReal ‖fderiv ℝ f z‖)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RegularPieceCoarea ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma weighted_coarea_empty (f : ℂ → ℝ) (q : ℂ → ℝ≥0∞) :
    WeightedScalarCoareaIdentity ∅ f q := by
  constructor
  · have he : weightedScalarLevelLength ∅ f q = fun _ : ℝ => 0 := by
      funext t
      simp [weightedScalarLevelLength]
    rw [he]
    exact measurable_const.aemeasurable
  · simp [weightedScalarLevelLength]
lemma regular_piece_weighted_coarea {F : ℂ → ℂ} {f : ℂ → ℝ}
    {S : Set ℂ} {L K : ℝ≥0} (hS : MeasurableSet S) (hb : IsBounded S)
    (hL : LipschitzOnWith L F S) (hK : AntilipschitzWith K (S.domRestrict F))
    (he : ∀ z, (F z).re = f z) (hd : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hi : ∀ z ∈ S, (fderiv ℝ F z).IsInvertible)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity S f q := by
  have hinj : InjOn F S := by
    intro x hx y hy hxy
    have hh : (⟨x,hx⟩ : S) = ⟨y,hy⟩ := hK.injective hxy
    exact congrArg Subtype.val hh
  have hT : MeasurableSet (F '' S) := hS.image_of_continuousOn_injOn hL.continuousOn hinj
  have hTb : IsBounded (F '' S) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    apply Metric.isBounded_iff.mpr
    refine ⟨L*C, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left (hC hx hy) L.coe_nonneg)
  have h := inverse_piece_weighted_coarea hK he hd hi hT hTb (Subset.refl _) hq
  have hinverse : (invFunOn F S) '' (F '' S) = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact invFunOn_mem hy
    · intro hx
      exact ⟨F x, mem_image_of_mem F hx, hinj (invFunOn_mem (mem_image_of_mem F hx)) hx (invFunOn_eq (mem_image_of_mem F hx))⟩
  rwa [hinverse] at h
lemma regular_map_weighted_coarea {F : ℂ → ℂ} {f : ℂ → ℝ}
    (hf : Continuous f) {S : Set ℂ} (hS : MeasurableSet S) (hb : IsBounded S)
    (he : ∀ z, (F z).re = f z) (hd : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hi : ∀ z ∈ S, (fderiv ℝ F z).IsInvertible)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity S f q := by
  rcases S.eq_empty_or_nonempty with h0 | hn
  · rw [h0]
    exact weighted_coarea_empty f q
  obtain ⟨B,L,K,hB,hdj,hcover,hLK⟩ := regular_map_measurable_pieces hS hn
    (fun z hz => (hd z hz).hasFDerivAt) hi
  have hBS (n : ℕ) : B n ⊆ S := by rw [← hcover]; exact subset_iUnion B n
  have hlocal (n : ℕ) : WeightedScalarCoareaIdentity (B n) f q :=
    regular_piece_weighted_coarea (hB n) (hb.subset (hBS n)) (hLK n).1 (hLK n).2 he
      (fun z hz => hd z (hBS n hz)) (fun z hz => hi z (hBS n hz)) hq
  have hh := weighted_coarea_iUnion isOpen_univ hf.continuousOn B hB hdj
    (fun _ => subset_univ _) q hlocal
  rwa [hcover] at hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarRegularCoordinates ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma planar_linear_isInvertible_of_det_ne_zero (A : ℂ →L[ℝ] ℂ) (hA : A.det ≠ 0) :
    A.IsInvertible := by
  have hunit : IsUnit A := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
  obtain ⟨a, rfl⟩ := hunit
  exact ⟨ContinuousLinearEquiv.ofUnit a, rfl⟩
public def scalarLevelCoordinate (f : ℂ → ℝ) (H : ℂ →L[ℝ] ℝ) : ℂ → ℂ :=
  fun z => (f z : ℂ) + H z • Complex.I
public def scalarLevelDifferential (L H : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp L + (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp H
lemma scalarLevelCoordinate_re (f : ℂ → ℝ) (H : ℂ →L[ℝ] ℝ) (z : ℂ) :
    (scalarLevelCoordinate f H z).re = f z := by
  simp [scalarLevelCoordinate]
lemma hasFDerivAt_scalarLevelCoordinate {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hf : HasFDerivAt f L z) (H : ℂ →L[ℝ] ℝ) :
    HasFDerivAt (scalarLevelCoordinate f H) (scalarLevelDifferential L H) z := by
  exact (Complex.ofRealCLM.hasFDerivAt.comp z hf).add
    ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).hasFDerivAt.comp z H.hasFDerivAt)
lemma scalarLevelDifferential_det (L H : ℂ →L[ℝ] ℝ) :
    (scalarLevelDifferential L H).det = L 1 * H Complex.I - L Complex.I * H 1 := by
  rw [complex_real_det_columns]
  simp [scalarLevelDifferential, ContinuousLinearMap.toSpanSingleton_apply]
lemma scalarLevelCoordinate_im_isInvertible {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : fderiv ℝ f z 1 ≠ 0) :
    (fderiv ℝ (scalarLevelCoordinate f Complex.imCLM) z).IsInvertible := by
  rw [(hasFDerivAt_scalarLevelCoordinate hf.hasFDerivAt _).fderiv]
  apply planar_linear_isInvertible_of_det_ne_zero
  simpa only [scalarLevelDifferential_det, Complex.imCLM_apply, Complex.I_im,
    Complex.one_im, mul_one, mul_zero, sub_zero] using hz
lemma scalarLevelCoordinate_re_isInvertible {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : fderiv ℝ f z Complex.I ≠ 0) :
    (fderiv ℝ (scalarLevelCoordinate f Complex.reCLM) z).IsInvertible := by
  rw [(hasFDerivAt_scalarLevelCoordinate hf.hasFDerivAt _).fderiv]
  apply planar_linear_isInvertible_of_det_ne_zero
  simpa only [scalarLevelDifferential_det, Complex.reCLM_apply, Complex.I_re,
    Complex.one_re, mul_zero, mul_one, zero_sub, neg_ne_zero] using hz
lemma scalar_regular_im_weighted_coarea {f : ℂ → ℝ} (hf : Continuous f)
    {S : Set ℂ} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hn : ∀ z ∈ S, fderiv ℝ f z 1 ≠ 0)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity S f q :=
  regular_map_weighted_coarea hf hS hb (scalarLevelCoordinate_re f Complex.imCLM)
    (fun z hz => (hasFDerivAt_scalarLevelCoordinate (hd z hz).hasFDerivAt _).differentiableAt)
    (fun z hz => scalarLevelCoordinate_im_isInvertible (hd z hz) (hn z hz)) hq
lemma scalar_regular_re_weighted_coarea {f : ℂ → ℝ} (hf : Continuous f)
    {S : Set ℂ} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hn : ∀ z ∈ S, fderiv ℝ f z Complex.I ≠ 0)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity S f q :=
  regular_map_weighted_coarea hf hS hb (scalarLevelCoordinate_re f Complex.reCLM)
    (fun z hz => (hasFDerivAt_scalarLevelCoordinate (hd z hz).hasFDerivAt _).differentiableAt)
    (fun z hz => scalarLevelCoordinate_re_isInvertible (hd z hz) (hn z hz)) hq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedCoareaFiniteUnion ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma weighted_coarea_union {f : ℂ → ℝ} (hf : Continuous f)
    {A B : Set ℂ} (hB : MeasurableSet B) (hd : Disjoint A B) (q : ℂ → ℝ≥0∞)
    (hAco : WeightedScalarCoareaIdentity A f q)
    (hBco : WeightedScalarCoareaIdentity B f q) :
    WeightedScalarCoareaIdentity (A ∪ B) f q := by
  have hsplit : weightedScalarLevelLength (A ∪ B) f q =
      fun t => weightedScalarLevelLength A f q t + weightedScalarLevelLength B f q t := by
    funext t
    unfold weightedScalarLevelLength
    rw [union_inter_distrib_right]
    apply lintegral_union
    · exact hB.inter (measurableSet_eq_fun hf.measurable measurable_const)
    · exact hd.mono inter_subset_left inter_subset_left
  refine ⟨by rw [hsplit]; exact hAco.1.add hBco.1, ?_⟩
  rw [hsplit, lintegral_add_left' hAco.1, hAco.2, hBco.2, lintegral_union hB hd]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarRegularCoarea ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma scalar_regular_weighted_coarea {f : ℂ → ℝ} (hf : Continuous f)
    {S : Set ℂ} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hd : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hn : ∀ z ∈ S, fderiv ℝ f z ≠ 0)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity S f q := by
  let A := S ∩ {z | fderiv ℝ f z 1 ≠ 0}
  let B := S ∩ {z | fderiv ℝ f z 1 = 0}
  have hz : MeasurableSet {z | fderiv ℝ f z 1 = 0} :=
    measurableSet_eq_fun (measurable_fderiv_apply_const ℝ f 1) measurable_const
  have hA : MeasurableSet A := hS.inter hz.compl
  have hB : MeasurableSet B := hS.inter hz
  have hneI : ∀ z ∈ B, fderiv ℝ f z Complex.I ≠ 0 := by
    intro z hz hI
    apply hn z hz.1
    ext w
    rw [complexCovector_apply, hz.2, hI]
    simp
  have hAc := scalar_regular_im_weighted_coarea hf hA (hb.subset inter_subset_left)
    (fun z hz => hd z hz.1) (fun _ hz => hz.2) hq
  have hBc := scalar_regular_re_weighted_coarea hf hB (hb.subset inter_subset_left)
    (fun z hz => hd z hz.1) hneI hq
  have hdAB : Disjoint A B := by
    apply disjoint_left.mpr
    exact fun z ha hb => ha.2 hb.2
  have he : A ∪ B = S := by ext z; simp [A, B]; tauto
  have hh := weighted_coarea_union hf hB hdAB q hAc hBc
  rwa [he] at hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzScalarCoarea ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma weighted_coarea_of_zero_fibers {f : ℂ → ℝ} {A : Set ℂ} {q : ℂ → ℝ≥0∞}
    (hzero : ∀ᵐ t, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {t}) = 0)
    (henergy : (∫⁻ z in A, q z*ENNReal.ofReal ‖fderiv ℝ f z‖) = 0) :
    WeightedScalarCoareaIdentity A f q := by
  have he : weightedScalarLevelLength A f q =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hzero] with t ht
    change (∫⁻ z in A ∩ {z | f z = t}, q z ∂μH[1]) = 0
    rw [show A ∩ {z | f z = t} = A ∩ f ⁻¹' {t} from rfl,
      Measure.restrict_eq_zero.mpr ht]
    exact lintegral_zero_measure q
  exact ⟨aemeasurable_const.congr he.symm, by rw [lintegral_congr_ae he, lintegral_zero, henergy]⟩
lemma lipschitz_scalar_weighted_coarea {f : ℂ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {E : Set ℂ} (hE : MeasurableSet E) (hb : IsBounded E)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) : WeightedScalarCoareaIdentity E f q := by
  let D := {z | DifferentiableAt ℝ f z}
  let R := (E ∩ D) ∩ {z | fderiv ℝ f z ≠ 0}
  let C := (E ∩ D) ∩ {z | fderiv ℝ f z = 0}
  let N := E \ D
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ f
  have hz : MeasurableSet {z | fderiv ℝ f z = 0} :=
    measurableSet_eq_fun (measurable_fderiv ℝ f) measurable_const
  have hR : MeasurableSet R := (hE.inter hD).inter hz.compl
  have hC : MeasurableSet C := (hE.inter hD).inter hz
  have hN : MeasurableSet N := hE.diff hD
  have hRco := scalar_regular_weighted_coarea hf.continuous hR
    (hb.subset (inter_subset_left.trans inter_subset_left)) (fun z hz => hz.1.2)
    (fun _ hz => hz.2) hq
  have hCzero := ae_zero_differentiable_critical_fiber_length hC
    (bounded_plane_hausdorff_two_lt_top (hb.subset (inter_subset_left.trans inter_subset_left)))
    (fun z hz => hz.1.2) (fun _ hz => hz.2)
  have hCenergy : (∫⁻ z in C, q z*ENNReal.ofReal ‖fderiv ℝ f z‖) = 0 := by
    apply setLIntegral_eq_zero hC
    intro z hz
    change q z*ENNReal.ofReal ‖fderiv ℝ f z‖ = 0
    rw [hz.2, norm_zero, ENNReal.ofReal_zero, mul_zero]
  have hCco := weighted_coarea_of_zero_fibers hCzero hCenergy
  have hNzero : volume N = 0 := by
    apply measure_mono_null (show N ⊆ Dᶜ from fun _ hz => hz.2)
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf.ae_differentiableAt] with z hz
    exact fun hn => hn hz
  have hNenergy : (∫⁻ z in N, q z*ENNReal.ofReal ‖fderiv ℝ f z‖) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hNzero]
    exact lintegral_zero_measure _
  have hNco := weighted_coarea_of_zero_fibers (lipschitz_null_fibers hf hNzero) hNenergy
  have hRC : Disjoint R C := by
    apply disjoint_left.mpr
    exact fun _ hr hc => hr.2 hc.2
  have heRC : R ∪ C = E ∩ D := by ext z; simp [R,C]; tauto
  have hED := weighted_coarea_union hf.continuous hC hRC q hRco hCco
  rw [heRC] at hED
  have hdEN : Disjoint (E ∩ D) N := by
    apply disjoint_left.mpr
    exact fun _ hd hn => hn.2 hd.2
  have heE : (E ∩ D) ∪ N = E := inter_union_sdiff E D
  have hh := weighted_coarea_union hf.continuous hN hdEN q hED hNco
  rwa [heE] at hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCoareaCoordinates ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def complexPlaneLinearIsometry : EuclideanPlane ≃ₗᵢ[ℝ] ℂ :=
  { complexPlaneCoordinates.toLinearEquiv with
    norm_map' := complexPlaneCoordinates_norm }
lemma complexPlaneLinearIsometry_apply (x : EuclideanPlane) :
    complexPlaneLinearIsometry x = complexPlaneCoordinates x := rfl
lemma physical_complex_hausdorff_preserving (d : ℝ) :
    MeasurePreserving complexPlaneCoordinates (μH[d] : Measure EuclideanPlane)
      (μH[d] : Measure ℂ) :=
  complexPlaneLinearIsometry.toIsometryEquiv.measurePreserving_hausdorffMeasure d
lemma complex_precomposition_fderiv_norm (u : EuclideanPlane → ℝ) (z : ℂ) :
    ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖ =
      ‖fderiv ℝ u (complexPlaneCoordinates.symm z)‖ := by
  rw [complexPlaneCoordinates.symm.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ complexPlaneLinearIsometry.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCoareaTransport ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma complex_weighted_level_eq_physical (E : Set EuclideanPlane) (u : EuclideanPlane → ℝ)
    (q : EuclideanPlane → ℝ≥0∞) (t : ℝ) :
    weightedScalarLevelLength (complexPlaneCoordinates '' E)
      (u ∘ complexPlaneCoordinates.symm) (q ∘ complexPlaneCoordinates.symm) t =
      sobolevLevelIntegral E u q t := by
  have hp : complexPlaneCoordinates ⁻¹'
      ((complexPlaneCoordinates '' E) ∩ {z | (u ∘ complexPlaneCoordinates.symm) z = t}) =
        E ∩ {x | u x = t} := by
    ext x
    simp only [mem_preimage,mem_inter_iff,mem_image,mem_ofPred_eq,comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    constructor
    · rintro ⟨⟨y,hy,hxy⟩,hx⟩
      have he : y = x := complexPlaneCoordinates.injective hxy
      exact ⟨he ▸ hy,hx⟩
    · rintro ⟨hx,hu⟩
      exact ⟨⟨x,hx,rfl⟩,hu⟩
  have h := (physical_complex_hausdorff_preserving 1).setLIntegral_comp_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding (q ∘ complexPlaneCoordinates.symm)
    ((complexPlaneCoordinates '' E) ∩ {z | (u ∘ complexPlaneCoordinates.symm) z = t})
  rw [hp] at h
  simpa only [weightedScalarLevelLength,sobolevLevelIntegral,comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h.symm
lemma complex_weighted_energy_eq_physical (E : Set EuclideanPlane) (u : EuclideanPlane → ℝ)
    (q : EuclideanPlane → ℝ≥0∞) :
    (∫⁻ z in complexPlaneCoordinates '' E, (q ∘ complexPlaneCoordinates.symm) z *
      ENNReal.ofReal ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖) =
      ∫⁻ x in E, q x * ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  have h := complexPlaneCoordinates_measurePreserving.setLIntegral_comp_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding
    (fun z => (q ∘ complexPlaneCoordinates.symm) z * ENNReal.ofReal
      ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) z‖) (complexPlaneCoordinates '' E)
  rw [Set.preimage_image_eq _ complexPlaneCoordinates.injective] at h
  simpa only [comp_apply,complex_precomposition_fderiv_norm,
    ContinuousLinearEquiv.symm_apply_apply] using h.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalLipschitzCoarea ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public def PhysicalWeightedCoareaIdentity (E : Set EuclideanPlane) (u : EuclideanPlane → ℝ)
    (q : EuclideanPlane → ℝ≥0∞) : Prop :=
  AEMeasurable (sobolevLevelIntegral E u q) volume ∧
    (∫⁻ t, sobolevLevelIntegral E u q t) =
      ∫⁻ x in E, q x * ENNReal.ofReal ‖fderiv ℝ u x‖
lemma physical_lipschitz_weighted_coarea {u : EuclideanPlane → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u) {E : Set EuclideanPlane} (hE : MeasurableSet E)
    (hb : IsBounded E) {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q) :
    PhysicalWeightedCoareaIdentity E u q := by
  have hF : LipschitzWith L (u ∘ complexPlaneCoordinates.symm) := by
    have he : (complexPlaneLinearIsometry.symm : ℂ → EuclideanPlane) = complexPlaneCoordinates.symm := rfl
    simpa only [he,mul_one] using hu.comp complexPlaneLinearIsometry.symm.lipschitz
  have hEc : MeasurableSet (complexPlaneCoordinates '' E) :=
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding.measurableSet_image' hE
  have hEb : IsBounded (complexPlaneCoordinates '' E) :=
    complexPlaneLinearIsometry.lipschitz.isBounded_image hb
  obtain ⟨hm,he⟩ := lipschitz_scalar_weighted_coarea hF hEc hEb
    (hq.comp complexPlaneCoordinates.symm.continuous.measurable)
  have hlevels : weightedScalarLevelLength (complexPlaneCoordinates '' E)
      (u ∘ complexPlaneCoordinates.symm) (q ∘ complexPlaneCoordinates.symm) =
      sobolevLevelIntegral E u q :=
    funext (complex_weighted_level_eq_physical E u q)
  rw [hlevels] at hm he
  exact ⟨hm,he.trans (complex_weighted_energy_eq_physical E u q)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalFieldCoarea ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
public def PhysicalFieldCoareaIdentity (E : Set EuclideanPlane) (u : EuclideanPlane → ℝ)
    (V : EuclideanPlane → EuclideanPlane) (q : EuclideanPlane → ℝ≥0∞) : Prop :=
  AEMeasurable (sobolevLevelIntegral E u q) volume ∧
    (∫⁻ t, sobolevLevelIntegral E u q t) = ∫⁻ x in E, q x*ENNReal.ofReal ‖V x‖
lemma physical_field_coarea_piece {u g : EuclideanPlane → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {A : Set EuclideanPlane} (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) (heq : EqOn u g A)
    {V : EuclideanPlane → EuclideanPlane}
    (hV : ∀ᵐ x ∂volume.restrict A, ∀ i : Fin 2,
      fderiv ℝ g x (EuclideanSpace.single i 1) = V x i)
    {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q) :
    PhysicalFieldCoareaIdentity A u V q := by
  obtain ⟨hm,hi⟩ := physical_lipschitz_weighted_coarea hg hA hb hq
  have hlev : sobolevLevelIntegral A g q = sobolevLevelIntegral A u q := by
    funext t
    have hs : A ∩ {x | g x = t} = A ∩ {x | u x = t} := by
      ext x
      constructor
      · rintro ⟨hx,ht⟩
        exact ⟨hx,(heq hx).trans ht⟩
      · rintro ⟨hx,ht⟩
        exact ⟨hx,(heq hx).symm.trans ht⟩
    simp only [sobolevLevelIntegral,hs]
  rw [hlev] at hm hi
  refine ⟨hm,hi.trans ?_⟩
  apply lintegral_congr_ae
  filter_upwards [hV] with x hx
  have he : planeCovectorGradient (fderiv ℝ g x) = V x := by
    unfold planeCovectorGradient
    rw [hx 0,hx 1,planePair_coordinates]
  rw [← planeCovectorGradient_norm,he]
lemma physical_field_coarea_iUnion {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (V : EuclideanPlane → EuclideanPlane) (q : EuclideanPlane → ℝ≥0∞)
    (A : ℕ → Set EuclideanPlane) (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise (Disjoint on A))
    (hco : ∀ n, PhysicalFieldCoareaIdentity (A n) u V q) :
    PhysicalFieldCoareaIdentity (⋃ n, A n) u V q := by
  have hlev : sobolevLevelIntegral (⋃ n, A n) u q =
      fun t => ∑' n, sobolevLevelIntegral (A n) u q t := by
    funext t
    unfold sobolevLevelIntegral
    rw [iUnion_inter]
    apply lintegral_iUnion
    · exact fun n => (hA n).inter (measurableSet_eq_fun hu.measurable measurable_const)
    · exact fun i j hij => (hd hij).mono inter_subset_left inter_subset_left
  refine ⟨by rw [hlev]; exact AEMeasurable.tsum (fun n => (hco n).1),?_⟩
  rw [hlev,lintegral_tsum (fun n => (hco n).1)]
  calc
    _ = ∑' n, ∫⁻ x in A n, q x*ENNReal.ofReal ‖V x‖ := tsum_congr (fun n => (hco n).2)
    _ = _ := (lintegral_iUnion hA hd _).symm
lemma physical_field_coarea_union {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (V : EuclideanPlane → EuclideanPlane) (q : EuclideanPlane → ℝ≥0∞)
    {A B : Set EuclideanPlane} (hB : MeasurableSet B) (hd : Disjoint A B)
    (hAco : PhysicalFieldCoareaIdentity A u V q) (hBco : PhysicalFieldCoareaIdentity B u V q) :
    PhysicalFieldCoareaIdentity (A ∪ B) u V q := by
  have hs : sobolevLevelIntegral (A ∪ B) u q =
      fun t => sobolevLevelIntegral A u q t + sobolevLevelIntegral B u q t := by
    funext t
    unfold sobolevLevelIntegral
    rw [union_inter_distrib_right]
    exact lintegral_union (hB.inter (measurableSet_eq_fun hu.measurable measurable_const))
      (hd.mono inter_subset_left inter_subset_left)
  refine ⟨by rw [hs]; exact hAco.1.add hBco.1,?_⟩
  rw [hs,lintegral_add_left' hAco.1,hAco.2,hBco.2,lintegral_union hB hd]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DominatedLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma line_payment_of_dominated_derivatives
    {f : ℕ → ℝ → ℝ} {u g P : ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hP : LocallyIntegrable P volume)
    (hdom : ∀ᵐ x ∂volume, ∀ n, |deriv (f n) x| ≤ P x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n => deriv (f n) x) atTop (𝓝 (g x))) :
    ∀ x z : ℝ, IntervalIntegrable g volume x z ∧
      |u x-u z| ≤ ∫ t in uIoc x z, |g t| := by
  have hgm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hf n).continuous_deriv_one.aestronglyMeasurable) hlim
  have hgb : ∀ᵐ t ∂volume, ‖g t‖ ≤ P t := by
    filter_upwards [hdom, hlim] with t ht hl
    exact le_of_tendsto hl.norm (Eventually.of_forall fun n => by simpa only [Real.norm_eq_abs] using ht n)
  intro x z
  have hPi : IntegrableOn P (uIoc x z) volume :=
    (hP.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hgi : IntegrableOn g (uIoc x z) volume :=
    hPi.mono' hgm.restrict (ae_restrict_of_ae hgb)
  refine ⟨intervalIntegrable_iff.mpr hgi, ?_⟩
  have hi : Tendsto (fun n => ∫ t in uIoc x z, |deriv (f n) t|) atTop
      (𝓝 (∫ t in uIoc x z, |g t|)) := by
    apply tendsto_integral_of_dominated_convergence P
      (fun n => (hf n).continuous_deriv_one.abs.aestronglyMeasurable.restrict) hPi
    · intro n
      filter_upwards [ae_restrict_of_ae hdom] with t ht
      simpa only [Real.norm_eq_abs, abs_abs] using ht n
    · filter_upwards [ae_restrict_of_ae hlim] with t ht
      exact ht.abs
  have hpay (n : ℕ) : |f n x-f n z| ≤ ∫ t in uIoc x z, |deriv (f n) t| :=
    smooth_line_increment_payment_ae (hf n)
      ((hf n).continuous_deriv_one.abs.intervalIntegrable x z)
      (Eventually.of_forall fun _ => le_rfl)
  exact le_of_tendsto_of_tendsto ((hu x).sub (hu z)).abs hi (Eventually.of_forall hpay)
lemma line_integral_eq_sub_of_dominated_derivatives
    {f : ℕ → ℝ → ℝ} {u g P : ℝ → ℝ}
    (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hP : LocallyIntegrable P volume)
    (hdom : ∀ᵐ x ∂volume, ∀ n, |deriv (f n) x| ≤ P x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n => deriv (f n) x) atTop (𝓝 (g x))) :
    ∀ x z : ℝ, (∫ t in x..z, g t) = u z-u x := by
  intro x z
  wlog horder : x ≤ z generalizing x z
  · have he := this z x (le_of_not_ge horder)
    rw [intervalIntegral.integral_symm z x, he]
    ring
  have hPi : IntegrableOn P (Ioc x z) volume :=
    (hP.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi : Tendsto (fun n => ∫ t in Ioc x z, deriv (f n) t) atTop
      (𝓝 (∫ t in Ioc x z, g t)) := by
    apply tendsto_integral_of_dominated_convergence P
      (fun n => (hf n).continuous_deriv_one.aestronglyMeasurable.restrict) hPi
    · intro n
      filter_upwards [ae_restrict_of_ae hdom] with t ht
      simpa only [Real.norm_eq_abs] using ht n
    · exact ae_restrict_of_ae hlim
  have heq (n : ℕ) : (∫ t in Ioc x z, deriv (f n) t) = f n z-f n x := by
    rw [← intervalIntegral.integral_of_le horder]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun _ _ => (hf n).differentiable_one _) ((hf n).continuous_deriv_one.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le horder]
  exact tendsto_nhds_unique hi (by simpa only [heq] using (hu z).sub (hu x))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExactSobolevLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma exact_sobolev_line_payment {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ x z : ℝ,
      IntervalIntegrable (fun t => W.weakGrad (physicalCoordinateLine i y t) i) volume x z ∧
      |u (physicalCoordinateLine i y x)-u (physicalCoordinateLine i y z)| ≤
        ∫ t in uIoc x z, |W.weakGrad (physicalCoordinateLine i y t) i| := by
  have hg : MemLp (fun x => W.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  obtain ⟨ρ, P, hρ, hP, hP0, hPL, hdom⟩ := exists_L2_dominated_ae_subsequence
    (fun n => planarMollification_partial_memLp W hs n i) hg
    (planarMollification_tendsto_gradient_L2 W i)
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using W.memLp
  have hfn (n : ℕ) : ContDiff ℝ 1 (planarMollification u (ρ n)) :=
    (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) (ρ n)).of_le (by simp)
  filter_upwards [memLp_physicalCoordinateLine_ae hP hPL i,
    ae_ae_physicalCoordinateLine hdom i] with y hy hd
  apply line_payment_of_dominated_derivatives
    (fun n => (hfn n).comp ((physicalCoordinateLine_contDiff i y).of_le (by simp)))
    (fun t => (planarMollification_tendsto_of_continuous hu _).comp hρ)
    (hy.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  · filter_upwards [hd] with t ht
    intro n
    simpa only [Function.comp_def, physicalCoordinateLine_deriv (hfn n)] using ht.1 n
  · filter_upwards [hd] with t ht
    simpa only [Function.comp_def, physicalCoordinateLine_deriv (hfn _)] using ht.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.IntegralPaymentAbsoluteContinuity ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma absolutelyContinuous_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hlen
  apply lt_of_le_of_lt _ (hbound E hE hlen)
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2
lemma integral_payment_implies_absoluteContinuity {u G : ℝ → ℝ}
    (hG : ∀ a b, IntervalIntegrable G volume a b)
    (hpay : ∀ x y, |u x-u y| ≤ ∫ t in uIoc x y, |G t|) (a b : ℝ) :
    AbsolutelyContinuousOnInterval u a b := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, |G t|
  have hF : AbsolutelyContinuousOnInterval F a b :=
    (hG a b).abs.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  apply absolutelyContinuous_of_dist_le hF
  intro x _ y _
  have he : dist (F x) (F y) = ∫ t in uIoc x y, |G t| := by
    rw [Real.dist_eq, abs_sub_comm]
    change |(∫ t in a..y, |G t|)-(∫ t in a..x, |G t|)| = _
    rw [intervalIntegral.integral_interval_sub_left (hG a y).abs (hG a x).abs,
      intervalIntegral.abs_integral_eq_abs_integral_uIoc,
      abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  rw [he, Real.dist_eq]
  exact hpay x y
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCoordinateFTC ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma sobolev_coordinate_fundamentalTheorem {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ x z : ℝ,
      (∫ t in x..z, W.weakGrad (physicalCoordinateLine i y t) i) =
        u (physicalCoordinateLine i y z)-u (physicalCoordinateLine i y x) := by
  have hg : MemLp (fun x => W.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  obtain ⟨ρ, P, hρ, hP, _, hPL, hdom⟩ := exists_L2_dominated_ae_subsequence
    (fun n => planarMollification_partial_memLp W hs n i) hg
    (planarMollification_tendsto_gradient_L2 W i)
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using W.memLp
  have hfn (n : ℕ) : ContDiff ℝ 1 (planarMollification u (ρ n)) :=
    (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) (ρ n)).of_le (by simp)
  filter_upwards [memLp_physicalCoordinateLine_ae hP hPL i,
    ae_ae_physicalCoordinateLine hdom i] with y hy hd
  apply line_integral_eq_sub_of_dominated_derivatives
    (fun n => (hfn n).comp ((physicalCoordinateLine_contDiff i y).of_le (by simp)))
    (fun t => (planarMollification_tendsto_of_continuous hu _).comp hρ)
    (hy.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  · filter_upwards [hd] with t ht
    intro n
    simpa only [Function.comp_def, physicalCoordinateLine_deriv (hfn n)] using ht.1 n
  · filter_upwards [hd] with t ht
    simpa only [Function.comp_def, physicalCoordinateLine_deriv (hfn _)] using ht.2
lemma sobolev_coordinate_absolutelyContinuous {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun t => u (physicalCoordinateLine i y t)) a b := by
  filter_upwards [exact_sobolev_line_payment hu hs W i] with y hy
  exact integral_payment_implies_absoluteContinuity
    (fun a b => (hy a b).1) (fun a b => (hy a b).2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevClassicalPartials ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma locallyIntegrable_of_intervalIntegrable {G : ℝ → ℝ}
    (hG : ∀ a b, IntervalIntegrable G volume a b) : LocallyIntegrable G volume := by
  intro x
  refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (hG (x-1) (x+1)).1.mono_set Ioo_subset_Ioc_self
lemma ae_hasDerivAt_of_integral_increments {u G : ℝ → ℝ}
    (hG : ∀ a b, IntervalIntegrable G volume a b)
    (hinc : ∀ a b, (∫ t in a..b, G t) = u b-u a) :
    ∀ᵐ t ∂volume, HasDerivAt u (G t) t := by
  have hu : u = fun t => u 0 + ∫ s in (0 : ℝ)..t, G s := by
    funext t
    rw [hinc]
    ring
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (locallyIntegrable_of_intervalIntegrable hG)] with t ht
  rw [hu]
  exact (ht 0).const_add _
lemma sobolev_coordinate_ae_hasDerivAt {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ᵐ t ∂volume,
      HasDerivAt (fun s => u (physicalCoordinateLine i y s))
        (W.weakGrad (physicalCoordinateLine i y t) i) t := by
  filter_upwards [exact_sobolev_line_payment hu hs W i,
    sobolev_coordinate_fundamentalTheorem hu hs W i] with y hy hftc
  exact ae_hasDerivAt_of_integral_increments (fun a b => (hy a b).1) hftc
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevClassicalPartials ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma compact_core_sobolev_coordinate_derivative
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u Ω) (i : Fin 2) :
    ∃ V : Set EuclideanPlane, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      ∀ᵐ y ∂volume, ∀ᵐ t ∂volume, physicalCoordinateLine i y t ∈ V →
        HasDerivAt (fun s => u (physicalCoordinateLine i y s))
          (W.weakGrad (physicalCoordinateLine i y t) i) t := by
  obtain ⟨η, V, hη, hsη, _, hηΩ, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro p hp
    apply hηΩ
    apply subset_tsupport η
    change η p ≠ 0
    rw [hone p hp]
    exact one_ne_zero
  let w : EuclideanPlane → ℝ := fun p => η p*u p
  obtain ⟨Ww⟩ := exists_global_compact_cutoff_witness hΩ W.memW1p hη hsη hηΩ
  have heq : EqOn w u V := fun p hp => by dsimp only [w]; rw [hone p hp, one_mul]
  have hg : ∀ᵐ p ∂volume, p ∈ V → Ww.weakGrad p i = W.weakGrad p i :=
    (ae_restrict_iff' hV.measurableSet).mp (weakGrad_eq_on_cutoff_plateau hV hVΩ W Ww hone i)
  refine ⟨V, hV, hKV, hVΩ, ?_⟩
  filter_upwards [sobolev_coordinate_ae_hasDerivAt (hη.continuous.mul hu) hsη.mul_right Ww i,
    ae_ae_physicalCoordinateLine hg i] with y hy hgy
  filter_upwards [hy, hgy] with t ht hgt
  intro htV
  rw [hgt htV] at ht
  apply ht.congr_of_eventuallyEq
  have hn : ∀ᶠ s in 𝓝 t, physicalCoordinateLine i y s ∈ V :=
    (physicalCoordinateLine_contDiff i y).continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds htV)
  filter_upwards [hn] with s hs
  exact (heq hs).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocallySobolevPartials ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def scalarBallWeakWitness {u : EuclideanPlane → ℝ} (hu : Continuous u)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) (R : ℝ) :
    DeGiorgi.MemW1pWitness 2 u (ball 0 R) where
  memLp := continuous_memLp_ball hu R
  weakGrad := V
  weakGrad_component_memLp := hLp R
  isWeakGrad := fun i => weakPartial_restrict_from_univ (hw i) _
lemma locally_sobolev_coordinate_ae_hasDerivAt {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ᵐ t ∂volume,
      HasDerivAt (fun s => u (physicalCoordinateLine i y s))
        (V (physicalCoordinateLine i y t) i) t := by
  have hsub (n : ℕ) : closedBall (0 : EuclideanPlane) n ⊆ ball 0 (n+1) := by
    intro p hp
    exact (mem_closedBall.mp hp).trans_lt (by linarith)
  choose O hO hKO hOsub hder using fun n : ℕ =>
    compact_core_sobolev_coordinate_derivative isOpen_ball (isCompact_closedBall (0 : EuclideanPlane) n)
      (hsub n) hu (scalarBallWeakWitness hu hw hLp (n+1)) i
  have hall : ∀ᵐ y ∂volume, ∀ n : ℕ, ∀ᵐ t ∂volume,
      physicalCoordinateLine i y t ∈ O n →
        HasDerivAt (fun s => u (physicalCoordinateLine i y s))
          (V (physicalCoordinateLine i y t) i) t := by
    apply ae_all_iff.mpr
    intro n
    exact hder n
  filter_upwards [hall] with y hy
  filter_upwards [ae_all_iff.mpr hy] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt ‖physicalCoordinateLine i y t‖
  apply ht n (hKO n ?_)
  simpa only [mem_closedBall, dist_zero_right] using hn.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocallySobolevACL ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma compact_core_sobolev_coordinate_ACL
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u Ω) (i : Fin 2) :
    ∃ V : Set EuclideanPlane, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      ∀ᵐ y ∂volume, ∀ a b : ℝ, MapsTo (physicalCoordinateLine i y) (uIcc a b) V →
        AbsolutelyContinuousOnInterval (fun s => u (physicalCoordinateLine i y s)) a b := by
  obtain ⟨η, V, hη, hsη, _, hηΩ, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro p hp
    apply hηΩ
    apply subset_tsupport η
    change η p ≠ 0
    rw [hone p hp]
    exact one_ne_zero
  let w : EuclideanPlane → ℝ := fun p => η p*u p
  obtain ⟨Ww⟩ := exists_global_compact_cutoff_witness hΩ W.memW1p hη hsη hηΩ
  have heq : EqOn w u V := fun p hp => by dsimp only [w]; rw [hone p hp, one_mul]
  refine ⟨V, hV, hKV, hVΩ, ?_⟩
  filter_upwards [sobolev_coordinate_absolutelyContinuous (hη.continuous.mul hu) hsη.mul_right Ww i]
    with y hy
  intro a b hab
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp (hy a b) ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hsum : ∑ j ∈ Finset.range E.1,
      dist (u (physicalCoordinateLine i y (E.2 j).1)) (u (physicalCoordinateLine i y (E.2 j).2)) =
      ∑ j ∈ Finset.range E.1,
      dist ((η * u) (physicalCoordinateLine i y (E.2 j).1)) ((η * u) (physicalCoordinateLine i y (E.2 j).2)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [← heq (hab (hE.1 j hj).1), ← heq (hab (hE.1 j hj).2)]; rfl
  rw [hsum]
  exact hbound E hE hlen
lemma locally_sobolev_coordinate_absolutelyContinuous {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun s => u (physicalCoordinateLine i y s)) a b := by
  have hsub (n : ℕ) : closedBall (0 : EuclideanPlane) n ⊆ ball 0 (n+1) := by
    intro p hp
    exact (mem_closedBall.mp hp).trans_lt (by linarith)
  choose O hO hKO hOsub hac using fun n : ℕ =>
    compact_core_sobolev_coordinate_ACL isOpen_ball (isCompact_closedBall (0 : EuclideanPlane) n)
      (hsub n) hu (scalarBallWeakWitness hu hw hLp (n+1)) i
  have hall : ∀ᵐ y ∂volume, ∀ n : ℕ, ∀ a b : ℝ,
      MapsTo (physicalCoordinateLine i y) (uIcc a b) (O n) →
        AbsolutelyContinuousOnInterval (fun s => u (physicalCoordinateLine i y s)) a b :=
    ae_all_iff.mpr hac
  filter_upwards [hall] with y hy
  intro a b
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image
    ((physicalCoordinateLine_contDiff i y).continuous.norm.continuousOn)
  obtain ⟨n, hn⟩ := exists_nat_gt B
  apply hy n a b
  intro t ht
  apply hKO n
  rw [mem_closedBall, dist_zero_right]
  exact (hB (mem_image_of_mem _ ht)).trans hn.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocallySobolevCoordinateFTC ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_coordinate_fundamentalTheorem {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ a b : ℝ,
      IntervalIntegrable (fun t => V (physicalCoordinateLine i y t) i) volume a b ∧
      (∫ t in a..b, V (physicalCoordinateLine i y t) i) =
        u (physicalCoordinateLine i y b)-u (physicalCoordinateLine i y a) := by
  filter_upwards [locally_sobolev_coordinate_absolutelyContinuous hu hw hLp i,
    locally_sobolev_coordinate_ae_hasDerivAt hu hw hLp i] with y hac hd
  have heq : (fun t => deriv (fun s => u (physicalCoordinateLine i y s)) t) =ᵐ[volume]
      fun t => V (physicalCoordinateLine i y t) i := hd.mono fun t ht => ht.deriv
  intro a b
  refine ⟨(hac a b).intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae heq), ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae heq)]
  exact (hac a b).integral_deriv_eq_sub
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalGradientIntegrability ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_partial_integrableOn_compact {V : EuclideanPlane → EuclideanPlane}
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {K : Set EuclideanPlane} (hK : IsCompact K) (i : Fin 2) :
    IntegrableOn (fun p => V p i) K volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn (fun p => V p i) (ball 0 R) volume :=
    (hLp R i).integrable (by norm_num)
  exact hi.mono_set hR
lemma local_partial_coordinate_integrableOn {V : EuclideanPlane → EuclideanPlane}
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (i : Fin 2) :
    IntegrableOn (fun p => V (euclideanPlaneCoordinates.symm p) i) K volume := by
  have hKC := hK.image euclideanPlaneCoordinates.symm.continuous
  have hI := local_partial_integrableOn_compact hLp hKC i
  have hP := euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage
    hKC.measurableSet
  have hpre : euclideanPlaneCoordinates.symm ⁻¹' (euclideanPlaneCoordinates.symm '' K) = K :=
    Set.preimage_image_eq K euclideanPlaneCoordinates.symm.injective
  rw [hpre] at hP
  exact hP.integrable_comp_of_integrable hI
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalPartialMeasurability ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma local_partial_aestronglyMeasurable {V : EuclideanPlane → EuclideanPlane}
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) (i : Fin 2) :
    AEStronglyMeasurable (fun p => V p i) volume := by
  have h : AEStronglyMeasurable (fun p => V p i)
      (volume.restrict (⋃ n : ℕ, ball (0 : EuclideanPlane) n)) :=
    AEStronglyMeasurable.iUnion (fun n : ℕ => (hLp n i).aestronglyMeasurable)
  simpa only [Metric.iUnion_ball_nat, Measure.restrict_univ] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalLineDifferentiation ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma hasDerivAt_physicalCoordinate_comp {g : EuclideanPlane → ℝ}
    {i : Fin 2} {y t : ℝ} (hg : DifferentiableAt ℝ g (physicalCoordinateLine i y t)) :
    HasDerivAt (fun s => g (physicalCoordinateLine i y s))
      (fderiv ℝ g (physicalCoordinateLine i y t) (EuclideanSpace.single i 1)) t := by
  have h0 := euclideanPlaneCoordinates.symm.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have h1 := euclideanPlaneCoordinates.symm.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  fin_cases i
  · simpa [physicalCoordinateLine, Function.comp_def,
      show euclideanPlaneCoordinates.symm (1,0) = EuclideanSpace.single (0:Fin 2) 1 from
        euclideanPlaneCoordinates_symm_axis 0] using hg.hasFDerivAt.comp_hasDerivAt t h0
  · simpa [physicalCoordinateLine, Function.comp_def,
      show euclideanPlaneCoordinates.symm (0,1) = EuclideanSpace.single (1:Fin 2) 1 from
        euclideanPlaneCoordinates_symm_axis 1] using hg.hasFDerivAt.comp_hasDerivAt t h1
lemma ae_of_ae_ae_physicalCoordinateLine {P : EuclideanPlane → Prop}
    (hP : MeasurableSet {p | P p}) (i : Fin 2)
    (h : ∀ᵐ y ∂volume, ∀ᵐ t ∂volume, P (physicalCoordinateLine i y t)) :
    ∀ᵐ p ∂volume, P p := by
  have hm := physicalCoordinatePlane_measurePreserving i
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable hP]
  exact (Measure.ae_prod_iff_ae_ae (hP.preimage hm.measurable)).mpr h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LipschitzPieceGradient ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma lipschitz_piece_partial_eq {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {S : Set EuclideanPlane} (hS : MeasurableSet S)
    {g : EuclideanPlane → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (heq : EqOn u g S) (i : Fin 2) :
    (fun p => fderiv ℝ g p (EuclideanSpace.single i 1)) =ᵐ[volume.restrict S]
      fun p => V p i := by
  have hVm := local_partial_aestronglyMeasurable hLp i
  let G : EuclideanPlane → ℝ := hVm.mk (fun p => V p i)
  have hG : Measurable G := hVm.stronglyMeasurable_mk.measurable
  have hVG : (fun p => V p i) =ᵐ[volume] G := hVm.ae_eq_mk
  have hP : MeasurableSet {p | p ∈ Sᶜ ∨ fderiv ℝ g p (EuclideanSpace.single i 1) = G p} :=
    hS.compl.union (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ g (EuclideanSpace.single i 1)) hG)
  have hglobal : ∀ᵐ p ∂volume,
      p ∈ Sᶜ ∨ fderiv ℝ g p (EuclideanSpace.single i 1) = G p := by
    apply ae_of_ae_ae_physicalCoordinateLine hP i
    filter_upwards [locally_sobolev_coordinate_ae_hasDerivAt hu hw hLp i,
      ae_ae_physicalCoordinateLine (hg.ae_differentiableAt (μ := volume)) i,
      ae_ae_physicalCoordinateLine hVG i] with y hy hgy hVy
    have hline : EqOn (fun t => u (physicalCoordinateLine i y t))
        (fun t => g (physicalCoordinateLine i y t))
        {t | physicalCoordinateLine i y t ∈ S} := fun t ht => heq ht
    filter_upwards [hy, hgy, hVy, ae_derivative_eq_of_eqOn hline] with t ht hgt hVt hloc
    by_cases hmem : physicalCoordinateLine i y t ∈ S
    · right
      exact (hloc hmem _ _ ht (hasDerivAt_physicalCoordinate_comp hgt)).symm.trans hVt
    · exact Or.inl hmem
  change ∀ᵐ p ∂volume.restrict S, fderiv ℝ g p (EuclideanSpace.single i 1) = V p i
  rw [ae_restrict_iff' hS]
  filter_upwards [hglobal, hVG] with p hp hVp hpS
  exact (hp.resolve_left (not_not_intro hpS)).trans hVp.symm
lemma lipschitz_piece_gradient_eq {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {S : Set EuclideanPlane} (hS : MeasurableSet S)
    {g : EuclideanPlane → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (heq : EqOn u g S) :
    ∀ᵐ p ∂volume.restrict S, ∀ i : Fin 2,
      fderiv ℝ g p (EuclideanSpace.single i 1) = V p i :=
  ae_all_iff.mpr (fun i => lipschitz_piece_partial_eq hu hw hLp hS hg heq i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.AverageOscillation ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
private lemma average_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (⨍ x, (f + g) x ∂μ) = (⨍ x, f x ∂μ) + (⨍ x, g x ∂μ) := by
  simp only [average_eq, smul_eq_mul, Pi.add_apply]
  rw [integral_add hf hg, mul_add]
private lemma average_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (⨍ x, (f - g) x ∂μ) = (⨍ x, f x ∂μ) - (⨍ x, g x ∂μ) := by
  simp only [average_eq, smul_eq_mul, Pi.sub_apply]
  rw [integral_sub hf hg, mul_sub]
private lemma average_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℝ) (f : X → ℝ) :
    (⨍ x, c * f x ∂μ) = c * (⨍ x, f x ∂μ) := by
  simp only [average_eq, smul_eq_mul]
  rw [integral_const_mul, mul_left_comm]
private lemma average_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (⨍ x, f x ∂μ) := by
  simp only [average_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hf)
lemma average_mono_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hfg : f ≤ᵐ[μ] g) :
    (⨍ x, f x ∂μ) ≤ ⨍ x, g x ∂μ := by
  rw [average_eq, average_eq]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg hfg) (by positivity)
lemma abs_average_le_average_abs {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : |⨍ x, f x ∂μ| ≤ ⨍ x, |f x| ∂μ := by
  simpa only [average, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (f := f) (μ := (μ univ)⁻¹ • μ))
lemma abs_sub_average_le_average_abs_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {f : X → ℝ}
    (hf : Integrable f μ) (a : ℝ) :
    |a-(⨍ x, f x ∂μ)| ≤ ⨍ x, |a-f x| ∂μ := by
  have he : (⨍ x, a-f x ∂μ) = a-(⨍ x, f x ∂μ) := by
    have hh := average_sub (integrable_const a : Integrable (fun _ : X => a) μ) hf
    simpa only [Pi.sub_apply, average_const] using hh
  rw [← he]
  exact abs_average_le_average_abs μ _
lemma abs_sub_average_le_of_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {f : X → ℝ}
    (hf : Integrable f μ) (a C : ℝ) (h : ∀ᵐ x ∂μ, |a-f x| ≤ C) :
    |a-(⨍ x, f x ∂μ)| ≤ C := by
  apply (abs_sub_average_le_average_abs_sub hf a).trans
  simpa only [Pi.sub_apply, average_const] using
    average_mono_real ((integrable_const a).sub hf).abs (integrable_const C) h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TensorAverageBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma abs_sub_iterated_average_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NeZero μ] [NeZero ν] {f : X → Y → ℝ} {V : X → ℝ} {z H : ℝ}
    (hf : ∀ᵐ x ∂μ, Integrable (f x) ν)
    (hmean : Integrable (fun x => ⨍ y, f x y ∂ν) μ)
    (hV : Integrable V μ)
    (hb : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, |z-f x y| ≤ H+V x) :
    |z-(⨍ x, ⨍ y, f x y ∂ν ∂μ)| ≤ H+(⨍ x, V x ∂μ) := by
  have hpoint : ∀ᵐ x ∂μ, |z-(⨍ y, f x y ∂ν)| ≤ H+V x := by
    filter_upwards [hf, hb] with x hx hbx
    exact abs_sub_average_le_of_ae hx z (H+V x) hbx
  apply (abs_sub_average_le_average_abs_sub hmean z).trans
  have hh := average_mono_real ((integrable_const z).sub hmean).abs
    ((integrable_const H).add hV) hpoint
  have he : (⨍ x, H+V x ∂μ) = H+(⨍ x, V x ∂μ) := by
    simpa only [Pi.add_apply, average_const] using
      (average_add (integrable_const H : Integrable (fun _ : X => H) μ) hV)
  have hh' : (⨍ x, |z-(⨍ y, f x y ∂ν)| ∂μ) ≤ (⨍ x, H+V x ∂μ) := by
    simpa only [Pi.sub_apply, Pi.add_apply] using hh
  exact hh'.trans_eq he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ProductAverage ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma product_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (⨍ p, f p ∂μ.prod ν) = ⨍ x, ⨍ y, f (x,y) ∂ν ∂μ := by
  have hm : (μ.prod ν).real univ = μ.real univ * ν.real univ := by
    simpa only [univ_prod_univ] using (measureReal_prod_prod (μ := μ) (ν := ν) univ univ)
  simp only [average_eq, smul_eq_mul, hm, integral_const_mul, integral_prod _ hf, mul_inv_rev]
  ring
lemma iterated_average_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (⨍ x, ⨍ y, f (x,y) ∂ν ∂μ) = ⨍ y, ⨍ x, f (x,y) ∂μ ∂ν := by
  simp only [average_eq, smul_eq_mul, integral_const_mul]
  rw [integral_integral_swap (f := fun x y => f (x,y)) hf]
  ring
lemma average_integral_first {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (⨍ y, ∫ x, f (x,y) ∂μ ∂ν) = μ.real univ * (⨍ p, f p ∂μ.prod ν) := by
  simp_rw [← measure_smul_average μ (fun x => f (x,_)), smul_eq_mul]
  rw [average_const_mul, ← iterated_average_swap hf, ← product_average hf]
lemma average_integral_second {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (⨍ x, ∫ y, f (x,y) ∂ν ∂μ) = ν.real univ * (⨍ p, f p ∂μ.prod ν) := by
  simp_rw [← measure_smul_average ν (fun y => f (_,y)), smul_eq_mul]
  rw [average_const_mul, ← product_average hf]
lemma iterated_average_row_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NeZero μ] [NeZero ν] {f : X × Y → ℝ} {H : Y → ℝ} {C : ℝ}
    (hf : Integrable f (μ.prod ν)) (hH : Integrable H ν)
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x,y) ≤ H y+C) :
    (⨍ y, ⨍ x, f (x,y) ∂μ ∂ν) ≤ (⨍ y, H y ∂ν)+C := by
  have hi : Integrable (fun y => ⨍ x, f (x,y) ∂μ) ν := by
    simp only [average_eq, smul_eq_mul]
    exact hf.integral_prod_right.const_mul _
  have hh : (fun y => ⨍ x, f (x,y) ∂μ) ≤ᵐ[ν] fun y => H y+C := by
    filter_upwards [hf.prod_left_ae, h] with y hy hle
    simpa only [average_const] using average_mono_real hy (integrable_const (H y+C)) hle
  have he : (⨍ y, H y+C ∂ν) = (⨍ y, H y ∂ν)+C := by
    simpa only [Pi.add_apply, average_const] using average_add hH (integrable_const C)
  exact (average_mono_real hi (hH.add (integrable_const C)) hh).trans_eq he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.IntervalPoincare ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma interval_increment_le_integral {u G : ℝ → ℝ} {a b x y : ℝ}
    (hG : IntegrableOn G (Icc a b) volume) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hftc : (∫ t in x..y, G t) = u y-u x) :
    |u x-u y| ≤ ∫ t in Icc a b, |G t| := by
  calc
    |u x-u y| = |∫ t in x..y, G t| := by rw [hftc, abs_sub_comm]
    _ ≤ ∫ t in uIoc x y, |G t| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := G) (a := x) (b := y))
    _ ≤ ∫ t in Icc a b, |G t| :=
      setIntegral_mono_set hG.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ ht => uIcc_subset_Icc hx hy (uIoc_subset_uIcc ht))
lemma volume_restrict_Icc_ne_zero {a b : ℝ} (hab : a < b) :
    (volume : Measure ℝ).restrict (Icc a b) ≠ 0 := by
  intro h
  have hh := congrArg (fun μ : Measure ℝ => μ univ) h
  have hv : volume (Icc a b) = 0 := by simpa using hh
  rw [Real.volume_Icc] at hv
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hv
lemma interval_abs_sub_average_le_integral {u G : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hG : IntegrableOn G (Icc a b) volume)
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (∫ t in x..y, G t) = u y-u x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x-(⨍ t in Icc a b, u t)| ≤ ∫ t in Icc a b, |G t| := by
  have hμ := volume_restrict_Icc_ne_zero hab
  let : NeZero ((volume : Measure ℝ).restrict (Icc a b)) := ⟨hμ⟩
  have hui : IntegrableOn u (Icc a b) volume := hu.integrableOn_compact isCompact_Icc
  apply abs_sub_average_le_of_ae hui (u x)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact interval_increment_le_integral hG hx hy (hftc x hx y hy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RectanglePoincare ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma rectangle_point_mean_bound {f Gx Gy : ℝ × ℝ → ℝ} {a b c d x y : ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGy : Integrable Gy ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hrow : IntegrableOn (fun s => Gx (s,y)) (Icc a b) volume)
    (hfx : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∫ r in s..t, Gx (r,y)) = f (t,y)-f (s,y))
    (hfy : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ t ∈ Icc c d, ∀ w ∈ Icc c d,
      (∫ r in t..w, Gy (s,r)) = f (s,w)-f (s,t))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    |f (x,y) - (⨍ s in Icc a b, ⨍ t in Icc c d, f (s,t))| ≤
      (∫ s in Icc a b, |Gx (s,y)|) +
        (⨍ s in Icc a b, ∫ t in Icc c d, |Gy (s,t)|) := by
  let : NeZero ((volume : Measure ℝ).restrict (Icc a b)) :=
    ⟨volume_restrict_Icc_ne_zero hab⟩
  let : NeZero ((volume : Measure ℝ).restrict (Icc c d)) :=
    ⟨volume_restrict_Icc_ne_zero hcd⟩
  have hm : Integrable (fun s => ⨍ t in Icc c d, f (s,t))
      (volume.restrict (Icc a b)) := by
    simp only [average_eq, smul_eq_mul]
    exact hf.integral_prod_left.const_mul _
  apply abs_sub_iterated_average_le hf.prod_right_ae hm hGy.abs.integral_prod_left
  filter_upwards [hGy.prod_right_ae, hfy, ae_restrict_mem measurableSet_Icc]
    with s hs hfs hsmem
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc
    |f (x,y)-f (s,t)| ≤ |f (x,y)-f (s,y)| + |f (s,y)-f (s,t)| := abs_sub_le _ _ _
    _ ≤ (∫ r in Icc a b, |Gx (r,y)|) + (∫ r in Icc c d, |Gy (s,r)|) :=
      add_le_add (interval_increment_le_integral (u := fun r => f (r,y)) hrow hx hsmem (hfx x hx s hsmem))
        (interval_increment_le_integral (u := fun r => f (s,r)) hs hy ht (hfs y hy t ht))
lemma rectangle_ae_mean_bound {f Gx Gy : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGx : Integrable Gx ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGy : Integrable Gy ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hfx : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ s ∈ Icc a b, ∀ w ∈ Icc a b,
      (∫ r in s..w, Gx (r,t)) = f (w,t)-f (s,t))
    (hfy : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ t ∈ Icc c d, ∀ w ∈ Icc c d,
      (∫ r in t..w, Gy (s,r)) = f (s,w)-f (s,t)) :
    ∀ᵐ y ∂volume.restrict (Icc c d), ∀ x ∈ Icc a b,
    |f (x,y) - (⨍ s in Icc a b, ⨍ t in Icc c d, f (s,t))| ≤
      (∫ s in Icc a b, |Gx (s,y)|) +
        (⨍ s in Icc a b, ∫ t in Icc c d, |Gy (s,t)|) := by
  filter_upwards [hGx.prod_left_ae, hfx, ae_restrict_mem measurableSet_Icc]
    with y hy hfy' hymem
  intro x hx
  exact rectangle_point_mean_bound hab hcd hf hGy hy hfy' hfy hx hymem
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RectangleMeanOscillation ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma rectangle_mean_oscillation {f Gx Gy : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGx : Integrable Gx ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGy : Integrable Gy ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hfx : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ s ∈ Icc a b, ∀ w ∈ Icc a b,
      (∫ r in s..w, Gx (r,t)) = f (w,t)-f (s,t))
    (hfy : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ t ∈ Icc c d, ∀ w ∈ Icc c d,
      (∫ r in t..w, Gy (s,r)) = f (s,w)-f (s,t)) :
    (⨍ y in Icc c d, ⨍ x in Icc a b,
      |f (x,y)-(⨍ s in Icc a b, ⨍ t in Icc c d, f (s,t))|) ≤
      (⨍ y in Icc c d, ∫ x in Icc a b, |Gx (x,y)|) +
      (⨍ x in Icc a b, ∫ y in Icc c d, |Gy (x,y)|) := by
  let : NeZero ((volume : Measure ℝ).restrict (Icc a b)) :=
    ⟨volume_restrict_Icc_ne_zero hab⟩
  let : NeZero ((volume : Measure ℝ).restrict (Icc c d)) :=
    ⟨volume_restrict_Icc_ne_zero hcd⟩
  apply iterated_average_row_bound (hf.sub (integrable_const _)).abs
    hGx.abs.integral_prod_right
  filter_upwards [rectangle_ae_mean_bound hab hcd hf hGx hGy hfx hfy] with y hy
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hy x hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RectangularPoincare ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma rectangular_poincare {f Gx Gy : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hf : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGx : Integrable Gx ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hGy : Integrable Gy ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
    (hfx : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ s ∈ Icc a b, ∀ w ∈ Icc a b,
      (∫ r in s..w, Gx (r,t)) = f (w,t)-f (s,t))
    (hfy : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ t ∈ Icc c d, ∀ w ∈ Icc c d,
      (∫ r in t..w, Gy (s,r)) = f (s,w)-f (s,t)) :
    (⨍ p, |f p-(⨍ q, f q ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))|
      ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) ≤
    (b-a)*(⨍ p, |Gx p| ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) +
    (d-c)*(⨍ p, |Gy p| ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let m := ⨍ s in Icc a b, ⨍ t in Icc c d, f (s,t)
  have ho : Integrable (fun p => |f p-m|)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
    (hf.sub (integrable_const m)).abs
  calc
    _ = ⨍ y in Icc c d, ⨍ x in Icc a b, |f (x,y)-m| := by
      rw [product_average hf]
      exact (product_average ho).trans (iterated_average_swap ho)
    _ ≤ (⨍ y in Icc c d, ∫ x in Icc a b, |Gx (x,y)|) +
        (⨍ x in Icc a b, ∫ y in Icc c d, |Gy (x,y)|) :=
      rectangle_mean_oscillation hab hcd hf hGx hGy hfx hfy
    _ = _ := by
      rw [average_integral_first hGx.abs, average_integral_second hGy.abs]
      simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab.le,
        Real.volume_real_Icc_of_le hcd.le]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevPoincare ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_rectangular_poincare {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))
    (⨍ p, |u (euclideanPlaneCoordinates.symm p)-
      (⨍ q, u (euclideanPlaneCoordinates.symm q) ∂μ)| ∂μ) ≤
    (b-a)*(⨍ p, |V (euclideanPlaneCoordinates.symm p) 0| ∂μ) +
    (d-c)*(⨍ p, |V (euclideanPlaneCoordinates.symm p) 1| ∂μ) := by
  dsimp only
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hμ : (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) =
      (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcont : Continuous (fun p => u (euclideanPlaneCoordinates.symm p)) :=
    hu.comp euclideanPlaneCoordinates.symm.continuous
  have hf : Integrable (fun p => u (euclideanPlaneCoordinates.symm p))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [hμ]
    exact hcont.continuousOn.integrableOn_compact hK
  have hI (i : Fin 2) : Integrable (fun p => V (euclideanPlaneCoordinates.symm p) i)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [hμ]
    exact local_partial_coordinate_integrableOn hLp hK i
  apply rectangular_poincare hab hcd hf (hI 0) (hI 1)
  · filter_upwards [ae_restrict_of_ae (locally_sobolev_coordinate_fundamentalTheorem hu hw hLp 0)]
      with t ht
    intro s _ w _
    simpa only [physicalCoordinateLine, ite_true] using (ht s w).2
  · filter_upwards [ae_restrict_of_ae (locally_sobolev_coordinate_fundamentalTheorem hu hw hLp 1)]
      with s hs
    intro t _ w _
    simpa [physicalCoordinateLine] using (hs t w).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoordinateSquares ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def coordinateSquare (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := closedBall c r
lemma coordinateSquare_eq_rectangle (c : ℝ × ℝ) (r : ℝ) :
    coordinateSquare c r = Icc (c.1-r) (c.1+r) ×ˢ Icc (c.2-r) (c.2+r) := by
  change closedBall (c.1,c.2) r = _
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
lemma coordinateSquare_compact (c : ℝ × ℝ) (r : ℝ) : IsCompact (coordinateSquare c r) :=
  isCompact_closedBall c r
lemma coordinateSquare_real_volume (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (coordinateSquare c r) = 4*r^2 := by
  rw [coordinateSquare_eq_rectangle]
  have h0 : c.1-r ≤ c.1+r := by linarith
  have h1 : c.2-r ≤ c.2+r := by linarith
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le h0, Real.volume_real_Icc_of_le h1]
  ring
lemma coordinateSquare_volume_ne_zero (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (coordinateSquare c r) ≠ 0 := by
  intro hz
  have he := coordinateSquare_real_volume c hr.le
  rw [measureReal_def, hz, ENNReal.toReal_zero] at he
  nlinarith [sq_pos_of_pos hr]
lemma locally_sobolev_square_poincare {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (⨍ p in coordinateSquare c r, |u (euclideanPlaneCoordinates.symm p)-
      (⨍ q in coordinateSquare c r, u (euclideanPlaneCoordinates.symm q))|) ≤
    2*r*(⨍ p in coordinateSquare c r,
      |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|) := by
  have h0 : c.1-r < c.1+r := by linarith
  have h1 : c.2-r < c.2+r := by linarith
  have h := locally_sobolev_rectangular_poincare hu hw hLp h0 h1
  dsimp only at h
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
    ← coordinateSquare_eq_rectangle] at h
  have hI (i : Fin 2) : IntegrableOn
      (fun p => |V (euclideanPlaneCoordinates.symm p) i|) (coordinateSquare c r) volume :=
    (local_partial_coordinate_integrableOn hLp (coordinateSquare_compact c r) i).abs
  have he : (⨍ p in coordinateSquare c r,
      |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|) =
      (⨍ p in coordinateSquare c r, |V (euclideanPlaneCoordinates.symm p) 0|)+
      (⨍ p in coordinateSquare c r, |V (euclideanPlaneCoordinates.symm p) 1|) := by
    simpa only [Pi.add_apply] using average_add (hI 0) (hI 1)
  rw [he]
  convert h using 1
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SquareAverageLimit ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def squareAverage (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) (r : ℝ) : ℝ :=
  ⨍ p in coordinateSquare c r, f p
lemma squareAverage_tendsto {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (c : ℝ × ℝ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => squareAverage f c (r n)) atTop (𝓝 (f c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hfd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := c))
    (ε/2) (half_pos hε)
  have hev : ∀ᶠ n in atTop, r n < δ := (tendsto_order.mp hlim).2 δ hδ
  filter_upwards [hev] with n hn
  let : IsFiniteMeasure (volume.restrict (coordinateSquare c (r n))) :=
    isFiniteMeasure_restrict.mpr (coordinateSquare_compact c (r n)).measure_lt_top.ne
  let : NeZero (volume.restrict (coordinateSquare c (r n))) :=
    ⟨by simpa using coordinateSquare_volume_ne_zero c (hr n)⟩
  have hi : IntegrableOn f (coordinateSquare c (r n)) volume :=
    hf.continuousOn.integrableOn_compact (coordinateSquare_compact c (r n))
  have hb : ∀ᵐ p ∂volume.restrict (coordinateSquare c (r n)), |f c-f p| ≤ ε/2 := by
    filter_upwards [ae_restrict_mem (coordinateSquare_compact c (r n)).measurableSet] with p hp
    have hd : dist p c < δ := (mem_closedBall.mp hp).trans_lt hn
    simpa only [Real.dist_eq, abs_sub_comm] using (hfd hd).le
  have hbound := abs_sub_average_le_of_ae hi (f c) (ε/2) hb
  have hh : dist (squareAverage f c (r n)) (f c) ≤ ε/2 := by
    simpa only [squareAverage, Real.dist_eq, abs_sub_comm] using hbound
  exact hh.trans_lt (half_lt_self hε)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SquareAverageBounded ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma abs_squareAverage_le_global_integral {g : ℝ × ℝ → ℝ}
    (hg : Integrable g volume) (x : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    |squareAverage g x r| ≤ (4*r^2)⁻¹ * (∫ p, |g p|) := by
  apply (abs_average_le_average_abs (volume.restrict (coordinateSquare x r)) g).trans
  rw [average_eq, measureReal_restrict_apply_univ, coordinateSquare_real_volume x hr.le,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => abs_nonneg _) hg.abs)
    (by positivity)
lemma ae_squareAverage_bounded {g : ℝ × ℝ → ℝ} (hg : Integrable g volume) :
    ∀ᵐ x ∂volume, ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, squareAverage g x r ≤ B := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1] with x hx
  have hl : Tendsto (fun r : ℝ => squareAverage g x r) (𝓝[>] 0) (𝓝 (g x)) := by
    apply hx (fun _ => x) id tendsto_id
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa only [one_mul] using hr.le)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), squareAverage g x r < g x+1 :=
    hl (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp he
  let B := max (|g x|+1) ((4*δ^2)⁻¹ * (∫ p, |g p|))
  refine ⟨B, (by dsimp only [B]; positivity), ?_⟩
  intro r hr
  by_cases hrd : r < δ
  · have hs : squareAverage g x r < g x+1 := hsmall ⟨?_, hr⟩
    · calc
        _ ≤ g x+1 := hs.le
        _ ≤ |g x|+1 := by linarith [le_abs_self (g x)]
        _ ≤ B := le_max_left _ _
    · simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hrd
  · have hdr : δ ≤ r := le_of_not_gt hrd
    apply le_trans (le_abs_self _) ((abs_squareAverage_le_global_integral hg x hr).trans ?_)
    apply le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => abs_nonneg _)
    apply inv_anti₀ (by positivity)
    nlinarith [mul_self_le_mul_self hδ.le hdr]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AverageSubsets ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma abs_average_sub_average_le_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f t μ) :
    |(⨍ x in s, f x ∂μ)-(⨍ x in t, f x ∂μ)| ≤
    (μ.real s)⁻¹ * (∫ x in t, |f x-(⨍ y in t, f y ∂μ)| ∂μ) := by
  have hsf : μ s ≠ ∞ := ne_top_of_le_ne_top ht (measure_mono hst)
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hsf
  let : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ht
  let : NeZero (μ.restrict s) := ⟨by simpa using hs⟩
  have he : (⨍ x in s, f x-(⨍ y in t, f y ∂μ) ∂μ) =
      (⨍ x in s, f x ∂μ)-(⨍ y in t, f y ∂μ) := by
    simpa only [Pi.sub_apply, average_const] using
      average_sub (hf.mono_set hst) (integrable_const (⨍ y in t, f y ∂μ))
  rw [← he]
  apply (abs_average_le_average_abs (μ.restrict s) _).trans
  rw [average_eq, measureReal_restrict_apply_univ, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (hf.sub (integrable_const _)).abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hx => hst hx))
    (inv_nonneg.mpr measureReal_nonneg)
lemma abs_average_sub_average_le_oscillation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hst : s ⊆ t) (hs : μ s ≠ 0) (ht : μ t ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f t μ) {C : ℝ}
    (hC : μ.real t ≤ C * μ.real s) :
    |(⨍ x in s, f x ∂μ)-(⨍ x in t, f x ∂μ)| ≤
      C*(⨍ x in t, |f x-(⨍ y in t, f y ∂μ)| ∂μ) := by
  have hsf : μ s ≠ ∞ := ne_top_of_le_ne_top ht (measure_mono hst)
  have hspos : 0 < μ.real s := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff hsf).mpr hs).symm
  let : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ht
  have he : (∫ x in t, |f x-(⨍ y in t, f y ∂μ)| ∂μ) =
      μ.real t * (⨍ x in t, |f x-(⨍ y in t, f y ∂μ)| ∂μ) := by
    simpa only [measureReal_restrict_apply_univ, smul_eq_mul] using
      (measure_smul_average (μ.restrict t) (fun x => |f x-(⨍ y in t, f y ∂μ)|)).symm
  apply (abs_average_sub_average_le_integral hst hs ht hf).trans
  rw [he, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (average_nonneg fun _ => abs_nonneg _)
  exact (inv_mul_le_iff₀ hspos).mpr (by simpa only [mul_comm] using hC)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SquareAverageComparison ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma squareAverage_comparison {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {c d : ℝ × ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub : coordinateSquare c r ⊆ coordinateSquare d R) (hscale : R ≤ 2*r) :
    |squareAverage f c r-squareAverage f d R| ≤
    4*(⨍ p in coordinateSquare d R, |f p-squareAverage f d R|) := by
  apply abs_average_sub_average_le_oscillation hsub
    (coordinateSquare_volume_ne_zero c hr) (coordinateSquare_compact d R).measure_lt_top.ne
    (hf.continuousOn.integrableOn_compact (coordinateSquare_compact d R))
  rw [coordinateSquare_real_volume d hR.le, coordinateSquare_real_volume c hr.le]
  nlinarith [mul_self_le_mul_self hR.le hscale]
lemma squareAverage_halving {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    |squareAverage f c r-squareAverage f c (r/2)| ≤
    4*(⨍ p in coordinateSquare c r, |f p-squareAverage f c r|) := by
  rw [abs_sub_comm]
  exact squareAverage_comparison hf (half_pos hr) hr
    (closedBall_subset_closedBall (by linarith)) (by linarith)
lemma square_point_average_bound {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (c : ℝ × ℝ) {r K : ℝ} (hr : 0 < r)
    (hosc : ∀ n : ℕ, (⨍ p in coordinateSquare c (r*(1/2:ℝ)^n),
      |f p-squareAverage f c (r*(1/2:ℝ)^n)|) ≤ K*(r*(1/2:ℝ)^n)) :
    |f c-squareAverage f c r| ≤ 8*K*r := by
  have hpos (n : ℕ) : 0 < r*(1/2:ℝ)^n := mul_pos hr (pow_pos (by norm_num) n)
  have hlim : Tendsto (fun n : ℕ => r*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul r
  have hstep (n : ℕ) : dist (squareAverage f c (r*(1/2:ℝ)^n))
      (squareAverage f c (r*(1/2:ℝ)^(n+1))) ≤ (4*K*r)*(1/2:ℝ)^n := by
    have he : r*(1/2:ℝ)^(n+1) = (r*(1/2:ℝ)^n)/2 := by rw [pow_succ]; ring
    rw [he, Real.dist_eq]
    calc
      _ ≤ 4*(⨍ p in coordinateSquare c (r*(1/2:ℝ)^n),
          |f p-squareAverage f c (r*(1/2:ℝ)^n)|) := squareAverage_halving hf c (hpos n)
      _ ≤ 4*(K*(r*(1/2:ℝ)^n)) := mul_le_mul_of_nonneg_left (hosc n) (by norm_num)
      _ = _ := by ring
  have hb := dist_le_of_le_geometric_of_tendsto₀ (1/2:ℝ) (4*K*r) (by norm_num)
    hstep (squareAverage_tendsto hf c hpos hlim)
  simpa only [pow_zero, mul_one, Real.dist_eq, abs_sub_comm] using
    (show dist (squareAverage f c (r*(1/2:ℝ)^0)) (f c) ≤ 8*K*r by
      convert hb using 1
      ring)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SquareOscillationLipschitz ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma square_oscillation_lipschitzOn {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {S : Set (ℝ × ℝ)} (M : ℝ≥0)
    (hosc : ∀ c ∈ S, ∀ r > 0,
      (⨍ p in coordinateSquare c r, |f p-squareAverage f c r|) ≤ (M:ℝ)*r) :
    LipschitzOnWith (32*M) f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases heq : x = y
  · simp [heq]
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr heq
  have hxr : |f x-squareAverage f x (2*r)| ≤ 8*(M:ℝ)*(2*r) :=
    square_point_average_bound hf x (by positivity) (fun n =>
      hosc x hx _ (mul_pos (by positivity) (pow_pos (by norm_num) n)))
  have hyr : |f y-squareAverage f y r| ≤ 8*(M:ℝ)*r :=
    square_point_average_bound hf y hr (fun n =>
      hosc y hy _ (mul_pos hr (pow_pos (by norm_num) n)))
  have hsub : coordinateSquare y r ⊆ coordinateSquare x (2*r) :=
    closedBall_subset_closedBall' (by dsimp only [r]; rw [dist_comm y x]; linarith)
  have hcomp := squareAverage_comparison hf hr (by positivity : 0 < 2*r) hsub (le_refl _)
  have havg : |squareAverage f x (2*r)-squareAverage f y r| ≤ 8*(M:ℝ)*r := by
    rw [abs_sub_comm]
    calc
      _ ≤ 4*(⨍ p in coordinateSquare x (2*r), |f p-squareAverage f x (2*r)|) := hcomp
      _ ≤ 4*((M:ℝ)*(2*r)) := mul_le_mul_of_nonneg_left (hosc x hx _ (by positivity)) (by norm_num)
      _ = _ := by ring
  have htriangle : |f x-f y| ≤ |f x-squareAverage f x (2*r)| +
      |squareAverage f x (2*r)-squareAverage f y r| + |squareAverage f y r-f y| := by
    calc
      _ ≤ |f x-squareAverage f x (2*r)|+|squareAverage f x (2*r)-f y| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [abs_sub_le (squareAverage f x (2*r)) (squareAverage f y r) (f y)]
  rw [abs_sub_comm (squareAverage f y r) (f y)] at htriangle
  change |f x-f y| ≤ _
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  change |f x-f y| ≤ 32*(M:ℝ)*r
  linarith
lemma locally_sobolev_lipschitzOn_of_square_averages {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {S : Set (ℝ × ℝ)} (B : ℝ≥0)
    (havg : ∀ c ∈ S, ∀ r > 0, (⨍ p in coordinateSquare c r,
      |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|) ≤ B) :
    LipschitzOnWith (64*B) (fun p => u (euclideanPlaneCoordinates.symm p)) S := by
  have ho : ∀ c ∈ S, ∀ r > 0,
      (⨍ p in coordinateSquare c r, |u (euclideanPlaneCoordinates.symm p)-
        squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c r|) ≤ (2*B:ℝ≥0)*r := by
    intro c hc r hr
    calc
      _ ≤ 2*r*(⨍ p in coordinateSquare c r,
          |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|) :=
        locally_sobolev_square_poincare hu hw hLp c hr
      _ ≤ 2*r*(B:ℝ) := mul_le_mul_of_nonneg_left (havg c hc r hr) (by positivity)
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
  convert square_oscillation_lipschitzOn (hu.comp euclideanPlaneCoordinates.symm.continuous)
    (2*B) ho using 1
  · ring
  · rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevClosedLipschitzCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_closed_lipschitz_cover_of_integrable_partials {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (hI : Integrable (fun p : ℝ × ℝ =>
      |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|) volume) :
    ∃ K : ℕ → Set (ℝ × ℝ),
      (∀ n, IsClosed (K n) ∧
        LipschitzOnWith (64*(n:ℝ≥0)) (fun p => u (euclideanPlaneCoordinates.symm p)) (K n)) ∧
      ∀ᵐ p ∂volume, p ∈ ⋃ n, K n := by
  let g : ℝ × ℝ → ℝ := fun p =>
    |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|
  let S : ℕ → Set (ℝ × ℝ) := fun n => {c | ∀ r > 0, squareAverage g c r ≤ n}
  refine ⟨fun n => closure (S n), ?_, ?_⟩
  · intro n
    refine ⟨isClosed_closure, ?_⟩
    apply LipschitzOnWith.closure (hu.comp euclideanPlaneCoordinates.symm.continuous).continuousOn
    exact locally_sobolev_lipschitzOn_of_square_averages hu hw hLp (n:ℝ≥0) (fun c hc => hc)
  · filter_upwards [ae_squareAverage_bounded hI] with p hp
    obtain ⟨B, _, hB⟩ := hp
    obtain ⟨n, hn⟩ := exists_nat_ge B
    apply mem_iUnion.mpr
    refine ⟨n, subset_closure ?_⟩
    intro r hr
    exact (hB r hr).trans hn
lemma compact_sobolev_closed_lipschitz_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u) (W : DeGiorgi.MemW1pWitness 2 u univ) :
    ∃ K : ℕ → Set (ℝ × ℝ),
      (∀ n, IsClosed (K n) ∧
        LipschitzOnWith (64*(n:ℝ≥0)) (fun p => u (euclideanPlaneCoordinates.symm p)) (K n)) ∧
      ∀ᵐ p ∂volume, p ∈ ⋃ n, K n := by
  have hLp (R : ℝ) (i : Fin 2) :
      MemLp (fun p => W.weakGrad p i) 2 (volume.restrict (ball 0 R)) := by
    have h : MemLp (fun p => W.weakGrad p i) 2 volume := by
      simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
    exact h.restrict _
  have hI (i : Fin 2) : Integrable (fun p : ℝ × ℝ => W.weakGrad (euclideanPlaneCoordinates.symm p) i)
      volume := euclideanPlaneCoordinates_symm_measurePreserving.integrable_comp_of_integrable
        (compact_weakGradient_integrable W hs i)
  exact exists_closed_lipschitz_cover_of_integrable_partials hu W.isWeakGrad hLp ((hI 0).abs.add (hI 1).abs)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalSobolevLipschitzCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma euclideanPlaneCoordinates_lipschitz : LipschitzWith 1 euclideanPlaneCoordinates := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, euclideanPlaneCoordinates_apply, Prod.dist_eq]
  rw [Real.dist_eq, Real.dist_eq, dist_eq_norm, max_le_iff]
  constructor
  · simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x-y) (0:Fin 2)
  · simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x-y) (1:Fin 2)
lemma compact_sobolev_physical_lipschitz_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u) (W : DeGiorgi.MemW1pWitness 2 u univ) :
    ∃ K : ℕ → Set EuclideanPlane,
      (∀ n, IsClosed (K n) ∧ LipschitzOnWith (64*(n:ℝ≥0)) u (K n)) ∧
      ∀ᵐ p ∂volume, p ∈ ⋃ n, K n := by
  obtain ⟨K, hK, hcover⟩ := compact_sobolev_closed_lipschitz_cover hu hs W
  refine ⟨fun n => euclideanPlaneCoordinates ⁻¹' K n, ?_, ?_⟩
  · intro n
    refine ⟨(hK n).1.preimage euclideanPlaneCoordinates.continuous, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := (hK n).2.dist_le_mul _ hx _ hy
    simp only [euclideanPlaneCoordinates.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using euclideanPlaneCoordinates_lipschitz.dist_le_mul x y)
      (by positivity))
  · filter_upwards [euclideanPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae hcover]
      with p hp
    simpa only [mem_iUnion, mem_preimage] using hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevLipschitzCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_sobolev_core_lipschitz_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {K : Set EuclideanPlane} (hK : IsCompact K) :
    ∃ F : ℕ → Set EuclideanPlane,
      (∀ n, IsClosed (F n) ∧ F n ⊆ K ∧ LipschitzOnWith (64*(n:ℝ≥0)) u (F n)) ∧
      ∀ᵐ p ∂volume, p ∈ K → p ∈ ⋃ n, F n := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨η, O, hη, hsη, _, hηR, _, hKO, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK isOpen_ball hR
  let w : EuclideanPlane → ℝ := fun p => η p*u p
  obtain ⟨W⟩ := exists_global_compact_cutoff_witness isOpen_ball
    (scalarBallWeakWitness hu hw hLp R).memW1p hη hsη hηR
  have hwc : Continuous w := hη.continuous.mul hu
  have hws : HasCompactSupport w := hsη.mul_right
  have heq (p : EuclideanPlane) (hp : p ∈ K) : w p = u p := by
    dsimp only [w]
    rw [hone p (hKO hp), one_mul]
  obtain ⟨L, hL, hcover⟩ := compact_sobolev_physical_lipschitz_cover hwc hws W
  refine ⟨fun n => L n ∩ K, ?_, ?_⟩
  · intro n
    refine ⟨(hL n).1.inter hK.isClosed, inter_subset_right, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [← heq p hp.2, ← heq q hq.2]
    exact (hL n).2.dist_le_mul _ hp.1 _ hq.1
  · filter_upwards [hcover] with p hp hpK
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨n, hn, hpK⟩
lemma locally_sobolev_closed_lipschitz_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) :
    ∃ K : ℕ × ℕ → Set EuclideanPlane,
      (∀ n, IsClosed (K n) ∧ LipschitzOnWith (64*(n.2:ℝ≥0)) u (K n)) ∧
      ∀ᵐ p ∂volume, p ∈ ⋃ n, K n := by
  choose K hK hcover using fun n : ℕ => local_sobolev_core_lipschitz_cover hu hw hLp
    (isCompact_closedBall (0 : EuclideanPlane) n)
  refine ⟨fun n => K n.1 n.2, ?_, ?_⟩
  · intro n
    exact ⟨(hK n.1 n.2).1, (hK n.1 n.2).2.2⟩
  · have hall : ∀ᵐ p ∂volume, ∀ n : ℕ,
        p ∈ closedBall (0 : EuclideanPlane) n → p ∈ ⋃ j, K n j := ae_all_iff.mpr hcover
    filter_upwards [hall] with p hp
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p‖
    have hpK : p ∈ closedBall (0 : EuclideanPlane) n := by
      simpa only [mem_closedBall, dist_zero_right] using hn.le
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hp n hpK)
    exact mem_iUnion.mpr ⟨(n,j), hj⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevLipschitzRepresentatives ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_lipschitz_representatives {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R))) :
    ∃ (K : ℕ × ℕ → Set EuclideanPlane) (g : ℕ × ℕ → EuclideanPlane → ℝ),
      (∀ n, IsClosed (K n) ∧ LipschitzWith (64*(n.2:ℝ≥0)) (g n) ∧ EqOn u (g n) (K n) ∧
        ∀ᵐ p ∂volume.restrict (K n), ∀ i : Fin 2,
          fderiv ℝ (g n) p (EuclideanSpace.single i 1) = V p i) ∧
      ∀ᵐ p ∂volume, p ∈ ⋃ n, K n := by
  obtain ⟨K, hK, hcover⟩ := locally_sobolev_closed_lipschitz_cover hu hw hLp
  choose g hg heq using fun n => (hK n).2.extend_real
  refine ⟨K, g, ?_, hcover⟩
  intro n
  exact ⟨(hK n).1, hg n, heq n,
    lipschitz_piece_gradient_eq hu hw hLp (hK n).1.measurableSet (hg n) (heq n)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.EnergyBallCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma energy_ball_cover {A : Set (ℝ × ℝ)} {r : (ℝ × ℝ) → ℝ}
    (hr : ∀ x ∈ A, 0 < r x) (hsmall : ∀ x ∈ A, r x ≤ 1)
    (μ : Measure (ℝ × ℝ)) (C : ℝ≥0∞)
    (hpay : ∀ x ∈ A, ENNReal.ofReal (r x) ≤ C * μ (closedBall x (r x))) :
    ∃ U : Set (ℝ × ℝ), U ⊆ A ∧ U.Countable ∧
      A ⊆ ⋃ x : U, closedBall (x : ℝ × ℝ) (4*r x) ∧
      (∑' x : U, ENNReal.ofReal (r x)) ≤ C * μ univ := by
  obtain ⟨U,hUA,hdj,hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A id r 1 hsmall 4 (by norm_num)
  have hc : U.Countable :=
    (hdj.mono (fun _ => ball_subset_closedBall)).countable_of_isOpen
      (fun _ _ => isOpen_ball) (fun x hx => nonempty_ball.mpr (hr x (hUA hx)))
  have : Countable U := hc.to_subtype
  refine ⟨U,hUA,hc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, hxy (mem_closedBall_self (hr x hx).le)⟩
  · calc
      _ ≤ ∑' x : U, C * μ (closedBall (x : ℝ × ℝ) (r x)) :=
        ENNReal.tsum_le_tsum (fun x => hpay x (hUA x.property))
      _ = C * μ (⋃ x : U, closedBall (x : ℝ × ℝ) (r x)) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion]
        · exact hdj.subtype _ _
        · exact fun _ => isClosed_closedBall.measurableSet
      _ ≤ C * μ univ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LengthContent ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def lengthContent {X : Type*} [EMetricSpace X] : OuterMeasure X :=
  OuterMeasure.ofFunction ediam ediam_empty
lemma lengthContent_le_ediam {X : Type*} [EMetricSpace X] (S : Set X) :
    lengthContent S ≤ ediam S := OuterMeasure.ofFunction_le S
lemma lengthContent_closedBall_le (x : ℝ × ℝ) (r : ℝ) :
    lengthContent (closedBall x r) ≤ ENNReal.ofReal (2*r) := by
  apply (lengthContent_le_ediam _).trans
  apply ediam_le_of_forall_dist_le
  intro a ha b hb
  have hh := dist_triangle a x b
  rw [dist_comm x b] at hh
  linarith [mem_closedBall.mp ha, mem_closedBall.mp hb]
lemma lengthContent_le_of_energy_payment {A : Set (ℝ × ℝ)} {r : (ℝ × ℝ) → ℝ}
    (hr : ∀ x ∈ A, 0 < r x) (hsmall : ∀ x ∈ A, r x ≤ 1)
    (μ : Measure (ℝ × ℝ)) (C : ℝ≥0∞)
    (hpay : ∀ x ∈ A, ENNReal.ofReal (r x) ≤ C * μ (closedBall x (r x))) :
    lengthContent A ≤ 8*C*μ univ := by
  obtain ⟨U,hUA,hUc,hcover,hcost⟩ := energy_ball_cover hr hsmall μ C hpay
  have : Countable U := hUc.to_subtype
  calc
    lengthContent A ≤ lengthContent (⋃ x : U, closedBall (x : ℝ × ℝ) (4*r x)) :=
      measure_mono hcover
    _ ≤ ∑' x : U, lengthContent (closedBall (x : ℝ × ℝ) (4*r x)) := measure_iUnion_le _
    _ ≤ ∑' x : U, (8 : ℝ≥0∞)*ENNReal.ofReal (r x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      convert lengthContent_closedBall_le (x : ℝ × ℝ) (4*r x) using 1
      rw [show (2:ℝ)*(4*r x) = 8*r x by ring, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ = 8*∑' x : U, ENNReal.ofReal (r x) := ENNReal.tsum_mul_left
    _ ≤ 8*(C*μ univ) := mul_le_mul' le_rfl hcost
    _ = _ := by rw [mul_assoc]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.VerticalCylinderCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma vertical_cylinder_cover (c : ℝ × ℝ) (t : ℝ) {d R : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hdR : d ≤ 4*R) :
    ∃ (N : ℕ) (T : Fin N → Set ((ℝ × ℝ) × ℝ)),
      closedBall c d ×ˢ Icc (t-R) (t+R) ⊆ ⋃ i, T i ∧
      (∀ i, ediam (T i) ≤ ENNReal.ofReal (2*d)) ∧
      (N : ℝ)*(2*d)^2 ≤ 32*R*d := by
  let N := Nat.floor (2*R/d)+1
  let T : Fin N → Set ((ℝ × ℝ) × ℝ) := fun i =>
    closedBall c d ×ˢ closedBall (t-R+(i:ℕ)*d) d
  refine ⟨N,T,?_,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    let w := (y-(t-R))/d
    have hw0 : 0 ≤ w := div_nonneg (by linarith [hy.1]) hd.le
    have hwR : w ≤ 2*R/d := (div_le_div_iff_of_pos_right hd).mpr (by linarith [hy.2])
    let k := Nat.floor w
    have hk : k < N := Nat.lt_succ_of_le (Nat.floor_mono hwR)
    apply mem_iUnion.mpr
    refine ⟨⟨k,hk⟩,hx,?_⟩
    change dist y (t-R+(k:ℝ)*d) ≤ d
    rw [Real.dist_eq]
    apply abs_le.mpr
    have hlo := (le_div_iff₀ hd).mp (Nat.floor_le hw0)
    have hhi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one w)
    dsimp only [w, k] at hlo hhi ⊢
    constructor <;> nlinarith
  · intro i
    change ediam (closedBall c d ×ˢ closedBall (t-R+(i:ℕ)*d) d) ≤ _
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [Prod.dist_eq]
    apply max_le
    · have htri := dist_triangle x.1 c y.1
      rw [dist_comm c y.1] at htri
      linarith [mem_closedBall.mp hx.1, mem_closedBall.mp hy.1]
    · have htri := dist_triangle x.2 (t-R+(i:ℕ)*d) y.2
      rw [dist_comm (t-R+(i:ℕ)*d) y.2] at htri
      linarith [mem_closedBall.mp hx.2, mem_closedBall.mp hy.2]
  · have hN : (N : ℝ) ≤ 2*R/d+1 := by
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (div_nonneg (show 0 ≤ 2*R by positivity) hd.le)) le_rfl
    have hNd : (N : ℝ)*d ≤ 2*R+d := by
      have h := mul_le_mul_of_nonneg_right hN hd.le
      field_simp [hd.ne'] at h
      nlinarith
    nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.EqualScaleCellSeparation ===
section
open Set
noncomputable section
namespace CircleDomainRigidity
lemma equal_scale_cell_separation {s : ℝ} (hs : 0 < s) {k l : ℤ} (hkl : k ≠ l)
    (r : ℝ) {x y : ℝ}
    (hx : x ∈ Icc ((16*(k:ℝ)+r)*s) ((16*(k:ℝ)+r+1)*s))
    (hy : y ∈ Icc ((16*(l:ℝ)+r)*s) ((16*(l:ℝ)+r+1)*s)) :
    8*s < |x-y| := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have hi : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
    have hm := mul_le_mul_of_nonneg_right hi hs.le
    have hgap : 15*s ≤ y-x := by nlinarith [hx.2,hy.1]
    have he : y-x ≤ |x-y| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hi : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show l+1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hi hs.le
    have hgap : 15*s ≤ x-y := by nlinarith [hy.2,hx.1]
    linarith [le_abs_self (x-y)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GraphGridCells ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
public abbrev GraphGridColor := (Fin 16 × Fin 16) × Fin 16
public abbrev GraphGridIndex := (ℤ × ℤ) × ℤ
public abbrev GraphSpace := (ℝ × ℝ) × ℝ
public def graphGridInterval (r : Fin 16) (k : ℤ) (s : ℝ) : Set ℝ :=
  Icc ((16*(k:ℝ)+(r:ℕ))*s) ((16*(k:ℝ)+(r:ℕ)+1)*s)
public def graphGridCell (r : GraphGridColor) (k : GraphGridIndex) (s : ℝ) : Set GraphSpace :=
  (graphGridInterval r.1.1 k.1.1 s ×ˢ graphGridInterval r.1.2 k.1.2 s) ×ˢ
    graphGridInterval r.2 k.2 s
lemma graphGridCell_dist_gt {s : ℝ} (hs : 0 < s) (r : GraphGridColor)
    {k l : GraphGridIndex} (hkl : k ≠ l) {x y : GraphSpace}
    (hx : x ∈ graphGridCell r k s) (hy : y ∈ graphGridCell r l s) :
    8*s < dist x y := by
  by_cases h₀ : k.1.1 = l.1.1
  · by_cases h₁ : k.1.2 = l.1.2
    · have h₂ : k.2 ≠ l.2 := by
        intro h
        exact hkl (Prod.ext (Prod.ext h₀ h₁) h)
      have hh := equal_scale_cell_separation hs h₂ (r.2:ℕ) hx.2 hy.2
      exact hh.trans_le (by
        rw [Prod.dist_eq,Real.dist_eq]
        exact le_max_right _ _)
    · have hh := equal_scale_cell_separation hs h₁ (r.1.2:ℕ) hx.1.2 hy.1.2
      exact hh.trans_le (by
        rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq]
        exact (le_max_right _ _).trans (le_max_left _ _))
  · have hh := equal_scale_cell_separation hs h₀ (r.1.1:ℕ) hx.1.1 hy.1.1
    exact hh.trans_le (by
      rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq]
      exact (le_max_left _ _).trans (le_max_left _ _))
lemma graphGridCell_enlarged_disjoint {s : ℝ} (hs : 0 < s) (r : GraphGridColor)
    {k l : GraphGridIndex} (hkl : k ≠ l) {x y : GraphSpace}
    (hx : x ∈ graphGridCell r k s) (hy : y ∈ graphGridCell r l s) :
    Disjoint (closedBall x (4*s)) (closedBall y (4*s)) := by
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hle : dist x y ≤ 8*s := by
    linarith [mem_closedBall.mp hzx, mem_closedBall.mp hzy]
  exact (not_lt_of_ge hle) (graphGridCell_dist_gt hs r hkl hx hy)
lemma exists_graphGridInterval {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∃ (r : Fin 16) (k : ℤ), x ∈ graphGridInterval r k s := by
  let n : ℤ := Int.floor (x/s)
  have hn0 : 0 ≤ n % 16 := Int.emod_nonneg _ (by norm_num)
  have hn16 : n % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
  let r : Fin 16 := ⟨(n%16).toNat,by omega⟩
  refine ⟨r,n/16,?_⟩
  have he : (16:ℝ)*(n/16:ℤ)+(r:ℕ) = (n:ℝ) := by
    have hr : ((r:ℕ):ℝ) = ((n%16:ℤ):ℝ) := by
      dsimp only [r]
      exact_mod_cast (Int.natCast_toNat_eq_self.mpr hn0)
    rw [hr]
    have hh : (16:ℤ)*(n/16)+n%16 = n := by simpa only [add_comm] using Int.emod_add_mul_ediv n 16
    exact_mod_cast hh
  change (16*(n/16:ℤ)+(r:ℕ))*s ≤ x ∧ x ≤ (16*(n/16:ℤ)+(r:ℕ)+1)*s
  rw [he]
  have hlo := (le_div_iff₀ hs).mp (Int.floor_le (x/s))
  have hhi := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x/s))
  exact ⟨hlo,hhi.le⟩
lemma exists_graphGridCell {s : ℝ} (hs : 0 < s) (x : GraphSpace) :
    ∃ (r : GraphGridColor) (k : GraphGridIndex), x ∈ graphGridCell r k s := by
  obtain ⟨r₀,k₀,h₀⟩ := exists_graphGridInterval hs x.1.1
  obtain ⟨r₁,k₁,h₁⟩ := exists_graphGridInterval hs x.1.2
  obtain ⟨r₂,k₂,h₂⟩ := exists_graphGridInterval hs x.2
  exact ⟨((r₀,r₁),r₂),((k₀,k₁),k₂),⟨⟨h₀,h₁⟩,h₂⟩⟩
lemma graphGridCell_dist_le {s : ℝ} (r : GraphGridColor) (k : GraphGridIndex)
    {x y : GraphSpace} (hx : x ∈ graphGridCell r k s) (hy : y ∈ graphGridCell r k s) :
    dist x y ≤ s := by
  have hcoord {a x y : ℝ} (hx : x ∈ Icc a (a+s)) (hy : y ∈ Icc a (a+s)) :
      |x-y| ≤ s := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have h₀ := hcoord (a := (16*(k.1.1:ℝ)+(r.1.1:ℕ))*s)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hx.1.1)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hy.1.1)
  have h₁ := hcoord (a := (16*(k.1.2:ℝ)+(r.1.2:ℕ))*s)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hx.1.2)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hy.1.2)
  have h₂ := hcoord (a := (16*(k.2:ℝ)+(r.2:ℕ))*s)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hx.2)
    (by simpa only [graphGridInterval,add_mul,one_mul] using hy.2)
  simpa only [Prod.dist_eq,Real.dist_eq,max_le_iff] using And.intro (And.intro h₀ h₁) h₂
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableGraphCover ===
section
open Set Function MeasureTheory Metric Encodable
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma nat_graph_cover_of_countable {ι : Type*} [Countable ι]
    (T : ι → Set GraphSpace) {D : ℝ≥0∞} (hD : ∀ i, ediam (T i) ≤ D) :
    ∃ S : ℕ → Set GraphSpace,
      (⋃ i, T i) = (⋃ n, S n) ∧ (∀ n, ediam (S n) ≤ D) ∧
      (∑' n, ediam (S n)^2) = ∑' i, ediam (T i)^2 := by
  let : Encodable ι := Encodable.ofCountable ι
  let S : ℕ → Set GraphSpace := fun n => ⋃ i ∈ Encodable.decode₂ ι n, T i
  refine ⟨S,?_,?_,?_⟩
  · exact (iUnion_decode₂ T).symm
  · intro n
    rw [show S n = ⋃ i ∈ Encodable.decode₂ ι n, T i from rfl, ediam_iUnion_mem_option]
    exact iSup_le fun i => iSup_le fun _ => hD i
  · exact tsum_iUnion_decode₂ (fun A : Set GraphSpace => ediam A^2) (by simp) T
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ColoredGridEnergy ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma colored_grid_energy_sum (μ : Measure GraphSpace) {s : ℝ} (hs : 0 < s)
    (r : GraphGridColor) (I : Set GraphGridIndex) (c : I → GraphSpace)
    (hc : ∀ i : I, c i ∈ graphGridCell r (i : GraphGridIndex) s) {O : Set GraphSpace}
    (hO : ∀ i : I, closedBall (c i) (4*s) ⊆ O) :
    (∑' i : I, μ (closedBall (c i) (4*s))) ≤ μ O := by
  have hd : Pairwise (Disjoint on (fun i : I => closedBall (c i) (4*s))) := by
    intro i j hij
    exact graphGridCell_enlarged_disjoint hs r (Subtype.coe_ne_coe.mpr hij) (hc i) (hc j)
  rw [← measure_iUnion hd (fun _ => isClosed_closedBall.measurableSet)]
  exact measure_mono (iUnion_subset hO)
lemma all_colored_grid_energy_sum (μ : Measure GraphSpace) {s : ℝ} (hs : 0 < s)
    (I : GraphGridColor → Set GraphGridIndex) (c : (r : GraphGridColor) → I r → GraphSpace)
    (hc : ∀ (r : GraphGridColor) (i : I r), c r i ∈ graphGridCell r (i : GraphGridIndex) s) {O : Set GraphSpace}
    (hO : ∀ (r : GraphGridColor) (i : I r), closedBall (c r i) (4*s) ⊆ O) :
    (∑' r, ∑' i : I r, μ (closedBall (c r i) (4*s))) ≤ 4096 * μ O := by
  calc
    _ ≤ ∑' _r : GraphGridColor, μ O :=
      ENNReal.tsum_le_tsum (fun r => colored_grid_energy_sum μ hs r (I r) (c r) (hc r) (hO r))
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_num
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.UniformGraphCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma uniform_graph_cover {A O : Set GraphSpace} (μ : Measure GraphSpace)
    (K : ℝ≥0∞) {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ x ∈ A, closedBall x (4*s) ⊆ O)
    (hlocal : ∀ x ∈ A, ∃ T : ℕ → Set GraphSpace,
      A ∩ closedBall x s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤ K*μ (closedBall x (4*s))) :
    ∃ (I : GraphGridColor → Set GraphGridIndex)
      (T : (r : GraphGridColor) → I r → ℕ → Set GraphSpace),
      A ⊆ ⋃ r, ⋃ i, ⋃ n, T r i n ∧
      (∀ r i n, ediam (T r i n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' r, ∑' i : I r, ∑' n, ediam (T r i n)^2) ≤ 4096*K*μ O := by
  classical
  let I : GraphGridColor → Set GraphGridIndex := fun r => {k | (A ∩ graphGridCell r k s).Nonempty}
  choose c hc using fun r (i : I r) => i.property
  choose T hT using fun r (i : I r) => hlocal (c r i) (hc r i).1
  refine ⟨I,T,?_,(fun r i n => (hT r i).2.1 n),?_⟩
  · intro x hx
    obtain ⟨r,k,hk⟩ := exists_graphGridCell hs x
    have hi : k ∈ I r := ⟨x,hx,hk⟩
    let i : I r := ⟨k,hi⟩
    have hd : dist x (c r i) ≤ s := graphGridCell_dist_le r k hk (hc r i).2
    obtain ⟨n,hn⟩ := mem_iUnion.mp ((hT r i).1 ⟨hx,hd⟩)
    exact mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,hn⟩⟩⟩
  · calc
      _ ≤ ∑' r, ∑' i : I r, K*μ (closedBall (c r i) (4*s)) :=
        ENNReal.tsum_le_tsum (fun r => ENNReal.tsum_le_tsum (fun i => (hT r i).2.2))
      _ = K*(∑' r, ∑' i : I r, μ (closedBall (c r i) (4*s))) := by
        simp only [ENNReal.tsum_mul_left]
      _ ≤ K*(4096*μ O) := mul_le_mul' le_rfl
        (all_colored_grid_energy_sum μ hs I c (fun r i => (hc r i).2)
          (fun r i => hsmall (c r i) (hc r i).1))
      _ = _ := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.UniformGraphHausdorff ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma uniform_graph_hausdorff_le {A O : Set GraphSpace} (μ : Measure GraphSpace)
    (K : ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ x ∈ A, closedBall x (4*δ) ⊆ O)
    (hlocal : ∀ s, 0 < s → s ≤ δ → ∀ x ∈ A, ∃ T : ℕ → Set GraphSpace,
      A ∩ closedBall x s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤ K*μ (closedBall x (4*s))) :
    (μH[2] : Measure GraphSpace) A ≤ 4096*K*μ O := by
  let s : ℕ → ℝ := fun n => δ*(1/2:ℝ)^n
  have hs (n : ℕ) : 0 < s n := mul_pos hδ (pow_pos (by norm_num) _)
  have hsδ (n : ℕ) : s n ≤ δ := by
    dsimp only [s]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hδ.le).trans_eq (mul_one δ)
  have hst : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)))
  choose I T hcover hdiam hcost using fun n => uniform_graph_cover μ K (hs n)
    (fun x hx => (closedBall_subset_closedBall (by nlinarith [hsδ n])).trans (hsmall x hx))
    (hlocal (s n) (hs n) (hsδ n))
  let ι := fun n => Σ r : GraphGridColor, Σ i : I n r, ℕ
  have : ∀ n, Countable (ι n) := fun _ => inferInstance
  let S : (n : ℕ) → ι n → Set GraphSpace := fun n p => T n p.1 p.2.1 p.2.2
  have hD (n : ℕ) (i : ι n) : ediam (S n i) ≤ ENNReal.ofReal (8*s n) := hdiam n i.1 i.2.1 i.2.2
  have hcov (n : ℕ) : A ⊆ ⋃ i, S n i := by
    simpa only [S,ι,iUnion_sigma] using hcover n
  have hsum (n : ℕ) : (∑' i : ι n, ediam (S n i)^(2:ℝ)) ≤ 4096*K*μ O := by
    simpa only [S,ι,ENNReal.rpow_two,ENNReal.tsum_sigma'] using hcost n
  have ht : Tendsto (fun n => ENNReal.ofReal (8*s n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hst)
  have hh := Measure.hausdorffMeasure_le_liminf_tsum 2 A _ ht S
    (Eventually.of_forall hD) (Eventually.of_forall hcov)
  apply hh.trans
  simpa only [liminf_const] using liminf_le_liminf (f := atTop) (Eventually.of_forall hsum)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OpenGraphHausdorff ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_graph_hausdorff_le_open {A O : Set GraphSpace} (hO : IsOpen O) (hAO : A ⊆ O)
    (μ : Measure GraphSpace) (K : ℝ≥0∞)
    (hlocal : ∀ s, 0 < s → ∀ x ∈ A, ∃ T : ℕ → Set GraphSpace,
      A ∩ closedBall x s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤ K*μ (closedBall x (4*s))) :
    (μH[2] : Measure GraphSpace) A ≤ 4096*K*μ O := by
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  let B : ℕ → Set GraphSpace := fun n => Subtype.val '' compactCovering O n
  have hB (n : ℕ) : IsCompact (B n) :=
    (isCompact_compactCovering O n).image continuous_subtype_val
  have hBO (n : ℕ) : B n ⊆ O := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hmB : Monotone B := fun _ _ h => image_mono (compactCovering_subset O h)
  have hcap (n : ℕ) : (μH[2] : Measure GraphSpace) (A ∩ B n) ≤ 4096*K*μ O := by
    obtain ⟨ε,hε,hεO⟩ := (hB n).exists_cthickening_subset_open hO (hBO n)
    apply uniform_graph_hausdorff_le μ K (show 0 < ε/4 by positivity)
    · intro x hx
      have hh : closedBall x (4*(ε/4)) ⊆ cthickening ε (B n) := by
        simpa only [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using
          (closedBall_subset_cthickening hx.2 ε)
      exact hh.trans hεO
    · intro s hs _ x hx
      obtain ⟨T,hT,hD,hC⟩ := hlocal s hs x hx.1
      exact ⟨T,(inter_subset_inter_left _ inter_subset_left).trans hT,hD,hC⟩
  have hcover : (⋃ n, A ∩ B n) = A := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hAO hx⟩ : O)
    exact mem_iUnion.mpr ⟨n,hx,⟨⟨x,hAO hx⟩,hn,rfl⟩⟩
  have hm : Monotone (fun n => A ∩ B n) := fun _ _ h _ hx => ⟨hx.1,hmB h hx.2⟩
  rw [← hcover,hm.measure_iUnion]
  exact iSup_le hcap
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GraphHausdorffDomination ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma graph_hausdorff_le_of_local_covers {A : Set GraphSpace}
    (μ : Measure GraphSpace) [μ.OuterRegular] (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hlocal : ∀ s, 0 < s → ∀ x ∈ A, ∃ T : ℕ → Set GraphSpace,
      A ∩ closedBall x s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤ K*μ (closedBall x (4*s))) :
    (μH[2] : Measure GraphSpace) A ≤ 4096*K*μ A := by
  by_cases hK0 : K = 0
  · simpa only [hK0,mul_zero,zero_mul] using
      local_graph_hausdorff_le_open isOpen_univ (subset_univ A) μ K hlocal
  · have hc0 : (4096:ℝ≥0∞)*K ≠ 0 := mul_ne_zero (by norm_num) hK0
    have hct : (4096:ℝ≥0∞)*K ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hK
    rw [A.measure_eq_iInf_isOpen μ]
    simp_rw [ENNReal.mul_iInf_of_ne hc0 hct]
    exact le_iInf fun O => le_iInf fun hAO => le_iInf fun hO =>
      local_graph_hausdorff_le_open hO hAO μ K hlocal
lemma graph_hausdorff_zero_of_local_covers {A : Set GraphSpace}
    (μ : Measure GraphSpace) [μ.OuterRegular] (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hlocal : ∀ s, 0 < s → ∀ x ∈ A, ∃ T : ℕ → Set GraphSpace,
      A ∩ closedBall x s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤ K*μ (closedBall x (4*s)))
    (hA : μ A = 0) : (μH[2] : Measure GraphSpace) A = 0 := by
  apply le_antisymm _ bot_le
  simpa only [bot_eq_zero,hA,mul_zero] using graph_hausdorff_le_of_local_covers μ K hK hlocal
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarAffineRescale ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def planarAffineHomeomorph (a : EuclideanPlane) (s : ℝ) (hs : s ≠ 0) :
    EuclideanPlane ≃ₜ EuclideanPlane where
  toFun x := a+s • x
  invFun y := s⁻¹ • (y-a)
  left_inv x := by simp [smul_smul, hs]
  right_inv y := by simp [smul_smul, hs]
  continuous_toFun := continuous_const.add (continuous_id.const_smul s)
  continuous_invFun := (continuous_id.sub continuous_const).const_smul s⁻¹
lemma planarAffineHomeomorph_apply (a : EuclideanPlane) (s : ℝ) (hs : s ≠ 0) (x : EuclideanPlane) :
    planarAffineHomeomorph a s hs x = a+s • x := rfl
lemma planarAffineHomeomorph_symm_apply (a : EuclideanPlane) (s : ℝ) (hs : s ≠ 0) (y : EuclideanPlane) :
    (planarAffineHomeomorph a s hs).symm y = s⁻¹ • (y-a) := rfl
lemma integral_planarAffine (a : EuclideanPlane) {s : ℝ} (hs : 0 < s)
    (h : EuclideanPlane → ℝ) :
    (∫ x, h (a+s • x)) = (s^2)⁻¹ * ∫ y, h y := by
  have he := Measure.integral_comp_smul_of_nonneg (E := EuclideanPlane) volume
    (fun y => h (a+y)) s (hR := hs.le)
  calc
    _ = (s ^ Module.finrank ℝ EuclideanPlane)⁻¹ • (∫ y, h (a+y)) := he
    _ = _ := by rw [finrank_euclideanSpace_fin, integral_add_left_eq_self, smul_eq_mul]
lemma planarAffine_inverse_hasFDerivAt (a : EuclideanPlane) {s : ℝ} (hs : s ≠ 0)
    (y : EuclideanPlane) :
    HasFDerivAt (planarAffineHomeomorph a s hs).symm
      (s⁻¹ • ContinuousLinearMap.id ℝ EuclideanPlane) y :=
  ((hasFDerivAt_id y).sub_const a).const_smul s⁻¹
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AffineLpTransport ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma map_volume_planarAffine (a : EuclideanPlane) {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x : EuclideanPlane => a+s • x) volume =
      ENNReal.ofReal ((s^2)⁻¹) • volume := by
  have hm : Measurable (fun x : EuclideanPlane => s • x) := by fun_prop
  have ha : Measurable (fun x : EuclideanPlane => a+x) := by fun_prop
  rw [show (fun x : EuclideanPlane => a+s • x) =
    (fun x => a+x) ∘ (fun x => s • x) from rfl, ← Measure.map_map ha hm,
    Measure.map_addHaar_smul volume hs.ne', Measure.map_smul]
  simp only [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)),
    map_add_left_eq_self]
lemma memLp_planarAffine {F : Type*} [NormedAddCommGroup F] {f : EuclideanPlane → F}
    {p : ℝ≥0∞} (hf : MemLp f p volume) (a : EuclideanPlane) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => f (a+s • x)) p volume := by
  have h : MemLp f p (Measure.map (fun x : EuclideanPlane => a+s • x) volume) := by
    rw [map_volume_planarAffine a hs]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (by fun_prop)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakGradientAffineRescale ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma weakGradient_planarAffine {u : EuclideanPlane → ℝ} {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ) (a : EuclideanPlane) {s : ℝ} (hs : 0 < s) :
    DeGiorgi.HasWeakGrad (fun x => s • V (a+s • x)) (fun x => u (a+s • x)) univ := by
  intro i φ hφ hsφ _
  let e := planarAffineHomeomorph a s hs.ne'
  let ψ := φ ∘ e.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
  have hsψ : HasCompactSupport ψ := hsφ.comp_homeomorph e.symm
  have heq (x : EuclideanPlane) : ψ (a+s • x) = φ x := e.symm_apply_apply x |> congrArg φ
  have hd (x : EuclideanPlane) :
      fderiv ℝ ψ (a+s • x) (EuclideanSpace.single i 1) =
        s⁻¹ * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have hh := (hφ.differentiable (by simp) (e.symm (a+s • x))).hasFDerivAt.comp (a+s • x)
      (planarAffine_inverse_hasFDerivAt a hs.ne' (a+s • x))
    have h := congrArg (fun L : EuclideanPlane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hh.fderiv
    simpa only [ψ, ← planarAffineHomeomorph_apply a s hs.ne', e, Homeomorph.symm_apply_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul] using h
  have hbase := hw i ψ hψ hsψ (subset_univ _)
  simp only [Measure.restrict_univ] at hbase ⊢
  let A : EuclideanPlane → ℝ := fun y => u y * fderiv ℝ ψ y (EuclideanSpace.single i 1)
  let B : EuclideanPlane → ℝ := fun y => V y i * ψ y
  have ht : (∫ x, A (a+s • x)) = -(∫ x, B (a+s • x)) := by
    rw [integral_planarAffine a hs, integral_planarAffine a hs]
    change (s^2)⁻¹*(∫ y, u y*fderiv ℝ ψ y (EuclideanSpace.single i 1)) = _
    rw [hbase, mul_neg]
  have hA : (fun x => A (a+s • x)) = fun x => s⁻¹*(u (a+s • x)*fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    funext x
    dsimp only [A]
    rw [hd]
    ring
  have hB : (fun x => B (a+s • x)) = fun x => V (a+s • x) i * φ x := by
    funext x
    dsimp only [B]
    rw [heq]
  rw [hA, hB, integral_const_mul] at ht
  have hh := congrArg (fun t : ℝ => s*t) ht
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_neg] at hh
  have hR : (fun x => (s • V (a+s • x)) i * φ x) = fun x => s*(V (a+s • x) i * φ x) := by
    funext x
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hR, integral_const_mul]
  exact hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AffineSobolevWitness ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
public def affineSobolevWitness {u : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 u univ) (a : EuclideanPlane)
    {s : ℝ} (hs : 0 < s) :
    DeGiorgi.MemW1pWitness 2 (fun x => u (a+s • x)) univ where
  memLp := by
    simp only [Measure.restrict_univ] at *
    exact memLp_planarAffine (by simpa using W.memLp) a hs
  weakGrad := fun x => s • W.weakGrad (a+s • x)
  weakGrad_component_memLp := by
    intro i
    simp only [Measure.restrict_univ, PiLp.smul_apply, smul_eq_mul]
    exact (memLp_planarAffine (by simpa using W.weakGrad_component_memLp i) a hs).const_mul s
  isWeakGrad := weakGradient_planarAffine W.isWeakGrad a hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FixedCapacityCutoffs ===
section
open Set Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def scalarCapacityBump : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
public def spatialCapacityBump : ContDiffBump (0 : EuclideanPlane) := ⟨2,4,by norm_num,by norm_num⟩
lemma euclideanPlane_norm_le_two_of_coordinate_unit {x : EuclideanPlane}
    (hx : euclideanPlaneCoordinates x ∈ closedBall 0 1) : ‖x‖ ≤ 2 := by
  have hp : |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    simpa only [mem_closedBall, euclideanPlaneCoordinates_apply, Prod.dist_eq,
      Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_le_iff] using hx
  have he : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
  have h0 : (x 0)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg (x 0)) zero_le_one).mpr hp.1
  have h1 : (x 1)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg (x 1)) zero_le_one).mpr hp.2
  nlinarith [norm_nonneg x]
lemma scalarCapacityBump_one {t : ℝ} (ht : |t| ≤ 1) : scalarCapacityBump t = 1 := by
  apply scalarCapacityBump.one_of_mem_closedBall
  simpa only [scalarCapacityBump, mem_closedBall, Real.dist_eq, sub_zero] using ht
lemma spatialCapacityBump_one {x : EuclideanPlane}
    (hx : euclideanPlaneCoordinates x ∈ closedBall 0 1) : spatialCapacityBump x = 1 := by
  apply spatialCapacityBump.one_of_mem_closedBall
  simpa only [spatialCapacityBump, mem_closedBall, dist_zero_right] using
    euclideanPlane_norm_le_two_of_coordinate_unit hx
lemma scalarCapacityBump_zero {t : ℝ} (ht : 2 < |t|) :
    scalarCapacityBump t = 0 ∧ deriv scalarCapacityBump t = 0 := by
  have hn : t ∉ tsupport (scalarCapacityBump : ℝ → ℝ) := by
    rw [scalarCapacityBump.tsupport_eq]
    simpa only [scalarCapacityBump, mem_closedBall, Real.dist_eq, sub_zero, not_le] using ht
  exact ⟨image_eq_zero_of_notMem_tsupport hn,
    image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩
lemma spatialCapacityBump_zero {x : EuclideanPlane} (hx : 4 < ‖x‖) :
    spatialCapacityBump x = 0 ∧ fderiv ℝ spatialCapacityBump x = 0 := by
  have hn : x ∉ tsupport (spatialCapacityBump : EuclideanPlane → ℝ) := by
    rw [spatialCapacityBump.tsupport_eq]
    simpa only [spatialCapacityBump, mem_closedBall, dist_zero_right, not_le] using hx
  exact ⟨image_eq_zero_of_notMem_tsupport hn,
    image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))⟩
lemma exists_capacity_cutoff_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    (∀ t, ‖deriv scalarCapacityBump t‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ spatialCapacityBump x‖ ≤ C) := by
  obtain ⟨A,hA⟩ := ((scalarCapacityBump.contDiff : ContDiff ℝ 1 (scalarCapacityBump : ℝ → ℝ)).continuous_deriv le_rfl).bounded_above_of_compact_support
    scalarCapacityBump.hasCompactSupport.deriv
  obtain ⟨B,hB⟩ := ((spatialCapacityBump.contDiff : ContDiff ℝ 1 (spatialCapacityBump : EuclideanPlane → ℝ)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (spatialCapacityBump.hasCompactSupport.fderiv ℝ)
  exact ⟨max 0 (max A B),le_max_left _ _,
    fun t => (hA t).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x => (hB x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RescaledScalarBump ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def rescaledScalarBump (t s : ℝ) (y : ℝ) : ℝ :=
  scalarCapacityBump ((y-t)/s)
lemma rescaledScalarBump_contDiff (t s : ℝ) :
    ContDiff ℝ 1 (rescaledScalarBump t s) :=
  scalarCapacityBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const s)
lemma rescaledScalarBump_deriv (t s y : ℝ) :
    deriv (rescaledScalarBump t s) y =
      deriv scalarCapacityBump ((y-t)/s) / s := by
  have hd := ((scalarCapacityBump.contDiff : ContDiff ℝ 1
    (scalarCapacityBump : ℝ → ℝ)).differentiable one_ne_zero ((y-t)/s)).hasDerivAt.comp y
      (((hasDerivAt_id y).sub_const t).div_const s)
  have he : (scalarCapacityBump : ℝ → ℝ) ∘ (fun x => (id x-t)/s) = rescaledScalarBump t s := rfl
  rw [he] at hd
  simpa only [one_div, div_eq_mul_inv, one_mul] using hd.deriv
lemma rescaledScalarBump_unit (t s y : ℝ) : rescaledScalarBump t s y ∈ Icc 0 1 :=
  ⟨scalarCapacityBump.nonneg,scalarCapacityBump.le_one⟩
lemma rescaledScalarBump_one (t : ℝ) {s y : ℝ} (hs : 0 < s) (hy : |y-t| ≤ s) :
    rescaledScalarBump t s y = 1 := by
  apply scalarCapacityBump_one
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact hy
lemma rescaledScalarBump_zero (t : ℝ) {s y : ℝ} (hs : 0 < s) (hy : 2*s < |y-t|) :
    rescaledScalarBump t s y = 0 ∧ deriv (rescaledScalarBump t s) y = 0 := by
  have h : 2 < |(y-t)/s| := by
    rw [abs_div, abs_of_pos hs]
    exact (lt_div_iff₀ hs).mpr hy
  obtain ⟨hz,hd⟩ := scalarCapacityBump_zero h
  exact ⟨hz,by rw [rescaledScalarBump_deriv,hd,zero_div]⟩
lemma rescaledScalarBump_deriv_bound {C : ℝ}
    (hC : ∀ t, ‖deriv scalarCapacityBump t‖ ≤ C)
    (t : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ‖deriv (rescaledScalarBump t s) y‖ ≤ C/s := by
  rw [rescaledScalarBump_deriv,norm_div,Real.norm_eq_abs s,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (hC _) hs.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothScalarCutoffWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def smoothScalarCutoffWitness {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hFu : ∀ t, F t ∈ Icc 0 1)
    {C : ℝ} (hC : ∀ t, ‖deriv F t‖ ≤ C)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : HasCompactSupport η) :
    DeGiorgi.MemW1pWitness 2 (fun x => η x * F (u x)) univ := by
  let B := Classical.choose (hu.bounded_above_of_compact_support hsu)
  have hB := Classical.choose_spec (hu.bounded_above_of_compact_support hsu)
  have hub (x : EuclideanPlane) : u x ∈ Icc (-B) B := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hB x)
  let G : EuclideanPlane → EuclideanPlane := fun x =>
    WithLp.toLp 2 (fun i => deriv F (u x) * W.weakGrad x i)
  have hG (i : Fin 2) : MemLp (fun x => G x i) 2 volume := by
    change MemLp (fun x => deriv F (u x) * W.weakGrad x i) 2 volume
    apply (show MemLp (fun x => W.weakGrad x i) 2 volume by
      simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i).of_le_mul
      (c := C)
      (((hF.continuous_deriv le_rfl).comp hu).aestronglyMeasurable.mul
        (by simpa only [Measure.restrict_univ] using
          (W.weakGrad_component_memLp i).aestronglyMeasurable))
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (u x)) (norm_nonneg _)
  have hwG : DeGiorgi.HasWeakGrad G (F ∘ u) univ := by
    intro i
    exact bounded_sobolev_chain_rule_Icc W hsu hub hF i
  exact boundedCompactCutoffWitness (hF.continuous.comp hu).aestronglyMeasurable
    (fun x => hFu (u x)) hG hwG hη hsη
lemma smoothScalarCutoffWitness_gradient {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hFu : ∀ t, F t ∈ Icc 0 1)
    {C : ℝ} (hC : ∀ t, ‖deriv F t‖ ≤ C)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : HasCompactSupport η) (x : EuclideanPlane) (i : Fin 2) :
    (smoothScalarCutoffWitness hu W hsu hF hFu hC hη hsη).weakGrad x i =
      η x * (deriv F (u x) * W.weakGrad x i) +
        fderiv ℝ η x (EuclideanSpace.single i 1) * F (u x) := rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarCutoffEnergy ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
lemma scalar_cutoff_energy_algebra {u₀ u₁ d₀ d₁ a b c C : ℝ}
    (hC : 0 ≤ C) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ C) (hd₀ : |d₀| ≤ C) (hd₁ : |d₁| ≤ C) :
    (a*b)^2 + (|a*(c*u₀)+d₀*b|+|a*(c*u₁)+d₁*b|)^2 ≤
      (1+8*C^2)*(1+(|u₀|+|u₁|)^2) := by
  have hab : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hd (u d : ℝ) (hd : |d| ≤ C) : |a*(c*u)+d*b| ≤ C*|u|+C := by
    calc
      _ ≤ |a| * (|c| * |u|)+|d| * |b| := by simpa only [abs_mul] using abs_add_le (a*(c*u)) (d*b)
      _ ≤ 1*(C*|u|)+C*1 := add_le_add
        (mul_le_mul ha (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
        (mul_le_mul hd hb (abs_nonneg _) hC)
      _ = _ := by ring
  have hs : |a*(c*u₀)+d₀*b|+|a*(c*u₁)+d₁*b| ≤ C*((|u₀|+|u₁|)+2) := by
    nlinarith [hd u₀ d₀ hd₀, hd u₁ d₁ hd₁]
  have hs2 := sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg hC (by positivity)) |>.mpr hs
  have hab2 : (a*b)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg (a*b)) zero_le_one).mpr hab
  have hquad : ((|u₀|+|u₁|)+2)^2 ≤ 8*(1+(|u₀|+|u₁|)^2) := by
    nlinarith [sq_nonneg ((|u₀|+|u₁|)-2)]
  have hmul := mul_le_mul_of_nonneg_left hquad (sq_nonneg C)
  nlinarith [sq_nonneg (|u₀|+|u₁|)]
lemma smoothScalarCutoffWitness_energy {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hFu : ∀ t, F t ∈ Icc 0 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, ‖deriv F t‖ ≤ C)
    {η : EuclideanPlane → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsη : HasCompactSupport η) (hηu : ∀ x, η x ∈ Icc 0 1)
    (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ C) (x : EuclideanPlane) :
    let Q := smoothScalarCutoffWitness hu W hsu hF hFu hC hη hsη
    (η x*F (u x))^2 + (|Q.weakGrad x 0|+|Q.weakGrad x 1|)^2 ≤
      (1+8*C^2)*(1+(|W.weakGrad x 0|+|W.weakGrad x 1|)^2) := by
  dsimp only
  rw [smoothScalarCutoffWitness_gradient, smoothScalarCutoffWitness_gradient]
  have hd (i : Fin 2) : |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ C := by
    have he := (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i 1)
    simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      using he.trans (mul_le_mul_of_nonneg_right (hηd x) (norm_nonneg _))
  apply scalar_cutoff_energy_algebra hC0
  · exact abs_le.mpr ⟨by linarith [(hηu x).1], (hηu x).2⟩
  · exact abs_le.mpr ⟨by linarith [(hFu (u x)).1], (hFu (u x)).2⟩
  · exact hC (u x)
  · exact hd 0
  · exact hd 1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RescaledBandWitness ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def rescaledBandWitness {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C) :
    DeGiorgi.MemW1pWitness 2
      (fun x => spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s)) univ :=
  smoothScalarCutoffWitness
    (hu.comp (planarAffineHomeomorph a s hs.ne').continuous)
    (affineSobolevWitness W a hs)
    (hsu.comp_homeomorph (planarAffineHomeomorph a s hs.ne'))
    (rescaledScalarBump_contDiff t s) (rescaledScalarBump_unit t s)
    (rescaledScalarBump_deriv_bound hC t hs)
    spatialCapacityBump.contDiff spatialCapacityBump.hasCompactSupport
lemma rescaledBandWitness_gradient {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C)
    (x : EuclideanPlane) (i : Fin 2) :
    (rescaledBandWitness hu W hsu a t hs hC).weakGrad x i =
      spatialCapacityBump x *
        (deriv scalarCapacityBump ((u (a+s • x)-t)/s) * W.weakGrad (a+s • x) i) +
      fderiv ℝ spatialCapacityBump x (EuclideanSpace.single i 1) *
        scalarCapacityBump ((u (a+s • x)-t)/s) := by
  change spatialCapacityBump x *
      (deriv (rescaledScalarBump t s) (u (a+s • x)) * (s • W.weakGrad (a+s • x)) i) +
      fderiv ℝ spatialCapacityBump x (EuclideanSpace.single i 1) *
        rescaledScalarBump t s (u (a+s • x)) = _
  rw [rescaledScalarBump_deriv, PiLp.smul_apply, smul_eq_mul]
  dsimp only [rescaledScalarBump]
  field_simp [hs.ne']
lemma rescaledBandWitness_one {u : EuclideanPlane → ℝ}
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s) {x : EuclideanPlane}
    (hx : euclideanPlaneCoordinates x ∈ Metric.closedBall 0 1)
    (hu : |u (a+s • x)-t| ≤ s) :
    spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s) = 1 := by
  rw [spatialCapacityBump_one hx]
  exact one_mul _ |>.trans (rescaledScalarBump_one t hs hu)
lemma rescaledBandWitness_zero {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C) {x : EuclideanPlane}
    (hx : 4 < ‖x‖ ∨ 2*s < |u (a+s • x)-t|) :
    spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s) = 0 ∧
      (rescaledBandWitness hu W hsu a t hs hC).weakGrad x = 0 := by
  rcases hx with hx | hx
  · obtain ⟨hz,hd⟩ := spatialCapacityBump_zero hx
    refine ⟨by rw [hz,zero_mul],?_⟩
    ext i
    simp only [rescaledBandWitness_gradient, hz, hd, zero_apply,
      zero_mul, add_zero, PiLp.zero_apply]
  · have hlarge : 2 < |(u (a+s • x)-t)/s| := by
      rw [abs_div, abs_of_pos hs]
      exact (lt_div_iff₀ hs).mpr hx
    obtain ⟨hz,hd⟩ := scalarCapacityBump_zero hlarge
    refine ⟨by rw [hz,mul_zero],?_⟩
    ext i
    simp only [rescaledBandWitness_gradient, hz, hd, mul_zero, zero_mul,
      add_zero, PiLp.zero_apply]
lemma rescaledBandWitness_energy {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C)
    (hηd : ∀ y, ‖fderiv ℝ spatialCapacityBump y‖ ≤ C) (x : EuclideanPlane) :
    let Q := rescaledBandWitness hu W hsu a t hs hC
    (spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s))^2 +
      (|Q.weakGrad x 0|+|Q.weakGrad x 1|)^2 ≤
      ({y : EuclideanPlane | ‖y‖ ≤ 4 ∧ |u (a+s • y)-t| ≤ 2*s}).indicator
        (fun y => (1+8*C^2)*(1+(|W.weakGrad (a+s • y) 0|+|W.weakGrad (a+s • y) 1|)^2)) x := by
  dsimp only
  by_cases hx : x ∈ {y : EuclideanPlane | ‖y‖ ≤ 4 ∧ |u (a+s • y)-t| ≤ 2*s}
  · rw [indicator_of_mem hx]
    rw [rescaledBandWitness_gradient, rescaledBandWitness_gradient]
    have hd (i : Fin 2) : |fderiv ℝ spatialCapacityBump x (EuclideanSpace.single i 1)| ≤ C := by
      have he := (fderiv ℝ spatialCapacityBump x).le_opNorm (EuclideanSpace.single i 1)
      simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        using he.trans (mul_le_mul_of_nonneg_right (hηd x) (norm_nonneg _))
    apply scalar_cutoff_energy_algebra hC0
    · exact abs_le.mpr ⟨by linarith [spatialCapacityBump.nonneg (x := x)],
        spatialCapacityBump.le_one⟩
    · exact abs_le.mpr ⟨by linarith [scalarCapacityBump.nonneg (x := (u (a+s • x)-t)/s)],
        scalarCapacityBump.le_one⟩
    · exact hC _
    · exact hd 0
    · exact hd 1
  · rw [indicator_of_notMem hx]
    have hh : 4 < ‖x‖ ∨ 2*s < |u (a+s • x)-t| := by
      simpa only [mem_ofPred_eq, not_and_or, not_le] using hx
    obtain ⟨hz,hg⟩ := rescaledBandWitness_zero hu W hsu a t hs hC hh
    simp only [hz, hg, PiLp.zero_apply, abs_zero, zero_add, zero_pow (by decide : 2 ≠ 0), le_rfl]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AffineLIntegral ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma lintegral_planarAffine (a : EuclideanPlane) {s : ℝ} (hs : 0 < s)
    (f : EuclideanPlane → ℝ≥0∞) :
    (∫⁻ x, f (a+s • x)) = ENNReal.ofReal ((s^2)⁻¹) * ∫⁻ y, f y := by
  have he := (planarAffineHomeomorph a s hs.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map (μ := volume) f
  change (∫⁻ y, f y ∂Measure.map (fun x : EuclideanPlane => a+s • x) volume) =
    ∫⁻ x, f (a+s • x) at he
  rw [← he, map_volume_planarAffine a hs, lintegral_smul_measure, smul_eq_mul]
lemma scaled_lintegral_planarAffine (a : EuclideanPlane) {s : ℝ} (hs : 0 < s)
    (f : EuclideanPlane → ℝ≥0∞) :
    ENNReal.ofReal (s^2) * (∫⁻ x, f (a+s • x)) = ∫⁻ y, f y := by
  rw [lintegral_planarAffine a hs, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg s), mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'),
    ENNReal.ofReal_one, one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AverageSquareBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma sq_average_le_average_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NeZero μ] {g : X → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x => g x^2) μ) :
    (⨍ x, g x ∂μ)^2 ≤ ⨍ x, g x^2 ∂μ := by
  let a := ⨍ x, g x ∂μ
  have hp : (fun x => (g x-a)^2) = (fun x => g x^2-(2*a)*g x+a^2) := by
    funext x
    ring
  have hn : 0 ≤ (⨍ x, (g x-a)^2 ∂μ) := average_nonneg (fun x => sq_nonneg (g x-a))
  have he1 := average_add (hg2.sub (hg.const_mul (2*a)))
    (integrable_const (a^2) : Integrable (fun _ : X => a^2) μ)
  have he2 := average_sub hg2 (hg.const_mul (2*a))
  simp only [Pi.add_apply, Pi.sub_apply] at he1 he2
  rw [hp, he1, he2, average_const_mul, average_const] at hn
  dsimp only [a] at hn
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SquarePoincareEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_partial_coordinate_memLp {V : EuclideanPlane → EuclideanPlane}
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (i : Fin 2) :
    MemLp (fun p => V (euclideanPlaneCoordinates.symm p) i) 2 (volume.restrict K) := by
  have hKC := hK.image euclideanPlaneCoordinates.symm.continuous
  obtain ⟨R,hR⟩ := hKC.isBounded.subset_ball 0
  have hi := (hLp R i).mono_measure (Measure.restrict_mono hR le_rfl)
  have hP := euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage hKC.measurableSet
  have hpre : euclideanPlaneCoordinates.symm ⁻¹' (euclideanPlaneCoordinates.symm '' K) = K :=
    Set.preimage_image_eq K euclideanPlaneCoordinates.symm.injective
  rw [hpre] at hP
  exact hi.comp_measurePreserving hP
lemma locally_sobolev_square_oscillation_sq {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (⨍ p in coordinateSquare c r, |u (euclideanPlaneCoordinates.symm p)-
      squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c r|)^2 ≤
    ∫ p in coordinateSquare c r,
      (|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2 := by
  let G := fun p => |V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|
  let μ := volume.restrict (coordinateSquare c r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (coordinateSquare_compact c r).measure_lt_top.ne
  let : NeZero μ := ⟨by simpa [μ] using coordinateSquare_volume_ne_zero c hr⟩
  have hG : MemLp G 2 μ :=
    (local_partial_coordinate_memLp hLp (coordinateSquare_compact c r) 0).norm.add
      (local_partial_coordinate_memLp hLp (coordinateSquare_compact c r) 1).norm
  have hsq := sq_average_le_average_sq (hG.integrable (by norm_num))
    ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG)
  have hP := locally_sobolev_square_poincare hu hw hLp c hr
  have hA : 0 ≤ ⨍ p in coordinateSquare c r, |u (euclideanPlaneCoordinates.symm p)-
      squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c r| :=
    average_nonneg (fun _ => abs_nonneg _)
  have hle := pow_le_pow_left₀ hA hP 2
  calc
    _ ≤ (2*r)^2 * (⨍ p, G p ∂μ)^2 := by simpa only [mul_pow] using hle
    _ ≤ (2*r)^2 * (⨍ p, G p^2 ∂μ) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by
      rw [average_eq, show μ.real univ = 4*r^2 by
        change (volume.restrict (coordinateSquare c r)).real univ = 4*r^2
        rw [measureReal_restrict_apply_univ, coordinateSquare_real_volume c hr.le], smul_eq_mul]
      dsimp only [μ, G]
      field_simp [hr.ne']
      ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevEnergyMeasure ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def coordinateSobolevEnergy (V : EuclideanPlane → EuclideanPlane) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal
    ((|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2))
lemma coordinateSobolevEnergy_square (V : EuclideanPlane → EuclideanPlane)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (c : ℝ × ℝ) (r : ℝ) :
    coordinateSobolevEnergy V (coordinateSquare c r) = ENNReal.ofReal
      (∫ p in coordinateSquare c r,
        (|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2) := by
  have hG := (local_partial_coordinate_memLp hLp (coordinateSquare_compact c r) 0).norm.add
    (local_partial_coordinate_memLp hLp (coordinateSquare_compact c r) 1).norm
  rw [coordinateSobolevEnergy, withDensity_apply _ (coordinateSquare_compact c r).measurableSet]
  exact (ofReal_integral_eq_lintegral_ofReal hG.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCapacityMass ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma sobolev_capacity_mass {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (huL2 : MemLp (fun p => u (euclideanPlaneCoordinates.symm p)) 2 volume)
    (V : EuclideanPlane → EuclideanPlane) :
    ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
        coordinateSobolevEnergy V univ =
      ∫⁻ x, ENNReal.ofReal ((u x)^2+(|V x 0|+|V x 1|)^2) := by
  have hi := ofReal_integral_eq_lintegral_ofReal huL2.integrable_sq
    (Eventually.of_forall fun p => sq_nonneg (u (euclideanPlaneCoordinates.symm p)))
  rw [hi, coordinateSobolevEnergy, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← euclideanPlaneCoordinates_symm_measurePreserving.lintegral_comp_emb
    euclideanPlaneCoordinates.symm.toHomeomorph.measurableEmbedding
    (fun x => ENNReal.ofReal ((u x)^2+(|V x 0|+|V x 1|)^2))]
  simp only [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (lintegral_add_left
    (ENNReal.measurable_ofReal.comp ((hu.comp euclideanPlaneCoordinates.symm.continuous).pow 2).measurable)
    _).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RescaledBandEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma rescaled_band_set (u : EuclideanPlane → ℝ) (a : EuclideanPlane) (t : ℝ)
    {s : ℝ} (hs : 0 < s) (x : EuclideanPlane) :
    (‖a+s • x-a‖ ≤ 4*s ∧ |u (a+s • x)-t| ≤ 2*s) ↔
      (‖x‖ ≤ 4 ∧ |u (a+s • x)-t| ≤ 2*s) := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  constructor <;> intro h
  · exact ⟨by nlinarith [h.1],h.2⟩
  · exact ⟨by nlinarith [h.1],h.2⟩
lemma rescaled_band_energy_payment {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C)
    (hηd : ∀ y, ‖fderiv ℝ spatialCapacityBump y‖ ≤ C) :
    let w := fun x => spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s)
    let Q := rescaledBandWitness hu W hsu a t hs hC
    ENNReal.ofReal (s^2) *
      (ENNReal.ofReal (∫ p, (w (euclideanPlaneCoordinates.symm p))^2) +
        coordinateSobolevEnergy Q.weakGrad univ) ≤
      ENNReal.ofReal (1+8*C^2) *
        ∫⁻ y in {y : EuclideanPlane | ‖y-a‖ ≤ 4*s ∧ |u y-t| ≤ 2*s},
          ENNReal.ofReal (1+(|W.weakGrad y 0|+|W.weakGrad y 1|)^2) := by
  dsimp only
  let w := fun x => spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s)
  let Q := rescaledBandWitness hu W hsu a t hs hC
  have hw : Continuous w := spatialCapacityBump.continuous.mul
    (scalarCapacityBump.continuous.comp
      ((hu.comp (planarAffineHomeomorph a s hs.ne').continuous).sub continuous_const |>.div_const s))
  have hLp : MemLp (fun p => w (euclideanPlaneCoordinates.symm p)) 2 volume :=
    (show MemLp w 2 volume by simpa only [Measure.restrict_univ] using Q.memLp).comp_measurePreserving
      euclideanPlaneCoordinates_symm_measurePreserving
  rw [sobolev_capacity_mass hw hLp Q.weakGrad]
  let S := {y : EuclideanPlane | ‖y-a‖ ≤ 4*s ∧ |u y-t| ≤ 2*s}
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_id.sub continuous_const |>.norm) continuous_const).measurableSet.inter
      (isClosed_le ((hu.sub continuous_const).abs) continuous_const).measurableSet
  let g := fun y => ENNReal.ofReal (1+8*C^2) *
    ENNReal.ofReal (1+(|W.weakGrad y 0|+|W.weakGrad y 1|)^2)
  have hbound (x : EuclideanPlane) :
      ENNReal.ofReal ((w x)^2+(|Q.weakGrad x 0|+|Q.weakGrad x 1|)^2) ≤
        S.indicator g (a+s • x) := by
    have he := ENNReal.ofReal_le_ofReal (rescaledBandWitness_energy hu W hsu a t hs hC0 hC hηd x)
    by_cases hx : x ∈ {y : EuclideanPlane | ‖y‖ ≤ 4 ∧ |u (a+s • y)-t| ≤ 2*s}
    · have hy : a+s • x ∈ S := (rescaled_band_set u a t hs x).mpr hx
      rw [indicator_of_mem hy]
      simp only [indicator_of_mem hx] at he
      rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 1+8*C^2 by positivity)] at he
      exact he
    · have hy : a+s • x ∉ S := fun h => hx ((rescaled_band_set u a t hs x).mp h)
      rw [indicator_of_notMem hy]
      simpa only [indicator_of_notMem hx, ENNReal.ofReal_zero, w, Q] using he
  calc
    _ ≤ ENNReal.ofReal (s^2) * ∫⁻ x, S.indicator g (a+s • x) :=
      mul_le_mul' le_rfl (lintegral_mono hbound)
    _ = ∫⁻ y, S.indicator g y := scaled_lintegral_planarAffine a hs _
    _ = _ := by
      rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevGraphEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def sobolevGraph (u : EuclideanPlane → ℝ) (x : EuclideanPlane) : (ℝ × ℝ) × ℝ :=
  (euclideanPlaneCoordinates x,u x)
public def sobolevGraphEnergy (u : EuclideanPlane → ℝ) (V : EuclideanPlane → EuclideanPlane) :
    Measure ((ℝ × ℝ) × ℝ) :=
  Measure.map (sobolevGraph u)
    (volume.withDensity (fun x => ENNReal.ofReal (1+(|V x 0|+|V x 1|)^2)))
lemma sobolevGraph_continuous {u : EuclideanPlane → ℝ} (hu : Continuous u) :
    Continuous (sobolevGraph u) := euclideanPlaneCoordinates.continuous.prodMk hu
lemma sobolev_graph_band_energy_le_ball {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (V : EuclideanPlane → EuclideanPlane) (a : EuclideanPlane) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ y in {y : EuclideanPlane | ‖y-a‖ ≤ 4*s ∧ |u y-t| ≤ 2*s},
      ENNReal.ofReal (1+(|V y 0|+|V y 1|)^2)) ≤
      sobolevGraphEnergy u V (closedBall (euclideanPlaneCoordinates a,t) (4*s)) := by
  rw [sobolevGraphEnergy, Measure.map_apply (sobolevGraph_continuous hu).measurable
    isClosed_closedBall.measurableSet,
    withDensity_apply _ (isClosed_closedBall.preimage (sobolevGraph_continuous hu)).measurableSet]
  apply lintegral_mono_set
  intro y hy
  change dist (euclideanPlaneCoordinates y,u y) (euclideanPlaneCoordinates a,t) ≤ 4*s
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have h := euclideanPlaneCoordinates_lipschitz.dist_le_mul y a
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using h.trans (by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hy.1)
  · rw [Real.dist_eq]
    exact hy.2.trans (by linarith)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevGraphEnergyRegular ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma sobolevGraph_injective (u : EuclideanPlane → ℝ) : Injective (sobolevGraph u) := by
  intro x y h
  exact euclideanPlaneCoordinates.injective (congrArg Prod.fst h)
lemma sobolevGraphEnergy_finiteOnCompacts {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) :
    IsFiniteMeasureOnCompacts (sobolevGraphEnergy u W.weakGrad) := by
  constructor
  intro K hK
  have hS : IsCompact (euclideanPlaneCoordinates.symm '' (Prod.fst '' K)) :=
    (hK.image continuous_fst).image euclideanPlaneCoordinates.symm.continuous
  have hpre : IsCompact (sobolevGraph u ⁻¹' K) := by
    apply hS.of_isClosed_subset (hK.isClosed.preimage (sobolevGraph_continuous hu))
    intro x hx
    exact ⟨euclideanPlaneCoordinates x,⟨sobolevGraph u x,hx,rfl⟩,
      euclideanPlaneCoordinates.symm_apply_apply x⟩
  have hG : MemLp (fun x => |W.weakGrad x 0|+|W.weakGrad x 1|) 2 volume := by
    exact (show MemLp (fun x => W.weakGrad x 0) 2 volume by
      simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp 0).norm.add
      (show MemLp (fun x => W.weakGrad x 1) 2 volume by
        simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp 1).norm
  let : IsFiniteMeasure (volume.restrict (sobolevGraph u ⁻¹' K)) :=
    isFiniteMeasure_restrict.mpr hpre.measure_lt_top.ne
  have hi : IntegrableOn (fun x => 1+(|W.weakGrad x 0|+|W.weakGrad x 1|)^2)
      (sobolevGraph u ⁻¹' K) :=
    (integrable_const 1).add hG.integrable_sq.integrableOn
  rw [sobolevGraphEnergy,Measure.map_apply (sobolevGraph_continuous hu).measurable hK.measurableSet,
    withDensity_apply _ hpre.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_lt_top
lemma sobolevGraphEnergy_outerRegular {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) :
    (sobolevGraphEnergy u W.weakGrad).OuterRegular := by
  let : IsFiniteMeasureOnCompacts (sobolevGraphEnergy u W.weakGrad) :=
    sobolevGraphEnergy_finiteOnCompacts hu W
  infer_instance
lemma sobolevGraphEnergy_null {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (V : EuclideanPlane → EuclideanPlane) {E : Set EuclideanPlane}
    (hE : MeasurableSet E) (hnull : volume E = 0) :
    sobolevGraphEnergy u V (sobolevGraph u '' E) = 0 := by
  have hm := (sobolevGraph_continuous hu).measurableEmbedding (sobolevGraph_injective u)
  rw [sobolevGraphEnergy,Measure.map_apply hm.measurable (hm.measurableSet_image' hE),
    Set.preimage_image_eq _ (sobolevGraph_injective u)]
  exact withDensity_absolutelyContinuous volume _ hnull
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.GraphCylinderCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma graph_cover_of_base_balls {U : Set (ℝ × ℝ)} (hU : U.Countable)
    (r : (ℝ × ℝ) → ℝ) {R : ℝ} (hR : 0 < R)
    (hr : ∀ x ∈ U, 0 < r x ∧ r x ≤ 4*R)
    {A : Set (ℝ × ℝ)} (hcover : A ⊆ ⋃ x : U, closedBall (x : ℝ × ℝ) (r x))
    (f : (ℝ × ℝ) → ℝ) (t : ℝ) (hband : ∀ x ∈ A, f x ∈ Icc (t-R) (t+R)) :
    ∃ (N : U → ℕ) (T : (x : U) → Fin (N x) → Set ((ℝ × ℝ) × ℝ)),
      (fun x => (x,f x)) '' A ⊆ ⋃ x : U, ⋃ j : Fin (N x), T x j ∧
      (∀ x j, ediam (T x j) ≤ ENNReal.ofReal (8*R)) ∧
      (∑' x : U, ∑' j : Fin (N x), ediam (T x j)^2) ≤
        32*ENNReal.ofReal R * ∑' x : U, ENNReal.ofReal (r x) := by
  have : Countable U := hU.to_subtype
  choose N T hT hdiam hcost using fun x : U =>
    vertical_cylinder_cover (x : ℝ × ℝ) t (hr x x.property).1 hR (hr x x.property).2
  refine ⟨N,T,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hx)
    have htmem : (x,f x) ∈ ⋃ j, T y j := hT y ⟨hy,hband x hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp htmem
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨j,hj⟩⟩
  · intro x j
    exact (hdiam x j).trans (ENNReal.ofReal_le_ofReal (by linarith [(hr x x.property).2]))
  · have hbound (x : U) : (∑' j : Fin (N x), ediam (T x j)^2) ≤
        32*ENNReal.ofReal R*ENNReal.ofReal (r x) := by
      calc
        _ ≤ ∑' _j : Fin (N x), (ENNReal.ofReal (2*r x))^2 :=
          ENNReal.tsum_le_tsum (fun j => pow_le_pow_left' (hdiam x j) 2)
        _ = ENNReal.ofReal ((N x : ℝ)*(2*r x)^2) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg (N x)),
            ENNReal.ofReal_pow (mul_nonneg (by norm_num) (hr x x.property).1.le)]
          simp
        _ ≤ ENNReal.ofReal (32*R*r x) := ENNReal.ofReal_le_ofReal (hcost x)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          norm_num
    exact (ENNReal.tsum_le_tsum hbound).trans_eq ENNReal.tsum_mul_left
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SquareQuarterOscillation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma squareAverage_quartering {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    |squareAverage f c r-squareAverage f c (r/4)| ≤
      16*(⨍ p in coordinateSquare c r, |f p-squareAverage f c r|) := by
  rw [abs_sub_comm]
  apply abs_average_sub_average_le_oscillation
    (closedBall_subset_closedBall (by linarith))
    (coordinateSquare_volume_ne_zero c (by positivity))
    (coordinateSquare_compact c r).measure_lt_top.ne
    (hf.continuousOn.integrableOn_compact (coordinateSquare_compact c r))
  change volume.real (coordinateSquare c r) ≤ 16*volume.real (coordinateSquare c (r/4))
  rw [coordinateSquare_real_volume c hr.le,
    coordinateSquare_real_volume c (show 0 ≤ r/4 by positivity)]
  nlinarith
lemma square_point_average_bound_quarters {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (c : ℝ × ℝ) {r K : ℝ} (hr : 0 < r)
    (hosc : ∀ n : ℕ, (⨍ p in coordinateSquare c (r*(1/4:ℝ)^n),
      |f p-squareAverage f c (r*(1/4:ℝ)^n)|) ≤ K*(1/2:ℝ)^n) :
    |f c-squareAverage f c r| ≤ 32*K := by
  have hpos (n : ℕ) : 0 < r*(1/4:ℝ)^n := mul_pos hr (pow_pos (by norm_num) n)
  have hlim : Tendsto (fun n : ℕ => r*(1/4:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) < 1)).const_mul r
  have hstep (n : ℕ) : dist (squareAverage f c (r*(1/4:ℝ)^n))
      (squareAverage f c (r*(1/4:ℝ)^(n+1))) ≤ (16*K)*(1/2:ℝ)^n := by
    have he : r*(1/4:ℝ)^(n+1) = (r*(1/4:ℝ)^n)/4 := by rw [pow_succ]; ring
    rw [he, Real.dist_eq]
    calc
      _ ≤ 16*(⨍ p in coordinateSquare c (r*(1/4:ℝ)^n),
          |f p-squareAverage f c (r*(1/4:ℝ)^n)|) := squareAverage_quartering hf c (hpos n)
      _ ≤ 16*(K*(1/2:ℝ)^n) := mul_le_mul_of_nonneg_left (hosc n) (by norm_num)
      _ = _ := by ring
  have hb := dist_le_of_le_geometric_of_tendsto₀ (1/2:ℝ) (16*K) (by norm_num)
    hstep (squareAverage_tendsto hf c hpos hlim)
  simpa only [pow_zero, mul_one, Real.dist_eq, abs_sub_comm] using
    (show dist (squareAverage f c (r*(1/4:ℝ)^0)) (f c) ≤ 32*K by
      convert hb using 1
      ring)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCapacityScale ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_capacity_scale {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (c : ℝ × ℝ) (hc : 1 ≤ u (euclideanPlaneCoordinates.symm c))
    (hmean : |squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1| ≤ 1/2) :
    ∃ n : ℕ, (1/128:ℝ)^2 * (1/4:ℝ)^n ≤
      ∫ p in coordinateSquare c ((1/4:ℝ)^n),
        (|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2 := by
  by_contra! hn
  have hosc (n : ℕ) :
      (⨍ p in coordinateSquare c (1*(1/4:ℝ)^n),
        |u (euclideanPlaneCoordinates.symm p)-
          squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c (1*(1/4:ℝ)^n)|) ≤
        (1/128:ℝ)*(1/2:ℝ)^n := by
    have he := locally_sobolev_square_oscillation_sq hu hw hLp c
      (pow_pos (by norm_num : (0:ℝ)<1/4) n)
    have hp : ((1/2:ℝ)^n)^2 = (1/4:ℝ)^n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    have hb : 0 ≤ (1/128:ℝ)*(1/2:ℝ)^n := by positivity
    simp only [one_mul]
    nlinarith [hn n]
  have hpoint := square_point_average_bound_quarters
    (hu.comp euclideanPlaneCoordinates.symm.continuous) c (by norm_num : (0:ℝ)<1) hosc
  have hmean' := (le_abs_self (squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1)).trans hmean
  have hl := le_abs_self (u (euclideanPlaneCoordinates.symm c)-
    squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1)
  change |u (euclideanPlaneCoordinates.symm c)-
    squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1| ≤ 32*(1/128:ℝ) at hpoint
  norm_num at hpoint
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCapacityCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_lengthContent_le {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {A : Set (ℝ × ℝ)} (hA : ∀ c ∈ A, 1 ≤ u (euclideanPlaneCoordinates.symm c))
    (hmean : ∀ c ∈ A,
      |squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1| ≤ 1/2) :
    lengthContent A ≤ 131072 * coordinateSobolevEnergy V univ := by
  classical
  choose n hn using fun c : A => locally_sobolev_capacity_scale hu hw hLp c (hA c c.property)
    (hmean c c.property)
  let r : (ℝ × ℝ) → ℝ := fun c => if hc : c ∈ A then (1/4:ℝ)^(n ⟨c,hc⟩) else 1
  have hr : ∀ c ∈ A, 0 < r c := by
    intro c hc
    simp only [r, dif_pos hc]
    positivity
  have hb : ∀ c ∈ A, r c ≤ 1 := by
    intro c hc
    simp only [r, dif_pos hc]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpay : ∀ c ∈ A, ENNReal.ofReal (r c) ≤
      16384 * coordinateSobolevEnergy V (closedBall c (r c)) := by
    intro c hc
    let E := ∫ p in coordinateSquare c (r c),
      (|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2
    have he : (1/128:ℝ)^2*r c ≤ E := by
      simpa only [r, dif_pos hc, E] using hn ⟨c,hc⟩
    have hh : r c ≤ 16384*E := by nlinarith
    have hm := coordinateSobolevEnergy_square V hLp c (r c)
    change coordinateSobolevEnergy V (closedBall c (r c)) = ENNReal.ofReal E at hm
    calc
      ENNReal.ofReal (r c) ≤ ENNReal.ofReal (16384*E) := ENNReal.ofReal_le_ofReal hh
      _ = 16384 * ENNReal.ofReal E := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = _ := by rw [hm]
  have h := lengthContent_le_of_energy_payment hr hb (coordinateSobolevEnergy V) 16384 hpay
  norm_num at h ⊢
  exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SquareAverageL2 ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma abs_unitSquareAverage_le_half {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hsmall : (∫ p, f p^2) ≤ 1) (c : ℝ × ℝ) :
    |squareAverage f c 1| ≤ 1/2 := by
  let μ := volume.restrict (coordinateSquare c 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (coordinateSquare_compact c 1).measure_lt_top.ne
  let : NeZero μ := ⟨by
    simpa [μ] using coordinateSquare_volume_ne_zero c (by norm_num)⟩
  have hfm : MemLp f 2 μ := hf.mono_measure Measure.restrict_le_self
  have hJ := sq_average_le_average_sq (hfm.integrable (by norm_num)) hfm.integrable_sq
  have hglobal : (∫ p, f p^2 ∂μ) ≤ 1 :=
    (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun p => sq_nonneg (f p))
      hf.integrable_sq).trans hsmall
  have hm : μ.real univ = 4 := by
    change (volume.restrict (coordinateSquare c 1)).real univ = 4
    rw [measureReal_restrict_apply_univ, coordinateSquare_real_volume c (by norm_num)]
    norm_num
  have havg2 : (⨍ p, f p^2 ∂μ) = (4:ℝ)⁻¹*(∫ p, f p^2 ∂μ) := by
    rw [average_eq, hm, smul_eq_mul]
  rw [havg2] at hJ
  change (squareAverage f c 1)^2 ≤ _ at hJ
  nlinarith [sq_abs (squareAverage f c 1), abs_nonneg (squareAverage f c 1)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevLengthCapacity ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_unit_length_capacity {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (huL2 : MemLp (fun p => u (euclideanPlaneCoordinates.symm p)) 2 volume)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ closedBall 0 1)
    (hone : ∀ c ∈ A, 1 ≤ u (euclideanPlaneCoordinates.symm c)) :
    lengthContent A ≤ 131072 *
      (ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
        coordinateSobolevEnergy V univ) := by
  by_cases hs : (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) ≤ 1
  · exact (locally_sobolev_lengthContent_le hu hw hLp hone
      (fun c _ => abs_unitSquareAverage_le_half huL2 hs c)).trans
        (mul_le_mul' le_rfl (le_add_of_nonneg_left (by positivity)))
  · have hb : lengthContent A ≤ 2 := by
      apply (measure_mono hA).trans
      simpa using lengthContent_closedBall_le (0 : ℝ × ℝ) 1
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) := by
      exact_mod_cast (ENNReal.ofReal_le_ofReal (le_of_not_ge hs))
    have h2 : (2 : ℝ≥0∞) ≤ 131072 *
        (ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
          coordinateSobolevEnergy V univ) := by
      calc
        2 ≤ (131072 : ℝ≥0∞) := by norm_num
        _ = 131072*1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' le_rfl (h1.trans (le_add_of_nonneg_right (by positivity)))
    exact hb.trans h2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCapacityBallCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_unit_ball_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (huL2 : MemLp (fun p => u (euclideanPlaneCoordinates.symm p)) 2 volume)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ closedBall 0 1)
    (hone : ∀ c ∈ A, 1 ≤ u (euclideanPlaneCoordinates.symm c)) :
    ∃ (U : Set (ℝ × ℝ)) (r : (ℝ × ℝ) → ℝ), U.Countable ∧
      (∀ x ∈ U, 0 < r x ∧ r x ≤ 4) ∧
      A ⊆ ⋃ x : U, closedBall (x : ℝ × ℝ) (r x) ∧
      (∑' x : U, ENNReal.ofReal (r x)) ≤ 131072 *
        (ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
          coordinateSobolevEnergy V univ) := by
  classical
  by_cases hs : (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) ≤ 1
  · have hmean (c : ℝ × ℝ) :
        |squareAverage (fun p => u (euclideanPlaneCoordinates.symm p)) c 1| ≤ 1/2 :=
      abs_unitSquareAverage_le_half huL2 hs c
    choose n hn using fun c : A => locally_sobolev_capacity_scale hu hw hLp c (hone c c.property) (hmean c)
    let r : (ℝ × ℝ) → ℝ := fun c => if hc : c ∈ A then (1/4:ℝ)^(n ⟨c,hc⟩) else 1
    have hr : ∀ c ∈ A, 0 < r c := by
      intro c hc
      simp only [r, dif_pos hc]
      positivity
    have hb : ∀ c ∈ A, r c ≤ 1 := by
      intro c hc
      simp only [r, dif_pos hc]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hpay : ∀ c ∈ A, ENNReal.ofReal (r c) ≤
        16384 * coordinateSobolevEnergy V (closedBall c (r c)) := by
      intro c hc
      let E := ∫ p in coordinateSquare c (r c),
        (|V (euclideanPlaneCoordinates.symm p) 0|+|V (euclideanPlaneCoordinates.symm p) 1|)^2
      have he : (1/128:ℝ)^2*r c ≤ E := by
        simpa only [r, dif_pos hc, E] using hn ⟨c,hc⟩
      have hh : r c ≤ 16384*E := by nlinarith
      have hm := coordinateSobolevEnergy_square V hLp c (r c)
      change coordinateSobolevEnergy V (closedBall c (r c)) = ENNReal.ofReal E at hm
      calc
        ENNReal.ofReal (r c) ≤ ENNReal.ofReal (16384*E) := ENNReal.ofReal_le_ofReal hh
        _ = 16384*ENNReal.ofReal E := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ = _ := by rw [hm]
    obtain ⟨U,hUA,hUc,hcover,hcost⟩ := energy_ball_cover hr hb (coordinateSobolevEnergy V) 16384 hpay
    refine ⟨U,fun x => 4*r x,hUc,(fun x hx => ⟨mul_pos (by norm_num) (hr x (hUA hx)), by linarith [hb x (hUA hx)]⟩),hcover,?_⟩
    have hsum : (∑' x : U, ENNReal.ofReal (4*r x)) = 4*∑' x : U, ENNReal.ofReal (r x) := by
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4), ENNReal.ofReal_ofNat]
      exact ENNReal.tsum_mul_left
    rw [hsum]
    calc
      _ ≤ 4*(16384*coordinateSobolevEnergy V univ) := mul_le_mul' le_rfl hcost
      _ ≤ 131072*(ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
          coordinateSobolevEnergy V univ) := by
        rw [← mul_assoc]
        apply mul_le_mul'
        · norm_num
        · exact le_add_of_nonneg_left (by positivity)
  · refine ⟨{0},fun _ => 1,countable_singleton _,(by simp),?_,?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨0,mem_singleton 0⟩,hA hx⟩
    · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) := by
        exact_mod_cast (ENNReal.ofReal_le_ofReal (le_of_not_ge hs))
      have hcard : (∑' _x : ({0} : Set (ℝ × ℝ)), (1 : ℝ≥0∞)) = 1 := by simp
      simp only [ENNReal.ofReal_one]
      change (∑' _x : ({0} : Set (ℝ × ℝ)), (1 : ℝ≥0∞)) ≤ _
      rw [hcard]
      calc
        1 ≤ 131072*(1:ℝ≥0∞) := by norm_num
        _ ≤ _ := mul_le_mul' le_rfl (h1.trans (le_add_of_nonneg_right (by positivity)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.UnitGraphCapacity ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma unit_graph_capacity_cover {u : EuclideanPlane → ℝ}
    (hu : Continuous u) {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    (huL2 : MemLp (fun p => u (euclideanPlaneCoordinates.symm p)) 2 volume)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ closedBall 0 1)
    (hone : ∀ c ∈ A, 1 ≤ u (euclideanPlaneCoordinates.symm c))
    (f : (ℝ × ℝ) → ℝ) (t : ℝ)
    (hband : ∀ x ∈ A, f x ∈ Icc (t-1) (t+1)) :
    ∃ (U : Set (ℝ × ℝ)) (N : U → ℕ)
      (T : (x : U) → Fin (N x) → Set ((ℝ × ℝ) × ℝ)),
      U.Countable ∧ (fun x => (x,f x)) '' A ⊆ ⋃ x : U, ⋃ j, T x j ∧
      (∀ x j, ediam (T x j) ≤ 8) ∧
      (∑' x : U, ∑' j : Fin (N x), ediam (T x j)^2) ≤
        4194304 * (ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
          coordinateSobolevEnergy V univ) := by
  obtain ⟨U,r,hU,hr,hcover,hcost⟩ :=
    locally_sobolev_unit_ball_cover hu hw hLp huL2 hA hone
  obtain ⟨N,T,hcover',hdiam,hcost'⟩ := graph_cover_of_base_balls hU r zero_lt_one
    (by simpa using hr) hcover f t hband
  refine ⟨U,N,T,hU,hcover',?_,?_⟩
  · simpa using hdiam
  · calc
      _ ≤ 32*∑' x : U, ENNReal.ofReal (r x) := by simpa using hcost'
      _ ≤ 32*(131072*(ENNReal.ofReal (∫ p, (u (euclideanPlaneCoordinates.symm p))^2) +
          coordinateSobolevEnergy V univ)) := mul_le_mul' le_rfl hcost
      _ = _ := by rw [← mul_assoc]; norm_num
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScaledGraphCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public def graphAffine (c : ℝ × ℝ) (t s : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (c+s • p.1,t+s*p.2)
lemma graphAffine_lipschitz (c : ℝ × ℝ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith ⟨s,hs⟩ (graphAffine c t s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((c,t)+s • x) ((c,t)+s • y) ≤ s*dist x y
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hs]
lemma scaled_graph_cover {ι : Type*} [Countable ι]
    (T : ι → Set ((ℝ × ℝ) × ℝ)) (c : ℝ × ℝ) (t : ℝ) {s D : ℝ}
    (hs : 0 < s) (hdiam : ∀ i, ediam (T i) ≤ ENNReal.ofReal D)
    {A : Set ((ℝ × ℝ) × ℝ)} (hcover : A ⊆ ⋃ i, T i) :
    graphAffine c t s '' A ⊆ ⋃ i, graphAffine c t s '' T i ∧
    (∀ i, ediam (graphAffine c t s '' T i) ≤ ENNReal.ofReal (s*D)) ∧
    (∑' i, ediam (graphAffine c t s '' T i)^2) ≤
      ENNReal.ofReal (s^2) * ∑' i, ediam (T i)^2 := by
  have hL := graphAffine_lipschitz c t hs.le
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ hi⟩
  · intro i
    calc
      _ ≤ ENNReal.ofReal s * ediam (T i) := by
        simpa only [ENNReal.ofReal_eq_coe_nnreal hs.le, NNReal.mk] using hL.ediam_image_le (T i)
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal D := mul_le_mul' le_rfl (hdiam i)
      _ = _ := (ENNReal.ofReal_mul hs.le).symm
  · calc
      _ ≤ ∑' i, (ENNReal.ofReal s * ediam (T i))^2 := by
        apply ENNReal.tsum_le_tsum
        intro i
        apply pow_le_pow_left'
        simpa only [ENNReal.ofReal_eq_coe_nnreal hs.le, NNReal.mk] using hL.ediam_image_le (T i)
      _ = ENNReal.ofReal (s^2) * ∑' i, ediam (T i)^2 := by
        simp only [mul_pow, ← ENNReal.ofReal_pow hs.le]
        exact ENNReal.tsum_mul_left
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalGraphCapacity ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma local_graph_capacity_cover {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C)
    (hηd : ∀ y, ‖fderiv ℝ spatialCapacityBump y‖ ≤ C)
    {A : Set (ℝ × ℝ)} (hA : A ⊆ closedBall 0 1)
    (hband : ∀ p ∈ A, |u (a+s • euclideanPlaneCoordinates.symm p)-t| ≤ s) :
    ∃ (U : Set (ℝ × ℝ)) (N : U → ℕ)
      (T : (x : U) → Fin (N x) → Set ((ℝ × ℝ) × ℝ)),
      U.Countable ∧
      (fun p => (euclideanPlaneCoordinates (a+s • euclideanPlaneCoordinates.symm p),
        u (a+s • euclideanPlaneCoordinates.symm p))) '' A ⊆ ⋃ x : U, ⋃ j, T x j ∧
      (∀ x j, ediam (T x j) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' x : U, ∑' j : Fin (N x), ediam (T x j)^2) ≤
        4194304 * ENNReal.ofReal (1+8*C^2) *
          ∫⁻ y in {y : EuclideanPlane | ‖y-a‖ ≤ 4*s ∧ |u y-t| ≤ 2*s},
            ENNReal.ofReal (1+(|W.weakGrad y 0|+|W.weakGrad y 1|)^2) := by
  let w := fun x => spatialCapacityBump x * scalarCapacityBump ((u (a+s • x)-t)/s)
  let Q := rescaledBandWitness hu W hsu a t hs hC
  have hw : Continuous w := spatialCapacityBump.continuous.mul
    (scalarCapacityBump.continuous.comp
      ((hu.comp (planarAffineHomeomorph a s hs.ne').continuous).sub continuous_const |>.div_const s))
  have hwLp : MemLp (fun p => w (euclideanPlaneCoordinates.symm p)) 2 volume :=
    (show MemLp w 2 volume by simpa only [Measure.restrict_univ] using Q.memLp).comp_measurePreserving
      euclideanPlaneCoordinates_symm_measurePreserving
  let f := fun p => (u (a+s • euclideanPlaneCoordinates.symm p)-t)/s
  have hone (p) (hp : p ∈ A) : 1 ≤ w (euclideanPlaneCoordinates.symm p) := by
    have h := rescaledBandWitness_one a t hs (by simpa using hA hp) (hband p hp)
    exact le_of_eq h.symm
  have hfb (p) (hp : p ∈ A) : f p ∈ Icc (0-1) (0+1) := by
    have habs : |f p| ≤ 1 := by
      rw [abs_div,abs_of_pos hs,div_le_one hs]
      exact hband p hp
    simpa only [mem_Icc, zero_sub, zero_add] using abs_le.mp habs
  have hQLp (R : ℝ) (i : Fin 2) : MemLp (fun x => Q.weakGrad x i) 2 (volume.restrict (ball 0 R)) :=
    (show MemLp (fun x => Q.weakGrad x i) 2 volume by
      simpa only [Measure.restrict_univ] using Q.weakGrad_component_memLp i).restrict _
  obtain ⟨U,N,T,hU,hcover,hdiam,hcost⟩ := unit_graph_capacity_cover hw Q.isWeakGrad hQLp
    hwLp hA hone f 0 hfb
  have : Countable U := hU.to_subtype
  let S : (Σ x : U, Fin (N x)) → Set ((ℝ × ℝ) × ℝ) := fun p => T p.1 p.2
  have hcoverS : (fun p => (p,f p)) '' A ⊆ ⋃ j, S j := by
    simpa only [S, iUnion_sigma] using hcover
  obtain ⟨hc,hd,hcst⟩ := scaled_graph_cover (D := 8) S (euclideanPlaneCoordinates a) t hs
    (by simpa using fun p : Σ x : U, Fin (N x) => hdiam p.1 p.2) hcoverS
  refine ⟨U,N,fun x j => graphAffine (euclideanPlaneCoordinates a) t s '' T x j,hU,?_,?_,?_⟩
  · have himage : (fun p => (euclideanPlaneCoordinates (a+s • euclideanPlaneCoordinates.symm p),
        u (a+s • euclideanPlaneCoordinates.symm p))) '' A =
      graphAffine (euclideanPlaneCoordinates a) t s '' ((fun p => (p,f p)) '' A) := by
      rw [image_image]
      congr 1
      funext p
      apply Prod.ext
      · simp only [graphAffine, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      · dsimp only [graphAffine,comp_apply,f]
        field_simp [hs.ne']
        ring
    rw [himage]
    simpa only [S,iUnion_sigma] using hc
  · intro x j
    have h := hd ⟨x,j⟩
    simpa only [S,mul_comm s 8] using h
  · have hcst' := hcst
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma'] at hcst'
    calc
      _ ≤ ENNReal.ofReal (s^2) * ∑' x : U, ∑' j : Fin (N x), ediam (T x j)^2 := hcst'
      _ ≤ ENNReal.ofReal (s^2) * (4194304 *
          (ENNReal.ofReal (∫ p, (w (euclideanPlaneCoordinates.symm p))^2) +
            coordinateSobolevEnergy Q.weakGrad univ)) := mul_le_mul' le_rfl hcost
      _ = 4194304 * (ENNReal.ofReal (s^2) *
          (ENNReal.ofReal (∫ p, (w (euclideanPlaneCoordinates.symm p))^2) +
            coordinateSobolevEnergy Q.weakGrad univ)) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul' (show (4194304:ℝ≥0∞) ≤ 4194304 from le_rfl)
          (rescaled_band_energy_payment hu W hsu a t hs hC0 hC hηd)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevGraphLocalCover ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma sobolev_graph_local_cover {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    (E : Set EuclideanPlane) (a : EuclideanPlane) (t : ℝ) {s : ℝ} (hs : 0 < s)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, ‖deriv scalarCapacityBump y‖ ≤ C)
    (hηd : ∀ y, ‖fderiv ℝ spatialCapacityBump y‖ ≤ C) :
    ∃ T : ℕ → Set GraphSpace,
      sobolevGraph u '' E ∩ closedBall (euclideanPlaneCoordinates a,t) s ⊆ ⋃ n, T n ∧
      (∀ n, ediam (T n) ≤ ENNReal.ofReal (8*s)) ∧
      (∑' n, ediam (T n)^2) ≤
        (4194304 * ENNReal.ofReal (1+8*C^2)) *
          sobolevGraphEnergy u W.weakGrad (closedBall (euclideanPlaneCoordinates a,t) (4*s)) := by
  let A : Set (ℝ × ℝ) := {p | a+s • euclideanPlaneCoordinates.symm p ∈ E ∧
    p ∈ closedBall 0 1 ∧ |u (a+s • euclideanPlaneCoordinates.symm p)-t| ≤ s}
  obtain ⟨U,N,T,hU,hcover,hdiam,hcost⟩ := local_graph_capacity_cover hu W hsu a t hs hC0 hC hηd
    (A := A) (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
  have : Countable U := hU.to_subtype
  let S : (Σ x : U, Fin (N x)) → Set GraphSpace := fun i => T i.1 i.2
  obtain ⟨B,hB,hBd,hBc⟩ := nat_graph_cover_of_countable S
    (fun i => hdiam i.1 i.2)
  refine ⟨B,?_,hBd,?_⟩
  · rintro z ⟨⟨y,hy,rfl⟩,hz⟩
    let p := euclideanPlaneCoordinates ((planarAffineHomeomorph a s hs.ne').symm y)
    have hp : a+s • euclideanPlaneCoordinates.symm p = y := by
      dsimp only [p]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (planarAffineHomeomorph a s hs.ne').apply_symm_apply y
    have hb : dist (euclideanPlaneCoordinates y) (euclideanPlaneCoordinates a) ≤ s ∧
        |u y-t| ≤ s := by
      simpa only [mem_closedBall,sobolevGraph,Prod.dist_eq,max_le_iff,Real.dist_eq] using hz
    have hunit : p ∈ closedBall 0 1 := by
      have he : euclideanPlaneCoordinates y - euclideanPlaneCoordinates a = s • p := by
        rw [← hp,map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply,add_sub_cancel_left]
      have hn : s*‖p‖ ≤ s := by
        simpa only [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos hs] using hb.1
      have hpn : ‖p‖ ≤ 1 := by nlinarith
      simpa only [mem_closedBall,dist_zero_right] using hpn
    have hpA : p ∈ A := by
      change a+s • euclideanPlaneCoordinates.symm p ∈ E ∧ _
      exact ⟨by rwa [hp],hunit,by simpa only [hp] using hb.2⟩
    have hin := hcover (mem_image_of_mem _ hpA)
    rw [hp] at hin
    rw [← hB]
    simpa only [S,iUnion_sigma,sobolevGraph] using hin
  · rw [hBc,ENNReal.tsum_sigma']
    exact hcost.trans (mul_le_mul' le_rfl (sobolev_graph_band_energy_le_ball hu W.weakGrad a t hs.le))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevGraphNull ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma compact_sobolev_graph_null {u : EuclideanPlane → ℝ} (hu : Continuous u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (hsu : HasCompactSupport u)
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hnull : volume E = 0) :
    (μH[2] : Measure GraphSpace) (sobolevGraph u '' E) = 0 := by
  obtain ⟨C,hC0,hC,hηd⟩ := exists_capacity_cutoff_derivative_bound
  let μ := sobolevGraphEnergy u W.weakGrad
  let : μ.OuterRegular := sobolevGraphEnergy_outerRegular hu W
  let K : ℝ≥0∞ := 4194304 * ENNReal.ofReal (1+8*C^2)
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  apply graph_hausdorff_zero_of_local_covers μ K hK
  · intro s hs x hx
    obtain ⟨a,ha,rfl⟩ := hx
    exact sobolev_graph_local_cover hu W hsu E a (u a) hs hC0 hC hηd
  · exact sobolevGraphEnergy_null hu W.weakGrad hE hnull
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevGraphNull ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma locally_sobolev_graph_null {u : EuclideanPlane → ℝ} (hu : Continuous u)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hEb : IsBounded E)
    (hnull : volume E = 0) :
    (μH[2] : Measure GraphSpace) (sobolevGraph u '' E) = 0 := by
  have hK : IsCompact (closure E) := hEb.isCompact_closure
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨η,O,hη,hsη,_,hηR,_,hKO,hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK isOpen_ball hR
  let w : EuclideanPlane → ℝ := fun p => η p*u p
  obtain ⟨W⟩ := exists_global_compact_cutoff_witness isOpen_ball
    (scalarBallWeakWitness hu hw hLp R).memW1p hη hsη hηR
  have heq : EqOn (sobolevGraph w) (sobolevGraph u) E := by
    intro x hx
    change (euclideanPlaneCoordinates x,w x) = (euclideanPlaneCoordinates x,u x)
    apply Prod.ext
    · rfl
    · change η x*u x = u x
      rw [hone x (hKO (subset_closure hx)),one_mul]
  rw [← Set.image_congr heq]
  exact compact_sobolev_graph_null (hη.continuous.mul hu) W hsη.mul_right hE hnull
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevNullFibers ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
lemma physical_graph_null_fibers (u : EuclideanPlane → ℝ) (E : Set EuclideanPlane)
    (hG : (μH[2] : Measure GraphSpace) (sobolevGraph u '' E) = 0) :
    ∀ᵐ t, (μH[1] : Measure EuclideanPlane) (E ∩ u ⁻¹' {t}) = 0 := by
  let G := sobolevGraph u '' E
  obtain ⟨H,hH,hbound,hint⟩ := exists_exact_lipschitz_length_fiber_majorant G
    (by rw [hG]; exact ENNReal.zero_lt_top) 1 Prod.snd LipschitzWith.prod_snd
  have hzero : (∫⁻ t, H t) = 0 := by
    apply le_antisymm _ bot_le
    simpa only [bot_eq_zero,G,hG,mul_zero] using hint
  let P : GraphSpace → EuclideanPlane := euclideanPlaneCoordinates.symm ∘ Prod.fst
  have hp := euclideanPlaneCoordinates.symm.toContinuousLinearMap.lipschitz.comp
    (LipschitzWith.prod_fst (α := ℝ × ℝ) (β := ℝ))
  filter_upwards [(lintegral_eq_zero_iff hH).mp hzero] with t ht
  have hset : P '' (G ∩ Prod.snd ⁻¹' {t}) = E ∩ u ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨z,⟨⟨y,hy,rfl⟩,hty⟩,rfl⟩
      simpa only [P,comp_apply,sobolevGraph,Prod.fst,Prod.snd,
        ContinuousLinearEquiv.symm_apply_apply,mem_inter_iff,mem_preimage,mem_singleton_iff]
        using And.intro hy hty
    · intro hx
      refine ⟨sobolevGraph u x,⟨⟨x,hx.1,rfl⟩,hx.2⟩,?_⟩
      exact euclideanPlaneCoordinates.symm_apply_apply x
  apply le_antisymm _ bot_le
  rw [← hset]
  have hm : (μH[1] : Measure GraphSpace) (G ∩ Prod.snd ⁻¹' {t}) = 0 := by
    apply le_antisymm _ bot_le
    simpa only [bot_eq_zero,ht,Pi.zero_apply] using hbound t
  have hp' : LipschitzWith _ P := hp
  have hh := hp'.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (G ∩ Prod.snd ⁻¹' {t})
  simpa only [bot_eq_zero,hm,mul_zero] using hh
lemma locally_sobolev_null_fibers {u : EuclideanPlane → ℝ} (hu : Continuous u)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V u univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hEb : Bornology.IsBounded E)
    (hnull : volume E = 0) :
    ∀ᵐ t, (μH[1] : Measure EuclideanPlane) (E ∩ u ⁻¹' {t}) = 0 :=
  physical_graph_null_fibers u E (locally_sobolev_graph_null hu hw hLp hE hEb hnull)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCoareaProof ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
lemma physical_field_coarea_null {u : EuclideanPlane → ℝ}
    (V : EuclideanPlane → EuclideanPlane) (q : EuclideanPlane → ℝ≥0∞)
    {N : Set EuclideanPlane} (hnull : volume N = 0)
    (hfiber : ∀ᵐ t, (μH[1] : Measure EuclideanPlane) (N ∩ u ⁻¹' {t}) = 0) :
    PhysicalFieldCoareaIdentity N u V q := by
  have he : sobolevLevelIntegral N u q =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hfiber] with t ht
    change (∫⁻ x in N ∩ u ⁻¹' {t}, q x ∂μH[1]) = 0
    rw [Measure.restrict_eq_zero.mpr ht]
    exact lintegral_zero_measure q
  refine ⟨aemeasurable_const.congr he.symm,?_⟩
  rw [lintegral_congr_ae he,lintegral_zero,Measure.restrict_eq_zero.mpr hnull]
  exact (lintegral_zero_measure _).symm
lemma planarSobolevCoarea : PlanarSobolevCoarea := by
  intro u hu V hw hLp E hE hEb q hq
  obtain ⟨K,g,hK,hcover⟩ := locally_sobolev_lipschitz_representatives hu hw hLp
  let C : ℕ → Set EuclideanPlane := fun n => E ∩ K (Nat.unpair n)
  let A : ℕ → Set EuclideanPlane := disjointed C
  have hC (n : ℕ) : MeasurableSet (C n) := hE.inter (hK _).1.measurableSet
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed hC n
  have hAC (n : ℕ) : A n ⊆ C n := disjointed_subset C n
  have hAE (n : ℕ) : A n ⊆ E := (hAC n).trans inter_subset_left
  have hAK (n : ℕ) : A n ⊆ K (Nat.unpair n) := (hAC n).trans inter_subset_right
  have hco (n : ℕ) : PhysicalFieldCoareaIdentity (A n) u V q := by
    exact physical_field_coarea_piece (hK _).2.1 (hA n) (hEb.subset (hAE n))
      (fun _ hx => (hK _).2.2.1 (hAK n hx))
      (ae_restrict_of_ae_restrict_of_subset (hAK n) (hK _).2.2.2) hq
  let U := ⋃ n, A n
  have hUE : U ⊆ E := iUnion_subset hAE
  have hU : U = E ∩ ⋃ i, K i := by
    change (⋃ n, disjointed C n) = _
    rw [iUnion_disjointed]
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1,mem_iUnion.mpr ⟨Nat.unpair n,hn.2⟩⟩
    · rintro ⟨hx,hxK⟩
      obtain ⟨⟨j,k⟩,hjk⟩ := mem_iUnion.mp hxK
      apply mem_iUnion.mpr
      refine ⟨Nat.pair j k,?_⟩
      simpa only [C,Nat.unpair_pair,mem_inter_iff] using And.intro hx hjk
  have hUc : MeasurableSet U := MeasurableSet.iUnion hA
  let N := E \ U
  have hN : MeasurableSet N := hE.diff hUc
  have hN0 : volume N = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcover] with x hx hxn
    apply hxn.2
    rw [hU]
    exact ⟨hxn.1,hx⟩
  have hNco : PhysicalFieldCoareaIdentity N u V q := physical_field_coarea_null V q hN0
    (locally_sobolev_null_fibers hu hw hLp hN (hEb.subset sdiff_subset) hN0)
  have hUco : PhysicalFieldCoareaIdentity U u V q :=
    physical_field_coarea_iUnion hu V q A hA (disjoint_disjointed C) hco
  have hd : Disjoint U N := disjoint_sdiff_right
  have hall := physical_field_coarea_union hu V q hN hd hUco hNco
  have he : U ∪ N = E := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hUE hx
      · exact hx.1
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr ⟨hx,hxU⟩
  rw [he] at hall
  exact hall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.LevelChartJacobian ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma level_chart_inverse_jacobian
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target) :
    ‖fderiv ℝ f (e.symm y)‖ * |(fderiv ℝ e.symm y).det| =
      ‖fderiv ℝ e.symm y Complex.I‖ := by
  have hA := (hf.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hB := (heI.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hfun : (f ∘ e.symm) =ᶠ[𝓝 y] Complex.re := by
    filter_upwards [e.open_target.mem_nhds hy] with w hw
    change f (e.symm w) = w.re
    rw [← he, e.right_inv hw]
  have hder : (fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y) = Complex.reCLM :=
    ((hA.hasFDerivAt.comp y hB.hasFDerivAt).congr_of_eventuallyEq hfun.symm).unique
      Complex.reCLM.hasFDerivAt
  apply coarea_covector_jacobian
  · have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hder
    simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.one_re] using h
  · have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) hder
    simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.I_re] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.InverseChartCoarea ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace CircleDomainRigidity
public def inverseChartWeight (e : OpenPartialHomeomorph ℂ ℂ) (T : Set ℂ)
    (q : ℂ → ℝ≥0∞) : ℂ → ℝ≥0∞ :=
  T.indicator (fun y => q (e.symm y) * ENNReal.ofReal ‖fderiv ℝ e.symm y Complex.I‖)
lemma measurable_inverseChartWeight (e : OpenPartialHomeomorph ℂ ℂ)
    (heI : ContDiffOn ℝ 1 e.symm e.target) {T : Set ℂ} (hT : MeasurableSet T)
    (hTe : T ⊆ e.target) {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    Measurable (inverseChartWeight e T q) := by
  let E : ℂ → ℂ := T.piecewise e.symm (fun _ => 0)
  let R : ℂ → ℂ := T.piecewise (fun y => fderiv ℝ e.symm y Complex.I) (fun _ => 0)
  have hE : Measurable E := (heI.continuousOn.mono hTe).measurable_piecewise continuousOn_const hT
  have hR : Measurable R :=
    (((heI.continuousOn_fderiv_of_isOpen e.open_target (by norm_num)).clm_apply continuousOn_const).mono hTe).measurable_piecewise
      continuousOn_const hT
  have h := ((hq.comp hE).mul hR.norm.ennreal_ofReal).indicator hT
  have heq : inverseChartWeight e T q =
      T.indicator (fun y => q (E y) * ENNReal.ofReal ‖R y‖) := by
    funext y
    by_cases hy : y ∈ T <;> simp [inverseChartWeight, E, R, hy]
  rw [heq]
  exact h
lemma inverse_chart_fiber_eq
    {f : ℂ → ℝ} (e : OpenPartialHomeomorph ℂ ℂ) (he : ∀ z, (e z).re = f z)
    (heI : ContDiffOn ℝ 1 e.symm e.target) {T : Set ℂ} (hT : MeasurableSet T)
    (hb : IsBounded T) (hTe : T ⊆ e.target) {q : ℂ → ℝ≥0∞} (hq : Measurable q) (t : ℝ) :
    weightedScalarLevelLength (e.symm '' T) f q t =
      ∫⁻ s, inverseChartWeight e T q (coareaVerticalLine t s) := by
  have hset : (e.symm '' T) ∩ {z | f z = t} =
      (e.symm ∘ coareaVerticalLine t) '' ((coareaVerticalLine t) ⁻¹' T) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hfy⟩
      have hyr : y.re = t := by
        change f (e.symm y) = t at hfy
        rwa [← he, e.right_inv (hTe hy)] at hfy
      have heqy : coareaVerticalLine t y.im = y := by
        apply Complex.ext <;> simp [hyr]
      exact ⟨y.im, by rwa [mem_preimage, heqy], by simp only [comp_apply, heqy]⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨coareaVerticalLine t s, hs, rfl⟩, ?_⟩
      change f (e.symm (coareaVerticalLine t s)) = t
      rw [← he, e.right_inv (hTe hs), coareaVerticalLine_re]
  rw [weightedScalarLevelLength, hset, weighted_vertical_inverse_curve e heI hT hb hTe t hq]
  rw [← lintegral_indicator (hT.preimage (coareaVerticalLine_contDiff t).continuous.measurable)]
  apply lintegral_congr
  intro s
  by_cases hs : coareaVerticalLine t s ∈ T <;> simp [inverseChartWeight, hs]
lemma inverse_chart_energy_eq
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hTe : T ⊆ e.target) (q : ℂ → ℝ≥0∞) :
    (∫⁻ z in e.symm '' T, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) =
      ∫⁻ y, inverseChartWeight e T q y := by
  have hd : ∀ y ∈ T, HasFDerivWithinAt e.symm (fderiv ℝ e.symm y) T y := fun y hy =>
    ((heI.contDiffAt (e.open_target.mem_nhds (hTe hy))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd (e.symm.injOn.mono hTe),
    inverseChartWeight, lintegral_indicator hT]
  apply setLIntegral_congr_fun hT
  intro y hy
  dsimp only
  have hj := level_chart_inverse_jacobian hD hf e heD he heI (hTe hy)
  calc
    ENNReal.ofReal |(fderiv ℝ e.symm y).det| *
        (q (e.symm y) * ENNReal.ofReal ‖fderiv ℝ f (e.symm y)‖) =
        q (e.symm y) * ENNReal.ofReal (‖fderiv ℝ f (e.symm y)‖ * |(fderiv ℝ e.symm y).det|) := by
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      ac_rfl
    _ = _ := by rw [hj]
lemma inverse_chart_weighted_coarea
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hb : IsBounded T) (hTe : T ⊆ e.target)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    WeightedScalarCoareaIdentity (e.symm '' T) f q := by
  let W := inverseChartWeight e T q
  have hW : Measurable W := measurable_inverseChartWeight e heI hT hTe hq
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => W (Complex.measurableEquivRealProd.symm p)
  have hH : Measurable H := hW.comp Complex.measurableEquivRealProd.symm.measurable
  have hline (t s : ℝ) : coareaVerticalLine t s = Complex.measurableEquivRealProd.symm (t, s) := by
    apply Complex.ext <;> simp
  have hfun : weightedScalarLevelLength (e.symm '' T) f q = fun t => ∫⁻ s, H (t, s) := by
    funext t
    rw [inverse_chart_fiber_eq e he heI hT hb hTe hq]
    simp only [H, W, hline]
  refine ⟨by rw [hfun]; exact hH.lintegral_prod_right'.aemeasurable, ?_⟩
  rw [hfun, ← lintegral_prod H hH.aemeasurable, ← Measure.volume_eq_prod]
  have hm := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).lintegral_comp hW
  exact hm.trans (inverse_chart_energy_eq hD hf e heD he heI hT hTe q).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RegularCoareaNeighborhood ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace CircleDomainRigidity
lemma isOpen_planar_regular {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    IsOpen (D ∩ {z | fderiv ℝ f z ≠ 0}) :=
  (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).isOpen_inter_preimage
    hD isClosed_singleton.isOpen_compl
lemma exists_regular_coarea_neighborhood {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {x : ℂ} (hx : x ∈ D)
    (hr : fderiv ℝ f x ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∩ {z | fderiv ℝ f z ≠ 0} ∧
      ∀ S : Set ℂ, MeasurableSet S → S ⊆ U →
        ∀ q : ℂ → ℝ≥0∞, Measurable q → WeightedScalarCoareaIdentity S f q := by
  obtain ⟨e, hxe, heD, he, heC, heI⟩ := exists_complex_c1_level_chart hD hf hx hr
  let U := (e.source ∩ e ⁻¹' ball (e x) 1) ∩ (D ∩ {z | fderiv ℝ f z ≠ 0})
  have hU : IsOpen U :=
    (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).inter (isOpen_planar_regular hD hf)
  refine ⟨U, hU, ⟨⟨hxe, mem_ball_self (by norm_num)⟩, hx, hr⟩, inter_subset_right, ?_⟩
  intro S hS hSU q hq
  have hSe : S ⊆ e.source := fun z hz => (hSU hz).1.1
  have hT : MeasurableSet (e '' S) :=
    hS.image_of_continuousOn_injOn (heC.continuousOn.mono hSe) (e.injOn.mono hSe)
  have hb : IsBounded (e '' S) := isBounded_ball.subset (by
    rintro y ⟨z, hz, rfl⟩
    exact (hSU hz).1.2)
  have hTe : e '' S ⊆ e.target := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_source (hSe hz)
  have h := inverse_chart_weighted_coarea hD hf e heD he heI hT hb hTe hq
  have heq : e.symm '' (e '' S) = S := by
    exact e.toPartialEquiv.symm_image_image_of_subset_source hSe
  rwa [heq] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RegularCoareaProof ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
lemma regular_weighted_coarea {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    WeightedScalarCoareaIdentity (D ∩ {z | fderiv ℝ f z ≠ 0}) f q := by
  let R := D ∩ {z | fderiv ℝ f z ≠ 0}
  rcases R.eq_empty_or_nonempty with hempty | hne
  · change WeightedScalarCoareaIdentity R f q
    rw [hempty]
    constructor
    · have he : weightedScalarLevelLength ∅ f q = fun _ : ℝ => 0 := by
        funext t
        simp [weightedScalarLevelLength]
      rw [he]
      exact measurable_const.aemeasurable
    · simp [weightedScalarLevelLength]
  let : Nonempty R := hne.to_subtype
  choose U hU hxU hUR hco using fun x : R =>
    exists_regular_coarea_neighborhood hD hf x.property.1 x.property.2
  have hcover : R ⊆ ⋃ x : R, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hlin : IsLindelof R := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨v, hv⟩ := hlin.indexed_countable_subcover U hU hcover
  let A : ℕ → Set ℂ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    MeasurableSet.disjointed (fun j => (hU (v j)).measurableSet) n
  have hAD : ∀ n, A n ⊆ D := fun n => (hAU n).trans ((hUR (v n)).trans inter_subset_left)
  have hlocal : ∀ n, WeightedScalarCoareaIdentity (A n) f q := fun n =>
    hco (v n) (A n) (hA n) (hAU n) q hq
  have heq : (⋃ n, A n) = R := by
    rw [show A = disjointed (fun n => U (v n)) by rfl, iUnion_disjointed]
    exact (iUnion_subset (fun n => hUR (v n))).antisymm hv
  have h := weighted_coarea_iUnion hD hf.continuousOn A hA (disjoint_disjointed _) hAD q hlocal
  rwa [heq] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeightedPlanarCoareaProof ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem weightedPlanarScalarCoarea : WeightedPlanarScalarCoarea := by
  intro D hD f hf q hq
  let R := D ∩ {z | fderiv ℝ f z ≠ 0}
  let C := D ∩ {z | fderiv ℝ f z = 0}
  have hR : WeightedScalarCoareaIdentity R f q := regular_weighted_coarea hD hf hq
  have hCm : MeasurableSet C := measurableSet_planar_critical hD hf
  have hCD : C ⊆ D := inter_subset_left
  have hRC : Disjoint R C := by
    apply disjoint_left.mpr
    intro z hzR hzC
    exact hzR.2 hzC.2
  have hDC : D = R ∪ C := by
    ext z
    simp only [R, C, mem_union, mem_inter_iff, mem_ofPred_eq]
    tauto
  have hCzero : ∀ᵐ t, weightedScalarLevelLength C f q t = 0 :=
    ae_zero_weighted_planar_critical_fiber hD hf q
  have hsplit (t : ℝ) : weightedScalarLevelLength D f q t =
      weightedScalarLevelLength R f q t + weightedScalarLevelLength C f q t := by
    unfold weightedScalarLevelLength
    rw [hDC, union_inter_distrib_right]
    exact lintegral_union (measurableSet_restricted_scalar_level hD hf.continuousOn hCm hCD t)
      (hRC.mono inter_subset_left inter_subset_left)
  have heq : weightedScalarLevelLength D f q =ᵐ[volume] weightedScalarLevelLength R f q := by
    filter_upwards [hCzero] with t ht
    rw [hsplit t, ht, add_zero]
  have hCE : (∫⁻ z in C, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro z hz
    change q z * ENNReal.ofReal ‖fderiv ℝ f z‖ = 0
    have hz0 : fderiv ℝ f z = 0 := hz.2
    rw [hz0, norm_zero, ENNReal.ofReal_zero, mul_zero]
  refine ⟨hR.1.congr heq.symm, ?_⟩
  calc
    (∫⁻ t, weightedScalarLevelLength D f q t) = ∫⁻ t, weightedScalarLevelLength R f q t :=
      lintegral_congr_ae heq
    _ = ∫⁻ z in R, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ := hR.2
    _ = ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ := by
      conv_rhs => rw [hDC, lintegral_union hCm hRC, hCE, add_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryArcComplement ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma boundaryClosingArc_complement_image {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    (fun s : ℝ => standardCirclePoint (s : UnitAddCircle)) ''
        Ioo (unitCircleCut (normalizedArgument a)) 1 =
      Metric.sphere (0 : ℂ) 1 \ range (boundaryClosingArc a ha) := by
  let α := unitCircleCut (normalizedArgument a)
  have hα : 0 < α := boundary_angle_pos ha ha1
  have hα1 : α < 1 := (unitCircleCut_mem _).2
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _), ?_⟩
    rintro ⟨t, ht⟩
    have he := standardCirclePoint_injective ht
    change ((α*(t : ℝ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle) at he
    have ht' : α * (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
      simpa only [zero_add] using boundary_arc_parameter_mem ha ha1 t
    have hs' : s ∈ Ico (0 : ℝ) (0 + 1) := by
      exact ⟨(hα.trans hs.1).le, by simpa using hs.2⟩
    have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico ht' hs').mp he
    have htle : α*(t : ℝ) ≤ α := mul_le_of_le_one_right hα.le t.property.2
    exact (not_lt_of_ge (he' ▸ htle)) hs.1
  · rintro ⟨hz, hznot⟩
    let s := unitCircleCut (normalizedArgument z)
    have hs : s ∈ Ico (0 : ℝ) 1 := unitCircleCut_mem _
    have he : standardCirclePoint (s : UnitAddCircle) = z := by
      rw [show (s : UnitAddCircle) = normalizedArgument z from AddCircle.coe_equivIco]
      exact standardCirclePoint_normalizedArgument (mem_sphere_zero_iff_norm.mp hz)
    have hsα : α < s := by
      by_contra! hh
      let t : PathTime := ⟨s/α, ⟨div_nonneg hs.1 hα.le, (div_le_one hα).mpr hh⟩⟩
      apply hznot
      refine ⟨t, ?_⟩
      change standardCirclePoint ((α*(s/α) : ℝ) : UnitAddCircle) = z
      rw [mul_div_cancel₀ s hα.ne']
      exact he
    exact ⟨s, ⟨hsα,hs.2⟩,he⟩
lemma isConnected_boundaryClosingArc_complement {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    IsConnected (Metric.sphere (0 : ℂ) 1 \ range (boundaryClosingArc a ha)) := by
  rw [← boundaryClosingArc_complement_image ha ha1]
  apply (isConnected_Ioo ((unitCircleCut_mem (normalizedArgument a)).2)).image
  exact ((continuous_subtype_val.comp
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous).comp
      (AddCircle.continuous_mk' (1 : ℝ))).continuousOn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskComponentBoundary ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma closure_component_inter_subset {V : Set ℂ} {x : ℂ} (hx : x ∈ V) :
    closure (connectedComponentIn V x) ∩ V ⊆ connectedComponentIn V x := by
  have hc : IsPreconnected (closure (connectedComponentIn V x) ∩ V) :=
    isPreconnected_connectedComponentIn.subset_closure
      (fun z hz => ⟨subset_closure hz, connectedComponentIn_subset V x hz⟩) inter_subset_left
  exact hc.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩
    inter_subset_right
lemma disk_component_boundary_neighborhood {E : Set ℂ} (hE : IsOpen E)
    {x z : ℂ} (hzE : z ∈ E)
    (hz : z ∈ closure (connectedComponentIn (E ∩ ball 0 1) x)) :
    ∃ r > 0, ball z r ∩ ball 0 1 ⊆ connectedComponentIn (E ∩ ball 0 1) x ∧
      ball z r ∩ sphere 0 1 ⊆ closure (connectedComponentIn (E ∩ ball 0 1) x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE z hzE
  have hS : IsPreconnected (ball z r ∩ ball (0 : ℂ) 1) :=
    ((convex_ball z r).inter (convex_ball 0 1)).isPreconnected
  obtain ⟨a, ha, haC⟩ := mem_closure_iff.1 hz (ball z r) isOpen_ball (mem_ball_self hr)
  have haV := connectedComponentIn_subset (E ∩ ball 0 1) x haC
  have hsub : ball z r ∩ ball 0 1 ⊆ E ∩ ball 0 1 := fun _ hy => ⟨hball hy.1, hy.2⟩
  have hSsub : ball z r ∩ ball 0 1 ⊆ connectedComponentIn (E ∩ ball 0 1) x := by
    have hh := hS.subset_connectedComponentIn ⟨ha, haV.2⟩ hsub
    rwa [← connectedComponentIn_eq haC] at hh
  refine ⟨r, hr, hSsub, ?_⟩
  intro y hy
  apply closure_mono hSsub
  apply isOpen_ball.inter_closure
  rw [closure_ball _ one_ne_zero]
  exact ⟨hy.1, sphere_subset_closedBall hy.2⟩
lemma disk_component_touches_available_circle {E : Set ℂ} (hE : IsOpen E)
    (hEc : IsPreconnected E) (hC : (E ∩ sphere (0 : ℂ) 1).Nonempty)
    {x : ℂ} (hx : x ∈ E ∩ ball 0 1) :
    (closure (connectedComponentIn (E ∩ ball 0 1) x) ∩ (E ∩ sphere 0 1)).Nonempty := by
  let V := E ∩ ball (0 : ℂ) 1
  let A := connectedComponentIn V x
  have hxA : x ∈ A := mem_connectedComponentIn hx
  have hAo : IsOpen A := (hE.inter isOpen_ball).connectedComponentIn
  have hAc : closure A ⊆ closedBall (0 : ℂ) 1 := by
    apply closure_minimal ((connectedComponentIn_subset V x).trans (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  by_contra hempty
  have hclosed : closure A ∩ E ⊆ A := by
    intro y hy
    have hyn : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hAc hy.1)
    by_cases hylt : ‖y‖ < 1
    · exact closure_component_inter_subset hx ⟨hy.1, hy.2, mem_ball_zero_iff.mpr hylt⟩
    · exact (hempty ⟨y, hy.1, hy.2, mem_sphere_zero_iff_norm.mpr (le_antisymm hyn (not_lt.mp hylt))⟩).elim
  have hEA : E ⊆ A := hEc.subset_of_closure_inter_subset hAo ⟨x, hx.1, hxA⟩ hclosed
  obtain ⟨z, hzE, hzC⟩ := hC
  have hzV := connectedComponentIn_subset V x (hEA hzE)
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hzV.2
  exact (ne_of_lt hzlt) (mem_sphere_zero_iff_norm.mp hzC)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedDiskIntersection ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma disk_component_closure_contains_circle {E : Set ℂ} (hE : IsOpen E)
    (hEc : IsPreconnected E) (hC : IsPreconnected (E ∩ sphere (0 : ℂ) 1))
    (hCn : (E ∩ sphere (0 : ℂ) 1).Nonempty)
    {x : ℂ} (hx : x ∈ E ∩ ball 0 1) :
    E ∩ sphere 0 1 ⊆ closure (connectedComponentIn (E ∩ ball 0 1) x) := by
  let C := E ∩ sphere (0 : ℂ) 1
  let A := connectedComponentIn (E ∩ ball (0 : ℂ) 1) x
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let T : Set C := {z | z.val ∈ closure A}
  have hTc : IsClosed T := isClosed_closure.preimage continuous_subtype_val
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨r, hr, _, hclose⟩ := disk_component_boundary_neighborhood hE z.property.1 hz
    have hn : ∀ᶠ w : C in 𝓝 z, w.val ∈ ball z.val r :=
      continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [hn] with w hw
    exact hclose ⟨hw, w.property.2⟩
  have hTn : T.Nonempty := by
    obtain ⟨z, hzA, hzC⟩ := disk_component_touches_available_circle hE hEc hCn hx
    exact ⟨⟨z,hzC⟩,hzA⟩
  have hTu := (show IsClopen T from ⟨hTc,hTo⟩).eq_univ hTn
  intro z hz
  have hh : (⟨z,hz⟩ : C) ∈ T := hTu.symm ▸ mem_univ _
  exact hh
lemma isPreconnected_inter_disk_of_circle {E : Set ℂ} (hE : IsOpen E)
    (hEc : IsPreconnected E) (hC : IsPreconnected (E ∩ sphere (0 : ℂ) 1)) :
    IsPreconnected (E ∩ ball 0 1) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  by_cases hCn : (E ∩ sphere (0 : ℂ) 1).Nonempty
  · let V := E ∩ ball (0 : ℂ) 1
    let A := connectedComponentIn V x
    have hCA := disk_component_closure_contains_circle hE hEc hC hCn hx
    have hCB := disk_component_closure_contains_circle hE hEc hC hCn hy
    obtain ⟨z, hz⟩ := hCn
    obtain ⟨r, hr, hsub, _⟩ := disk_component_boundary_neighborhood hE hz.1 (hCA hz)
    obtain ⟨b, hb, hbB⟩ := mem_closure_iff.1 (hCB hz) (ball z r) isOpen_ball (mem_ball_self hr)
    have hbV := connectedComponentIn_subset V y hbB
    have hbA : b ∈ A := hsub ⟨hb,hbV.2⟩
    have heq : connectedComponentIn V y = A :=
      (connectedComponentIn_eq hbB).trans (connectedComponentIn_eq hbA).symm
    refine ⟨A, connectedComponentIn_subset V x, mem_connectedComponentIn hx, ?_,
      isPreconnected_connectedComponentIn⟩
    rw [← heq]
    exact mem_connectedComponentIn hy
  · have hball : E ⊆ ball (0 : ℂ) 1 := by
      apply hEc.subset_of_closure_inter_subset isOpen_ball ⟨x,hx.1,hx.2⟩
      intro z hz
      rw [closure_ball _ one_ne_zero] at hz
      have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      have hne : ‖z‖ ≠ 1 := fun he => hCn ⟨z,hz.2,mem_sphere_zero_iff_norm.mpr he⟩
      exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hzn hne)
    exact ⟨E, fun z hz => ⟨hz,hball hz⟩, hx.1, hy.1,hEc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCrosscutJordan ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma disk_crosscut_norm_le {a : ℂ} (p : Path a 1) (ha : ‖a‖ = 1)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) (t : PathTime) : ‖p t‖ ≤ 1 := by
  by_cases ht0 : t = 0
  · simp only [ht0, p.source, ha, le_refl]
  by_cases ht1 : t = 1
  · simp only [ht1, p.target, norm_one, le_refl]
  exact (hp t ⟨lt_of_le_of_ne bot_le (Ne.symm ht0), lt_of_le_of_ne le_top ht1⟩).le
lemma disk_crosscut_circle_subset {a : ℂ} (p : Path a 1) (ha : ‖a‖ = 1)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) :
    range p ∩ sphere (0 : ℂ) 1 ⊆ range (boundaryClosingArc a ha) := by
  rintro z ⟨⟨t,rfl⟩,hz⟩
  by_cases ht0 : t = 0
  · exact ⟨1, by simp only [ht0, p.source, (boundaryClosingArc a ha).target]⟩
  by_cases ht1 : t = 1
  · exact ⟨0, by simp only [ht1, p.target, (boundaryClosingArc a ha).source]⟩
  have hh := hp t ⟨lt_of_le_of_ne bot_le (Ne.symm ht0), lt_of_le_of_ne le_top ht1⟩
  exact (ne_of_lt hh (mem_sphere_zero_iff_norm.mp hz)).elim
lemma exists_disk_crosscut_jordan (hsch : PlanarSchoenflies)
    {a : ℂ} (p : Path a 1) (hi : Injective p)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    ∃ H : ℂ ≃ₜ ℂ,
      frontier (jordanInterior H) = range p ∪ range (boundaryClosingArc a ha) ∧
      closure (jordanInterior H) ⊆ closedBall (0 : ℂ) 1 ∧
      jordanInterior H ⊆ ball (0 : ℂ) 1 := by
  obtain ⟨H,hH⟩ := exists_schoenflies_of_disk_crosscut hsch p hi hp ha ha1
  have hf : frontier (jordanInterior H) = range p ∪ range (boundaryClosingArc a ha) := by
    rw [frontier_jordanInterior_eq_circle_range H _ hH]
    have hr : range (fun z : Circle => circleOfClosedPath (p.trans (boundaryClosingArc a ha))
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)) =
        range (circleOfClosedPath (p.trans (boundaryClosingArc a ha))) := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩; exact mem_range_self _
      · rintro ⟨w,rfl⟩
        exact ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) w, by simp⟩
    rw [hr,circleOfClosedPath_range]
    exact Path.trans_range _ _
  have hc : closure (jordanInterior H) ⊆ closedBall (0 : ℂ) 1 := by
    apply jordan_fill_subset_closed_unitDisk
    intro z hz
    rw [hf] at hz
    rcases hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact disk_crosscut_norm_le p ha hp t
    · exact (boundaryClosingArc_norm _ _ t).le
  refine ⟨H,hf,hc,?_⟩
  have hh := interior_mono hc
  rwa [interior_closure_jordanInterior, interior_closedBall _ one_ne_zero] at hh
lemma disk_crosscut_exterior_circle {a : ℂ} (p : Path a 1) (ha : ‖a‖ = 1)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1)
    (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range p ∪ range (boundaryClosingArc a ha))
    (hinside : jordanInterior H ⊆ ball (0 : ℂ) 1) :
    (closure (jordanInterior H))ᶜ ∩ sphere (0 : ℂ) 1 =
      sphere (0 : ℂ) 1 \ range (boundaryClosingArc a ha) := by
  ext z
  constructor
  · rintro ⟨hz,hzs⟩
    exact ⟨hzs,fun h => hz (frontier_subset_closure (hf ▸ Or.inr h))⟩
  · rintro ⟨hzs,hza⟩
    refine ⟨?_,hzs⟩
    rw [closure_eq_self_union_frontier,hf]
    rintro (hzJ | hzp | hza')
    · have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp (hinside hzJ)
      exact ne_of_lt hn (mem_sphere_zero_iff_norm.mp hzs)
    · exact hza (disk_crosscut_circle_subset p ha hp ⟨hzp,hzs⟩)
    · exact hza hza'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCrosscutSides ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma disk_crosscut_sides_at_one (hsch : PlanarSchoenflies)
    {a : ℂ} (p : Path a 1) (hi : Injective p)
    (hp : ∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = ball 0 1 \ range p ∧
      frontier U ∩ ball 0 1 = range p ∩ ball 0 1 ∧
      frontier V ∩ ball 0 1 = range p ∩ ball 0 1 := by
  obtain ⟨H,hf,_,hinside⟩ := exists_disk_crosscut_jordan hsch p hi hp ha ha1
  let E := (closure (jordanInterior H))ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hec : E ∩ sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 \ range (boundaryClosingArc a ha) :=
    disk_crosscut_exterior_circle p ha hp H hf hinside
  have hC : IsConnected (E ∩ sphere (0 : ℂ) 1) := by
    rw [hec]
    exact isConnected_boundaryClosingArc_complement ha ha1
  have hV : IsConnected (E ∩ ball (0 : ℂ) 1) := by
    refine ⟨?_, isPreconnected_inter_disk_of_circle hE
      (isConnected_exterior_jordanInterior H).isPreconnected hC.isPreconnected⟩
    obtain ⟨z,hzE,hzs⟩ := hC.nonempty
    apply closure_nonempty_iff.mp
    refine ⟨z, hE.inter_closure ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact ⟨hzE,sphere_subset_closedBall hzs⟩
  have harc : Disjoint (range (boundaryClosingArc a ha)) (ball (0 : ℂ) 1) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨t,rfl⟩ hz
    have hn := mem_ball_zero_iff.mp hz
    rw [boundaryClosingArc_norm] at hn
    exact lt_irrefl _ hn
  have hfront : frontier (jordanInterior H) ∩ ball (0 : ℂ) 1 = range p ∩ ball 0 1 := by
    rw [hf,union_inter_distrib_right,harc.inter_eq,union_empty]
  have hEf : frontier E = frontier (jordanInterior H) := by
    change frontier (closure (jordanInterior H))ᶜ = _
    rw [frontier_compl,frontier,closure_closure,interior_closure_jordanInterior,
      frontier,(jordanInterior_isOpen H).interior_eq]
  refine ⟨jordanInterior H,E ∩ ball 0 1,jordanInterior_isOpen H,hE.inter isOpen_ball,
    isConnected_jordanInterior H,hV,?_,?_,hfront,?_⟩
  · exact Set.disjoint_left.mpr (fun z hz hzE => hzE.1 (subset_closure hz))
  · ext z
    constructor
    · rintro (hz | ⟨hzE,hzb⟩)
      · refine ⟨hinside hz,?_⟩
        intro hzp
        have hzfront : z ∈ frontier (jordanInterior H) := hf ▸ Or.inl hzp
        rw [frontier,(jordanInterior_isOpen H).interior_eq] at hzfront
        exact hzfront.2 hz
      · refine ⟨hzb,fun hzp => hzE (frontier_subset_closure (hf ▸ Or.inl hzp))⟩
    · rintro ⟨hzb,hzp⟩
      by_cases hzJ : z ∈ jordanInterior H
      · exact Or.inl hzJ
      · right
        refine ⟨?_,hzb⟩
        change z ∉ closure (jordanInterior H)
        rw [closure_eq_self_union_frontier]
        rintro (hz | hz)
        · exact hzJ hz
        · have h := hfront ▸ (show z ∈ frontier (jordanInterior H) ∩ ball 0 1 from ⟨hz,hzb⟩)
          exact hzp h.1
  · rw [frontier_inter_open_inter isOpen_ball,hEf,hfront]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CrosscutSeparationProof ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem unitDiskCrosscutSeparation (hsch : PlanarSchoenflies) :
    UnitDiskCrosscutSeparation := by
  intro p hi ha hb hp
  have hb0 : p 1 ≠ 0 := by
    intro h
    rw [h,norm_zero] at hb
    exact zero_ne_one hb
  let R := Homeomorph.mulLeft₀ (p 1) hb0
  let q : Path ((p 1)⁻¹ * p 0) 1 := {
    toFun := fun t => (p 1)⁻¹ * p t
    continuous_toFun := continuous_const.mul p.continuous
    source' := rfl
    target' := inv_mul_cancel₀ hb0 }
  have hqp (t : PathTime) : R (q t) = p t := by
    change p 1 * ((p 1)⁻¹ * p t) = p t
    rw [← mul_assoc,mul_inv_cancel₀ hb0,one_mul]
  have hqnorm (t : PathTime) : ‖q t‖ = ‖p t‖ := by
    change ‖(p 1)⁻¹ * p t‖ = ‖p t‖
    rw [norm_mul,norm_inv,hb,inv_one,one_mul]
  have hqa : ‖(p 1)⁻¹ * p 0‖ = 1 := (hqnorm 0).trans ha
  have hqa1 : (p 1)⁻¹ * p 0 ≠ 1 := by
    intro h
    have he : p 0 = p 1 := by
      rw [← hqp 0]
      change p 1 * ((p 1)⁻¹ * p 0) = p 1
      rw [h,mul_one]
    have hh : (0 : PathTime) = 1 := hi he
    exact zero_ne_one (congrArg (fun t : PathTime => (t : ℝ)) hh)
  have hqi : Injective q := fun s t he => hi (by rw [← hqp s,← hqp t,he])
  have hqpint : ∀ t ∈ Ioo (0 : PathTime) 1, ‖q t‖ < 1 := by
    intro t ht
    rw [hqnorm]
    exact hp t ht
  obtain ⟨U,V,hU,hV,hUc,hVc,hd,hu,hfu,hfv⟩ :=
    disk_crosscut_sides_at_one hsch q hqi hqpint hqa hqa1
  have hRnorm (z : ℂ) : ‖R z‖ = ‖z‖ := by
    change ‖p 1 * z‖ = ‖z‖
    rw [norm_mul,hb,one_mul]
  have hRb : R '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa only [mem_ball_zero_iff,hRnorm] using hw
    · intro hz
      refine ⟨R.symm z,?_,R.apply_symm_apply z⟩
      rw [mem_ball_zero_iff,← hRnorm, R.apply_symm_apply]
      exact mem_ball_zero_iff.mp hz
  have hRrange : R '' range q = range p := by
    rw [← range_comp]
    exact congrArg range (funext hqp)
  refine ⟨R '' U,R '' V,R.isOpenMap U hU,R.isOpenMap V hV,
    hUc.image R R.continuous.continuousOn,hVc.image R R.continuous.continuousOn,
    ?_,?_,?_,?_⟩
  · rw [disjoint_iff_inter_eq_empty,← image_inter R.injective,hd.inter_eq,image_empty]
  · rw [← image_union,hu,image_sdiff R.injective,hRb,hRrange]
  · rw [← R.image_frontier,← hRb,← image_inter R.injective,hfu,
      image_inter R.injective,hRrange,hRb]
  · rw [← R.image_frontier,← hRb,← image_inter R.injective,hfv,
      image_inter R.injective,hRrange,hRb]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AlternatingBoundaryCoordinates ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma standardCirclePoint_sub (θ φ : UnitAddCircle) :
    standardCirclePoint (θ-φ) = (standardCirclePoint φ)⁻¹ * standardCirclePoint θ := by
  simp only [standardCirclePoint,AddCircle.homeomorphCircle_apply,sub_eq_add_neg,
    AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul,Circle.coe_inv]
  exact mul_comm _ _
lemma unitCircleCut_coe_of_mem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    unitCircleCut (s : UnitAddCircle) = s := by
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
    (by simpa only [zero_add] using hs))
lemma alternating_boundary_rotated_arcs (θ : Fin 4 → UnitAddCircle)
    (hθ : StrictMono (unitCircleCut ∘ θ)) :
    let a := (standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ 2)
    let x := (standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ 1)
    let y := (standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ 3)
    ∃ ha : ‖a‖ = 1, a ≠ 1 ∧ x ∈ range (boundaryClosingArc a ha) ∧
      y ∈ Metric.sphere (0 : ℂ) 1 \ range (boundaryClosingArc a ha) := by
  let t : Fin 4 → ℝ := unitCircleCut ∘ θ
  have h01 : t 0 < t 1 := hθ (by decide)
  have h12 : t 1 < t 2 := hθ (by decide)
  have h23 : t 2 < t 3 := hθ (by decide)
  have h0 : 0 ≤ t 0 := (unitCircleCut_mem (θ 0)).1
  have h3 : t 3 < 1 := (unitCircleCut_mem (θ 3)).2
  have hd (i : Fin 4) : (((t i-t 0 : ℝ) : UnitAddCircle)) = θ i-θ 0 := by
    rw [AddCircle.coe_sub]
    exact congrArg₂ (·-·) AddCircle.coe_equivIco AddCircle.coe_equivIco
  have he (i : Fin 4) : (standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ i) =
      standardCirclePoint ((t i-t 0 : ℝ) : UnitAddCircle) := by
    rw [hd,standardCirclePoint_sub]
  have h2mem : t 2-t 0 ∈ Ico (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcut : unitCircleCut (normalizedArgument
      ((standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ 2))) = t 2-t 0 := by
    rw [he,normalizedArgument_standardCirclePoint,unitCircleCut_coe_of_mem h2mem]
  have ha : ‖(standardCirclePoint (θ 0))⁻¹ * standardCirclePoint (θ 2)‖ = 1 := by
    rw [he]; exact Circle.norm_coe _
  refine ⟨ha,?_,?_,?_⟩
  · intro h
    have harg : normalizedArgument (1 : ℂ) = (0 : UnitAddCircle) := by
      rw [← standardCirclePoint_zero,normalizedArgument_standardCirclePoint]
    have hz := unitCircleCut_coe_of_mem (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    rw [AddCircle.coe_zero] at hz
    rw [h,harg,hz] at hcut
    linarith
  · let u : PathTime := ⟨(t 1-t 0)/(t 2-t 0),⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    refine ⟨u,?_⟩
    change standardCirclePoint ((unitCircleCut (normalizedArgument _) * (u : ℝ) : ℝ) : UnitAddCircle) = _
    rw [hcut,he]
    congr 2
    exact mul_div_cancel₀ _ (by linarith)
  · rw [← boundaryClosingArc_complement_image ha (by
      intro h
      have harg : normalizedArgument (1 : ℂ) = (0 : UnitAddCircle) := by
        rw [← standardCirclePoint_zero,normalizedArgument_standardCirclePoint]
      have hz := unitCircleCut_coe_of_mem (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
      rw [AddCircle.coe_zero] at hz
      rw [h,harg,hz] at hcut
      linarith)]
    exact ⟨t 3-t 0,⟨by rw [hcut]; linarith,by linarith⟩,(he 3).symm⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DyadicPathApproximation ===
section
open Set Function Filter Metric unitInterval
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
public def leftHalf (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
public def rightHalf (t : I) : I := ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
lemma dist_leftHalf (s t : I) : dist (leftHalf s) (leftHalf t) = (1 / 2 : ℝ) * dist s t := by
  change |(s : ℝ) / 2 - (t : ℝ) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [← sub_div, abs_div]
  norm_num
  ring
lemma dist_rightHalf (s t : I) : dist (rightHalf s) (rightHalf t) = (1 / 2 : ℝ) * dist s t := by
  change |((s : ℝ) + 1) / 2 - ((t : ℝ) + 1) / 2| = (1 / 2 : ℝ) * |(s : ℝ) - (t : ℝ)|
  rw [show ((s : ℝ) + 1) / 2 - ((t : ℝ) + 1) / 2 = ((s : ℝ) - t) / 2 by ring, abs_div]
  norm_num
  ring
public def dyadicSmallOscillation {E : Type*} [PseudoMetricSpace E] : ℕ → (I → E) → ℝ → Prop
  | 0, f, ε => ∀ s t, dist (f s) (f t) < ε
  | n + 1, f, ε => dyadicSmallOscillation n (f ∘ leftHalf) ε ∧
      dyadicSmallOscillation n (f ∘ rightHalf) ε
lemma dyadicSmallOscillation_of_modulus {E : Type*} [PseudoMetricSpace E]
    (n : ℕ) (f : I → E) (ε : ℝ)
    (hf : ∀ s t, dist s t ≤ (1 / 2 : ℝ)^n → dist (f s) (f t) < ε) :
    dyadicSmallOscillation n f ε := by
  induction n generalizing f with
  | zero =>
      intro s t
      apply hf
      simp only [pow_zero]
      change |(s : ℝ) - (t : ℝ)| ≤ 1
      exact abs_le.mpr ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  | succ n ih =>
      constructor
      · apply ih
        intro s t hst
        apply hf
        rw [dist_leftHalf, pow_succ']
        exact mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 2)
      · apply ih
        intro s t hst
        apply hf
        rw [dist_rightHalf, pow_succ']
        exact mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 1 / 2)
lemma exists_dyadicSmallOscillation {E : Type*} [PseudoMetricSpace E]
    {f : I → E} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, dyadicSmallOscillation n f ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n, dyadicSmallOscillation_of_modulus n f ε (fun s t hst => hmod (hst.trans_lt hn))⟩
lemma path_trans_pointwise_error {E : Type*} [MetricSpace E] {a b c : E}
    (γ₀ : Path a b) (γ₁ : Path b c) (f : I → E) {ε : ℝ}
    (h₀ : ∀ t, dist (γ₀ t) (f (leftHalf t)) < ε)
    (h₁ : ∀ t, dist (γ₁ t) (f (rightHalf t)) < ε) :
    ∀ t, dist ((γ₀.trans γ₁) t) (f t) < ε := by
  intro t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I := ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    have hs : leftHalf s = t := by apply Subtype.ext; dsimp [leftHalf, s]; ring
    simpa only [hs] using h₀ s
  · let s : I := ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.property.2⟩⟩
    have hs : rightHalf s = t := by apply Subtype.ext; dsimp [rightHalf, s]; ring
    simpa only [hs] using h₁ s
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DyadicPathReplacement ===
section
open Set Function Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
public def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩
@[simp] lemma leftHalf_zero : leftHalf 0 = 0 := by apply Subtype.ext; norm_num [leftHalf]
@[simp] lemma leftHalf_one : leftHalf 1 = halfTime := by apply Subtype.ext; norm_num [leftHalf, halfTime]
@[simp] lemma rightHalf_zero : rightHalf 0 = halfTime := by apply Subtype.ext; norm_num [rightHalf, halfTime]
@[simp] lemma rightHalf_one : rightHalf 1 = 1 := by apply Subtype.ext; norm_num [rightHalf]
lemma dyadic_path_replacement
    {E : Type*} [MetricSpace E] {K : Set E} {τ δ r η : ℝ}
    (hδ : 3 * τ ≤ δ)
    (hjoin : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∃ γ : Path x y, (∀ t, dist (γ t) x < r) ∧
        (∀ t, ∃ c ∈ K, dist (γ t) c < η))
    (n : ℕ) (f k : I → E) (hk : ∀ t, k t ∈ K)
    (hosc : dyadicSmallOscillation n f τ) (hnear : ∀ t, dist (f t) (k t) < τ) :
    ∃ γ : Path (k 0) (k 1), (∀ t, dist (γ t) (f t) < r + 2 * τ) ∧
      (∀ t, ∃ c ∈ K, dist (γ t) c < η) := by
  induction n generalizing f k with
  | zero =>
      have hxy : dist (k 0) (k 1) < δ := by
        have h0 := hnear 0
        have h1 := hnear 1
        have h01 := hosc 0 1
        have ht := dist_triangle (k 0) (f 0) (k 1)
        have ht' := dist_triangle (f 0) (f 1) (k 1)
        rw [dist_comm (k 0) (f 0)] at ht
        linarith
      obtain ⟨γ, hγ, hKγ⟩ := hjoin (k 0) (hk 0) (k 1) (hk 1) hxy
      refine ⟨γ, ?_, hKγ⟩
      intro t
      have h0 := hnear 0
      have hos := hosc 0 t
      have hgt := hγ t
      have ht := dist_triangle (γ t) (k 0) (f t)
      have ht' := dist_triangle (k 0) (f 0) (f t)
      rw [dist_comm (k 0) (f 0)] at ht'
      linarith
  | succ n ih =>
      have hleft := ih (f ∘ leftHalf) (k ∘ leftHalf) (fun t => hk (leftHalf t))
        hosc.1 (fun t => hnear (leftHalf t))
      have hright := ih (f ∘ rightHalf) (k ∘ rightHalf) (fun t => hk (rightHalf t))
        hosc.2 (fun t => hnear (rightHalf t))
      simp only [comp_apply, leftHalf_zero, leftHalf_one] at hleft
      simp only [comp_apply, rightHalf_zero, rightHalf_one] at hright
      obtain ⟨γ₀, he₀, hn₀⟩ := hleft
      obtain ⟨γ₁, he₁, hn₁⟩ := hright
      refine ⟨γ₀.trans γ₁, path_trans_pointwise_error γ₀ γ₁ f he₀ he₁, ?_⟩
      intro t
      have ht : (γ₀.trans γ₁) t ∈ range γ₀ ∪ range γ₁ := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]
        exact hn₀ s
      · rw [← hs]
        exact hn₁ s
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallConnectedMetricSets ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_uniform_small_connected_sets
    (X : Type*) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
      ∃ V : Set X, IsConnected V ∧ x ∈ V ∧ y ∈ V ∧
        ∀ a ∈ V, ∀ b ∈ V, dist a b < ε := by
  choose U hUsub hUopen hxU hUconn using fun x : X =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) x (ball x (ε / 2))
      (ball_mem_nhds x (by linarith))
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨δ, hδ, hcoverδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUopen hcover
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  obtain ⟨c, hc⟩ := hcoverδ x (mem_univ x)
  refine ⟨U c, hUconn c, hc (mem_ball_self hδ), hc ?_, ?_⟩
  · exact mem_ball.mpr (by simpa only [dist_comm] using hxy)
  · intro a ha b hb
    have ha' := mem_ball.mp (hUsub c ha)
    have hb' := mem_ball.mp (hUsub c hb)
    have ht := dist_triangle a c b
    rw [dist_comm c b] at ht
    linarith
lemma metric_connected_reflTransGen
    {X : Type*} [MetricSpace X] [PreconnectedSpace X] {ε : ℝ} (hε : 0 < ε) (x y : X) :
    Relation.ReflTransGen (fun a b : X => dist a b < ε) x y := by
  let S := {z : X | Relation.ReflTransGen (fun a b : X => dist a b < ε) x z}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (ball_mem_nhds z hε)
    intro w hw
    exact hz.tail (by simpa only [mem_ball, dist_comm] using hw)
  have hSc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply Filter.mem_of_superset (ball_mem_nhds z hε)
    intro w hw hwS
    exact hz (hwS.tail (mem_ball.mp hw))
  have hclosed : IsClosed S := by simpa only [compl_compl] using hSc.isClosed_compl
  have hEq : S = univ := (show IsClopen S from ⟨hclosed, hS⟩).eq_univ
    ⟨x, Relation.ReflTransGen.refl⟩
  exact (Set.eq_univ_iff_forall.mp hEq) y
lemma connected_set_metric_chain
    {X : Type*} [MetricSpace X] {S : Set X} (hS : IsConnected S)
    {ε : ℝ} (hε : 0 < ε) (x y : S) :
    Relation.ReflTransGen (fun a b : S => dist (a : X) (b : X) < ε) x y := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  exact metric_connected_reflTransGen hε x y
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedSetPolygonalApproximation ===
section
open Set Function Metric
open scoped unitInterval Topology
noncomputable section
namespace CircleDomainRigidity
lemma metric_chain_path_near_set
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ε : ℝ} (hε : 0 < ε) {x y : S}
    (h : Relation.ReflTransGen (fun a b : S => dist (a : E) (b : E) < ε) x y) :
    ∃ γ : Path (x : E) (y : E), ∀ t, ∃ c ∈ S, dist (γ t) c < ε := by
  induction h with
  | refl =>
      refine ⟨Path.refl (x : E), fun t => ⟨x, x.property, ?_⟩⟩
      simpa using hε
  | @tail b c hprev hbc ih =>
      obtain ⟨γ, hγ⟩ := ih
      refine ⟨γ.trans (Path.segment (b : E) (c : E)), ?_⟩
      intro t
      have ht : γ.trans (Path.segment (b : E) (c : E)) t ∈
          range γ ∪ range (Path.segment (b : E) (c : E)) := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        exact hγ u
      · refine ⟨b, b.property, ?_⟩
        rw [← hu, Path.segment_apply, dist_lineMap_left, Real.norm_eq_abs,
          abs_of_nonneg u.property.1]
        exact (mul_le_mul_of_nonneg_right u.property.2 dist_nonneg).trans_lt (by simpa using hbc)
lemma connected_set_path_near
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsConnected S) {ε : ℝ} (hε : 0 < ε) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ γ : Path x y, ∀ t, ∃ c ∈ S, dist (γ t) c < ε := by
  exact metric_chain_path_near_set hε (connected_set_metric_chain hS hε ⟨x, hx⟩ ⟨y, hy⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LocalApproximatePaths ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma uniform_local_approximate_paths
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∀ η : ℝ, 0 < η → ∃ γ : Path x y,
        (∀ t, dist (γ t) x < ε) ∧ (∀ t, ∃ c ∈ K, dist (γ t) c < η) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ, hδ, hlocal⟩ := exists_uniform_small_connected_sets K (show 0 < ε / 3 by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy η hη
  obtain ⟨V, hV, hxV, hyV, hdiam⟩ := hlocal ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have hS : IsConnected (Subtype.val '' V) := hV.image _ continuous_subtype_val.continuousOn
  have hxS : x ∈ Subtype.val '' V := ⟨⟨x, hx⟩, hxV, rfl⟩
  have hyS : y ∈ Subtype.val '' V := ⟨⟨y, hy⟩, hyV, rfl⟩
  obtain ⟨γ, hγ⟩ := connected_set_path_near hS (lt_min hη (show 0 < ε / 3 by linarith)) hxS hyS
  refine ⟨γ, ?_, ?_⟩
  · intro t
    obtain ⟨c, ⟨a, ha, rfl⟩, htc⟩ := hγ t
    have hd := hdiam a ha ⟨x, hx⟩ hxV
    have he := lt_of_lt_of_le htc (min_le_right η (ε / 3))
    have ht := dist_triangle (γ t) (a : E) x
    change dist (a : E) x < ε / 3 at hd
    linarith
  · intro t
    obtain ⟨c, ⟨a, ha, rfl⟩, htc⟩ := hγ t
    exact ⟨a, a.property, htc.trans_le (min_le_left η (ε / 3))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPathApproximationStep ===
section
open Set Function Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma path_near_set_selector {E : Type*} [MetricSpace E] {K : Set E}
    {x y : E} (γ : Path x y) (hx : x ∈ K) (hy : y ∈ K) {τ : ℝ} (hτ : 0 < τ)
    (hnear : ∀ t, ∃ c ∈ K, dist (γ t) c < τ) :
    ∃ k : I → E, (∀ t, k t ∈ K) ∧ k 0 = x ∧ k 1 = y ∧
      ∀ t, dist (γ t) (k t) < τ := by
  classical
  let k : I → E := fun t => if t = 0 then x else if t = 1 then y else (hnear t).choose
  refine ⟨k, ?_, by simp [k], by simp [k], ?_⟩
  · intro t
    by_cases h0 : t = 0
    · simp only [k, if_pos h0]
      exact hx
    · by_cases h1 : t = 1
      · simp only [k, if_neg h0, if_pos h1]
        exact hy
      · simp only [k, if_neg h0, if_neg h1]
        exact (hnear t).choose_spec.1
  · intro t
    by_cases h0 : t = 0
    · subst t
      simpa [k] using hτ
    · by_cases h1 : t = 1
      · subst t
        simpa [k] using hτ
      · simp only [k, if_neg h0, if_neg h1]
        exact (hnear t).choose_spec.2
lemma compact_path_approximation_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < ρ) →
      ∀ η : ℝ, 0 < η → ∃ β : Path x y,
        (∀ t, dist (β t) (γ t) < ε) ∧ (∀ t, ∃ c ∈ K, dist (β t) c < η) := by
  obtain ⟨δ, hδ, hlocal⟩ := uniform_local_approximate_paths hK (show 0 < ε / 4 by linarith)
  let ρ := min (δ / 4) (ε / 4)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρδ : 3 * ρ ≤ δ := by
    have h := min_le_left (δ / 4) (ε / 4)
    dsimp [ρ]
    linarith
  have hρε : ε / 4 + 2 * ρ < ε := by
    have h := min_le_right (δ / 4) (ε / 4)
    dsimp [ρ]
    linarith
  refine ⟨ρ, hρ, ?_⟩
  intro x hx y hy γ hnear η hη
  obtain ⟨k, hk, hk0, hk1, hγk⟩ := path_near_set_selector γ hx hy hρ hnear
  obtain ⟨n, hosc⟩ := exists_dyadicSmallOscillation γ.continuous hρ
  have hjoin : ∀ a ∈ K, ∀ b ∈ K, dist a b < δ →
      ∃ β : Path a b, (∀ t, dist (β t) a < ε / 4) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < η) := fun a ha b hb hab =>
    hlocal a ha b hb hab η hη
  have h := dyadic_path_replacement hρδ hjoin n γ k hk hosc hγk
  rw [hk0, hk1] at h
  obtain ⟨β, hβ, hβK⟩ := h
  exact ⟨β, fun t => (hβ t).trans hρε, hβK⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedSetPathLimit ===
section
open Set Function Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma closed_set_path_limit
    {E : Type*} [MetricSpace E] [CompleteSpace E] {K : Set E} (hK : IsClosed K)
    {x y : E} (γ : ℕ → Path x y) (d η : ℕ → ℝ) (hd : Summable d) (hd0 : ∀ n, 0 ≤ d n)
    (hstep : ∀ n t, dist (γ n t) (γ (n + 1) t) ≤ d n)
    (hη : Tendsto η atTop (𝓝 0)) (hnear : ∀ n t, ∃ c ∈ K, dist (γ n t) c < η n) :
    ∃ β : Path x y, (∀ t, β t ∈ K) ∧
      ∀ n t, dist (γ n t) (β t) ≤ ∑' j, d (n + j) := by
  let F : ℕ → C(I, E) := fun n => (γ n).toContinuousMap
  have hdist : ∀ n, dist (F n) (F (n + 1)) ≤ d n := fun n =>
    (ContinuousMap.dist_le (hd0 n)).mpr (hstep n)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hdist hd)
  have hpt : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (g t)) := fun t =>
    (continuous_eval_const t).continuousAt.tendsto.comp hg
  have h0 : g 0 = x := by
    have h : Tendsto (fun _ : ℕ => x) atTop (𝓝 (g 0)) := by simpa [F] using hpt 0
    exact tendsto_nhds_unique h tendsto_const_nhds
  have h1 : g 1 = y := by
    have h : Tendsto (fun _ : ℕ => y) atTop (𝓝 (g 1)) := by simpa [F] using hpt 1
    exact tendsto_nhds_unique h tendsto_const_nhds
  let β : Path x y := { toContinuousMap := g, source' := h0, target' := h1 }
  refine ⟨β, ?_, ?_⟩
  · intro t
    choose c hc hdistance using fun n => hnear n t
    have hct : Tendsto c atTop (𝓝 (g t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hFe := Metric.tendsto_nhds.mp (hpt t) (ε / 2) (by linarith)
      have hηe := hη.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
      filter_upwards [hFe, hηe] with n hn hηn
      have hd' := hdistance n
      have ht := dist_triangle (c n) (F n t) (g t)
      rw [dist_comm (c n) (F n t)] at ht
      change dist (γ n t) (g t) < ε / 2 at hn
      change dist (c n) (g t) ≤ dist (γ n t) (c n) + dist (γ n t) (g t) at ht
      linarith
    exact hK.mem_of_tendsto hct (Eventually.of_forall hc)
  · intro n t
    have ht := dist_le_tsum_of_dist_le_of_tendsto d hdist hd hg n
    exact (ContinuousMap.dist_apply_le_dist t).trans ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.IteratedPathApproximation ===
section
open Set Function Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma iterate_path_approximations
    {E : Type*} [MetricSpace E] [CompleteSpace E] {K : Set E} (hK : IsClosed K)
    {x y : E} (d ρ : ℕ → ℝ) (hd : Summable d) (hd0 : ∀ n, 0 ≤ d n)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (γ₀ : Path x y) (hγ₀ : ∀ t, ∃ c ∈ K, dist (γ₀ t) c < ρ 0)
    (hstep : ∀ n, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < ρ n) →
      ∃ β : Path x y, (∀ t, dist (γ t) (β t) ≤ d n) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < ρ (n + 1))) :
    ∃ β : Path x y, (∀ t, β t ∈ K) ∧ ∀ t, dist (γ₀ t) (β t) ≤ ∑' n, d n := by
  let Stage (n : ℕ) := {γ : Path x y // ∀ t, ∃ c ∈ K, dist (γ t) c < ρ n}
  have hnext (n : ℕ) (p : Stage n) :
      ∃ q : Stage (n + 1), ∀ t, dist (p.val t) (q.val t) ≤ d n := by
    obtain ⟨β, he, hn⟩ := hstep n p.val p.property
    exact ⟨⟨β, hn⟩, he⟩
  let P : (n : ℕ) → Stage n := fun n => Nat.rec ⟨γ₀, hγ₀⟩ (fun j p => (hnext j p).choose) n
  have hPstep : ∀ n t, dist ((P n).val t) ((P (n + 1)).val t) ≤ d n := by
    intro n t
    exact (hnext n (P n)).choose_spec t
  obtain ⟨β, hβK, hβ⟩ := closed_set_path_limit hK (fun n => (P n).val) d ρ hd hd0 hPstep hρ
    (fun n => (P n).property)
  refine ⟨β, hβK, ?_⟩
  intro t
  simpa only [P, Nat.rec_zero, Nat.zero_add] using hβ 0 t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLocalPaths ===
section
open Set Function Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma compact_uniform_local_paths
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ∃ β : Path x y, (∀ t, β t ∈ K) ∧ ∀ t, dist (β t) x < ε := by
  obtain ⟨δ, hδ, hlocal⟩ := uniform_local_approximate_paths hK (show 0 < ε / 2 by linarith)
  let d : ℕ → ℝ := fun n => (ε / 8) * (1 / 2 : ℝ)^n
  have hdpos : ∀ n, 0 < d n := fun n => by dsimp [d]; positivity
  have hdsum : Summable d := summable_geometric_two.mul_left (ε / 8)
  have hdval : (∑' n, d n) = ε / 4 := by
    rw [show d = fun n => (ε / 8) * (1 / 2 : ℝ)^n by rfl, tsum_mul_left, tsum_geometric_two]
    ring
  choose ρ hρpos hreplace using fun n => compact_path_approximation_step hK (hdpos n)
  let τ : ℕ → ℝ := fun n => min (ρ n) (1 / (n + 1 : ℝ))
  have hτpos : ∀ n, 0 < τ n := fun n => lt_min (hρpos n) (by positivity)
  have hτlim : Tendsto τ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hτpos n).le) (fun n => min_le_right _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  obtain ⟨γ₀, hγ₀diam, hγ₀near⟩ := hlocal x hx y hy hxy (τ 0) (hτpos 0)
  have hstep : ∀ n, ∀ γ : Path x y,
      (∀ t, ∃ c ∈ K, dist (γ t) c < τ n) →
      ∃ β : Path x y, (∀ t, dist (γ t) (β t) ≤ d n) ∧
        (∀ t, ∃ c ∈ K, dist (β t) c < τ (n + 1)) := by
    intro n γ hn
    have hn' : ∀ t, ∃ c ∈ K, dist (γ t) c < ρ n := by
      intro t
      obtain ⟨c, hc, htc⟩ := hn t
      exact ⟨c, hc, htc.trans_le (min_le_left _ _)⟩
    obtain ⟨β, hβ, hβK⟩ := hreplace n x hx y hy γ hn' (τ (n + 1)) (hτpos (n + 1))
    exact ⟨β, fun t => by simpa only [dist_comm] using (hβ t).le, hβK⟩
  obtain ⟨β, hβK, hβ⟩ := iterate_path_approximations hK.isClosed d τ hdsum
    (fun n => (hdpos n).le) hτlim γ₀ hγ₀near hstep
  refine ⟨β, hβK, ?_⟩
  intro t
  have ht := hβ t
  rw [hdval, dist_comm] at ht
  have ht₀ := hγ₀diam t
  have htri := dist_triangle (β t) (γ₀ t) x
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLocalPathConnectivity ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma compact_subset_locallyPathConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) [LocallyConnectedSpace K] :
    LocallyPathConnectedSpace K := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨δ, hδ, hpaths⟩ := compact_uniform_local_paths hK hε
  apply mem_of_superset (Metric.ball_mem_nhds x hδ)
  intro y hy
  obtain ⟨β, hβK, hβsmall⟩ := hpaths x x.property y y.property (by simpa only [mem_ball, Subtype.dist_eq, dist_comm] using hy)
  let γ : Path x y :=
    { toFun := fun t => ⟨β t, hβK t⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext β.source
      target' := Subtype.ext β.target }
  refine ⟨γ, fun t => hball ?_⟩
  exact hβsmall t
lemma compact_metric_locallyPathConnected
    (X : Type*) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  let e : X ≃ₜ range (kuratowskiEmbedding X) :=
    (kuratowskiEmbedding.isometry X).isEmbedding.toHomeomorph
  let : LocallyConnectedSpace (range (kuratowskiEmbedding X)) :=
    e.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyPathConnectedSpace (range (kuratowskiEmbedding X)) :=
    compact_subset_locallyPathConnected
      (isCompact_range (kuratowskiEmbedding.isometry X).continuous)
  exact e.symm.isQuotientMap.locallyPathConnectedSpace
lemma compact_metric_connected_open_paths
    (X : Type*) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) (hconn : IsConnected U) : IsPathConnected U := by
  let := compact_metric_locallyPathConnected X
  exact hU.isConnected_iff_isPathConnected.mp hconn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ContinuousRunningMaximum ===
section
open Set
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
public def runningMaximum (k : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  let F : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p => k (min p.1 p.2), k.continuous.comp (continuous_fst.min continuous_snd)⟩
  ⟨fun t => ‖F.curry t‖, continuous_norm.comp F.curry.continuous⟩
lemma runningMaximum_nonneg (k : C(unitInterval, ℝ)) (t : unitInterval) :
    0 ≤ runningMaximum k t := by
  dsimp only [runningMaximum, ContinuousMap.coe_mk]
  exact norm_nonneg _
lemma le_runningMaximum (k : C(unitInterval, ℝ)) {s t : unitInterval} (hst : s ≤ t) :
    k s ≤ runningMaximum k t := by
  let F : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun p => k (min p.1 p.2), k.continuous.comp (continuous_fst.min continuous_snd)⟩
  have hh := (F.curry t).norm_coe_le_norm s
  change ‖k (min t s)‖ ≤ runningMaximum k t at hh
  rw [min_eq_right hst, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh
lemma runningMaximum_le (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u)
    {t : unitInterval} {c : ℝ} (hc : 0 ≤ c) (h : ∀ u ≤ t, k u ≤ c) :
    runningMaximum k t ≤ c := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro u
  change ‖k (min t u)‖ ≤ c
  rw [Real.norm_eq_abs, abs_of_nonneg (hk _)]
  exact h _ (min_le_left _ _)
lemma runningMaximum_mono (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u) :
    Monotone (runningMaximum k) := by
  intro s t hst
  exact runningMaximum_le k hk (runningMaximum_nonneg k t)
    (fun u hu => le_runningMaximum k (hu.trans hst))
lemma runningMaximum_eq_of_constant (k : C(unitInterval, ℝ)) (hk : ∀ u, 0 ≤ k u)
    {s t : unitInterval} (hst : s ≤ t) (heq : ∀ u ∈ Icc s t, k u = k s) :
    runningMaximum k s = runningMaximum k t := by
  apply le_antisymm (runningMaximum_mono k hk hst)
  apply runningMaximum_le k hk (runningMaximum_nonneg k s)
  intro u hut
  by_cases hus : u ≤ s
  · exact le_runningMaximum k hus
  · rw [heq u ⟨le_of_not_ge hus, hut⟩]
    exact le_runningMaximum k le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathLoopErasure ===
section
open Set Function Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
variable {a b : unitInterval}
public def erasePathLoop (g : C(unitInterval, X)) (a b : unitInterval)
    (hab : a ≤ b) (heq : g a = g b) : C(unitInterval, X) where
  toFun := (Iic b).piecewise (fun t => g (min t a)) g
  continuous_toFun := by
    apply Continuous.piecewise _ (g.continuous.comp (continuous_id.min continuous_const))
      g.continuous
    intro t ht
    have ht' : t = b := by
      have h := frontier_Iic_subset b ht
      simpa only [mem_singleton_iff] using h
    subst t
    change g (min b a) = g b
    simpa only [min_eq_right hab] using heq
lemma erasePathLoop_of_le (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : t ≤ a) : erasePathLoop g a b hab heq t = g t := by
  simp [erasePathLoop, ht.trans hab, min_eq_left ht]
lemma erasePathLoop_of_mem (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : t ∈ Icc a b) : erasePathLoop g a b hab heq t = g a := by
  simp [erasePathLoop, ht.2, min_eq_right ht.1]
lemma erasePathLoop_of_ge (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {t : unitInterval} (ht : b ≤ t) : erasePathLoop g a b hab heq t = g t := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [erasePathLoop_of_mem g hab heq ⟨hab, le_rfl⟩] using heq
  · simp [erasePathLoop, ht.not_ge]
lemma erasePathLoop_pair (g : C(unitInterval, X)) (hab : a ≤ b) (heq : g a = g b)
    {s t : unitInterval} (hst : s ≤ t) :
    erasePathLoop g a b hab heq s = erasePathLoop g a b hab heq t ∨
    ∃ u ∈ Icc s t, ∃ v ∈ Icc s t,
      erasePathLoop g a b hab heq s = g u ∧ erasePathLoop g a b hab heq t = g v := by
  by_cases hsa : s ≤ a
  · have hs := erasePathLoop_of_le g hab heq hsa
    by_cases hta : t ≤ a
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩, hs,
        erasePathLoop_of_le g hab heq hta⟩
    by_cases htb : t ≤ b
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, a, ⟨hsa, le_of_not_ge hta⟩, hs,
        erasePathLoop_of_mem g hab heq ⟨le_of_not_ge hta, htb⟩⟩
    · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩, hs,
        erasePathLoop_of_ge g hab heq (le_of_not_ge htb)⟩
  by_cases hsb : s ≤ b
  · have hs := erasePathLoop_of_mem g hab heq ⟨le_of_not_ge hsa, hsb⟩
    by_cases htb : t ≤ b
    · exact Or.inl (hs.trans (erasePathLoop_of_mem g hab heq
        ⟨(le_of_not_ge hsa).trans hst, htb⟩).symm)
    · exact Or.inr ⟨b, ⟨hsb, le_of_not_ge htb⟩, t, ⟨hst, le_rfl⟩,
        hs.trans heq, erasePathLoop_of_ge g hab heq (le_of_not_ge htb)⟩
  · exact Or.inr ⟨s, ⟨le_rfl, hst⟩, t, ⟨hst, le_rfl⟩,
      erasePathLoop_of_ge g hab heq (le_of_not_ge hsb),
      erasePathLoop_of_ge g hab heq ((le_of_not_ge hsb).trans hst)⟩
lemma unitInterval_dist_le_of_mem_Icc {s t u v : unitInterval}
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) : dist u v ≤ dist s t := by
  change |(u : ℝ) - v| ≤ |(s : ℝ) - t|
  have hu₁ : (s : ℝ) ≤ u := hu.1
  have hu₂ : (u : ℝ) ≤ t := hu.2
  have hv₁ : (s : ℝ) ≤ v := hv.1
  have hv₂ : (v : ℝ) ≤ t := hv.2
  rw [abs_of_nonpos (show (s : ℝ) - t ≤ 0 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Modulus.PathIntervalOscillation ===
section
open Set Function Metric Bornology
open scoped Topology unitInterval NNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def pathOscillation (S : Set unitInterval) (g : C(unitInterval, X)) : ℝ :=
  Metric.diam (g '' S)
lemma path_image_isBounded (S : Set unitInterval) (g : C(unitInterval, X)) :
    IsBounded (g '' S) :=
  (isCompact_range g.continuous).isBounded.subset (image_subset_range g S)
lemma pathOscillation_le_add (S : Set unitInterval) (g h : C(unitInterval, X)) :
    pathOscillation S g ≤ pathOscillation S h + 2 * dist g h := by
  apply diam_le_of_forall_dist_le (by unfold pathOscillation; positivity)
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have h₁ := ContinuousMap.dist_apply_le_dist (f := g) (g := h) s
  have h₂ := ContinuousMap.dist_apply_le_dist (f := g) (g := h) t
  have h₃ := dist_le_diam_of_mem (path_image_isBounded S h)
    (mem_image_of_mem h hs) (mem_image_of_mem h ht)
  have h₄ := dist_triangle (g s) (h s) (g t)
  have h₅ := dist_triangle (h s) (h t) (g t)
  rw [dist_comm (h t) (g t)] at h₅
  dsimp [pathOscillation] at *
  linarith
lemma lipschitzWith_pathOscillation (S : Set unitInterval) :
    LipschitzWith 2 (pathOscillation (X := X) S) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [Real.dist_eq]
  have h₁ := pathOscillation_le_add S g h
  have h₂ := pathOscillation_le_add S h g
  rw [dist_comm h g] at h₂
  change |pathOscillation S g - pathOscillation S h| ≤ 2 * dist g h
  exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma continuous_pathOscillation (S : Set unitInterval) :
    Continuous (pathOscillation (X := X) S) :=
  (lipschitzWith_pathOscillation S).continuous
lemma pathOscillation_erase_le (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b) (s t : unitInterval) :
    pathOscillation (Icc s t) (erasePathLoop g a b hab heq) ≤ pathOscillation (Icc s t) g := by
  apply diam_le_of_forall_dist_le Metric.diam_nonneg
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  wlog huv : u ≤ v generalizing u v
  · simpa only [dist_comm] using this v hv u hu (le_of_not_ge huv)
  rcases erasePathLoop_pair g hab heq huv with hsame | ⟨p, hp, q, hq, hup, hvq⟩
  · simpa only [hsame, dist_self] using (Metric.diam_nonneg (s := g '' Icc s t))
  · rw [hup, hvq]
    exact dist_le_diam_of_mem (path_image_isBounded (Icc s t) g)
      (mem_image_of_mem g ⟨hu.1.trans hp.1, hp.2.trans hv.2⟩)
      (mem_image_of_mem g ⟨hu.1.trans hq.1, hq.2.trans hv.2⟩)
lemma pathOscillation_erase_eq_zero (g : C(unitInterval, X))
    {a b s t : unitInterval} (hab : a ≤ b) (heq : g a = g b)
    (hs : a ≤ s) (ht : t ≤ b) :
    pathOscillation (Icc s t) (erasePathLoop g a b hab heq) = 0 := by
  apply le_antisymm _ Metric.diam_nonneg
  apply diam_le_of_forall_dist_le le_rfl
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [erasePathLoop_of_mem g hab heq ⟨hs.trans hu.1, hu.2.trans ht⟩,
    erasePathLoop_of_mem g hab heq ⟨hs.trans hv.1, hv.2.trans ht⟩, dist_self]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactLoopPathFamily ===
section
open Set Function Filter Topology Metric
open scoped Topology UniformConvergence unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def loopPathFamily (f : C(unitInterval, X)) : Set C(unitInterval, X) :=
  {g | g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f ∧
    ∀ ε δ : ℝ, (∀ s t : unitInterval, dist s t ≤ δ → dist (f s) (f t) ≤ ε) →
      ∀ s t : unitInterval, dist s t ≤ δ → dist (g s) (g t) ≤ ε}
lemma mem_loopPathFamily_self (f : C(unitInterval, X)) : f ∈ loopPathFamily f :=
  ⟨rfl, rfl, Subset.rfl, fun _ _ h => h⟩
lemma isClosed_loopPathFamily (f : C(unitInterval, X)) : IsClosed (loopPathFamily f) := by
  have hc : IsClosed {g : C(unitInterval, X) | range g ⊆ range f} := by
    simp only [range_subset_iff]
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => (isCompact_range f.continuous).isClosed.preimage
      (continuous_eval_const t)
  have hm : IsClosed {g : C(unitInterval, X) |
      ∀ ε δ : ℝ, (∀ s t : unitInterval, dist s t ≤ δ → dist (f s) (f t) ≤ ε) →
        ∀ s t : unitInterval, dist s t ≤ δ → dist (g s) (g t) ≤ ε} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun ε => isClosed_iInter fun δ => isClosed_iInter fun _ =>
      isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const
  exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    ((isClosed_eq (continuous_eval_const 1) continuous_const).inter (hc.inter hm))
lemma equicontinuous_loopPathFamily (f : C(unitInterval, X)) :
    Equicontinuous (fun g : loopPathFamily f => ((g : C(unitInterval, X)) : unitInterval → X)) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by linarith)
  refine ⟨δ / 2, by linarith, ?_⟩
  intro y hy g
  have hh := g.property.2.2.2 (ε / 2) (δ / 2)
    (fun s t hst => (hmod (lt_of_le_of_lt hst (by linarith))).le) x y
    (by simpa only [dist_comm] using hy.le)
  exact hh.trans_lt (by linarith)
lemma isCompact_loopPathFamily [CompleteSpace X] (f : C(unitInterval, X)) : IsCompact (loopPathFamily f) := by
  have hcover : ⋃₀ {K : Set unitInterval | IsCompact K} = univ := by
    exact eq_univ_of_forall fun z => mem_sUnion.mpr ⟨{z}, isCompact_singleton, mem_singleton z⟩
  let : T2Space (unitInterval →ᵤ[{K : Set unitInterval | IsCompact K}] X) :=
    UniformOnFun.t2Space_of_covering hcover
  have he : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set unitInterval | IsCompact K} ∘
        (fun g : C(unitInterval, X) => (g : unitInterval → X))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (fun K hK => hK) he (fun K _ => (equicontinuous_loopPathFamily f).equicontinuousOn K)
    (fun _ _ z _ => ⟨range f, isCompact_range f.continuous, fun g hg =>
      hg.2.2.1 (mem_range_self z)⟩)
  rwa [(isClosed_loopPathFamily f).closure_eq] at hc
lemma erasePathLoop_mem (f g : C(unitInterval, X)) (hg : g ∈ loopPathFamily f)
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b) :
    erasePathLoop g a b hab heq ∈ loopPathFamily f := by
  refine ⟨(erasePathLoop_of_le g hab heq bot_le).trans hg.1,
    (erasePathLoop_of_ge g hab heq le_top).trans hg.2.1, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    by_cases ht : t ≤ b
    · change (Iic b).piecewise (fun t => g (min t a)) g t ∈ range f
      simpa only [Set.piecewise, mem_Iic, ht, ↓reduceIte] using hg.2.2.1 (mem_range_self (min t a))
    · change (Iic b).piecewise (fun t => g (min t a)) g t ∈ range f
      simpa only [Set.piecewise, mem_Iic, ht, ↓reduceIte] using hg.2.2.1 (mem_range_self t)
  · intro ε δ hmod s t hst
    have hε : 0 ≤ ε := by
      have hh := hmod s s
      by_cases hδ : 0 ≤ δ
      · simpa using hh (by simpa using hδ)
      · exact False.elim (hδ (dist_nonneg.trans hst))
    wlog horder : s ≤ t generalizing s t
    · simpa only [dist_comm] using this t s (by simpa only [dist_comm] using hst) (le_of_not_ge horder)
    rcases erasePathLoop_pair g hab heq horder with hsame | ⟨u, hu, v, hv, hsu, htv⟩
    · simpa only [hsame, dist_self] using hε
    · rw [hsu, htv]
      exact hg.2.2.2 ε δ hmod u v ((unitInterval_dist_le_of_mem_Icc hu hv).trans hst)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LoopOscillationMinimum ===
section
open Set Function Filter Metric TopologicalSpace
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def pathTestInterval (n : ℕ) : Set unitInterval :=
  Icc (denseSeq unitInterval n.unpair.1) (denseSeq unitInterval n.unpair.2)
public def loopOscillationTerm (n : ℕ) (g : C(unitInterval, X)) : ℝ :=
  (1 / 2 : ℝ)^n * min 1 (pathOscillation (pathTestInterval n) g)
public def loopOscillationCost (g : C(unitInterval, X)) : ℝ :=
  ∑' n, loopOscillationTerm n g
lemma loopOscillationTerm_nonneg (n : ℕ) (g : C(unitInterval, X)) :
    0 ≤ loopOscillationTerm n g :=
  mul_nonneg (by positivity) (le_min zero_le_one Metric.diam_nonneg)
lemma loopOscillationTerm_le (n : ℕ) (g : C(unitInterval, X)) :
    loopOscillationTerm n g ≤ (1 / 2 : ℝ)^n := by
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)
lemma summable_loopOscillationTerm (g : C(unitInterval, X)) :
    Summable (fun n => loopOscillationTerm n g) :=
  Summable.of_nonneg_of_le (fun n => loopOscillationTerm_nonneg n g)
    (fun n => loopOscillationTerm_le n g) summable_geometric_two
lemma continuous_loopOscillationCost : Continuous (loopOscillationCost (X := X)) := by
  apply continuous_tsum (fun n => continuous_const.mul
    (continuous_const.min (continuous_pathOscillation (pathTestInterval n)))) summable_geometric_two
  intro n g
  change ‖loopOscillationTerm n g‖ ≤ (1 / 2 : ℝ)^n
  rw [Real.norm_eq_abs, abs_of_nonneg (loopOscillationTerm_nonneg n g)]
  exact loopOscillationTerm_le n g
lemma loopOscillationCost_erase_lt (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b) (heq : g a = g b)
    (hstrict : ∃ n, pathTestInterval n ⊆ Icc a b ∧
      0 < pathOscillation (pathTestInterval n) g) :
    loopOscillationCost (erasePathLoop g a b hab heq) < loopOscillationCost g := by
  obtain ⟨n, hsub, hn⟩ := hstrict
  have hle : ∀ k, loopOscillationTerm k (erasePathLoop g a b hab heq) ≤
      loopOscillationTerm k g := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact min_le_min_left 1 (pathOscillation_erase_le g hab heq _ _)
  have hz : pathOscillation (pathTestInterval n) (erasePathLoop g a b hab heq) = 0 := by
    apply le_antisymm _ Metric.diam_nonneg
    apply diam_le_of_forall_dist_le le_rfl
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [erasePathLoop_of_mem g hab heq (hsub hu),
      erasePathLoop_of_mem g hab heq (hsub hv), dist_self]
  have hlt : loopOscillationTerm n (erasePathLoop g a b hab heq) < loopOscillationTerm n g := by
    unfold loopOscillationTerm
    rw [hz, min_eq_right zero_le_one, mul_zero]
    exact mul_pos (by positivity) (lt_min zero_lt_one hn)
  exact Summable.tsum_lt_tsum hle hlt (summable_loopOscillationTerm _) (summable_loopOscillationTerm _)
lemma exists_loopOscillation_minimum [CompleteSpace X] (f : C(unitInterval, X)) :
    ∃ g ∈ loopPathFamily f, ∀ h ∈ loopPathFamily f, loopOscillationCost g ≤ loopOscillationCost h :=
  (isCompact_loopPathFamily f).exists_isMinOn ⟨f, mem_loopPathFamily_self f⟩
    continuous_loopOscillationCost.continuousOn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LooplessPath ===
section
open Set Function Metric TopologicalSpace
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
lemma dense_interval_closure {a b : unitInterval} (hab : a < b) :
    Icc a b ⊆ closure (Ioo a b ∩ range (denseSeq unitInterval)) := by
  have hsub : Ioo a b ⊆ closure (Ioo a b ∩ range (denseSeq unitInterval)) := by
    intro t ht
    apply isOpen_Ioo.inter_closure
    exact ⟨ht, (denseRange_denseSeq unitInterval) t⟩
  simpa only [closure_Ioo hab.ne, closure_closure] using closure_mono hsub
lemma nonconstant_loop_detected (g : C(unitInterval, X))
    {a b : unitInterval} (hab : a ≤ b)
    (hnc : ∃ u ∈ Icc a b, g u ≠ g a) :
    ∃ n, pathTestInterval n ⊆ Icc a b ∧ 0 < pathOscillation (pathTestInterval n) g := by
  have hlt : a < b := hab.lt_of_ne (by
    intro he
    subst b
    obtain ⟨u, hu, hne⟩ := hnc
    exact hne (congrArg g (le_antisymm hu.2 hu.1)))
  let D := Ioo a b ∩ range (denseSeq unitInterval)
  have hclosure : Icc a b ⊆ closure D := dense_interval_closure hlt
  have hD : D.Nonempty := by
    obtain ⟨t, ht, htr⟩ := (denseRange_denseSeq unitInterval).inter_open_nonempty
      (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hlt)
    exact ⟨t, ht, htr⟩
  obtain ⟨c, hc⟩ := hD
  have hne : ∃ s ∈ D, ∃ t ∈ D, g s ≠ g t := by
    by_contra! hall
    have heq : closure D ⊆ {t | g t = g c} := by
      apply closure_minimal _ (isClosed_eq g.continuous continuous_const)
      exact fun t ht => hall t ht c hc
    obtain ⟨u, hu, hnu⟩ := hnc
    exact hnu ((heq (hclosure hu)).trans (heq (hclosure ⟨le_rfl, hab⟩)).symm)
  obtain ⟨s, hs, t, ht, hst⟩ := hne
  wlog hord : s ≤ t generalizing s t
  · exact this t ht s hs hst.symm (le_of_not_ge hord)
  obtain ⟨i, rfl⟩ := hs.2
  obtain ⟨j, rfl⟩ := ht.2
  refine ⟨Nat.pair i j, ?_, ?_⟩
  · simp only [pathTestInterval, Nat.unpair_pair]
    exact Icc_subset_Icc hs.1.1.le ht.1.2.le
  · change 0 < Metric.diam (g '' pathTestInterval (Nat.pair i j))
    apply Metric.diam_pos _ (path_image_isBounded _ _)
    refine ⟨g (denseSeq unitInterval i), ?_, g (denseSeq unitInterval j), ?_, hst⟩
    · exact mem_image_of_mem g (by simpa only [pathTestInterval, Nat.unpair_pair, mem_Icc] using And.intro le_rfl hord)
    · exact mem_image_of_mem g (by simpa only [pathTestInterval, Nat.unpair_pair, mem_Icc] using And.intro hord le_rfl)
lemma exists_loopless_path [CompleteSpace X] (f : C(unitInterval, X)) :
    ∃ g ∈ loopPathFamily f, ∀ a b : unitInterval, a ≤ b → g a = g b →
      ∀ u ∈ Icc a b, g u = g a := by
  obtain ⟨g, hg, hmin⟩ := exists_loopOscillation_minimum f
  refine ⟨g, hg, ?_⟩
  intro a b hab heq
  by_contra! hbad
  have hstrict := loopOscillationCost_erase_lt g hab heq (nonconstant_loop_detected g hab hbad)
  exact hstrict.not_ge (hmin _ (erasePathLoop_mem f g hg hab heq))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LooplessTimeCoordinate ===
section
open Set Function Metric TopologicalSpace
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def prefixDistance (g : C(unitInterval, X)) (a : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun t => min 1 (infDist (g t) (g '' Iic a)),
    continuous_const.min ((continuous_infDist_pt (g '' Iic a)).comp g.continuous)⟩
lemma prefixDistance_nonneg (g : C(unitInterval, X)) (a t : unitInterval) :
    0 ≤ prefixDistance g a t := le_min zero_le_one infDist_nonneg
lemma prefixDistance_le_one (g : C(unitInterval, X)) (a t : unitInterval) :
    prefixDistance g a t ≤ 1 := min_le_left _ _
lemma prefixDistance_eq_zero (g : C(unitInterval, X)) {a t : unitInterval} (ht : t ≤ a) :
    prefixDistance g a t = 0 := by
  change min 1 (infDist (g t) (g '' Iic a)) = 0
  rw [infDist_zero_of_mem (mem_image_of_mem g ht), min_eq_right zero_le_one]
lemma prefixDistance_pos (g : C(unitInterval, X))
    (hloop : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {a t : unitInterval} (hat : a ≤ t) (hne : g a ≠ g t) :
    0 < prefixDistance g a t := by
  apply lt_min zero_lt_one
  have hc : IsClosed (g '' Iic a) := (isClosed_Iic.isCompact.image g.continuous).isClosed
  rw [← infDist_pos_iff_notMem_closure (s := g '' Iic a) ⟨g 0, mem_image_of_mem g (show (0 : unitInterval) ≤ a from bot_le)⟩, hc.closure_eq]
  rintro ⟨u, hu, heq⟩
  exact hne ((hloop u t (hu.trans hat) heq a ⟨hu, hat⟩).trans heq)
lemma prefixRunning_eq_zero (g : C(unitInterval, X)) {a t : unitInterval} (ht : t ≤ a) :
    runningMaximum (prefixDistance g a) t = 0 := by
  apply le_antisymm _ (runningMaximum_nonneg _ _)
  exact runningMaximum_le _ (prefixDistance_nonneg g a) le_rfl
    (fun u hu => (prefixDistance_eq_zero g (hu.trans ht)).le)
lemma prefixRunning_eq_of_loop (g : C(unitInterval, X))
    (hloop : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    (a : unitInterval) {s t : unitInterval} (hst : s ≤ t) (heq : g s = g t) :
    runningMaximum (prefixDistance g a) s = runningMaximum (prefixDistance g a) t := by
  apply runningMaximum_eq_of_constant _ (prefixDistance_nonneg g a) hst
  intro u hu
  change min 1 (infDist (g u) _) = min 1 (infDist (g s) _)
  rw [hloop s t hst heq u hu]
lemma dense_prefix_separates (g : C(unitInterval, X)) {s t : unitInterval}
    (hst : s < t) (hne : g s ≠ g t) :
    ∃ n, s < denseSeq unitInterval n ∧ denseSeq unitInterval n < t ∧
      g (denseSeq unitInterval n) ≠ g t := by
  by_contra! hall
  have hd : Ioo s t ∩ range (denseSeq unitInterval) ⊆ {u | g u = g t} := by
    rintro u ⟨hu, n, rfl⟩
    exact hall n hu.1 hu.2
  have hclosed : IsClosed {u | g u = g t} := isClosed_eq g.continuous continuous_const
  exact hne (closure_minimal hd hclosed (dense_interval_closure hst ⟨le_rfl, hst.le⟩))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LooplessSeparatingCoordinate ===
section
open Set Function Metric TopologicalSpace
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
public def looplessCoordinateTerm (g : C(unitInterval, X)) (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => (1 / 2 : ℝ)^n * runningMaximum (prefixDistance g (denseSeq unitInterval n)) t,
    continuous_const.mul (runningMaximum _).continuous⟩
lemma looplessCoordinateTerm_nonneg (g : C(unitInterval, X)) (n : ℕ) (t : unitInterval) :
    0 ≤ looplessCoordinateTerm g n t :=
  mul_nonneg (by positivity) (runningMaximum_nonneg _ _)
lemma looplessCoordinateTerm_le (g : C(unitInterval, X)) (n : ℕ) (t : unitInterval) :
    looplessCoordinateTerm g n t ≤ (1 / 2 : ℝ)^n := by
  apply (mul_le_mul_of_nonneg_left _ (by positivity)).trans_eq (mul_one _)
  exact runningMaximum_le _ (prefixDistance_nonneg _ _) zero_le_one
    (fun u _ => prefixDistance_le_one _ _ u)
lemma summable_looplessCoordinateTerm (g : C(unitInterval, X)) (t : unitInterval) :
    Summable (fun n => looplessCoordinateTerm g n t) :=
  Summable.of_nonneg_of_le (fun n => looplessCoordinateTerm_nonneg g n t)
    (fun n => looplessCoordinateTerm_le g n t) summable_geometric_two
public def looplessCoordinate (g : C(unitInterval, X)) : C(unitInterval, ℝ) where
  toFun t := ∑' n, looplessCoordinateTerm g n t
  continuous_toFun := by
    apply continuous_tsum (fun n => (looplessCoordinateTerm g n).continuous) summable_geometric_two
    intro n t
    rw [Real.norm_eq_abs, abs_of_nonneg (looplessCoordinateTerm_nonneg g n t)]
    exact looplessCoordinateTerm_le g n t
lemma looplessCoordinate_mono (g : C(unitInterval, X)) : Monotone (looplessCoordinate g) := by
  intro s t hst
  exact Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left
      (runningMaximum_mono _ (prefixDistance_nonneg _ _) hst) (by positivity))
    (summable_looplessCoordinateTerm g s) (summable_looplessCoordinateTerm g t)
lemma looplessCoordinate_eq_of_eq (g : C(unitInterval, X))
    (hloop : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {s t : unitInterval} (heq : g s = g t) : looplessCoordinate g s = looplessCoordinate g t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this heq.symm (le_of_not_ge hst)).symm
  apply tsum_congr
  intro n
  change (1 / 2 : ℝ)^n * _ = (1 / 2 : ℝ)^n * _
  rw [prefixRunning_eq_of_loop g hloop _ hst heq]
lemma looplessCoordinate_lt_of_ne (g : C(unitInterval, X))
    (hloop : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    {s t : unitInterval} (hst : s ≤ t) (hne : g s ≠ g t) :
    looplessCoordinate g s < looplessCoordinate g t := by
  have hlt : s < t := lt_of_le_of_ne hst (fun h => hne (congrArg g h))
  obtain ⟨n, hsn, hnt, hne'⟩ := dense_prefix_separates g hlt hne
  have hle : ∀ k, looplessCoordinateTerm g k s ≤ looplessCoordinateTerm g k t :=
    fun k => mul_le_mul_of_nonneg_left
      (runningMaximum_mono _ (prefixDistance_nonneg _ _) hst) (by positivity)
  have hterm : looplessCoordinateTerm g n s < looplessCoordinateTerm g n t := by
    change (1 / 2 : ℝ)^n * _ < (1 / 2 : ℝ)^n * _
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [prefixRunning_eq_zero g hsn.le]
    exact (prefixDistance_pos g hloop hnt.le hne').trans_le (le_runningMaximum _ le_rfl)
  exact Summable.tsum_lt_tsum hle hterm
    (summable_looplessCoordinateTerm g s) (summable_looplessCoordinateTerm g t)
lemma looplessCoordinate_fibers (g : C(unitInterval, X))
    (hloop : ∀ s t : unitInterval, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s)
    (s t : unitInterval) : looplessCoordinate g s = looplessCoordinate g t ↔ g s = g t := by
  constructor
  · intro h
    by_contra hne
    rcases le_total s t with hst | hts
    · exact (looplessCoordinate_lt_of_ne g hloop hst hne).ne h
    · exact (looplessCoordinate_lt_of_ne g hloop hts (Ne.symm hne)).ne h.symm
  · exact looplessCoordinate_eq_of_eq g hloop
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RealCoordinateSimplePath ===
section
open Set Function
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma simplePath_of_real_coordinate {X : Type*} [TopologicalSpace X]
    (g : C(unitInterval, X)) (q : C(unitInterval, ℝ)) (hqmono : Monotone q)
    (hfibers : ∀ s t, q s = q t ↔ g s = g t) (hne : g 0 ≠ g 1) :
    ∃ β : Path (g 0) (g 1), Injective β ∧ range β ⊆ range g := by
  let e : unitInterval → range q := fun t => ⟨q t, mem_range_self t⟩
  have he : Continuous e := q.continuous.subtype_mk _
  have hes : Surjective e := by
    rintro ⟨x, t, rfl⟩
    exact ⟨t, rfl⟩
  let r : range q → unitInterval := fun z => Classical.choose z.property
  have hr (z : range q) : q (r z) = z := Classical.choose_spec z.property
  let α : range q → X := fun z => g (r z)
  have hαe : α ∘ e = g := by
    funext t
    apply (hfibers _ _).mp
    exact hr (e t)
  have hα : Continuous α :=
    (Topology.IsQuotientMap.of_surjective_continuous hes he).continuous_iff.mpr
      (hαe ▸ g.continuous)
  have hαinj : Injective α := by
    intro z w h
    apply Subtype.ext
    exact (hr z).symm.trans (((hfibers _ _).mpr h).trans (hr w))
  have hq : q 0 < q 1 := lt_of_le_of_ne (hqmono bot_le)
    (fun h => hne ((hfibers 0 1).mp h))
  have hqr : Icc (q 0) (q 1) ⊆ range q :=
    (intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from bot_le)
      q.continuous.continuousOn).trans (image_subset_range _ _)
  let p : unitInterval → range q := fun t =>
    ⟨q 0 + (q 1 - q 0) * (t : ℝ), hqr (by
      have ht₀ := t.property.1
      have ht₁ := t.property.2
      constructor <;> nlinarith)⟩
  have hp : Continuous p :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hp0 : (p 0 : ℝ) = q 0 := by simp [p]
  have hp1 : (p 1 : ℝ) = q 1 := by simp [p]
  have hpinj : Injective p := by
    intro s t h
    have hv := congrArg Subtype.val h
    change q 0 + (q 1 - q 0) * (s : ℝ) = q 0 + (q 1 - q 0) * (t : ℝ) at hv
    apply Subtype.ext
    nlinarith
  let β : Path (g 0) (g 1) :=
    { toFun := fun t => α (p t)
      continuous_toFun := hα.comp hp
      source' := (hfibers _ _).mp ((hr (p 0)).trans hp0)
      target' := (hfibers _ _).mp ((hr (p 1)).trans hp1) }
  refine ⟨β, hαinj.comp hpinj, ?_⟩
  rintro z ⟨t, rfl⟩
  exact ⟨r (p t), rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimpleArcsProof ===
section
open Set Function
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
lemma exists_injective_subpath {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x y : X} (γ : Path x y) (hne : x ≠ y) :
    ∃ β : Path x y, Injective β ∧ range β ⊆ range γ := by
  obtain ⟨g, hg, hloop⟩ := exists_loopless_path γ.toContinuousMap
  have hg0 : g 0 = x := hg.1.trans γ.source
  have hg1 : g 1 = y := hg.2.1.trans γ.target
  have hgne : g 0 ≠ g 1 := fun h => hne (hg0.symm.trans (h.trans hg1))
  obtain ⟨β, hβinj, hβrange⟩ := simplePath_of_real_coordinate g (looplessCoordinate g)
    (looplessCoordinate_mono g) (looplessCoordinate_fibers g hloop) hgne
  refine ⟨β.cast hg0.symm hg1.symm, hβinj, ?_⟩
  exact hβrange.trans hg.2.2.1
theorem hasSimpleArcsInConnectedOpens_compact_metric
    (X : Type*) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] :
    HasSimpleArcsInConnectedOpens X := by
  intro U hU hconn x hx y hy hne
  obtain ⟨γ, hγ⟩ := (compact_metric_connected_open_paths X hU hconn).joinedIn x hx y hy
  obtain ⟨β, hβinj, hβrange⟩ := exists_injective_subpath γ hne
  exact ⟨β, hβinj, hβrange.trans (range_subset_iff.mpr hγ)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ThickenedContinuumDisk ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_inner_disk_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1-r < δ := by
  obtain ⟨r,hr,hr1⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1)
    (by linarith : 1-δ < 1))
  exact ⟨r,(le_max_left _ _).trans_lt hr,hr1,by linarith [le_max_right (0 : ℝ) (1-δ)]⟩
lemma inner_disk_scale_dist {r : ℝ} (_hr : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : dist (r • z) z ≤ 1-r := by
  calc
    dist (r • z) z = ‖(r-1) • z‖ := by rw [dist_eq_norm,sub_smul,one_smul]
    _ = (1-r) * ‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr1)]; ring
    _ ≤ (1-r)*1 := mul_le_mul_of_nonneg_left hz (by linarith)
    _ = 1-r := mul_one _
lemma isConnected_thickening_inter_disk {A : Set ℂ} (hA : IsConnected A)
    (hAd : A ⊆ closedBall (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (thickening δ A ∩ ball (0 : ℂ) 1) := by
  obtain ⟨r,hr,hr1,hrδ⟩ := exists_inner_disk_scale hδ
  let C := (fun z : ℂ => r • z) '' A
  have hC : IsConnected C := hA.image _ (continuous_const_smul (T := ℂ) r).continuousOn
  have hscaled (a : ℂ) (ha : a ∈ A) :
      r • a ∈ ball a δ ∩ ball (0 : ℂ) 1 := by
    have han : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp (hAd ha)
    refine ⟨(inner_disk_scale_dist hr hr1 han).trans_lt hrδ,?_⟩
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le han).trans_lt hr1
  have hCU : C ⊆ thickening δ A ∩ ball (0 : ℂ) 1 := by
    rintro z ⟨a,ha,rfl⟩
    exact ⟨mem_thickening_iff.mpr ⟨a,ha,(hscaled a ha).1⟩,(hscaled a ha).2⟩
  have hp : IsPreconnected (⋃ a : A, C ∪ (ball (a : ℂ) δ ∩ ball 0 1)) := by
    obtain ⟨c,hc⟩ := hC.nonempty
    apply isPreconnected_iUnion
    · exact ⟨c,mem_iInter.mpr (fun _ => Or.inl hc)⟩
    · intro a
      exact hC.isPreconnected.union (r • (a : ℂ)) ⟨a,a.property,rfl⟩ (hscaled a a.property)
        ((convex_ball (a : ℂ) δ).inter (convex_ball 0 1)).isPreconnected
  have he : (⋃ a : A, C ∪ (ball (a : ℂ) δ ∩ ball 0 1)) =
      thickening δ A ∩ ball (0 : ℂ) 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha⟩ := mem_iUnion.mp hz
      rcases ha with h | h
      · exact hCU h
      · exact ⟨mem_thickening_iff.mpr ⟨a,a.property,h.1⟩,h.2⟩
    · rintro ⟨hz,hzb⟩
      obtain ⟨a,ha,hza⟩ := mem_thickening_iff.mp hz
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,Or.inr ⟨hza,hzb⟩⟩
  obtain ⟨c,hc⟩ := hC.nonempty
  exact ⟨⟨c,hCU hc⟩,he ▸ hp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CrosscutAvoidingContinuum ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma radial_segment_in_thickened_disk {A : Set ℂ} {a : ℂ} (ha : a ∈ A)
    (han : ‖a‖ = 1) {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hrδ : 1-r < δ) :
    range (Path.segment a (r • a)) ⊆ insert a (thickening δ A ∩ ball (0 : ℂ) 1) := by
  rintro z ⟨t,rfl⟩
  by_cases ht0 : t = 0
  · exact Or.inl (by rw [ht0,(Path.segment a (r • a)).source])
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
    (fun h => ht0 (Subtype.ext h.symm))
  let s : ℝ := 1-(t : ℝ)+(t : ℝ)*r
  have hsr : r ≤ s := by dsimp [s]; nlinarith [t.property.2]
  have hs : 0 < s := hr.trans_le hsr
  have hs1 : s < 1 := by dsimp [s]; nlinarith
  have he : Path.segment a (r • a) t = s • a := by
    simp only [Path.segment_apply,AffineMap.lineMap_apply_module,smul_smul,← add_smul]
    rfl
  rw [he]
  right
  refine ⟨mem_thickening_iff.mpr ⟨a,ha,?_⟩,?_⟩
  · exact (inner_disk_scale_dist hs hs1 han.le).trans_lt (by linarith)
  · rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hs,han,mul_one]
    exact hs1
lemma exists_disk_crosscut_avoiding {A B : Set ℂ}
    (hAc : IsCompact A) (hA : IsConnected A) (hAd : A ⊆ closedBall (0 : ℂ) 1)
    (hBc : IsClosed B) (hAB : Disjoint A B)
    {a b : ℂ} (ha : a ∈ A) (hb : b ∈ A) (han : ‖a‖ = 1) (hbn : ‖b‖ = 1)
    (hab : a ≠ b) :
    ∃ p : Path a b, Injective p ∧
      (∀ t ∈ Ioo (0 : PathTime) 1, ‖p t‖ < 1) ∧ Disjoint (range p) B := by
  obtain ⟨δ,hδ,hδB⟩ := hAc.exists_thickening_subset_open hBc.isOpen_compl
    (Set.disjoint_left.mp hAB)
  obtain ⟨r,hr,hr1,hrδ⟩ := exists_inner_disk_scale hδ
  let U := thickening δ A ∩ ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_thickening.inter isOpen_ball
  have hUc : IsConnected U := isConnected_thickening_inter_disk hA hAd hδ
  have hmem (x : ℂ) (hx : x ∈ A) : r • x ∈ U := by
    have hxn := mem_closedBall_zero_iff.mp (hAd hx)
    refine ⟨mem_thickening_iff.mpr ⟨x,hx,(inner_disk_scale_dist hr hr1 hxn).trans_lt hrδ⟩,?_⟩
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hxn).trans_lt hr1
  obtain ⟨η,hη⟩ := (hU.isConnected_iff_isPathConnected.mp hUc).joinedIn _ (hmem a ha) _ (hmem b hb)
  let γ := ((Path.segment a (r • a)).trans η).trans (Path.segment b (r • b)).symm
  have hγ : range γ ⊆ insert a (insert b U) := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    apply union_subset
    · apply union_subset
      · exact (radial_segment_in_thickened_disk ha han hr hr1 hrδ).trans
          (insert_subset_insert (subset_insert b U))
      · exact (range_subset_iff.mpr hη).trans ((subset_insert b U).trans (subset_insert a _))
    · intro z hz
      rcases radial_segment_in_thickened_disk hb hbn hr hr1 hrδ hz with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  obtain ⟨p,hpi,hpγ⟩ := exists_injective_subpath γ hab
  have hp := hpγ.trans hγ
  refine ⟨p,hpi,?_,?_⟩
  · intro t ht
    rcases hp (mem_range_self t) with he | he | hu
    · have he' : p t = p 0 := he.trans p.source.symm
      exact (ne_of_gt ht.1 (hpi he')).elim
    · have he' : p t = p 1 := he.trans p.target.symm
      exact (ne_of_lt ht.2 (hpi he')).elim
    · exact mem_ball_zero_iff.mp hu.2
  · apply Set.disjoint_left.mpr
    intro z hz hzB
    rcases hp hz with rfl | rfl | hu
    · exact Set.disjoint_left.mp hAB ha hzB
    · exact Set.disjoint_left.mp hAB hb hzB
    · exact hδB hu.1 hzB
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CrosscutBoundarySeparation ===
section
open Set Function Metric Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma crosscut_closed_side_locally_open {a : ℂ} (p : Path a 1) (ha : ‖a‖ = 1)
    (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range p ∪ range (boundaryClosingArc a ha))
    (hinside : jordanInterior H ⊆ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ closure (jordanInterior H)) (hzp : z ∉ range p) :
    ∃ ε > 0, ball z ε ∩ closedBall (0 : ℂ) 1 ⊆ closure (jordanInterior H) := by
  by_cases hzJ : z ∈ jordanInterior H
  · obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (jordanInterior_isOpen H) z hzJ
    exact ⟨ε,hε,fun _ h => subset_closure (hball h.1)⟩
  · have hzf : z ∈ frontier (jordanInterior H) := by
      rw [(jordanInterior_isOpen H).frontier_eq]
      exact ⟨hz,hzJ⟩
    have hc : IsClosed (range p) := (isCompact_range p.continuous).isClosed
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hzp
    refine ⟨ε,hε,closed_disk_neighborhood_in_filling H hinside hzf hε ?_⟩
    rintro w ⟨hw,hwf⟩
    rw [hf] at hwf
    rcases hwf with hwp | ⟨t,rfl⟩
    · exact (hball hw hwp).elim
    · exact mem_sphere_zero_iff_norm.mpr (boundaryClosingArc_norm a ha t)
lemma connected_avoiding_crosscut_one_side {a : ℂ} (p : Path a 1) (ha : ‖a‖ = 1)
    (H : ℂ ≃ₜ ℂ)
    (hf : frontier (jordanInterior H) = range p ∪ range (boundaryClosingArc a ha))
    (hinside : jordanInterior H ⊆ ball (0 : ℂ) 1)
    {B : Set ℂ} (hB : IsPreconnected B) (hBd : B ⊆ closedBall (0 : ℂ) 1)
    (hBp : Disjoint B (range p)) :
    B ⊆ closure (jordanInterior H) ∨ B ⊆ (closure (jordanInterior H))ᶜ := by
  let T : Set B := {z | (z : ℂ) ∈ closure (jordanInterior H)}
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB
  have hc : IsClosed T := isClosed_closure.preimage continuous_subtype_val
  have ho : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨ε,hε,hball⟩ := crosscut_closed_side_locally_open p ha H hf hinside hz
      (fun h => Set.disjoint_left.mp hBp z.property h)
    have hn : ∀ᶠ w : B in 𝓝 z, (w : ℂ) ∈ ball z.val ε :=
      continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    filter_upwards [hn] with w hw
    exact hball ⟨hw,hBd w.property⟩
  by_cases hn : T.Nonempty
  · left
    have h := (show IsClopen T from ⟨hc,ho⟩).eq_univ hn
    intro z hz
    have hzT : (⟨z,hz⟩ : B) ∈ T := h.symm ▸ mem_univ _
    exact hzT
  · right
    intro z hz hzc
    exact hn ⟨⟨z,hz⟩,hzc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskCrossingProof ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem unitDiskAlternatingContinua (hsch : PlanarSchoenflies) : UnitDiskAlternatingContinua := by
  intro A B hAc hA hBc hB hAd hBd θ hθ h0 h2 h1 h3
  by_contra hn
  have hAB : Disjoint A B := Set.disjoint_left.mpr (fun z hzA hzB => hn ⟨z,hzA,hzB⟩)
  let z : Fin 4 → ℂ := fun i => standardCirclePoint (θ i)
  have hz0 : z 0 ≠ 0 := by
    intro h
    have he := Circle.norm_coe ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) (θ 0))
    change ‖z 0‖ = 1 at he
    rw [h,norm_zero] at he
    exact zero_ne_one he
  have h20 : z 2 ≠ z 0 := by
    intro h
    have he := congrArg unitCircleCut (standardCirclePoint_injective h)
    exact (ne_of_gt (hθ (by decide : (0 : Fin 4) < 2))) he
  obtain ⟨p,hpi,hpint,hpB⟩ := exists_disk_crosscut_avoiding hAc hA hAd hBc.isClosed hAB
    h2 h0 (Circle.norm_coe _) (Circle.norm_coe _) h20
  let R := Homeomorph.mulLeft₀ (z 0) hz0
  let q : Path ((z 0)⁻¹ * z 2) 1 := {
    toFun := fun t => (z 0)⁻¹ * p t
    continuous_toFun := continuous_const.mul p.continuous
    source' := by rw [p.source]
    target' := by rw [p.target,inv_mul_cancel₀ hz0] }
  have hqp (t : PathTime) : R (q t) = p t := by
    change z 0 * ((z 0)⁻¹ * p t) = p t
    rw [← mul_assoc,mul_inv_cancel₀ hz0,one_mul]
  have hRnorm (w : ℂ) : ‖R.symm w‖ = ‖w‖ := by
    change ‖(z 0)⁻¹ * w‖ = ‖w‖
    rw [norm_mul,norm_inv,show ‖z 0‖ = 1 from Circle.norm_coe _,inv_one,one_mul]
  have hqi : Injective q := fun s t he => hpi (by rw [← hqp s,← hqp t,he])
  have hqint : ∀ t ∈ Ioo (0 : PathTime) 1, ‖q t‖ < 1 := by
    intro t ht
    change ‖R.symm (p t)‖ < 1
    rw [hRnorm]
    exact hpint t ht
  obtain ⟨ha,ha1,hx,hy⟩ := alternating_boundary_rotated_arcs θ hθ
  obtain ⟨H,hf,_,hinside⟩ := exists_disk_crosscut_jordan hsch q hqi hqint ha ha1
  let C := R.symm '' B
  have hC : IsPreconnected C := hB.isPreconnected.image R.symm R.symm.continuous.continuousOn
  have hCd : C ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨w,hw,rfl⟩
    rw [mem_closedBall_zero_iff,hRnorm]
    exact mem_closedBall_zero_iff.mp (hBd hw)
  have hCq : Disjoint C (range q) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨b,hb,he⟩ ⟨t,ht⟩
    have hpt : p t = b := by
      rw [← hqp t,ht,← he,R.apply_symm_apply]
    exact Set.disjoint_left.mp hpB ⟨t,hpt⟩ hb
  have hxC : (z 0)⁻¹ * z 1 ∈ C := ⟨z 1,h1,rfl⟩
  have hyC : (z 0)⁻¹ * z 3 ∈ C := ⟨z 3,h3,rfl⟩
  have hxcl : (z 0)⁻¹ * z 1 ∈ closure (jordanInterior H) :=
    frontier_subset_closure (hf ▸ Or.inr hx)
  have hynot : (z 0)⁻¹ * z 3 ∉ closure (jordanInterior H) := by
    have he := disk_crosscut_exterior_circle q ha hqint H hf hinside
    have hh := he.symm ▸ hy
    exact hh.1
  rcases connected_avoiding_crosscut_one_side q ha H hf hinside hC hCd hCq with h | h
  · exact hynot (h hyC)
  · exact h hxC hxcl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PathSelectionProof ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem borelPathRelationSelection : BorelPathRelationSelection := by
  intro μ R hR hfull
  have ha : AnalyticSet R := hR.analyticSet
  rw [AnalyticSet] at ha
  rcases ha with hempty | ⟨q,hq,hqR⟩
  · obtain ⟨α,hα⟩ := hfull (ContinuousMap.const PathTime OnePoint.infty)
    rw [hempty] at hα
    exact hα.elim
  · let g : (ℕ → ℕ) → C(PathTime, Sphere) := fun b => (q b).1
    have hsurj : Surjective g := by
      intro γ
      obtain ⟨α,hα⟩ := hfull γ
      rw [← hqR] at hα
      obtain ⟨b,hb⟩ := hα
      exact ⟨b,congrArg Prod.fst hb⟩
    obtain ⟨b,hb,hinv⟩ := exists_nullMeasurable_baire_rightInverse
      (μ : Measure C(PathTime, Sphere)) g hq.fst hsurj
    refine ⟨fun γ => (q (b γ)).2,hq.snd.measurable.comp_nullMeasurable hb,?_⟩
    intro γ
    have hmem : q (b γ) ∈ R := hqR ▸ mem_range_self (b γ)
    have he : q (b γ) = (γ,(q (b γ)).2) := Prod.ext (hinv γ) rfl
    rwa [he] at hmem
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Model ===
section
open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
namespace CenteredDiskEndpoint
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public def absoluteDiskAverage (f : Plane → ℝ) (x : Plane) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in Metric.ball x r, ENNReal.ofReal |f y|) /
    ENNReal.ofReal (Real.pi * r ^ 2)
public def maximal (f : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), absoluteDiskAverage f x r
public def maximalReal (f : Plane → ℝ) (x : Plane) : ℝ := (maximal f x).toReal
public def testPartial (φ : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)
public def HasWeakGradient (f : Plane → ℝ) (g : Plane → Plane) : Prop :=
  ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ i : Fin 2, (∫ x, f x * testPartial φ i x) = -∫ x, g x i * φ x
public def InW11Loc (f : Plane → ℝ) : Prop :=
  LocallyIntegrable f ∧
    ∃ g : Plane → Plane, LocallyIntegrable g ∧ HasWeakGradient f g
public def gradientNorm (g : Plane → Plane) : ℝ := ∫ x, ‖g x‖
public def EndpointStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Plane → ℝ) (g : Plane → Plane),
      Integrable f → Integrable g → HasWeakGradient f g →
      (∀ᵐ x, maximal f x ≠ ⊤) ∧
      LocallyIntegrable (maximalReal f) ∧
      InW11Loc (maximalReal f) ∧
      ∃ G : Plane → Plane, Integrable G ∧
        HasWeakGradient (maximalReal f) G ∧ gradientNorm G ≤ C * gradientNorm g
public def diskAverage (f : Plane → ℝ) (x : Plane) (r : ℝ) : ℝ :=
  (∫ y in Metric.ball x r, f y) / (Real.pi * r ^ 2)
public def InW11 (f : Plane → ℝ) : Prop :=
  Integrable f ∧ ∃ g : Plane → Plane, Integrable g ∧ HasWeakGradient f g
end CenteredDiskEndpoint
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Basic ===
section
open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
namespace CenteredDiskEndpoint
theorem volume_disk (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_nonneg,
    ENNReal.ofReal_pow hr]
  exact mul_comm _ _
theorem absoluteDiskAverage_eq_ofReal {f : Plane → ℝ} {x : Plane} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) (hr : 0 < r) :
    absoluteDiskAverage f x r = ENNReal.ofReal (diskAverage (fun y => |f y|) x r) := by
  have hden : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr)
  rw [absoluteDiskAverage, diskAverage, ENNReal.ofReal_div_of_pos hden,
    ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall (fun y => abs_nonneg (f y)))]
theorem absoluteDiskAverage_ne_top {f : Plane → ℝ} {x : Plane} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball x r)) (hr : 0 < r) :
    absoluteDiskAverage f x r ≠ ⊤ := by
  rw [absoluteDiskAverage_eq_ofReal hf hr]
  exact ENNReal.ofReal_ne_top
theorem absoluteDiskAverage_le_maximal (f : Plane → ℝ) (x : Plane) {r : ℝ}
    (hr : 0 < r) : absoluteDiskAverage f x r ≤ maximal f x := by
  exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
theorem maximal_abs (f : Plane → ℝ) : maximal (fun y => |f y|) = maximal f := by
  funext x
  simp only [maximal, absoluteDiskAverage, abs_abs]
theorem inW11_of_gradient {f : Plane → ℝ} {g : Plane → Plane}
    (hf : Integrable f) (hg : Integrable g) (hw : HasWeakGradient f g) : InW11 f :=
  ⟨hf, g, hg, hw⟩
theorem inW11Loc_of_gradient {f : Plane → ℝ} {g : Plane → Plane}
    (hf : LocallyIntegrable f) (hg : Integrable g) (hw : HasWeakGradient f g) : InW11Loc f :=
  ⟨hf, g, hg.locallyIntegrable, hw⟩
theorem integral_smul_sub_const {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {b : α → E} {K : α → ℝ}
    (hb : Integrable b μ) (hK : Integrable (fun y => K y • b y) μ)
    (hzero : ∫ y, b y ∂μ = 0) (c : ℝ) :
    (∫ y, (K y - c) • b y ∂μ) = ∫ y, K y • b y ∂μ := by
  simp_rw [sub_smul]
  have hc : Integrable (fun y => c • b y) μ := hb.smul c
  rw [integral_sub hK hc, integral_smul, hzero, smul_zero, sub_zero]
theorem localized_cancellation {b : Plane → Plane} {K : Plane → ℝ}
    (hb : Integrable b) (hzero : ∫ y, b y = 0)
    {L : ℝ≥0} (hK : LipschitzWith L K) (z : Plane) {s : ℝ}
    (hsupp : ∀ᵐ y, b y ≠ 0 → ‖y - z‖ ≤ s) :
    ‖∫ y, K y • b y‖ ≤ (L : ℝ) * s * ∫ y, ‖b y‖ := by
  have hbound : ∀ᵐ y, ‖(K y - K z) • b y‖ ≤ ((L : ℝ) * s) * ‖b y‖ := by
    filter_upwards [hsupp] with y hy
    by_cases hby : b y = 0
    · simp [hby]
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((hK.norm_sub_le y z).trans (mul_le_mul_of_nonneg_left (hy hby) L.coe_nonneg))
        (norm_nonneg _)
  have hdiff : Integrable (fun y => (K y - K z) • b y) :=
    (hb.norm.smul ((L : ℝ) * s)).mono'
      ((hK.continuous.sub continuous_const).aestronglyMeasurable.smul hb.aestronglyMeasurable)
      hbound
  have hprod : Integrable (fun y => K y • b y) := by
    have h := hdiff.add (hb.smul (K z))
    change Integrable (fun y => (K y - K z) • b y + K z • b y) at h
    simpa only [← add_smul, sub_add_cancel] using h
  rw [← integral_smul_sub_const hb hprod hzero (K z)]
  calc
    ‖∫ y, (K y - K z) • b y‖ ≤ ∫ y, ((L : ℝ) * s) * ‖b y‖ :=
      norm_integral_le_of_norm_le (hb.norm.smul ((L : ℝ) * s)) hbound
    _ = (L : ℝ) * s * ∫ y, ‖b y‖ := integral_const_mul _ _
end CenteredDiskEndpoint
namespace CenteredDiskEndpoint
open InnerProductSpace
open scoped RealInnerProductSpace
theorem HasWeakGradient.congr_ae {f f' : Plane → ℝ} {g g' : Plane → Plane}
    (h : HasWeakGradient f g) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    HasWeakGradient f' g' := by
  intro φ hφ hφc i
  calc
    (∫ x, f' x * testPartial φ i x) = ∫ x, f x * testPartial φ i x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    _ = -∫ x, g x i * φ x := h φ hφ hφc i
    _ = -∫ x, g' x i * φ x := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
theorem HasWeakGradient.ae_unique {f : Plane → ℝ} {g g' : Plane → Plane}
    (h : HasWeakGradient f g) (h' : HasWeakGradient f g')
    (hg : LocallyIntegrable g) (hg' : LocallyIntegrable g') : g =ᵐ[volume] g' := by
  have hcoord (i : Fin 2) : ∀ᵐ x, g x i = g' x i := by
    have hgi : LocallyIntegrable (fun x => g x i) := fun x =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrableAtFilter_comp (hg x)
    have hgi' : LocallyIntegrable (fun x => g' x i) := fun x =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrableAtFilter_comp (hg' x)
    apply ae_eq_of_integral_contDiff_smul_eq hgi hgi'
    intro φ hφ hφc
    have heq := (h φ hφ hφc i).symm.trans (h' φ hφ hφc i)
    simpa only [neg_inj, smul_eq_mul, mul_comm] using heq
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext i
  exact hx i
theorem classicalGradient_apply (f : Plane → ℝ) (x : Plane) (i : Fin 2) :
    gradient f x i = testPartial f i x := by
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, testPartial] using
    (inner_gradient_left (f := f) (x := x) (y := EuclideanSpace.single i 1))
theorem contDiff_hasWeakGradient {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakGradient f (gradient f) := by
  intro φ hφ hφc i
  have hfd : Continuous (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφds : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    hφc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  simp_rw [classicalGradient_apply, testPartial]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hfd.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact (hf.continuous.mul hφd).integrable_of_hasCompactSupport hφds.mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · intro x _
    exact hf.differentiable one_ne_zero x
  · intro x _
    exact hφ.differentiable (by simp) x
end CenteredDiskEndpoint
open scoped RealInnerProductSpace
namespace CenteredDiskEndpoint
open Filter
theorem disk_ae_eq_closedDisk (x : Plane) (r : ℝ) :
    Metric.ball x r =ᵐ[volume] Metric.closedBall x r := by
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
  · exact (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
  · exact measurableSet_ball.nullMeasurableSet
  · exact measure_closedBall_lt_top.ne
theorem average_closedDisk_eq (f : Plane → ℝ) (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (⨍ y in Metric.closedBall x r, f y) = diskAverage f x r := by
  rw [← setAverage_congr (disk_ae_eq_closedDisk x r), setAverage_eq,
    diskAverage, measureReal_def, volume_disk x hr, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, div_eq_inv_mul]
theorem ae_tendsto_diskAverage_abs {f : Plane → ℝ} (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun r => diskAverage (fun y => |f y|) x r)
      (𝓝[>] (0 : ℝ)) (𝓝 |f x|) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.abs.locallyIntegrable 0]
    with x hx
  have h := hx (fun _ : ℝ => x) (fun r : ℝ => r) tendsto_id
    (Eventually.of_forall (fun r => by simp))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact average_closedDisk_eq (fun y => |f y|) x hr.le
theorem diskAverage_abs_le_of_radius_le {f : Plane → ℝ} (hf : Integrable f)
    (x : Plane) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    diskAverage (fun y => |f y|) x r ≤ (∫ y, |f y|) / (Real.pi * a ^ 2) := by
  have hr : 0 < r := ha.trans_le har
  have hnum : (∫ y in Metric.ball x r, |f y|) ≤ ∫ y, |f y| :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun y => abs_nonneg (f y))) hf.abs
  have hden : Real.pi * a ^ 2 ≤ Real.pi * r ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le hr.le).2 har) Real.pi_nonneg
  dsimp [diskAverage]
  calc
    (∫ y in Metric.ball x r, |f y|) / (Real.pi * r ^ 2) ≤
        (∫ y, |f y|) / (Real.pi * r ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (∫ y, |f y|) / (Real.pi * a ^ 2) :=
      div_le_div_of_nonneg_left (integral_nonneg (fun y => abs_nonneg (f y)))
        (by positivity) hden
theorem ae_maximal_ne_top {f : Plane → ℝ} (hf : Integrable f) :
    ∀ᵐ x, maximal f x ≠ ⊤ := by
  filter_upwards [ae_tendsto_diskAverage_abs hf] with x hx
  obtain ⟨C, hC⟩ := hx.isBoundedUnder_le
  obtain ⟨a, ha, haC⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  have hbound (r : ℝ) (hr : 0 < r) :
      diskAverage (fun y => |f y|) x r ≤ max C ((∫ y, |f y|) / (Real.pi * a ^ 2)) := by
    by_cases hra : r ≤ a
    · exact (haC ⟨hr, hra⟩).trans (le_max_left _ _)
    · exact (diskAverage_abs_le_of_radius_le hf x ha (le_of_not_ge hra)).trans
        (le_max_right _ _)
  have hmax : maximal f x ≤ ENNReal.ofReal
      (max C ((∫ y, |f y|) / (Real.pi * a ^ 2))) := by
    apply iSup_le
    intro r
    apply iSup_le
    intro hr
    rw [absoluteDiskAverage_eq_ofReal hf.integrableOn hr]
    exact ENNReal.ofReal_le_ofReal (hbound r hr)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmax
end CenteredDiskEndpoint
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
open scoped Real RealInnerProductSpace
end
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Geometry ===
section
open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
open scoped RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped Real RealInnerProductSpace
noncomputable section
namespace DiskGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem mem_tangent_ball_iff {z y θ : E} (hθ : ‖θ‖ = 1) {L : ℝ} (hL : 0 < L) :
    y ∈ Metric.ball (z + L • θ) L ↔ ‖y - z‖ ^ 2 < 2 * L * ⟪y - z, θ⟫ := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hv : y - (z + L • θ) = (y - z) - L • θ := by abel
  rw [hv, ← sq_lt_sq₀ (norm_nonneg _) hL.le, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, abs_of_pos hL, hθ, mul_one, real_inner_smul_right]
  constructor <;> intro h <;> nlinarith
theorem tangent_ball_mono {z θ : E} (hθ : ‖θ‖ = 1) {L L' : ℝ}
    (hL : 0 < L) (hLL' : L ≤ L') :
    Metric.ball (z + L • θ) L ⊆ Metric.ball (z + L' • θ) L' := by
  intro y hy
  rw [mem_tangent_ball_iff hθ hL] at hy
  rw [mem_tangent_ball_iff hθ (hL.trans_le hLL')]
  have hinner : 0 < ⟪y - z, θ⟫ := by
    by_contra hh
    have hh' : ⟪y - z, θ⟫ ≤ 0 := le_of_not_gt hh
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * L by positivity) hh'
    nlinarith [sq_nonneg ‖y - z‖]
  exact hy.trans_le (mul_le_mul_of_nonneg_right (by linarith) hinner.le)
public def entryParameter (z y θ : E) : ℝ := ‖y - z‖ ^ 2 / (2 * ⟪y - z, θ⟫)
theorem mem_tangent_ball_iff_entry {z y θ : E} (hθ : ‖θ‖ = 1)
    {L : ℝ} (hL : 0 < L) (ha : 0 < ⟪y - z, θ⟫) :
    y ∈ Metric.ball (z + L • θ) L ↔ entryParameter z y θ < L := by
  rw [mem_tangent_ball_iff hθ hL, entryParameter, div_lt_iff₀ (by positivity)]
  ring_nf
theorem shell_square_error {l δ d : ℝ} (hl : 0 ≤ l) (hl3 : l ≤ 3)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hd : 0 ≤ d) (hclose : |d - l| ≤ 2 * δ) :
    |d ^ 2 - l ^ 2| ≤ 13 * δ := by
  have hd_upper : d ≤ l + 2 * δ := (abs_le.mp hclose).2 |> fun h => by linarith
  have hsum : 0 ≤ d + l := add_nonneg hd hl
  calc
    |d ^ 2 - l ^ 2| = |d - l| * (d + l) := by
      rw [show d ^ 2 - l ^ 2 = (d - l) * (d + l) by ring, abs_mul, abs_of_nonneg hsum]
    _ ≤ (2 * δ) * (d + l) := mul_le_mul_of_nonneg_right hclose hsum
    _ ≤ 13 * δ := by nlinarith
theorem shell_projection_lower {ρ δ l a w2 : ℝ}
    (hρ : 0 < ρ) (hl : 0 < l) (hl3 : l ≤ 3)
    (hδ : δ ≤ ρ ^ 2 / 1600) (hw : ρ ^ 2 ≤ w2)
    (herr : |w2 - 2 * l * a| ≤ 13 * δ) :
    ρ ^ 2 / 12 ≤ a := by
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have he := (abs_le.mp herr).2
  have hla : 0 < a := by nlinarith
  nlinarith
theorem entry_window {ρ δ l a w2 : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (ha : ρ ^ 2 / 12 ≤ a)
    (herr : |w2 - 2 * l * a| ≤ 13 * δ) :
    |w2 / (2 * a) - l| ≤ 78 * δ / ρ ^ 2 := by
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h2a : 0 < 2 * a := by positivity
  rw [show w2 / (2 * a) - l = (w2 - 2 * l * a) / (2 * a) by field_simp,
    abs_div, abs_of_pos h2a]
  calc
    |w2 - 2 * l * a| / (2 * a) ≤ 13 * δ / (2 * a) :=
      div_le_div_of_nonneg_right herr h2a.le
    _ ≤ 78 * δ / ρ ^ 2 := by
      apply (div_le_div_iff₀ h2a hr2).2
      nlinarith [mul_le_mul_of_nonneg_right ha hδ]
theorem shell_entry_window {z y θ : E} (hθ : ‖θ‖ = 1) {l ρ δ : ℝ}
    (hl : 1 / 2 ≤ l) (hl3 : l ≤ 3) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600)
    (hsep : ρ ≤ ‖y - z‖)
    (hclose : |dist y (z + l • θ) - l| ≤ 2 * δ) :
    ρ ^ 2 / 12 ≤ ⟪y - z, θ⟫ ∧
    |entryParameter z y θ - l| ≤ 78 * δ / ρ ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hδ1 : δ ≤ 1 / 4 := by nlinarith
  have hsq : ρ ^ 2 ≤ ‖y - z‖ ^ 2 :=
    (sq_le_sq₀ hρ.le (norm_nonneg _)).2 hsep
  have hd := shell_square_error hl0.le hl3 hδ.le hδ1 (dist_nonneg (x := y)) hclose
  have hv : y - (z + l • θ) = (y - z) - l • θ := by abel
  have herr : |‖y - z‖ ^ 2 - 2 * l * ⟪y - z, θ⟫| ≤ 13 * δ := by
    rw [dist_eq_norm, hv, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hl0, hθ, mul_one] at hd
    convert hd using 1
    congr 1
    ring
  have ha := shell_projection_lower hρ hl0 hl3 hδρ hsq herr
  exact ⟨ha, entry_window hρ hδ.le ha herr⟩
theorem earlier_tangent_disk_subset {z θ : E} (hθ : ‖θ‖ = 1) {l ρ δ : ℝ}
    (hl : 1 / 2 ≤ l) (hl3 : l ≤ 3) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600) :
    {y : E | ρ ≤ ‖y - z‖} ∩
      Metric.ball (z + (l - 200 * δ / ρ ^ 2) • θ) (l - 200 * δ / ρ ^ 2) ⊆
      Metric.ball (z + l • θ) (l - 2 * δ) := by
  let v : ℝ := 200 * δ / ρ ^ 2
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hvsmall : v ≤ 1 / 8 := by
    dsimp [v]
    apply (div_le_iff₀ hr2).2
    linarith
  have hv_eq : v * ρ ^ 2 = 200 * δ := by
    dsimp [v]; exact div_mul_cancel₀ _ hr2.ne'
  have hl0 : 0 < l := by linarith
  have hlv : 0 < l - v := by linarith
  have hδquarter : δ ≤ 1 / 4 := by nlinarith
  have hrad : 0 < l - 2 * δ := by nlinarith
  rintro y ⟨hsep, hy⟩
  change y ∈ Metric.ball (z + (l - v) • θ) (l - v) at hy
  rw [mem_tangent_ball_iff hθ hlv] at hy
  have hnorm : ρ ^ 2 ≤ ‖y - z‖ ^ 2 :=
    (sq_le_sq₀ hρ.le (norm_nonneg _)).2 hsep
  have hapos : 0 < ⟪y - z, θ⟫ := by
    by_contra ha
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * (l - v) by positivity) (le_of_not_gt ha)
    nlinarith
  have halower : ρ ^ 2 / 6 < ⟪y - z, θ⟫ := by nlinarith
  have hva := mul_lt_mul_of_pos_left halower hvpos
  have hsqdist : dist y (z + l • θ) ^ 2 < (l - 2 * δ) ^ 2 := by
    rw [dist_eq_norm, show y - (z + l • θ) = (y - z) - l • θ by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hl0, hθ, mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hl3 hδ.le]
  exact (sq_lt_sq₀ dist_nonneg hrad.le).1 hsqdist
end DiskGeometry
namespace DiskGeometry
theorem monotone_increment_interval {G : ℝ → ℝ} (hG : Monotone G)
    {C v : ℝ} (h0 : ∀ x, 0 ≤ G x) (hC : ∀ x, G x ≤ C) (hv : 0 ≤ v)
    (a b : ℝ) :
    (∫ l in a..b, (G (l + v) - G (l - v))) ≤ 2 * v * C := by
  have hp : Monotone (fun l => G (l + v)) := hG.comp (by intro x y h; dsimp; linarith)
  have hm : Monotone (fun l => G (l - v)) := hG.comp (fun _ _ h => sub_le_sub_right h v)
  rw [intervalIntegral.integral_sub hp.intervalIntegrable hm.intervalIntegrable,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' hG.intervalIntegrable
      hG.intervalIntegrable hG.intervalIntegrable]
  have hn : 0 ≤ ∫ l in a - v..a + v, G l :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) h0
  have hb : (∫ l in b - v..b + v, G l) ≤ 2 * v * C := by
    calc
      (∫ l in b - v..b + v, G l) ≤ ∫ l in b - v..b + v, C :=
        intervalIntegral.integral_mono (by linarith) hG.intervalIntegrable
          intervalIntegrable_const hC
      _ = 2 * v * C := by
        rw [intervalIntegral.integral_const]
        change ((b + v) - (b - v)) * C = _
        ring
  linarith
theorem monotone_increment_integrable {G : ℝ → ℝ} (hG : Monotone G)
    {C v : ℝ} (h0 : ∀ x, 0 ≤ G x) (hC : ∀ x, G x ≤ C) (hv : 0 ≤ v) :
    Integrable (fun l => G (l + v) - G (l - v)) ∧
      (∫ l, (G (l + v) - G (l - v))) ≤ 2 * v * C := by
  have hp : Monotone (fun l => G (l + v)) := hG.comp (by intro x y h; dsimp; linarith)
  have hm : Monotone (fun l => G (l - v)) := hG.comp (fun _ _ h => sub_le_sub_right h v)
  have hn (l : ℝ) : 0 ≤ G (l + v) - G (l - v) := sub_nonneg.mpr (hG (by linarith))
  have hi (a b : ℝ) : IntervalIntegrable (fun l => G (l + v) - G (l - v)) volume a b :=
    hp.intervalIntegrable.sub hm.intervalIntegrable
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  have hint : Integrable (fun l => G (l + v) - G (l - v)) := by
    apply integrable_of_intervalIntegral_norm_bounded (2 * v * C)
      (fun n : ℕ => (hi (-(n : ℝ)) n).1) hbot htop
    exact Eventually.of_forall (fun n => by
      simp_rw [Real.norm_of_nonneg (hn _)]
      exact monotone_increment_interval hG h0 hC hv _ _)
  refine ⟨hint, ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral hint hbot htop)
    (Eventually.of_forall (fun n => monotone_increment_interval hG h0 hC hv (-(n : ℝ)) n))
theorem monotone_jump_window_measure {H : ℝ → ℝ} (hH : Monotone H)
    (hH0 : ∀ l, 0 ≤ H l) {T U v : ℝ} (hT : 0 ≤ T) (hU : 0 < U) (hv : 0 ≤ v) :
    volume {l | H (l - v) ≤ T ∧ U ≤ H (l + v) - H (l - v)} ≤
      ENNReal.ofReal (2 * v * (1 + T / U)) := by
  let G : ℝ → ℝ := fun l => min (H l) (T + U)
  have hG : Monotone G := hH.min monotone_const
  have hG0 : ∀ l, 0 ≤ G l := fun l => le_min (hH0 l) (by positivity)
  have hGC : ∀ l, G l ≤ T + U := fun l => min_le_right _ _
  obtain ⟨hi, hb⟩ := monotone_increment_integrable hG hG0 hGC hv
  have hn (l : ℝ) : 0 ≤ G (l + v) - G (l - v) := sub_nonneg.mpr (hG (by linarith))
  have hmi : Integrable (fun l => (G (l + v) - G (l - v)) / U) := hi.div_const U
  have hm := hmi.measure_le_integral
    (Eventually.of_forall (fun l => div_nonneg (hn l) hU.le))
    (s := {l | H (l - v) ≤ T ∧ U ≤ H (l + v) - H (l - v)}) (by
      intro l hl
      rw [le_div_iff₀ hU, one_mul]
      have hd : G (l - v) = H (l - v) := min_eq_left (by linarith [hl.1])
      rw [hd]
      change U ≤ min (H (l + v)) (T + U) - H (l - v)
      rw [le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith [hl.2], by linarith [hl.1]⟩)
  calc
    volume {l | H (l - v) ≤ T ∧ U ≤ H (l + v) - H (l - v)} ≤
        ENNReal.ofReal (∫ l, (G (l + v) - G (l - v)) / U) := hm
    _ ≤ ENNReal.ofReal (2 * v * (1 + T / U)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      calc
        (∫ l, G (l + v) - G (l - v)) / U ≤ (2 * v * (T + U)) / U :=
          div_le_div_of_nonneg_right hb hU.le
        _ = 2 * v * (1 + T / U) := by field_simp; ring
end DiskGeometry
namespace DiskGeometry
theorem volume_le_radial_sections {s : Set ℂ} (hs : MeasurableSet s)
    (z : ℂ) {R : ℝ} (hR : 0 ≤ R) {B : ℝ≥0∞}
    (hbound : ∀ x ∈ s, ‖x - z‖ ≤ R)
    (hsections : ∀ θ : ℝ, volume {r : ℝ | 0 < r ∧
      z + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ∈ s} ≤ B) :
    volume s ≤ ENNReal.ofReal (2 * Real.pi * R) * B := by
  classical
  let f : ℂ → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hfc : Measurable (fun p : ℝ × ℝ => f (z + Complex.polarCoord.symm p)) := by
    apply hf.comp
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hpolar : volume s = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * f (z + Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator_one hs]
    change (∫⁻ x, f x) = _
    rw [← lintegral_add_left_eq_self f z,
      ← Complex.lintegral_comp_polarCoord_symm (fun x => f (z + x))]
    rfl
  have hinner (θ : ℝ) : (∫⁻ r in Ioi (0 : ℝ), f (z + Complex.polarCoord.symm (r, θ))) ≤ B := by
    let A : Set ℝ := {r | 0 < r ∧
      z + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ∈ s}
    have hA : MeasurableSet A := measurableSet_Ioi.inter (hs.preimage (by fun_prop))
    calc
      _ = ∫⁻ r, A.indicator 1 r := by
        rw [← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro r
        by_cases hr : 0 < r <;>
        by_cases hx : z + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ∈ s <;>
        simp only [f, A, Complex.polarCoord_symm_apply, Set.indicator_apply,
          mem_Ioi, mem_ofPred_eq, Pi.one_apply, hr, hx,
          and_true, and_false, ite_true, ite_false]
      _ = volume A := lintegral_indicator_one hA
      _ ≤ B := hsections θ
  calc
    volume s = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * f (z + Complex.polarCoord.symm p) := hpolar
    _ ≤ ∫⁻ p in polarCoord.target,
        ENNReal.ofReal R * f (z + Complex.polarCoord.symm p) := by
      apply setLIntegral_mono' polarCoord.open_target.measurableSet
      intro p hp
      by_cases hx : z + Complex.polarCoord.symm p ∈ s
      · gcongr
        have hn := hbound _ hx
        rw [add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hp.1] at hn
        exact hn
      · simp only [f, indicator_of_notMem hx, mul_zero, le_refl]
    _ = ENNReal.ofReal R * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ r in Ioi (0 : ℝ), f (z + Complex.polarCoord.symm (r, θ)) := by
      rw [lintegral_const_mul _ hfc]
      congr 1
      exact setLIntegral_prod_symm _ hfc.aemeasurable
    _ ≤ ENNReal.ofReal R * ∫⁻ θ in Ioo (-Real.pi) Real.pi, B := by
      gcongr with θ
      exact hinner θ
    _ = ENNReal.ofReal (2 * Real.pi * R) * B := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
      rw [mul_comm (2 * Real.pi) R, ENNReal.ofReal_mul hR]
      ac_rfl
end DiskGeometry
namespace DiskGeometry
public def tangentMass (S : Measure ℂ) (ρ : ℝ) (z θ : ℂ) (L : ℝ) : ℝ :=
  (S ({y : ℂ | ρ ≤ ‖y - z‖} ∩ Metric.ball (z + L • θ) L)).toReal
theorem tangentMass_nonneg (S : Measure ℂ) (ρ : ℝ) (z θ : ℂ) (L : ℝ) :
    0 ≤ tangentMass S ρ z θ L := ENNReal.toReal_nonneg
theorem tangentMass_mono (S : Measure ℂ) [IsFiniteMeasure S] (ρ : ℝ)
    (z θ : ℂ) (hθ : ‖θ‖ = 1) : Monotone (tangentMass S ρ z θ) := by
  intro L L' hLL'
  by_cases hL : 0 < L
  · apply ENNReal.toReal_mono (measure_ne_top S _)
    exact measure_mono (inter_subset_inter_right _ (tangent_ball_mono hθ hL hLL'))
  · have hball : Metric.ball (z + L • θ) L = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hL)
    simp only [tangentMass, hball, inter_empty, measure_empty, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg
theorem measurable_tangentMass (S : Measure ℂ) [IsFiniteMeasure S] (ρ : ℝ)
    {α : Type*} [MeasurableSpace α] {z θ : α → ℂ} {L : α → ℝ}
    (hz : Measurable z) (hθ : Measurable θ) (hL : Measurable L) :
    Measurable (fun a => tangentMass S ρ (z a) (θ a) (L a)) := by
  have hm : MeasurableSet {p : α × ℂ | ρ ≤ ‖p.2 - z p.1‖ ∧
      dist p.2 (z p.1 + L p.1 • θ p.1) < L p.1} := by
    exact (measurableSet_le measurable_const ((measurable_snd.sub (hz.comp measurable_fst)).norm)).inter
      (measurableSet_lt (measurable_snd.dist ((hz.comp measurable_fst).add
        ((hL.comp measurable_fst).smul (hθ.comp measurable_fst)))) (hL.comp measurable_fst))
  exact (measurable_measure_prodMk_left (ν := S) hm).ennreal_toReal
public def rayCondition (S : Measure ℂ) (ρ T U v : ℝ) (x z : ℂ) : Prop :=
  1 / 2 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 ∧
    tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ - v) ≤ T ∧
    U ≤ tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ + v) -
      tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ - v)
theorem measurableSet_rayCondition (S : Measure ℂ) [IsFiniteMeasure S]
    (ρ T U v : ℝ) : MeasurableSet {p : ℂ × ℂ | rayCondition S ρ T U v p.1 p.2} := by
  have hn : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := by fun_prop
  have hdir : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) := by fun_prop
  have hm := measurable_tangentMass S ρ measurable_snd hdir (hn.sub_const v)
  have hp := measurable_tangentMass S ρ measurable_snd hdir (hn.add_const v)
  exact (measurableSet_le measurable_const hn).inter
    ((measurableSet_le hn measurable_const).inter
      ((measurableSet_le hm measurable_const).inter (measurableSet_le measurable_const (hp.sub hm))))
theorem volume_rayCondition (S : Measure ℂ) [IsFiniteMeasure S] (ρ : ℝ)
    {T U v : ℝ} (hT : 0 ≤ T) (hU : 0 < U) (hv : 0 ≤ v) (z : ℂ) :
    volume {x : ℂ | rayCondition S ρ T U v x z} ≤
      ENNReal.ofReal (6 * Real.pi) * ENNReal.ofReal (2 * v * (1 + T / U)) := by
  have hs : MeasurableSet {x : ℂ | rayCondition S ρ T U v x z} :=
    (measurableSet_rayCondition S ρ T U v).preimage
      (show Measurable (fun x : ℂ => (x, z)) by fun_prop)
  have hbound : ∀ x ∈ {x : ℂ | rayCondition S ρ T U v x z}, ‖x - z‖ ≤ 3 :=
    fun _ h => h.2.1
  have hsections (a : ℝ) : volume {r : ℝ | 0 < r ∧
      z + (r : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I) ∈
        {x : ℂ | rayCondition S ρ T U v x z}} ≤
      ENNReal.ofReal (2 * v * (1 + T / U)) := by
    let θ : ℂ := (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I
    have hθ : ‖θ‖ = 1 := by
      simpa only [θ, Complex.ofReal_cos, Complex.ofReal_sin] using Complex.norm_cos_add_sin_mul_I a
    apply le_trans (measure_mono (t := {l : ℝ | tangentMass S ρ z θ (l - v) ≤ T ∧
      U ≤ tangentMass S ρ z θ (l + v) - tangentMass S ρ z θ (l - v)}) ?_)
      (monotone_jump_window_measure (tangentMass_mono S ρ z θ hθ)
        (tangentMass_nonneg S ρ z θ) hT hU hv)
    rintro r ⟨hr, hx⟩
    have hnorm : ‖z + (r : ℂ) * θ - z‖ = r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
    have hdir : ‖z + (r : ℂ) * θ - z‖⁻¹ • (z + (r : ℂ) * θ - z) = θ := by
      rw [hnorm, add_sub_cancel_left, ← Complex.real_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    change rayCondition S ρ T U v (z + (r : ℂ) * θ) z at hx
    rw [rayCondition] at hx
    rw [hdir, hnorm] at hx
    exact hx.2.2
  simpa only [show (2 : ℝ) * Real.pi * 3 = 6 * Real.pi by ring] using
    volume_le_radial_sections hs z (by norm_num : (0 : ℝ) ≤ 3) hbound hsections
end DiskGeometry
namespace DiskGeometry
public def thinShell (x : ℂ) (r δ : ℝ) : Set ℂ := {y | |‖y - x‖ - r| ≤ δ}
theorem measurableSet_thinShell (x : ℂ) (r δ : ℝ) : MeasurableSet (thinShell x r δ) := by
  exact measurableSet_le (by fun_prop) measurable_const
theorem shell_center_bounds {x z : ℂ} {r δ : ℝ} (hr : r ∈ Icc (1 : ℝ) 2)
    (hδ : δ ≤ 1 / 4) (hz : z ∈ thinShell x r δ) :
    1 / 2 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 := by
  change |‖z - x‖ - r| ≤ δ at hz
  have hh := abs_le.mp hz
  rw [norm_sub_rev z x] at hh
  constructor <;> linarith [hr.1, hr.2]
theorem shell_pair_close {x y z : ℂ} {r δ : ℝ}
    (hy : y ∈ thinShell x r δ) (hz : z ∈ thinShell x r δ) :
    |‖y - x‖ - ‖x - z‖| ≤ 2 * δ := by
  change |‖y - x‖ - r| ≤ δ at hy
  change |‖z - x‖ - r| ≤ δ at hz
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  rw [norm_sub_rev z x] at hz'
  exact abs_le.mpr ⟨by linarith [hy'.1, hz'.2], by linarith [hy'.2, hz'.1]⟩
theorem shell_subset_tangent_difference {z θ : ℂ} (hθ : ‖θ‖ = 1) {l ρ δ : ℝ}
    (hl : 1 / 2 ≤ l) (hl3 : l ≤ 3) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600) :
    {y : ℂ | ρ ≤ ‖y - z‖ ∧ |‖y - (z + l • θ)‖ - l| ≤ 2 * δ} ⊆
      ({y : ℂ | ρ ≤ ‖y - z‖} ∩
        Metric.ball (z + (l + 200 * δ / ρ ^ 2) • θ) (l + 200 * δ / ρ ^ 2)) \
      ({y : ℂ | ρ ≤ ‖y - z‖} ∩
        Metric.ball (z + (l - 200 * δ / ρ ^ 2) • θ) (l - 200 * δ / ρ ^ 2)) := by
  let v : ℝ := 200 * δ / ρ ^ 2
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hvp : 0 < v := by dsimp [v]; positivity
  have hvs : v ≤ 1 / 8 := by
    dsimp [v]
    apply (div_le_iff₀ hr2).2
    linarith
  have hlm : 0 < l - v := by linarith
  have hlp : 0 < l + v := by linarith
  have h78 : 78 * δ / ρ ^ 2 < v := by
    dsimp [v]
    exact (div_lt_div_iff_of_pos_right hr2).2 (by linarith)
  rintro y ⟨hsep, hclose⟩
  obtain ⟨ha, hw⟩ := shell_entry_window hθ hl hl3 hρ hρ1 hδ hδρ hsep (by
    simpa only [dist_eq_norm] using hclose)
  have ha0 : 0 < ⟪y - z, θ⟫ := lt_of_lt_of_le (by positivity) ha
  have hentrylo : l - v < entryParameter z y θ := by linarith [(abs_le.mp hw).1]
  have hentryhi : entryParameter z y θ < l + v := by linarith [(abs_le.mp hw).2]
  refine ⟨⟨hsep, (mem_tangent_ball_iff_entry hθ hlp ha0).2 hentryhi⟩, ?_⟩
  rintro ⟨_, hm⟩
  have hm' := (mem_tangent_ball_iff_entry hθ hlm ha0).1 hm
  linarith
theorem shell_mass_le_jump (S : Measure ℂ) [IsFiniteMeasure S]
    {x z : ℂ} {r ρ δ : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600) (hz : z ∈ thinShell x r δ) :
    (S (thinShell x r δ \ Metric.ball z ρ)).toReal ≤
      tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ + 200 * δ / ρ ^ 2) -
      tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ - 200 * δ / ρ ^ 2) := by
  let l : ℝ := ‖x - z‖
  let θ : ℂ := l⁻¹ • (x - z)
  have hδquarter : δ ≤ 1 / 4 := by nlinarith
  obtain ⟨hl, hl3⟩ := shell_center_bounds hr hδquarter hz
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl0.le)]
    exact inv_mul_cancel₀ hl0.ne'
  have hx : z + l • θ = x := by
    dsimp only [θ]
    rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    abel
  let A := {y : ℂ | ρ ≤ ‖y - z‖} ∩
      Metric.ball (z + (l - 200 * δ / ρ ^ 2) • θ) (l - 200 * δ / ρ ^ 2)
  let B := {y : ℂ | ρ ≤ ‖y - z‖} ∩
      Metric.ball (z + (l + 200 * δ / ρ ^ 2) • θ) (l + 200 * δ / ρ ^ 2)
  have hAm : MeasurableSet A := (measurableSet_le measurable_const (by fun_prop)).inter
    Metric.isOpen_ball.measurableSet
  have hsub : thinShell x r δ \ Metric.ball z ρ ⊆ B \ A := by
    apply subset_trans _ (shell_subset_tangent_difference hθ hl hl3 hρ hρ1 hδ hδρ)
    rintro y ⟨hy, hyz⟩
    exact ⟨le_of_not_gt (by simpa only [Metric.mem_ball, dist_eq_norm] using hyz),
      by rw [hx]; exact shell_pair_close hy hz⟩
  have hAB : A ⊆ B := by
    apply inter_subset_inter_right
    apply tangent_ball_mono hθ
    · have : 200 * δ / ρ ^ 2 ≤ 1 / 8 := by
        apply (div_le_iff₀ (sq_pos_of_pos hρ)).2
        linarith
      change 0 < l - 200 * δ / ρ ^ 2
      linarith
    · have : 0 ≤ 200 * δ / ρ ^ 2 := by positivity
      linarith
  have hmass := ENNReal.toReal_mono (measure_ne_top S (B \ A)) (measure_mono hsub)
  rw [measure_sdiff hAB hAm.nullMeasurableSet (measure_ne_top S A),
    ENNReal.toReal_sub_of_le (measure_mono hAB) (measure_ne_top S B)] at hmass
  exact hmass
theorem earlier_mass_le_interior (S : Measure ℂ) [IsFiniteMeasure S]
    {x z : ℂ} {r ρ δ : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600) (hz : z ∈ thinShell x r δ) :
    tangentMass S ρ z (‖x - z‖⁻¹ • (x - z)) (‖x - z‖ - 200 * δ / ρ ^ 2) ≤
      (S (Metric.ball x (r - δ))).toReal := by
  let l : ℝ := ‖x - z‖
  let θ : ℂ := l⁻¹ • (x - z)
  have hδquarter : δ ≤ 1 / 4 := by nlinarith
  obtain ⟨hl, hl3⟩ := shell_center_bounds hr hδquarter hz
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl0.le)]
    exact inv_mul_cancel₀ hl0.ne'
  have hx : z + l • θ = x := by
    dsimp only [θ]
    rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    abel
  apply ENNReal.toReal_mono (measure_ne_top S _)
  apply measure_mono
  apply (earlier_tangent_disk_subset hθ hl hl3 hρ hρ1 hδ hδρ).trans
  rw [hx]
  apply Metric.ball_subset_ball
  change |‖z - x‖ - r| ≤ δ at hz
  have hh := (abs_le.mp hz).2
  rw [norm_sub_rev z x] at hh
  change l - 2 * δ ≤ r - δ
  dsimp [l]
  linarith
end DiskGeometry
namespace DiskGeometry
theorem volume_interval_fibers (c : ℝ → ℝ) (hc : Continuous c)
    (lo hi w : ℝ) :
    volume {p : ℝ × ℝ | p.2 ∈ Icc lo hi ∧
      p.1 ∈ Icc (c p.2 - w) (c p.2 + w)} =
      ENNReal.ofReal (hi - lo) * ENNReal.ofReal (2 * w) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc lo hi ∧
      p.1 ∈ Icc (c p.2 - w) (c p.2 + w)} := by
    exact (measurableSet_Icc.preimage continuous_snd.measurable).inter
      ((isClosed_le (hc.comp continuous_snd |>.sub continuous_const) continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst (hc.comp continuous_snd |>.add continuous_const)).measurableSet)
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply_symm hs]
  have hf (y : ℝ) :
      volume ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ Icc lo hi ∧
        p.1 ∈ Icc (c p.2 - w) (c p.2 + w)}) =
      (Icc lo hi).indicator (fun _ => ENNReal.ofReal (2 * w)) y := by
    by_cases hy : y ∈ Icc lo hi
    · simp only [preimage_ofPred_eq, hy, true_and, indicator_of_mem hy]
      change volume (Icc (c y - w) (c y + w)) = _
      rw [Real.volume_Icc]
      congr 1
      ring
    · simp only [preimage_ofPred_eq, hy, false_and, ofPred_false, measure_empty, indicator_of_notMem hy]
  simp_rw [hf]
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, mul_comm]
theorem volume_affine_strip {a : ℝ} (ha : a ≠ 0) (b c d R w : ℝ) :
    volume {p : ℝ × ℝ | |p.2 - d| ≤ R ∧ |a * p.1 + b * p.2 + c| ≤ w} =
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * (w / |a|)) := by
  have hs : {p : ℝ × ℝ | |p.2 - d| ≤ R ∧ |a * p.1 + b * p.2 + c| ≤ w} =
      {p : ℝ × ℝ | p.2 ∈ Icc (d - R) (d + R) ∧
        p.1 ∈ Icc (-(b * p.2 + c) / a - w / |a|)
          (-(b * p.2 + c) / a + w / |a|)} := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    have heq : a * p.1 + b * p.2 + c = a * (p.1 - -(b * p.2 + c) / a) := by
      field_simp
      ring
    rw [heq, abs_mul, ← le_div_iff₀' (abs_pos.mpr ha)]
    simp only [abs_le]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> constructor <;> constructor <;> linarith
  rw [hs]
  rw [volume_interval_fibers (fun y => -(b * y + c) / a) (by fun_prop)]
  congr 2
  ring
theorem complex_coordinate_separation {z : ℂ} {ρ : ℝ} (hz : ρ ≤ ‖z‖) :
    ρ / 2 ≤ |z.re| ∨ ρ / 2 ≤ |z.im| := by
  by_contra h
  push Not at h
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  linarith
theorem volume_two_point_strip {y z : ℂ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hyz : ρ ≤ ‖y - z‖) :
    volume {x : ℂ | ‖x - z‖ ≤ 3 ∧ |‖x - y‖ ^ 2 - ‖x - z‖ ^ 2| ≤ 13 * δ} ≤
      ENNReal.ofReal (156 * δ / ρ) := by
  let a : ℝ := 2 * (z.re - y.re)
  let b : ℝ := 2 * (z.im - y.im)
  let c : ℝ := ‖y‖ ^ 2 - ‖z‖ ^ 2
  have halg (x : ℂ) : ‖x - y‖ ^ 2 - ‖x - z‖ ^ 2 = a * x.re + b * x.im + c := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, a, b, c]
    ring
  have hsplit := complex_coordinate_separation hyz
  have hmain (a b c d : ℝ) (ha : ρ ≤ |a|) :
      volume {p : ℝ × ℝ | |p.2 - d| ≤ 3 ∧ |a * p.1 + b * p.2 + c| ≤ 13 * δ} ≤
        ENNReal.ofReal (156 * δ / ρ) := by
    have hap : 0 < |a| := hρ.trans_le ha
    rw [volume_affine_strip (abs_pos.mp hap)]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (2 * 3) * (2 * (13 * δ / |a|)) = 156 * δ / |a| := by ring
      _ ≤ 156 * δ / ρ := div_le_div_of_nonneg_left (by positivity) hρ ha
  rcases hsplit with hre | him
  · have ha : ρ ≤ |a| := by
      dsimp [a]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      simpa only [Complex.sub_re] using (show ρ ≤ 2 * |(y - z).re| by linarith)
    let s : Set (ℝ × ℝ) := {p | |p.2 - z.im| ≤ 3 ∧ |a * p.1 + b * p.2 + c| ≤ 13 * δ}
    have hsub : {x : ℂ | ‖x - z‖ ≤ 3 ∧ |‖x - y‖ ^ 2 - ‖x - z‖ ^ 2| ≤ 13 * δ} ⊆
        Complex.measurableEquivRealProd ⁻¹' s := by
      intro x hx
      exact ⟨(Complex.abs_im_le_norm (x - z)).trans hx.1, by simpa [halg x] using hx.2⟩
    have hs : MeasurableSet s := by
      exact (isClosed_le (show Continuous (fun p : ℝ × ℝ => |p.2 - z.im|) from by fun_prop)
        continuous_const).measurableSet.inter
        (isClosed_le (show Continuous (fun p : ℝ × ℝ => |a * p.1 + b * p.2 + c|) from by fun_prop)
        continuous_const).measurableSet
    calc
      _ ≤ volume (Complex.measurableEquivRealProd ⁻¹' s) := measure_mono hsub
      _ = volume s := Complex.volume_preserving_equiv_real_prod.measure_preimage hs.nullMeasurableSet
      _ ≤ _ := hmain a b c z.im ha
  · have hb : ρ ≤ |b| := by
      dsimp [b]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      simpa only [Complex.sub_im] using (show ρ ≤ 2 * |(y - z).im| by linarith)
    let s : Set (ℝ × ℝ) := {p | |p.2 - z.re| ≤ 3 ∧ |b * p.1 + a * p.2 + c| ≤ 13 * δ}
    have hmp : MeasurePreserving (fun x : ℂ => (x.im, x.re)) :=
      Measure.measurePreserving_swap.comp Complex.volume_preserving_equiv_real_prod
    have hsub : {x : ℂ | ‖x - z‖ ≤ 3 ∧ |‖x - y‖ ^ 2 - ‖x - z‖ ^ 2| ≤ 13 * δ} ⊆
        (fun x : ℂ => (x.im, x.re)) ⁻¹' s := by
      intro x hx
      refine ⟨(Complex.abs_re_le_norm (x - z)).trans hx.1, ?_⟩
      simpa only [halg x, add_comm (a * x.re) (b * x.im)] using hx.2
    have hs : MeasurableSet s := by
      exact (isClosed_le (show Continuous (fun p : ℝ × ℝ => |p.2 - z.re|) from by fun_prop)
        continuous_const).measurableSet.inter
        (isClosed_le (show Continuous (fun p : ℝ × ℝ => |b * p.1 + a * p.2 + c|) from by fun_prop)
        continuous_const).measurableSet
    calc
      _ ≤ volume ((fun x : ℂ => (x.im, x.re)) ⁻¹' s) := measure_mono hsub
      _ = volume s := hmp.measure_preimage hs.nullMeasurableSet
      _ ≤ _ := hmain b a c z.re hb
end DiskGeometry
namespace DiskGeometry
public def pairCondition (ρ δ : ℝ) (x z y : ℂ) : Prop :=
  1 / 2 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 ∧
    |‖y - x‖ - ‖x - z‖| ≤ 2 * δ ∧ ρ ≤ ‖y - z‖
theorem measurableSet_pairCondition (ρ δ : ℝ) :
    MeasurableSet {p : (ℂ × ℂ) × ℂ | pairCondition ρ δ p.1.1 p.1.2 p.2} := by
  have hn : Measurable (fun p : (ℂ × ℂ) × ℂ => ‖p.1.1 - p.1.2‖) := by fun_prop
  have hc : Measurable (fun p : (ℂ × ℂ) × ℂ => |‖p.2 - p.1.1‖ - ‖p.1.1 - p.1.2‖|) := by fun_prop
  have hs : Measurable (fun p : (ℂ × ℂ) × ℂ => ‖p.2 - p.1.2‖) := by fun_prop
  exact (measurableSet_le measurable_const hn).inter
    ((measurableSet_le hn measurable_const).inter
      ((measurableSet_le hc measurable_const).inter (measurableSet_le measurable_const hs)))
theorem volume_pairCondition {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hδquarter : δ ≤ 1 / 4) (z y : ℂ) :
    volume {x : ℂ | pairCondition ρ δ x z y} ≤ ENNReal.ofReal (156 * δ / ρ) := by
  by_cases hsep : ρ ≤ ‖y - z‖
  · apply le_trans (measure_mono (t := {x : ℂ | ‖x - z‖ ≤ 3 ∧
      |‖x - y‖ ^ 2 - ‖x - z‖ ^ 2| ≤ 13 * δ}) ?_)
      (volume_two_point_strip hρ hδ hsep)
    intro x hx
    obtain ⟨hl, hl3, hc, _⟩ := hx
    refine ⟨hl3, ?_⟩
    rw [norm_sub_rev x y]
    exact shell_square_error (norm_nonneg _) hl3 hδ hδquarter (norm_nonneg _) hc
  · have he : {x : ℂ | pairCondition ρ δ x z y} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hsep h.2.2.2
    rw [he, measure_empty]
    exact bot_le
public def pairMass (ν : Measure ℂ) (ρ δ : ℝ) (x z : ℂ) : ℝ≥0∞ :=
  ν {y : ℂ | pairCondition ρ δ x z y}
theorem measurable_pairMass (ν : Measure ℂ) [IsFiniteMeasure ν] (ρ δ : ℝ) :
    Measurable (fun p : ℂ × ℂ => pairMass ν ρ δ p.1 p.2) :=
  measurable_measure_prodMk_left (measurableSet_pairCondition ρ δ)
public def rayIndicator (S : Measure ℂ) (ρ T U v : ℝ) (x z : ℂ) : ℝ≥0∞ :=
  {p : ℂ × ℂ | rayCondition S ρ T U v p.1 p.2}.indicator 1 (x, z)
theorem measurable_rayIndicator (S : Measure ℂ) [IsFiniteMeasure S] (ρ T U v : ℝ) :
    Measurable (fun p : ℂ × ℂ => rayIndicator S ρ T U v p.1 p.2) :=
  measurable_const.indicator (measurableSet_rayCondition S ρ T U v)
theorem lintegral_pairMass (ν : Measure ℂ) [IsFiniteMeasure ν] {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδquarter : δ ≤ 1 / 4) :
    (∫⁻ x : ℂ, ∫⁻ z : ℂ, pairMass ν ρ δ x z ∂ν) ≤
      ENNReal.ofReal (156 * δ / ρ) * ν univ * ν univ := by
  rw [lintegral_lintegral_swap (measurable_pairMass ν ρ δ).aemeasurable]
  apply le_trans (lintegral_mono (fun z => ?_))
    (by rw [lintegral_const])
  let A : Set (ℂ × ℂ) := {p | pairCondition ρ δ p.1 z p.2}
  have hA : MeasurableSet A := (measurableSet_pairCondition ρ δ).preimage
    (show Measurable (fun p : ℂ × ℂ => ((p.1, z), p.2)) by fun_prop)
  have he (x : ℂ) : pairMass ν ρ δ x z = ∫⁻ y : ℂ, A.indicator 1 (x, y) ∂ν := by
    rw [show (fun y : ℂ => A.indicator 1 (x, y)) =
      {y : ℂ | pairCondition ρ δ x z y}.indicator 1 by
        ext y; exact (indicator_comp_right (fun y : ℂ => (x, y))).symm]
    exact (lintegral_indicator_one ((measurableSet_pairCondition ρ δ).preimage
      (show Measurable (fun y : ℂ => ((x, z), y)) by fun_prop))).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x y : ℂ => A.indicator 1 (x, y))
    (measurable_const.indicator hA).aemeasurable]
  calc
    _ ≤ ∫⁻ y : ℂ, ENNReal.ofReal (156 * δ / ρ) ∂ν := by
      apply lintegral_mono
      intro y
      have hei : (fun x : ℂ => A.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x, y)) =
          {x : ℂ | pairCondition ρ δ x z y}.indicator 1 := by
        ext x
        exact (indicator_comp_right (fun x : ℂ => (x, y))).symm
      dsimp only
      rw [hei]
      have hsm : MeasurableSet {x : ℂ | pairCondition ρ δ x z y} :=
        (measurableSet_pairCondition ρ δ).preimage
          (show Measurable (fun x : ℂ => ((x, z), y)) by fun_prop)
      exact (lintegral_indicator_one hsm).le.trans (volume_pairCondition hρ hδ hδquarter z y)
    _ = _ := lintegral_const _
theorem lintegral_rayIndicator (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    (ρ : ℝ) {T U v : ℝ} (hT : 0 ≤ T) (hU : 0 < U) (hv : 0 ≤ v) :
    (∫⁻ x : ℂ, ∫⁻ z : ℂ, rayIndicator S ρ T U v x z ∂ν) ≤
      (ENNReal.ofReal (6 * Real.pi) * ENNReal.ofReal (2 * v * (1 + T / U))) * ν univ := by
  rw [lintegral_lintegral_swap (measurable_rayIndicator S ρ T U v).aemeasurable]
  calc
    _ ≤ ∫⁻ _z : ℂ,
        ENNReal.ofReal (6 * Real.pi) * ENNReal.ofReal (2 * v * (1 + T / U)) ∂ν := by
      apply lintegral_mono
      intro z
      have he : (fun x : ℂ => rayIndicator S ρ T U v x z) =
          {x : ℂ | rayCondition S ρ T U v x z}.indicator 1 := by
        ext x
        exact (indicator_comp_right (fun x : ℂ => (x, z))).symm
      dsimp only
      rw [he]
      have hsm : MeasurableSet {x : ℂ | rayCondition S ρ T U v x z} :=
        (measurableSet_rayCondition S ρ T U v).preimage
          (show Measurable (fun x : ℂ => (x, z)) by fun_prop)
      exact (lintegral_indicator_one hsm).le.trans (volume_rayCondition S ρ hT hU hv z)
    _ = _ := lintegral_const _
end DiskGeometry
namespace DiskGeometry
theorem bad_cap_bracket (S ν : Measure ℂ) [IsFiniteMeasure S] [IsFiniteMeasure ν]
    {x z : ℂ} {r ρ δ T U : ℝ} (hr : r ∈ Icc (1 : ℝ) 2)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ 2 / 1600)
    (hT : 0 ≤ T) (hU : 0 < U) (hz : z ∈ thinShell x r δ)
    (hi : S (Metric.ball x (r - δ)) ≤ ENNReal.ofReal T)
    (hb : ENNReal.ofReal (2 * U) < (S + ν) (thinShell x r δ \ Metric.ball z ρ)) :
    1 ≤ (ENNReal.ofReal U)⁻¹ * pairMass ν ρ δ x z +
      rayIndicator S ρ T U (200 * δ / ρ ^ 2) x z := by
  have hδquarter : δ ≤ 1 / 4 := by nlinarith
  obtain ⟨hl, hl3⟩ := shell_center_bounds hr hδquarter hz
  have hcases : ENNReal.ofReal U ≤ ν (thinShell x r δ \ Metric.ball z ρ) ∨
      ENNReal.ofReal U ≤ S (thinShell x r δ \ Metric.ball z ρ) := by
    by_contra h
    push Not at h
    have he2 : ENNReal.ofReal (2 * U) = ENNReal.ofReal U + ENNReal.ofReal U := by
      rw [two_mul, ENNReal.ofReal_add hU.le hU.le]
    have hm : (S + ν) (thinShell x r δ \ Metric.ball z ρ) ≤ ENNReal.ofReal (2 * U) := by
      rw [Measure.add_apply, he2]
      exact add_le_add h.2.le h.1.le
    exact (not_le_of_gt hb) hm
  rcases hcases with hν | hS
  · have hp : ENNReal.ofReal U ≤ pairMass ν ρ δ x z := by
      apply hν.trans (measure_mono ?_)
      rintro y ⟨hy, hsep⟩
      exact ⟨hl, hl3, shell_pair_close hy hz,
        le_of_not_gt (by simpa only [Metric.mem_ball, dist_eq_norm] using hsep)⟩
    calc
      1 = (ENNReal.ofReal U)⁻¹ * ENNReal.ofReal U :=
        (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hU).ne' ENNReal.ofReal_ne_top).symm
      _ ≤ (ENNReal.ofReal U)⁻¹ * pairMass ν ρ δ x z := mul_le_mul_right hp _
      _ ≤ _ := le_self_add
  · have hi' : (S (Metric.ball x (r - δ))).toReal ≤ T := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
      simpa only [ENNReal.toReal_ofReal hT] using this
    have hS' : U ≤ (S (thinShell x r δ \ Metric.ball z ρ)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top S _)).1 hS
    have hc : rayCondition S ρ T U (200 * δ / ρ ^ 2) x z :=
      ⟨hl, hl3, (earlier_mass_le_interior S hr hρ hρ1 hδ hδρ hz).trans hi',
        hS'.trans (shell_mass_le_jump S hr hρ hρ1 hδ hδρ hz)⟩
    have hone : rayIndicator S ρ T U (200 * δ / ρ ^ 2) x z = 1 :=
      indicator_of_mem hc 1
    rw [hone]
    exact le_add_self
public def shellMajorant (ν S : Measure ℂ) (ρ δ T U : ℝ) (x : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal U)⁻¹ ^ 2 * (∫⁻ z, pairMass ν ρ δ x z ∂ν) +
    (ENNReal.ofReal U)⁻¹ * (∫⁻ z, rayIndicator S ρ T U (200 * δ / ρ ^ 2) x z ∂ν)
theorem measurable_shellMajorant (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    (ρ δ T U : ℝ) : Measurable (shellMajorant ν S ρ δ T U) := by
  exact ((measurable_pairMass ν ρ δ).lintegral_prod_right.const_mul _).add
    ((measurable_rayIndicator S ρ T U (200 * δ / ρ ^ 2)).lintegral_prod_right.const_mul _)
theorem shellMajorant_eq_bracket (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    (ρ δ T U : ℝ) (x : ℂ) :
    shellMajorant ν S ρ δ T U x = (ENNReal.ofReal U)⁻¹ * ∫⁻ z,
      ((ENNReal.ofReal U)⁻¹ * pairMass ν ρ δ x z +
        rayIndicator S ρ T U (200 * δ / ρ ^ 2) x z) ∂ν := by
  have hp : Measurable (fun z : ℂ => pairMass ν ρ δ x z) :=
    (measurable_pairMass ν ρ δ).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_add_left (hp.const_mul _), lintegral_const_mul _ hp]
  unfold shellMajorant
  ring
theorem lintegral_shellMajorant (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    {ρ δ T U : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδquarter : δ ≤ 1 / 4)
    (hT : 0 ≤ T) (hU : 0 < U) :
    (∫⁻ x, shellMajorant ν S ρ δ T U x) ≤
      (ENNReal.ofReal U)⁻¹ ^ 2 * (ENNReal.ofReal (156 * δ / ρ) * ν univ * ν univ) +
      (ENNReal.ofReal U)⁻¹ * ((ENNReal.ofReal (6 * Real.pi) *
        ENNReal.ofReal (2 * (200 * δ / ρ ^ 2) * (1 + T / U))) * ν univ) := by
  have hp : Measurable (fun x : ℂ => ∫⁻ z, pairMass ν ρ δ x z ∂ν) :=
    (measurable_pairMass ν ρ δ).lintegral_prod_right
  have hr : Measurable (fun x : ℂ => ∫⁻ z, rayIndicator S ρ T U (200 * δ / ρ ^ 2) x z ∂ν) :=
    (measurable_rayIndicator S ρ T U (200 * δ / ρ ^ 2)).lintegral_prod_right
  simp only [shellMajorant]
  rw [lintegral_add_left (hp.const_mul _), lintegral_const_mul _ hp, lintegral_const_mul _ hr]
  exact add_le_add
    (mul_le_mul_right (lintegral_pairMass ν hρ hδ hδquarter) _)
    (mul_le_mul_right (lintegral_rayIndicator ν S ρ hT hU (by positivity)) _)
theorem one_le_majorant_of_no_cap (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    {ρ δ T U : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ 2 / 1600) (hT : 0 ≤ T) (hU : 0 < U)
    {x : ℂ} {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2)
    (hν : ENNReal.ofReal U ≤ ν (thinShell x r δ))
    (hS : S (Metric.ball x (r - δ)) ≤ ENNReal.ofReal T)
    (hbad : ∀ z ∈ thinShell x r δ,
      ENNReal.ofReal (2 * U) < (S + ν) (thinShell x r δ \ Metric.ball z ρ)) :
    1 ≤ shellMajorant ν S ρ δ T U x := by
  have hu0 : ENNReal.ofReal U ≠ 0 := (ENNReal.ofReal_pos.mpr hU).ne'
  rw [shellMajorant_eq_bracket]
  calc
    1 = (ENNReal.ofReal U)⁻¹ * ENNReal.ofReal U :=
      (ENNReal.inv_mul_cancel hu0 ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal U)⁻¹ * ν (thinShell x r δ) := mul_le_mul_right hν _
    _ = (ENNReal.ofReal U)⁻¹ * (∫⁻ z, (thinShell x r δ).indicator 1 z ∂ν) := by
      rw [lintegral_indicator_one (measurableSet_thinShell x r δ)]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ thinShell x r δ
      · rw [indicator_of_mem hz]
        exact bad_cap_bracket S ν hr hρ hρ1 hδ hδρ hT hU hz hS (hbad z hz)
      · rw [indicator_of_notMem hz]
        exact bot_le
theorem shell_concentration (ν S : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure S]
    {ρ δ T U : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ 2 / 1600) (hT : 0 ≤ T) (hU : 0 < U) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤
        (ENNReal.ofReal U)⁻¹ ^ 2 * (ENNReal.ofReal (156 * δ / ρ) * ν univ * ν univ) +
        (ENNReal.ofReal U)⁻¹ * ((ENNReal.ofReal (6 * Real.pi) *
          ENNReal.ofReal (2 * (200 * δ / ρ ^ 2) * (1 + T / U))) * ν univ) ∧
      ∀ x ∉ E, ∀ r ∈ Icc (1 : ℝ) 2,
        ENNReal.ofReal U ≤ ν (thinShell x r δ) →
        S (Metric.ball x (r - δ)) ≤ ENNReal.ofReal T →
        ∃ z ∈ thinShell x r δ,
          (S + ν) (thinShell x r δ \ Metric.ball z ρ) ≤ ENNReal.ofReal (2 * U) := by
  let E : Set ℂ := {x | 1 ≤ shellMajorant ν S ρ δ T U x}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (measurable_shellMajorant ν S ρ δ T U)
  refine ⟨E, hE, ?_, ?_⟩
  · have hm := meas_ge_le_lintegral_div (μ := (volume : Measure ℂ))
      (measurable_shellMajorant ν S ρ δ T U).aemeasurable one_ne_zero ENNReal.one_ne_top
    simp only [div_one] at hm
    refine hm.trans (lintegral_shellMajorant ν S hρ hδ.le ?_ hT hU)
    have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
    linarith
  · intro x hx r hr hν hS
    by_contra h
    push Not at h
    exact hx (one_le_majorant_of_no_cap ν S hρ hρ1 hδ hδρ hT hU hr hν hS h)
end DiskGeometry
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
end
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Moments ===
section
open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
open scoped RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped Real RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskMoments
local instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
public def rotation (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.orientation.rotation (t : Real.Angle)
lemma rotation_apply (t : ℝ) (z : ℂ) :
    rotation t z = ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) * z := by
  simp only [rotation, Complex.rotation, Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe]
lemma rotation_zero (z : ℂ) : rotation 0 z = z := by simp [rotation_apply]
lemma rotation_norm (t : ℝ) (z : ℂ) : ‖rotation t z‖ = ‖z‖ :=
  (rotation t).norm_map z
lemma integral_rotation (g : ℂ → ℝ) (x : ℂ) (r t : ℝ) :
    (∫ z in Metric.ball 0 r, g (x + rotation t z)) =
      ∫ z in Metric.ball 0 r, g (x + z) := by
  have hpre : (rotation t) ⁻¹' Metric.ball (0 : ℂ) r = Metric.ball 0 r := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  have h := (rotation t).measurePreserving.setIntegral_preimage_emb
    (rotation t).toHomeomorph.measurableEmbedding (fun z => g (x + z)) (Metric.ball 0 r)
  rw [hpre] at h
  exact h
lemma hasDerivAt_rotation (t : ℝ) (z : ℂ) :
    HasDerivAt (fun a : ℝ => rotation a z) (Complex.I * rotation t z) t := by
  simp only [rotation_apply]
  convert! (((Real.hasDerivAt_cos t).ofReal_comp.add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const Complex.I )).mul_const z) using 1; try rfl
  simp only [Complex.ofReal_neg]
  ring_nf
  simp [sub_eq_add_neg]
theorem rotational_moment_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : ℂ) (r : ℝ) :
    (∫ z in Metric.ball 0 r, (fderiv ℝ g (x + z)) (Complex.I * z)) = 0 := by
  let F : ℝ → ℂ → ℝ := fun t z => g (x + rotation t z)
  let F' : ℝ → ℂ → ℝ := fun t z =>
    (fderiv ℝ g (x + rotation t z)) (Complex.I * rotation t z)
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hdc.continuousOn
  have hFm (t : ℝ) : Continuous (F t) := hg.continuous.comp (by fun_prop)
  have hF'm (t : ℝ) : Continuous (F' t) := by
    unfold F'
    exact (hdc.comp (by fun_prop)).clm_apply (by fun_prop)
  have hFi : IntegrableOn (F 0) (Metric.ball 0 r) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 r) (hFm 0).continuousOn).mono_set
      Metric.ball_subset_closedBall
  have hdiff (z : ℂ) (t : ℝ) : HasDerivAt (fun t => F t z) (F' t z) t := by
    exact ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_rotation t z).const_add x))
  have hbound : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) r), ∀ t ∈ (univ : Set ℝ),
      ‖F' t z‖ ≤ max C 0 * r := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz t _
    have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < r by simpa [Metric.mem_ball, dist_zero_right] using hz).le
    have hpos : x + rotation t z ∈ Metric.closedBall x r := by
      simpa [Metric.mem_closedBall, dist_eq_norm, rotation_norm] using hz'
    exact ((fderiv ℝ g (x + rotation t z)).le_opNorm _).trans
      (mul_le_mul ((hC _ hpos).trans (le_max_left _ _))
        (by simpa [norm_mul, rotation_norm] using hz') (norm_nonneg _) (le_max_right _ _))
  have hb : IntegrableOn (fun _ : ℂ => max C 0 * r) (Metric.ball 0 r) := by
    exact integrableOn_const (by finiteness)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Metric.ball (0 : ℂ) r))
    (x₀ := (0 : ℝ)) (s := univ) (F := F) (F' := F') (bound := fun _ => max C 0 * r)
    Filter.univ_mem (Filter.Eventually.of_forall (fun t => (hFm t).aestronglyMeasurable))
    hFi (hF'm 0).aestronglyMeasurable hbound hb
    (Filter.Eventually.of_forall (fun z t _ => hdiff z t))).2
  have hconst : (fun t => ∫ z in Metric.ball 0 r, F t z) =
      fun _ => ∫ z in Metric.ball 0 r, g (x + z) := by
    funext t
    exact integral_rotation g x r t
  rw [hconst] at hd
  have he := hd.unique (hasDerivAt_const 0 (∫ z in Metric.ball 0 r, g (x + z)))
  simpa only [F', rotation_zero] using he
lemma integral_translate_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (x : ℂ) (r : ℝ) :
    (∫ z in Metric.ball 0 r, f (x + z)) = ∫ y in Metric.ball x r, f y := by
  have hpre : (fun z : ℂ => x + z) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding f (Metric.ball x r)
  rwa [hpre] at h
lemma continuous_gradient {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
lemma real_moment_integrand (g : ℂ → ℝ) (x z : ℂ) :
    (star z * gradient g x).re = (fderiv ℝ g x) z := by
  rw [← inner_gradient_left, Complex.inner]
  simp [mul_comm]
lemma imaginary_moment_integrand (g : ℂ → ℝ) (x z : ℂ) :
    (star z * gradient g x).im = (fderiv ℝ g x) (Complex.I * z) := by
  rw [← inner_gradient_left, Complex.inner]
  simp [Complex.mul_re, Complex.mul_im]
  ring
theorem imaginary_moment_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : ℂ) (r : ℝ) :
    (∫ y in Metric.ball x r, star (y - x) * gradient g y).im = 0 := by
  have ht := (integral_translate_ball (fun y => star (y-x) * gradient g y) x r).symm
  rw [ht]
  have hi : IntegrableOn (fun z => star ((x+z)-x) * gradient g (x+z)) (Metric.ball 0 r) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 r)
      ((by fun_prop : Continuous (fun z : ℂ => star ((x+z)-x))).mul
        ((continuous_gradient hg).comp (by fun_prop))).continuousOn).mono_set
      Metric.ball_subset_closedBall
  change Complex.imCLM (∫ z in Metric.ball 0 r, star ((x+z)-x) * gradient g (x+z)) = 0
  rw [← Complex.imCLM.integral_comp_comm hi]
  convert rotational_moment_zero hg x r using 1
  congr 1
  funext z
  simpa using imaginary_moment_integrand g (x+z) z
theorem hasDerivAt_integral_unitDisk {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ z in Metric.ball (0 : ℂ) 1, g (x + s • z))
      (∫ z in Metric.ball (0 : ℂ) 1, (fderiv ℝ g (x + t • z)) z) t := by
  let F : ℝ → ℂ → ℝ := fun s z => g (x + s • z)
  let F' : ℝ → ℂ → ℝ := fun s z => (fderiv ℝ g (x + s • z)) z
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (|t|+1)).exists_bound_of_continuousOn hdc.continuousOn
  have hFm (s : ℝ) : Continuous (F s) := hg.continuous.comp (by fun_prop)
  have hF'm (s : ℝ) : Continuous (F' s) := by
    unfold F'
    exact (hdc.comp (by fun_prop)).clm_apply continuous_id
  have hFi : IntegrableOn (F t) (Metric.ball 0 1) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) (hFm t).continuousOn).mono_set
      Metric.ball_subset_closedBall
  have hdiff (z : ℂ) (s : ℝ) : HasDerivAt (fun s => F s z) (F' s z) s := by
    convert! ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const z).const_add x)) using 1
    simp [F', id_eq]
  have hbound : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      ∀ s ∈ Metric.ball t 1, ‖F' s z‖ ≤ max C 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz s hs
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_ball, dist_zero_right] using
      (show ‖z‖ < 1 by simpa [Metric.mem_ball, dist_zero_right] using hz).le
    have hs' : |s| ≤ |t| + 1 := by
      have hh : |s-t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hh' := abs_add_le (s-t) t
      rw [sub_add_cancel] at hh'
      linarith
    have hpos : x + s • z ∈ Metric.closedBall x (|t|+1) := by
      simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hz' (abs_nonneg s)).trans (by simpa using hs')
    exact ((fderiv ℝ g (x+s•z)).le_opNorm _).trans
      (by simpa only [mul_one] using (mul_le_mul ((hC _ hpos).trans (le_max_left C 0)) hz'
        (norm_nonneg _) (le_max_right C 0)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Metric.ball (0 : ℂ) 1))
    (x₀ := t) (s := Metric.ball t 1) (F := F) (F' := F') (bound := fun _ => max C 0)
    (Metric.ball_mem_nhds _ zero_lt_one) (Filter.Eventually.of_forall (fun s => (hFm s).aestronglyMeasurable))
    hFi (hF'm t).aestronglyMeasurable hbound (integrableOn_const (by finiteness))
    (Filter.Eventually.of_forall (fun z s _ => hdiff z s))).2
lemma integral_scale_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {t : ℝ} (ht : 0 < t) :
    (∫ z in Metric.ball (0 : ℂ) 1, f (t • z)) =
      (t^2)⁻¹ • ∫ z in Metric.ball (0 : ℂ) t, f z := by
  convert Measure.setIntegral_comp_smul_of_pos volume f (Metric.ball 0 1) ht using 1
  rw [Complex.finrank_real_complex, smul_ball ht.ne', smul_zero, Real.norm_eq_abs, abs_of_pos ht, mul_one]
public def signedAverage (g : ℂ → ℝ) (x : ℂ) (t : ℝ) : ℝ :=
  (∫ y in Metric.ball x t, g y) / (Real.pi * t^2)
lemma signedAverage_fixedDomain (g : ℂ → ℝ) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    signedAverage g x t = (∫ z in Metric.ball (0 : ℂ) 1, g (x + t • z)) / Real.pi := by
  rw [integral_scale_ball (fun z => g (x+z)) ht, integral_translate_ball]
  simp only [signedAverage, smul_eq_mul]
  ring
lemma integral_fderiv_scale (g : ℂ → ℝ) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ z in Metric.ball (0 : ℂ) 1, (fderiv ℝ g (x+t•z)) z) =
      (t^3)⁻¹ * ∫ y in Metric.ball x t, (fderiv ℝ g y) (y-x) := by
  have hi (z : ℂ) : (fderiv ℝ g (x+t•z)) z =
      t⁻¹ * (fderiv ℝ g (x+t•z)) (t•z) := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  simp_rw [hi]
  rw [integral_const_mul, integral_scale_ball (fun z => (fderiv ℝ g (x+z)) z) ht]
  have hh : (∫ z in Metric.ball (0 : ℂ) t, (fderiv ℝ g (x+z)) z) =
      ∫ y in Metric.ball x t, (fderiv ℝ g y) (y-x) := by
    simpa using integral_translate_ball (fun y => (fderiv ℝ g y) (y-x)) x t
  rw [hh]
  simp only [smul_eq_mul]
  ring
lemma integral_fderiv_moment_real {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ) (t : ℝ) :
    (∫ y in Metric.ball x t, (fderiv ℝ g y) (y-x)) =
      (∫ y in Metric.ball x t, star (y-x) * gradient g y).re := by
  have hi : IntegrableOn (fun y => star (y-x) * gradient g y) (Metric.ball x t) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall x t)
      ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul
        (continuous_gradient hg)).continuousOn).mono_set Metric.ball_subset_closedBall
  change _ = Complex.reCLM _
  rw [← Complex.reCLM.integral_comp_comm hi]
  congr 1
  funext y
  exact (real_moment_integrand g y (y-x)).symm
theorem hasDerivAt_signedAverage {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (signedAverage g x)
      ((∫ y in Metric.ball x t, star (y-x) * gradient g y).re / (Real.pi * t^3)) t := by
  have hd := (hasDerivAt_integral_unitDisk hg x t).div_const Real.pi
  rw [integral_fderiv_scale g x ht, integral_fderiv_moment_real hg x t] at hd
  have he : (fun s => (∫ z in Metric.ball (0 : ℂ) 1, g (x+s•z)) / Real.pi)
      =ᶠ[𝓝 t] signedAverage g x := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact (signedAverage_fixedDomain g x hs).symm
  convert! hd.congr_of_eventuallyEq he.symm using 1; try rfl
  ring
lemma ball_ae_closedBall (x : ℂ) (r : ℝ) :
    Metric.ball x r =ᵐ[volume] Metric.closedBall x r := by
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
  · exact (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
  · exact measurableSet_ball.nullMeasurableSet
  · exact measure_closedBall_lt_top.ne
lemma continuous_integral_fderiv_unit {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ) :
    Continuous (fun t : ℝ => ∫ z in Metric.ball (0 : ℂ) 1, (fderiv ℝ g (x+t•z)) z) := by
  have he (t : ℝ) : (∫ z in Metric.ball (0 : ℂ) 1, (fderiv ℝ g (x+t•z)) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, (fderiv ℝ g (x+t•z)) z :=
    setIntegral_congr_set (ball_ae_closedBall 0 1)
  simp_rw [he]
  apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall 0 1)
  exact ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_snd
end DiskMoments
open MeasureTheory Set Filter
open scoped Topology Interval NNReal
noncomputable section
namespace DiskKernels
public structure RadiusDensity (a b : ℝ) (M : ℝ≥0) where
  toFun : ℝ → ℝ
  integrable : Integrable toFun
  nonneg : ∀ t, 0 ≤ toFun t
  integral_one : ∫ t, toFun t = 1
  bound : ∀ t, toFun t ≤ M
  support : ∀ t, t ∉ Icc a b → toFun t = 0
public instance {a b : ℝ} {M : ℝ≥0} : CoeFun (RadiusDensity a b M) (fun _ => ℝ → ℝ) :=
  ⟨RadiusDensity.toFun⟩
public def tail {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (u : ℝ) : ℝ :=
  ∫ t in Ioi u, k t
lemma tail_nonneg {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (u : ℝ) :
    0 ≤ tail k u := integral_nonneg k.nonneg
lemma tail_le_one {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (u : ℝ) :
    tail k u ≤ 1 := by
  rw [← k.integral_one]
  exact setIntegral_le_integral k.integrable (Eventually.of_forall k.nonneg)
lemma tail_one {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) {u : ℝ} (hu : u < a) :
    tail k u = 1 := by
  rw [tail, setIntegral_eq_integral_of_forall_compl_eq_zero, k.integral_one]
  intro t ht
  apply k.support
  simp only [mem_Ioi, not_lt] at ht
  intro h
  linarith [h.1]
lemma tail_zero {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) {u : ℝ} (hu : b ≤ u) :
    tail k u = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  apply k.support
  intro h
  have := ht
  simp only [mem_Ioi] at this
  linarith [h.2]
lemma tail_lipschitz {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) :
    LipschitzWith M (tail k) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, ← Real.norm_eq_abs, tail, tail,
    intervalIntegral.integral_Ioi_sub_Ioi' k.integrable.integrableOn k.integrable.integrableOn]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (f := k) (C := (M : ℝ)) (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (k.nonneg t)]
      exact k.bound t)
  simpa only [Real.dist_eq, abs_sub_comm v u] using h
public def kernel {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x y : ℂ) : ℝ :=
  tail k (dist y x)
lemma kernel_lipschitz {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ) :
    LipschitzWith M (kernel k x) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  exact ((tail_lipschitz k).dist_le_mul (dist y x) (dist z x)).trans
    (mul_le_mul_of_nonneg_left (dist_dist_dist_le_left y z x) M.coe_nonneg)
lemma kernel_one {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ)
    {y : ℂ} (hy : y ∈ Metric.ball x a) : kernel k x y = 1 := tail_one k hy
lemma kernel_zero {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ)
    {y : ℂ} (hy : y ∉ Metric.ball x b) : kernel k x y = 0 :=
  tail_zero k (not_lt.mp hy)
lemma kernel_eq_integral {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x y : ℂ) :
    kernel k x y = ∫ t, k t * (Metric.ball x t).indicator (fun _ => (1 : ℝ)) y := by
  rw [kernel, tail, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases ht : dist y x < t
  · simp [Set.indicator_of_mem, ht, Metric.mem_ball]
  · simp [Set.indicator_of_notMem, ht, Metric.mem_ball]
public def mix {a b : ℝ} {M : ℝ≥0} (k l : RadiusDensity a b M)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : RadiusDensity a b M where
  toFun t := w * k t + (1-w) * l t
  integrable := (k.integrable.const_mul w).add (l.integrable.const_mul (1-w))
  nonneg t := add_nonneg (mul_nonneg hw0 (k.nonneg t)) (mul_nonneg (sub_nonneg.mpr hw1) (l.nonneg t))
  integral_one := by
    rw [integral_add (k.integrable.const_mul w) (l.integrable.const_mul (1-w)),
      integral_const_mul, integral_const_mul, k.integral_one, l.integral_one]
    ring
  bound t := by
    have h₁ := mul_le_mul_of_nonneg_left (k.bound t) hw0
    have h₂ := mul_le_mul_of_nonneg_left (l.bound t) (sub_nonneg.mpr hw1)
    nlinarith
  support t ht := by rw [k.support t ht, l.support t ht]; ring
lemma convex_zero {A B : ℝ} (hA : 0 ≤ A) (hB : B ≤ 0) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w*A+(1-w)*B = 0 := by
  by_cases h : A-B=0
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have : A = 0 := by linarith
    simp [this]
  · have hp : 0 < A-B := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨-B/(A-B), div_nonneg (neg_nonneg.mpr hB) hp.le, ?_, ?_⟩
    · apply (div_le_one hp).mpr
      linarith
    · field_simp
      ring
public def inverseCube (t : ℝ) : ℝ := (t^3)⁻¹
public def cubeMass (a b : ℝ) : ℝ := ∫ t in Icc a b, inverseCube t
lemma inverseCube_bounds {t : ℝ} (ht : t ∈ Icc ((1 : ℝ)/2) 3) :
    (1 : ℝ)/27 ≤ inverseCube t ∧ inverseCube t ≤ 8 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hl : (1 : ℝ)/8 ≤ t^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) ht.1 3
    norm_num at this
    exact this
  have hu : t^3 ≤ 27 := by
    have := pow_le_pow_left₀ ht0.le ht.2 3
    norm_num at this
    exact this
  constructor
  · simpa [inverseCube, one_div] using one_div_le_one_div_of_le (pow_pos ht0 3) hu
  · simpa [inverseCube, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/8) hl
lemma continuousOn_inverseCube {a b : ℝ} (ha : 0 < a) :
    ContinuousOn inverseCube (Icc a b) := by
  apply (continuous_id.pow 3).continuousOn.inv₀
  intro t ht
  exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ha ht.1))
lemma cubeMass_lower {a b : ℝ} (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) :
    (b-a)/27 ≤ cubeMass a b := by
  by_cases hab : a ≤ b
  · have hi := (continuousOn_inverseCube (b := b) (show 0 < a by linarith)).integrableOn_Icc (μ := volume)
    have h := setIntegral_mono_on (f := fun _ : ℝ => (1 : ℝ)/27)
      (integrableOn_const isCompact_Icc.measure_ne_top) hi measurableSet_Icc
      (fun t ht => (inverseCube_bounds ⟨ha.trans ht.1, ht.2.trans hb⟩).1)
    simp only [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] at h
    simpa only [cubeMass, div_eq_mul_inv, one_mul] using h
  · have he : Icc a b = ∅ := Icc_eq_empty hab
    have hx : cubeMass a b = 0 := by simp [cubeMass, he]
    rw [hx]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hab)) (by norm_num)
lemma cubeMass_pos {a b : ℝ} (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) (hab : a < b) :
    0 < cubeMass a b := (div_pos (sub_pos.mpr hab) (by norm_num)).trans_le (cubeMass_lower ha hb)
public def cubeDensity (a b t : ℝ) : ℝ :=
  (Icc a b).indicator (fun t => inverseCube t / cubeMass a b) t
lemma cubeDensity_integrable {a b : ℝ} (ha : 0 < a) : Integrable (cubeDensity a b) :=
  ((continuousOn_inverseCube ha).div_const (cubeMass a b)).integrableOn_Icc.integrable_indicator
    measurableSet_Icc
lemma cubeDensity_integral {a b : ℝ} (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) (hab : a < b) :
    (∫ t, cubeDensity a b t) = 1 := by
  simp only [cubeDensity]
  rw [integral_indicator measurableSet_Icc, integral_div, ← cubeMass,
    div_self (cubeMass_pos ha hb hab).ne']
lemma cubeDensity_nonneg {a b : ℝ} (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (t : ℝ) : 0 ≤ cubeDensity a b t := by
  apply Set.indicator_nonneg
  intro t ht
  exact div_nonneg ((by norm_num : (0 : ℝ) ≤ 1/27).trans
    (inverseCube_bounds ⟨ha.trans ht.1, ht.2.trans hb⟩).1) (cubeMass_pos ha hb hab).le
lemma cubeDensity_bound {a b : ℝ} (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (t : ℝ) : cubeDensity a b t ≤ 216/(b-a) := by
  by_cases ht : t ∈ Icc a b
  · rw [cubeDensity, Set.indicator_of_mem ht]
    have hM := cubeMass_pos ha hb hab
    have hl := cubeMass_lower ha hb
    have hbnd := (inverseCube_bounds ⟨ha.trans ht.1, ht.2.trans hb⟩).2
    apply (div_le_iff₀ hM).mpr
    have hD : 0 < b-a := sub_pos.mpr hab
    have hl' : 8 ≤ 216/(b-a) * cubeMass a b := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hD).mpr
      linarith
    exact hbnd.trans hl'
  · simp only [cubeDensity, Set.indicator_of_notMem ht]
    positivity
public def inverseCubeDensity (a b : ℝ) (ha : (1 : ℝ)/2 ≤ a) (hb : b ≤ 3) (hab : a < b) :
    RadiusDensity a b ⟨216/(b-a), by positivity⟩ where
  toFun := cubeDensity a b
  integrable := cubeDensity_integrable (by linarith)
  nonneg := cubeDensity_nonneg ha hb hab
  integral_one := cubeDensity_integral ha hb hab
  bound := cubeDensity_bound ha hb hab
  support t ht := Set.indicator_of_notMem ht _
public def enlarge {a b a' b' : ℝ} {M N : ℝ≥0} (k : RadiusDensity a b M)
    (ha : a' ≤ a) (hb : b ≤ b') (hM : M ≤ N) : RadiusDensity a' b' N where
  toFun := k
  integrable := k.integrable
  nonneg := k.nonneg
  integral_one := k.integral_one
  bound t := (k.bound t).trans hM
  support t ht := k.support t (fun h => ht ⟨ha.trans h.1, h.2.trans hb⟩)
theorem kernel_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ)
    {f : ℂ → E} (hf : Integrable f) :
    (∫ y, kernel k x y • f y) = ∫ t, k t • ∫ y in Metric.ball x t, f y := by
  let A : Set (ℝ × ℂ) := {p | dist p.2 x < p.1}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_fst
  let F : ℝ × ℂ → E := A.indicator (fun p => k p.1 • f p.2)
  have hF : Integrable F (volume.prod volume) := (k.integrable.smul_prod hf).indicator hA
  have hleft (t : ℝ) : (∫ y, F (t,y)) = k t • ∫ y in Metric.ball x t, f y := by
    have he : (fun y => F (t,y)) = fun y => k t • (Metric.ball x t).indicator f y := by
      funext y
      by_cases h : dist y x < t
      · simp [F, A, Metric.mem_ball, h]
      · simp [F, A, Metric.mem_ball, h]
    rw [he, integral_smul, integral_indicator measurableSet_ball]
  have hright (y : ℂ) : (∫ t, F (t,y)) = kernel k x y • f y := by
    have he : (fun t => F (t,y)) = fun t => (Ioi (dist y x)).indicator k t • f y := by
      funext t
      by_cases h : dist y x < t
      · simp [F, A, h]
      · simp [F, A, h]
    rw [he, integral_smul_const, integral_indicator measurableSet_Ioi]
    rfl
  have hh := integral_integral_swap (f := fun t y => F (t,y)) hF
  simp_rw [hleft, hright] at hh
  exact hh.symm
end DiskKernels
namespace DiskMoments
open DiskKernels
public def moment (g : ℂ → ℝ) (x : ℂ) (t : ℝ) : ℂ :=
  ∫ y in Metric.ball x t, star (y-x) * gradient g y
public def radialDerivative (g : ℂ → ℝ) (x : ℂ) (t : ℝ) : ℝ :=
  (∫ z in Metric.ball (0 : ℂ) 1, (fderiv ℝ g (x+t•z)) z) / Real.pi
lemma continuous_radialDerivative {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ) :
    Continuous (radialDerivative g x) := (continuous_integral_fderiv_unit hg x).div_const Real.pi
lemma moment_coefficient {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {t : ℝ} (ht : 0 < t) : (moment g x t).re / (Real.pi * t^3) = radialDerivative g x t := by
  rw [radialDerivative, integral_fderiv_scale g x ht, integral_fderiv_moment_real hg]
  simp only [moment]
  ring
lemma hasDerivAt_signedAverage_fixed {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (signedAverage g x) (radialDerivative g x t) t := by
  rw [← moment_coefficient hg x ht]
  exact hasDerivAt_signedAverage hg x ht
lemma moment_eq {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {t : ℝ} (ht : 0 < t) :
    moment g x t = ((Real.pi * t^3 * radialDerivative g x t : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    have hh := moment_coefficient hg x ht
    have hp : Real.pi * t^3 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 3 ht.ne')
    exact (div_eq_iff hp).mp hh |>.trans (mul_comm _ _)
  · simpa only [moment, Complex.ofReal_im] using imaginary_moment_zero hg x t
lemma integral_radialDerivative {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Icc a b, radialDerivative g x t) = signedAverage g x b - signedAverage g x a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((continuous_radialDerivative hg x).intervalIntegrable a b)
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact hasDerivAt_signedAverage_fixed hg x (lt_of_lt_of_le ha ht.1)
lemma cubeDensity_moment_integrable {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {a b : ℝ} (ha : 0 < a) :
    Integrable (fun t => cubeDensity a b t • moment g x t) := by
  have he : (fun t => cubeDensity a b t • moment g x t) =
      (Icc a b).indicator (fun t =>
        (((Real.pi / cubeMass a b) * radialDerivative g x t : ℝ) : ℂ)) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · have ht0 := lt_of_lt_of_le ha ht.1
      rw [cubeDensity, Set.indicator_of_mem ht, Set.indicator_of_mem ht, moment_eq hg x ht0]
      apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul, mul_zero]
      simp only [inverseCube]
      field_simp
    · simp [cubeDensity, Set.indicator_of_notMem ht]
  rw [he]
  exact (Complex.continuous_ofReal.comp ((continuous_radialDerivative hg x).const_mul _)).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma cubeDensity_moment_integral {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t, cubeDensity a b t • moment g x t) =
      (((Real.pi / cubeMass a b) * (signedAverage g x b - signedAverage g x a) : ℝ) : ℂ) := by
  have he : (fun t => cubeDensity a b t • moment g x t) =
      (Icc a b).indicator (fun t =>
        (((Real.pi / cubeMass a b) * radialDerivative g x t : ℝ) : ℂ)) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · have ht0 := lt_of_lt_of_le ha ht.1
      rw [cubeDensity, Set.indicator_of_mem ht, Set.indicator_of_mem ht, moment_eq hg x ht0]
      apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul, mul_zero]
      simp only [inverseCube]
      field_simp
    · simp [cubeDensity, Set.indicator_of_notMem ht]
  rw [he, integral_indicator measurableSet_Icc]
  change (∫ t in Icc a b, Complex.ofRealCLM ((Real.pi / cubeMass a b) * radialDerivative g x t)) = _
  rw [Complex.ofRealCLM.integral_comp_comm
    ((continuous_radialDerivative hg x).const_mul _).continuousOn.integrableOn_Icc,
    integral_const_mul, integral_radialDerivative hg x ha hab]
  rfl
lemma gradient_hasCompactSupport {g : ℂ → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (gradient g) := (hc.fderiv ℝ).comp_left (map_zero _)
lemma moment_density_integrable {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℂ) :
    Integrable (fun y => star (y-x) * gradient g y) :=
  ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul (continuous_gradient hg)).integrable_of_hasCompactSupport
    (gradient_hasCompactSupport hc).mul_left
end DiskMoments
namespace DiskKernels
theorem kernel_pairing_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ)
    {f : ℂ → E} (hf : IntegrableOn f (Metric.ball x b)) :
    (∫ y, kernel k x y • f y) = ∫ t, k t • ∫ y in Metric.ball x t, f y := by
  have hh := kernel_pairing k x (hf.integrable_indicator measurableSet_ball)
  have hleft : (fun y => kernel k x y • (Metric.ball x b).indicator f y) =
      fun y => kernel k x y • f y := by
    funext y
    by_cases hy : y ∈ Metric.ball x b
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, kernel_zero k x hy, zero_smul, zero_smul]
  rw [hleft] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc a b
  · congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact Set.indicator_of_mem (show y ∈ Metric.ball x b from lt_of_lt_of_le hy ht.2) f
  · rw [k.support t ht, zero_smul, zero_smul]
end DiskKernels
namespace DiskMoments
open DiskKernels
theorem balanced_kernel {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℂ)
    {r δ : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hm : signedAverage g x (r-δ) ≤ signedAverage g x r)
    (hp : signedAverage g x (r+δ) ≤ signedAverage g x r) :
    ∃ k : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩,
      (∫ y, kernel k x y • (star (y-x) * gradient g y)) = 0 := by
  have ha : (1 : ℝ)/2 ≤ r-δ := by linarith [hr.1]
  have hb : r+δ ≤ (3 : ℝ) := by linarith [hr.2]
  have hrh : (1 : ℝ)/2 ≤ r := by linarith [hr.1]
  have hrb : r ≤ (3 : ℝ) := by linarith [hr.2]
  have hmr : r-δ < r := by linarith
  have hpr : r < r+δ := by linarith
  let km : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩ :=
    enlarge (inverseCubeDensity (r-δ) r ha hrb hmr) le_rfl hpr.le (by
      change 216/(r-(r-δ)) ≤ 216/δ
      simp)
  let kp : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩ :=
    enlarge (inverseCubeDensity r (r+δ) hrh hb hpr) hmr.le le_rfl (by
      change 216/(r+δ-r) ≤ 216/δ
      simp)
  let A := Real.pi / cubeMass (r-δ) r * (signedAverage g x r - signedAverage g x (r-δ))
  let B := Real.pi / cubeMass r (r+δ) * (signedAverage g x (r+δ) - signedAverage g x r)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg Real.pi_pos.le (cubeMass_pos ha hrb hmr).le)
    (sub_nonneg.mpr hm)
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg Real.pi_pos.le (cubeMass_pos hrh hb hpr).le) (sub_nonpos.mpr hp)
  obtain ⟨w, hw0, hw1, hw⟩ := convex_zero hA hB
  let k := mix km kp w hw0 hw1
  refine ⟨k, ?_⟩
  have hfi : IntegrableOn (fun y => star (y-x) * gradient g y) (Metric.ball x (r+δ)) :=
    (((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul (continuous_gradient hg)).continuousOn.integrableOn_compact (isCompact_closedBall x (r+δ))).mono_set Metric.ball_subset_closedBall
  rw [kernel_pairing_local k x hfi]
  change (∫ t, (w * cubeDensity (r-δ) r t + (1-w) * cubeDensity r (r+δ) t) • moment g x t) = 0
  simp_rw [add_smul, mul_smul]
  have him : Integrable (fun t : ℝ => w • (cubeDensity (r-δ) r t • moment g x t)) := by
    convert! (cubeDensity_moment_integrable hg x (a := r-δ) (b := r) (by linarith [ha])).smul w
  have hip : Integrable (fun t : ℝ => (1-w) • (cubeDensity r (r+δ) t • moment g x t)) := by
    convert! (cubeDensity_moment_integrable hg x (a := r) (b := r+δ) (by linarith [hr.1])).smul (1-w)
  rw [integral_add him hip,
    integral_smul, integral_smul,
    cubeDensity_moment_integral hg x (by linarith [ha]) hmr.le,
    cubeDensity_moment_integral hg x (by linarith [hr.1]) hpr.le]
  change w • (A : ℂ) + (1-w) • (B : ℂ) = 0
  apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im,
    smul_eq_mul, mul_zero, add_zero]
  exact hw
end DiskMoments
end
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Cancellation ===
section
open MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
open scoped RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped Real RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Set Filter
open scoped Topology Interval NNReal
noncomputable section
namespace LocalCancellation
lemma integrable_lip_mul {b F : ℂ → ℂ} (hb : Integrable b)
    {L : ℝ≥0} (hF : LipschitzWith L F) (z : ℂ) {s : ℝ}
    (hsupp : ∀ᵐ y, b y ≠ 0 → ‖y-z‖ ≤ s) : Integrable (fun y => F y * b y) := by
  have hbound : ∀ᵐ y, ‖(F y - F z) * b y‖ ≤ ((L : ℝ) * s) * ‖b y‖ := by
    filter_upwards [hsupp] with y hy
    by_cases hby : b y = 0
    · simp [hby]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hF.norm_sub_le y z).trans (mul_le_mul_of_nonneg_left (hy hby) L.coe_nonneg))
        (norm_nonneg _)
  have hdiff : Integrable (fun y => (F y - F z) * b y) :=
    (hb.norm.smul ((L : ℝ) * s)).mono'
      ((hF.continuous.sub continuous_const).aestronglyMeasurable.mul hb.aestronglyMeasurable) hbound
  have h := hdiff.add (hb.const_mul (F z))
  change Integrable (fun y => (F y-F z)*b y + F z * b y) at h
  simpa only [← add_mul, sub_add_cancel] using h
lemma lip_cancellation {b F : ℂ → ℂ} (hb : Integrable b) (hzero : ∫ y, b y = 0)
    {L : ℝ≥0} (hF : LipschitzWith L F) (z : ℂ) {s : ℝ}
    (hsupp : ∀ᵐ y, b y ≠ 0 → ‖y-z‖ ≤ s) :
    ‖∫ y, F y * b y‖ ≤ (L : ℝ) * s * ∫ y, ‖b y‖ := by
  have hprod := integrable_lip_mul hb hF z hsupp
  have he : (∫ y, (F y - F z) * b y) = ∫ y, F y * b y := by
    simp_rw [sub_mul]
    rw [integral_sub hprod (hb.const_mul (F z)), integral_const_mul, hzero, mul_zero, sub_zero]
  rw [← he]
  calc
    ‖∫ y, (F y-F z) * b y‖ ≤ ∫ y, ((L : ℝ) * s) * ‖b y‖ := by
      apply norm_integral_le_of_norm_le (hb.norm.smul ((L : ℝ) * s))
      filter_upwards [hsupp] with y hy
      by_cases hby : b y = 0
      · simp [hby]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hF.norm_sub_le y z).trans (mul_le_mul_of_nonneg_left (hy hby) L.coe_nonneg))
          (norm_nonneg _)
    _ = (L : ℝ) * s * ∫ y, ‖b y‖ := integral_const_mul _ _
lemma bounded_pairing {b F : ℂ → ℂ} (hb : Integrable b) {M : ℝ}
    (hF : ∀ y, ‖F y‖ ≤ M) : ‖∫ y, F y * b y‖ ≤ M * ∫ y, ‖b y‖ := by
  calc
    ‖∫ y, F y * b y‖ ≤ ∫ y, M * ‖b y‖ := by
      apply norm_integral_le_of_norm_le (hb.norm.const_mul M)
      exact Eventually.of_forall (fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _))
    _ = M * ∫ y, ‖b y‖ := integral_const_mul _ _
lemma min_one_le_rpow {a α : ℝ} (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min 1 a ≤ a ^ α := by
  by_cases ha1 : a ≤ 1
  · rw [min_eq_right ha1]
    by_cases hz : a = 0
    · rw [hz]
      exact Real.rpow_nonneg (by norm_num) _
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ha (Ne.symm hz)) ha1 hα1
  · rw [min_eq_left (le_of_not_ge ha1)]
    exact Real.one_le_rpow (le_of_not_ge ha1) hα0
public structure ErrorPiece (Cs : ℝ) where
  density : ℂ → ℂ
  integrable : Integrable density
  size : ℝ
  size_pos : 0 < size
  size_le_one : size ≤ 1
  center : ℂ
  zero_mass : size < 1 → ∫ y, density y = 0
  support : size < 1 → ∀ᵐ y, density y ≠ 0 → ‖y-center‖ ≤ Cs * size
public def ErrorPiece.mass {Cs : ℝ} (b : ErrorPiece Cs) : ℝ := ∫ y, ‖b.density y‖
lemma ErrorPiece.mass_nonneg {Cs : ℝ} (b : ErrorPiece Cs) : 0 ≤ b.mass :=
  integral_nonneg (fun _ => norm_nonneg _)
lemma piece_discount {Cs α δ C : ℝ} (b : ErrorPiece Cs)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : 1 ≤ C) {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hLC : (L : ℝ) * Cs ≤ C / δ) :
    ‖∫ y, F y * b.density y‖ ≤ C * (b.size / δ) ^ α * b.mass := by
  have hr : ‖∫ y, F y * b.density y‖ ≤ b.mass := by
    convert! bounded_pairing b.integrable hFb using 1
    simp only [one_mul, ErrorPiece.mass]
  have hCm : 0 ≤ C * b.mass := mul_nonneg (by linarith) b.mass_nonneg
  have hm : ‖∫ y, F y * b.density y‖ ≤ C * min 1 (b.size/δ) * b.mass := by
    by_cases hs : b.size < 1
    · have hl := lip_cancellation b.integrable (b.zero_mass hs) hF b.center (b.support hs)
      have hl' : ‖∫ y, F y * b.density y‖ ≤ C * (b.size/δ) * b.mass := by
        have hh := mul_le_mul_of_nonneg_right hLC (mul_nonneg b.size_pos.le b.mass_nonneg)
        calc
          _ ≤ (L : ℝ) * (Cs * b.size) * b.mass := hl
          _ ≤ C * (b.size/δ) * b.mass := by convert! hh using 1 <;> ring
      have hr' : ‖∫ y, F y * b.density y‖ ≤ C * 1 * b.mass := by nlinarith [b.mass_nonneg]
      by_cases hh : 1 ≤ b.size/δ
      · simpa only [min_eq_left hh] using hr'
      · simpa only [min_eq_right (le_of_not_ge hh)] using hl'
    · have hs1 : b.size = 1 := le_antisymm b.size_le_one (le_of_not_gt hs)
      have hh : 1 ≤ b.size / δ := by rw [hs1]; exact (one_le_div hδ).mpr hδ1
      rw [min_eq_left hh]
      nlinarith [b.mass_nonneg]
  calc
    _ ≤ C * min 1 (b.size/δ) * b.mass := hm
    _ ≤ C * (b.size/δ)^α * b.mass := by
      nlinarith [mul_le_mul_of_nonneg_left
        (min_one_le_rpow (div_nonneg b.size_pos.le hδ.le) hα0 hα1) hCm]
end LocalCancellation
namespace LocalCancellation
lemma position_lipschitz {F : ℂ → ℂ} {L M R : ℝ≥0} (hF : LipschitzWith L F)
    (hM : ∀ y, ‖F y‖ ≤ M) (x : ℂ)
    (hR : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ R) :
    LipschitzWith (R*L+M) (fun y => star (y-x) * F y) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [dist_eq_norm, dist_eq_norm]
  change ‖star (y-x)*F y - star (z-x)*F z‖ ≤ ((R : ℝ)*(L : ℝ)+(M : ℝ))*‖y-z‖
  by_cases hz : F z = 0
  · rw [hz, mul_zero, sub_zero]
    by_cases hy : F y = 0
    · simp only [hy, mul_zero, norm_zero]
      positivity
    · have hFy : ‖F y‖ ≤ (L : ℝ)*‖y-z‖ := by simpa only [hz, sub_zero] using hF.norm_sub_le y z
      rw [norm_mul, norm_star]
      have hh := mul_le_mul (hR y hy) hFy (norm_nonneg _) R.coe_nonneg
      nlinarith [mul_nonneg M.coe_nonneg (norm_nonneg (y-z))]
  · have he : star (y-x)*F y-star (z-x)*F z =
        star (z-x)*(F y-F z)+star (y-z)*F y := by
      simp only [star_sub]
      ring
    rw [he]
    calc
      _ ≤ ‖star (z-x)*(F y-F z)‖+‖star (y-z)*F y‖ := norm_add_le _ _
      _ = ‖z-x‖*‖F y-F z‖+‖y-z‖*‖F y‖ := by rw [norm_mul, norm_mul, norm_star, norm_star]
      _ ≤ (R : ℝ)*((L : ℝ)*‖y-z‖)+‖y-z‖*(M : ℝ) :=
        add_le_add (mul_le_mul (hR z hz) (hF.norm_sub_le y z) (norm_nonneg _) R.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))
      _ = _ := by ring
public def correction (x z y : ℂ) : ℂ := 1 - star (y-x) / star (z-x)
lemma correction_eq {x z y : ℂ} (hz : z ≠ x) :
    correction x z y = star (z-y) / star (z-x) := by
  have hzx : star (z-x) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr hz)
  have he : star (z-x)-star (y-x) = star (z-y) := by simp only [star_sub]; ring
  calc
    correction x z y = (star (z-x)-star (y-x))/star (z-x) := by
      rw [sub_div, div_self hzx]
      rfl
    _ = star (z-y)/star (z-x) := by rw [he]
lemma norm_correction {x z y : ℂ} (hz : z ≠ x) :
    ‖correction x z y‖ = ‖y-z‖ / ‖z-x‖ := by
  rw [correction_eq hz, norm_div, norm_star, norm_star, norm_sub_rev z y]
lemma correction_cap_bound {x z y : ℂ} {ρ : ℝ}
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hy : ‖y-z‖ ≤ ρ) :
    ‖correction x z y‖ ≤ 2*ρ := by
  have hzx : 0 < ‖z-x‖ := by linarith
  have hne : z ≠ x := sub_ne_zero.mp (norm_pos_iff.mp hzx)
  rw [norm_correction hne]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hy
  apply (div_le_iff₀ hzx).mpr
  nlinarith
lemma correction_bounded {x z y : ℂ} (hz : (1 : ℝ)/2 ≤ ‖z-x‖)
    (hy : ‖y-x‖ ≤ 3) : ‖correction x z y‖ ≤ 7 := by
  have hzx : 0 < ‖z-x‖ := by linarith
  calc
    ‖correction x z y‖ ≤ 1+‖y-x‖/‖z-x‖ := by
      simpa only [correction, norm_one, norm_div, norm_star] using norm_sub_le (1 : ℂ) (star (y-x)/star (z-x))
    _ ≤ 7 := by
      have : ‖y-x‖/‖z-x‖ ≤ 6 := (div_le_iff₀ hzx).mpr (by linarith)
      linarith
lemma corrected_lipschitz {F : ℂ → ℂ} {L M R H : ℝ≥0} (hF : LipschitzWith L F)
    (hM : ∀ y, ‖F y‖ ≤ M) (x z : ℂ)
    (hR : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ R) (hH : ‖(star (z-x))⁻¹‖ ≤ H) :
    LipschitzWith (L+H*(R*L+M)) (fun y => correction x z y * F y) := by
  have hp := position_lipschitz hF hM x hR
  apply LipschitzWith.of_dist_le_mul
  intro y w
  have he : correction x z y*F y-correction x z w*F w =
      (F y-F w)-(star (z-x))⁻¹*(star (y-x)*F y-star (w-x)*F w) := by
    simp only [correction, div_eq_mul_inv]
    ring
  rw [dist_eq_norm, he, dist_eq_norm]
  calc
    _ ≤ ‖F y-F w‖+‖(star (z-x))⁻¹*(star (y-x)*F y-star (w-x)*F w)‖ := norm_sub_le _ _
    _ ≤ (L : ℝ)*‖y-w‖+(H : ℝ)*(((R : ℝ)*(L : ℝ)+(M : ℝ))*‖y-w‖) := by
      apply add_le_add (hF.norm_sub_le y w)
      rw [norm_mul]
      exact mul_le_mul hH (hp.norm_sub_le y w) (norm_nonneg _) H.coe_nonneg
    _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring
end LocalCancellation
namespace LocalCancellation
variable {ι : Type*} [Fintype ι]
public def errorPrice {Cs : ℝ} (b : ι → ErrorPiece Cs) (α : ℝ) : ℝ :=
  ∑ d, (b d).size ^ α * (b d).mass
lemma errorPrice_nonneg {Cs : ℝ} (b : ι → ErrorPiece Cs) (α : ℝ) :
    0 ≤ errorPrice b α := Finset.sum_nonneg (fun d _ =>
  mul_nonneg (Real.rpow_nonneg (b d).size_pos.le _) (b d).mass_nonneg)
lemma square_rpow {δ : ℝ} (hδ : 0 ≤ δ) (α : ℝ) :
    (δ^2)^α = δ^(2*α) := by
  rw [Real.rpow_mul hδ, Real.rpow_two]
lemma coarse_mass_mul_le {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hα : 0 ≤ α)
    (hδ : 0 ≤ δ) :
    δ^(2*α) * (∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), (b d).mass) ≤
      errorPrice b α := by
  classical
  rw [Finset.mul_sum]
  have hp : δ^(2*α) = (δ^2)^α := (square_rpow hδ α).symm
  calc
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), (b d).size^α*(b d).mass := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sq_nonneg δ) (Finset.mem_filter.mp hd).2 hα) (b d).mass_nonneg
    _ ≤ errorPrice b α := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => mul_nonneg (Real.rpow_nonneg (b d).size_pos.le _) (b d).mass_nonneg)
lemma fine_size_sum_le {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hα : α ≤ 1)
    (hδ : 0 ≤ δ) :
    (∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), (b d).size*(b d).mass) ≤
      δ^(2*(1-α))*errorPrice b α := by
  classical
  calc
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2),
        δ^(2*(1-α))*((b d).size^α*(b d).mass) := by
      apply Finset.sum_le_sum
      intro d hd
      have hs : (b d).size < δ^2 := (Finset.mem_filter.mp hd).2
      have he : (b d).size = (b d).size^α*(b d).size^(1-α) := by
        rw [← Real.rpow_add (b d).size_pos]
        simp
      have hh := Real.rpow_le_rpow (b d).size_pos.le hs.le (sub_nonneg.mpr hα)
      rw [square_rpow hδ] at hh
      calc
        _ = ((b d).size^α*(b d).size^(1-α))*(b d).mass := congrArg (fun v => v*(b d).mass) he
        _ = (b d).size^(1-α)*((b d).size^α*(b d).mass) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh
          (mul_nonneg (Real.rpow_nonneg (b d).size_pos.le _) (b d).mass_nonneg)
    _ = δ^(2*(1-α)) * (∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2),
        (b d).size^α*(b d).mass) := (Finset.mul_sum ..).symm
    _ ≤ δ^(2*(1-α))*errorPrice b α := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => mul_nonneg (Real.rpow_nonneg (b d).size_pos.le _) (b d).mass_nonneg))
      (Real.rpow_nonneg hδ _)
lemma total_pairing_discount {Cs α δ C : ℝ} (b : ι → ErrorPiece Cs)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : 1 ≤ C) {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hLC : (L : ℝ)*Cs ≤ C/δ) :
    ‖∑ d, ∫ y, F y*(b d).density y‖ ≤ C/δ^α*errorPrice b α := by
  calc
    _ ≤ ∑ d, ‖∫ y, F y*(b d).density y‖ := norm_sum_le _ _
    _ ≤ ∑ d, C*((b d).size/δ)^α*(b d).mass := Finset.sum_le_sum
      (fun d _ => piece_discount (b d) hα0 hα1 hδ hδ1 hC hF hFb hLC)
    _ = C/δ^α*errorPrice b α := by
      rw [errorPrice, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Real.div_rpow (b d).size_pos.le hδ.le]
      ring
lemma fine_pairing_bound {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) :
    ‖∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), ∫ y, F y*(b d).density y‖ ≤
      (L : ℝ)*Cs*δ^(2*(1-α))*errorPrice b α := by
  classical
  calc
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), ‖∫ y, F y*(b d).density y‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2),
        (L : ℝ)*Cs*((b d).size*(b d).mass) := by
      apply Finset.sum_le_sum
      intro d hd
      have hs : (b d).size < 1 := lt_of_lt_of_le (Finset.mem_filter.mp hd).2 (by nlinarith)
      have hh := lip_cancellation (b d).integrable ((b d).zero_mass hs) hF (b d).center ((b d).support hs)
      convert! hh using 1
      dsimp only [ErrorPiece.mass]
      ring
    _ = (L : ℝ)*Cs*(∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2),
        (b d).size*(b d).mass) := (Finset.mul_sum ..).symm
    _ ≤ (L : ℝ)*Cs*(δ^(2*(1-α))*errorPrice b α) :=
      mul_le_mul_of_nonneg_left (fine_size_sum_le b hα hδ) (mul_nonneg L.coe_nonneg hCs)
    _ = _ := by ring
end LocalCancellation
open MeasureTheory Set Filter
open scoped Topology NNReal Real
noncomputable section
namespace LocalCancellation
public def densityMeasure (b : ℂ → ℂ) : Measure ℂ := volume.withDensity (fun y => ENNReal.ofReal ‖b y‖)
lemma densityMeasure_apply {b : ℂ → ℂ} (hb : Integrable b) {D : Set ℂ}
    (hD : MeasurableSet D) : densityMeasure b D = ENNReal.ofReal (∫ y in D, ‖b y‖) := by
  rw [densityMeasure, withDensity_apply _ hD]
  exact (ofReal_integral_eq_lintegral_ofReal hb.integrableOn.norm
    (Eventually.of_forall (fun _ => norm_nonneg _))).symm
lemma densityMeasure_univ {b : ℂ → ℂ} (hb : Integrable b) :
    densityMeasure b univ = ENNReal.ofReal (∫ y, ‖b y‖) := by
  rw [densityMeasure_apply hb MeasurableSet.univ, Measure.restrict_univ]
lemma densityMeasure_finite {b : ℂ → ℂ} (hb : Integrable b) : IsFiniteMeasure (densityMeasure b) := by
  constructor
  rw [densityMeasure_univ hb]
  exact ENNReal.ofReal_lt_top
lemma pairing_majorant {b F : ℂ → ℂ} (hb : Integrable b) {A : Set ℂ}
    (hA : MeasurableSet A) (c d : ℝ)
    (hF : ∀ y, ‖F y‖ ≤ c + d*A.indicator (fun _ => (1 : ℝ)) y) :
    ‖∫ y, F y*b y‖ ≤ c*(∫ y, ‖b y‖)+d*(∫ y in A, ‖b y‖) := by
  have hi : Integrable (fun y => c*‖b y‖+d*A.indicator (fun y => ‖b y‖) y) :=
    (hb.norm.const_mul c).add ((hb.norm.indicator hA).const_mul d)
  calc
    _ ≤ ∫ y, c*‖b y‖+d*A.indicator (fun y => ‖b y‖) y := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with y
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_right (hF y) (norm_nonneg (b y))
      convert! hh using 1
      by_cases hy : y ∈ A
      · simp only [Set.indicator_of_mem hy, mul_one]
        ring
      · simp only [Set.indicator_of_notMem hy, mul_zero, add_zero]
    _ = _ := by
      rw [integral_add (hb.norm.const_mul c) ((hb.norm.indicator hA).const_mul d),
        integral_const_mul, integral_const_mul, integral_indicator hA]
lemma moment_correction {b F : ℂ → ℂ} (x z : ℂ)
    (hF : Integrable (fun y => F y*b y))
    (hM : Integrable (fun y => star (y-x)*F y*b y))
    (hzero : ∫ y, star (y-x)*F y*b y = 0) :
    (∫ y, F y*b y) = ∫ y, (1-star (y-x)/star (z-x))*F y*b y := by
  have he : (fun y => (1-star (y-x)/star (z-x))*F y*b y) =
      fun y => F y*b y-(star (z-x))⁻¹*(star (y-x)*F y*b y) := by
    funext y
    simp only [div_eq_mul_inv]
    ring
  rw [he, integral_sub hF (hM.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
end LocalCancellation
namespace LocalCancellation
lemma corrected_pairing_cap {b F : ℂ → ℂ} (hb : Integrable b) {D : Set ℂ}
    (hD : MeasurableSet D) (hFb : ∀ y, ‖F y‖ ≤ 1)
    (hFD : ∀ y, F y ≠ 0 → y ∈ D) (x z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3) :
    ‖∫ y, correction x z y*F y*b y‖ ≤
      2*ρ*(∫ y, ‖b y‖)+7*(∫ y in D \ Metric.ball z ρ, ‖b y‖) := by
  apply pairing_majorant hb (hD.diff measurableSet_ball) (2*ρ) 7
  intro y
  by_cases hFy : F y = 0
  · simp only [hFy, mul_zero, norm_zero]
    exact add_nonneg (mul_nonneg (by norm_num) hρ)
      (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => zero_le_one) y))
  · have hyD := hFD y hFy
    by_cases hyB : y ∈ Metric.ball z ρ
    · have hc := correction_cap_bound hz (show ‖y-z‖ ≤ ρ from by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hyB).le)
      rw [Set.indicator_of_notMem (show y ∉ D \ Metric.ball z ρ from fun h => h.2 hyB), mul_zero, add_zero]
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul hc (hFb y) (norm_nonneg _) (mul_nonneg (by norm_num) hρ)
    · rw [Set.indicator_of_mem (show y ∈ D \ Metric.ball z ρ from ⟨hyD,hyB⟩), mul_one]
      have hc := correction_bounded hz (hD3 y hyD)
      rw [norm_mul]
      have hh := mul_le_mul hc (hFb y) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)
      nlinarith
lemma supported_pairing {b F : ℂ → ℂ} (hb : Integrable b) {D : Set ℂ}
    (hD : MeasurableSet D) (hFb : ∀ y, ‖F y‖ ≤ 1)
    (hFD : ∀ y, F y ≠ 0 → y ∈ D) :
    ‖∫ y, F y*b y‖ ≤ ∫ y in D, ‖b y‖ := by
  have hh := pairing_majorant hb hD 0 1 (show ∀ y, ‖F y‖ ≤ 0+1*D.indicator (fun _ => (1 : ℝ)) y from by
    intro y
    by_cases hy : y ∈ D
    · simpa only [Set.indicator_of_mem hy, mul_one, zero_add] using hFb y
    · have hf : F y = 0 := by by_contra h; exact hy (hFD y h)
      simp only [hf, norm_zero, Set.indicator_of_notMem hy, mul_zero, zero_add, le_refl])
  simpa only [zero_mul, one_mul, zero_add] using hh
variable {ι : Type*} [Fintype ι]
public def coarseMeasure {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) : Measure ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), densityMeasure (b d).density
public def coarseMass {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) (D : Set ℂ) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), ∫ y in D, ‖(b d).density y‖
lemma coarseMass_nonneg {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) (D : Set ℂ) :
    0 ≤ coarseMass b δ D := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
lemma coarseMeasure_apply {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) {D : Set ℂ}
    (hD : MeasurableSet D) : coarseMeasure b δ D = ENNReal.ofReal (coarseMass b δ D) := by
  classical
  simp only [coarseMeasure, Measure.finsetSum_apply, densityMeasure_apply (b _).integrable hD,
    coarseMass]
  rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => integral_nonneg (fun _ => norm_nonneg _))]
public instance coarseMeasure_finite {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) :
    IsFiniteMeasure (coarseMeasure b δ) := by
  constructor
  rw [coarseMeasure_apply b δ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top
lemma coarseMass_univ {Cs : ℝ} (b : ι → ErrorPiece Cs) (δ : ℝ) :
    coarseMass b δ univ = ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), (b d).mass := by
  simp only [coarseMass, ErrorPiece.mass, Measure.restrict_univ]
lemma coarseMass_bound {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hα : 0 ≤ α)
    (hδ : 0 < δ) : coarseMass b δ univ ≤ errorPrice b α / δ^(2*α) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hδ _), mul_comm, coarseMass_univ]
  exact coarse_mass_mul_le b hα hδ.le
lemma increment_bound {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D) :
    ‖∑ d, ∫ y, F y*(b d).density y‖ ≤
      coarseMass b δ D+(L : ℝ)*Cs*δ^(2*(1-α))*errorPrice b α := by
  classical
  have he : (∑ d, ∫ y, F y*(b d).density y) =
      (∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), ∫ y, F y*(b d).density y)+
      (∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), ∫ y, F y*(b d).density y) := by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun d => δ^2 ≤ (b d).size) (fun d => ∫ y, F y*(b d).density y)).symm
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun d _ => supported_pairing (b d).integrable hD hFb hFD)
  · exact fine_pairing_bound b hCs hα hδ hδ1 hF
end LocalCancellation
namespace LocalCancellation
lemma integrable_bounded_pairing {b F : ℂ → ℂ} (hb : Integrable b)
    (hF : AEStronglyMeasurable F) {M : ℝ} (hM : ∀ y, ‖F y‖ ≤ M) :
    Integrable (fun y => F y*b y) := by
  apply (hb.norm.const_mul M).mono' (hF.mul hb.aestronglyMeasurable)
  filter_upwards with y
  change ‖F y * b y‖ ≤ M * ‖b y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
lemma position_bound {F : ℂ → ℂ} (hF : ∀ y, ‖F y‖ ≤ 1) (x : ℂ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ R) :
    ∀ y, ‖star (y-x)*F y‖ ≤ R := by
  intro y
  by_cases hy : F y = 0
  · simpa only [hy, mul_zero, norm_zero] using hR0
  · rw [norm_mul, norm_star]
    simpa only [mul_one] using mul_le_mul (hR y hy) (hF y) (norm_nonneg _) hR0
variable {ι : Type*} [Fintype ι]
lemma corrected_increment_bound {Cs α δ ρ : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D) (x z : ℂ)
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3)
    (hzero : ∑ d, ∫ y, star (y-x)*F y*(b d).density y = 0) :
    ‖∑ d, ∫ y, F y*(b d).density y‖ ≤
      2*ρ*coarseMass b δ univ+7*coarseMass b δ (D \ Metric.ball z ρ)+
      ((L : ℝ)+2*(3*(L : ℝ)+1))*Cs*δ^(2*(1-α))*errorPrice b α := by
  classical
  have hnorm : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ (3 : ℝ) := fun y hy => hD3 y (hFD y hy)
  have hH : ‖(star (z-x))⁻¹‖ ≤ (2 : ℝ) := by
    rw [norm_inv, norm_star]
    have hn : 0 < ‖z-x‖ := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hn]
    linarith
  have hcorr : LipschitzWith (L+2*(3*L+1)) (fun y => correction x z y*F y) :=
    corrected_lipschitz (M := 1) (R := 3) (H := 2) hF hFb x z hnorm hH
  have he (d : ι) : (∫ y, correction x z y*F y*(b d).density y) =
      (∫ y, F y*(b d).density y) - (star (z-x))⁻¹*(∫ y, star (y-x)*F y*(b d).density y) := by
    have hf := integrable_bounded_pairing (b d).integrable hF.continuous.aestronglyMeasurable hFb
    have hm : Integrable (fun y => star (y-x)*F y*(b d).density y) :=
      integrable_bounded_pairing (b d).integrable
        ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul hF.continuous).aestronglyMeasurable
        (position_bound hFb x (by norm_num) hnorm)
    have hid : (fun y => correction x z y*F y*(b d).density y) =
        fun y => F y*(b d).density y - (star (z-x))⁻¹*(star (y-x)*F y*(b d).density y) := by
      funext y
      simp only [correction, div_eq_mul_inv]
      ring
    rw [hid, integral_sub hf (hm.const_mul _), integral_const_mul]
  have hall : (∑ d, ∫ y, correction x z y*F y*(b d).density y) =
      ∑ d, ∫ y, F y*(b d).density y := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
  rw [← hall]
  have hsplit : (∑ d, ∫ y, correction x z y*F y*(b d).density y) =
      (∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), ∫ y, correction x z y*F y*(b d).density y)+
      (∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), ∫ y, correction x z y*F y*(b d).density y) := by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun d => δ^2 ≤ (b d).size) (fun d => ∫ y, correction x z y*F y*(b d).density y)).symm
  rw [hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size),
          ‖∫ y, correction x z y*F y*(b d).density y‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size),
          (2*ρ*(∫ y, ‖(b d).density y‖)+7*(∫ y in D \ Metric.ball z ρ, ‖(b d).density y‖)) :=
        Finset.sum_le_sum (fun d _ => corrected_pairing_cap (b d).integrable hD hFb hFD x z hρ hz hD3)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [coarseMass, Measure.restrict_univ]
  · exact fine_pairing_bound b hCs hα hδ hδ1 hcorr
end LocalCancellation
namespace DiskKernels
lemma kernel_nonneg {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x y : ℂ) :
    0 ≤ kernel k x y := tail_nonneg k _
lemma kernel_le_one {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x y : ℂ) :
    kernel k x y ≤ 1 := tail_le_one k _
lemma complex_kernel_lipschitz {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x : ℂ) :
    LipschitzWith M (fun y => (kernel k x y : ℂ)) := by
  simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitz.comp (kernel_lipschitz k x)
lemma complex_kernel_bound {a b : ℝ} {M : ℝ≥0} (k : RadiusDensity a b M) (x y : ℂ) :
    ‖(kernel k x y : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg k x y)] using kernel_le_one k x y
lemma difference_bound {a b c d : ℝ} {M N : ℝ≥0}
    (k : RadiusDensity a b M) (l : RadiusDensity c d N) (x y : ℂ) :
    ‖((kernel l x y : ℂ) - kernel k x y)‖ ≤ 1 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [kernel_nonneg k x y, kernel_nonneg l x y, kernel_le_one k x y, kernel_le_one l x y]
lemma difference_support {r δ ε : ℝ} {M N : ℝ≥0}
    (k : RadiusDensity (r-δ) (r+δ) M) (l : RadiusDensity (r-ε) (r+ε) N)
    (hεδ : ε ≤ δ) (x y : ℂ) (h : (kernel l x y : ℂ) - kernel k x y ≠ 0) :
    |‖y-x‖-r| ≤ δ := by
  by_cases hlo : ‖y-x‖ < r-δ
  · have hk : kernel k x y = 1 := kernel_one k x (by simpa only [Metric.mem_ball, dist_eq_norm] using hlo)
    have hl : kernel l x y = 1 := kernel_one l x (by
      simp only [Metric.mem_ball, dist_eq_norm]
      linarith)
    exact False.elim (h (by simp only [hk, hl, sub_self]))
  · by_cases hup : r+δ ≤ ‖y-x‖
    · have hk : kernel k x y = 0 := kernel_zero k x (by
        simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hup)
      have hl : kernel l x y = 0 := kernel_zero l x (by
        simp only [Metric.mem_ball, dist_eq_norm, not_lt]
        linarith)
      exact False.elim (h (by simp only [hk, hl, sub_self]))
    · rw [abs_le]
      constructor <;> linarith
end DiskKernels
namespace DiskKernels
lemma tendsto_kernel {r : ℝ} {δ : ℕ → ℝ} {M : ℕ → ℝ≥0}
    (k : ∀ n, RadiusDensity (r-δ n) (r+δ n) (M n))
    (hδ : Tendsto δ atTop (𝓝 0)) (x y : ℂ) (hy : ‖y-x‖ ≠ r) :
    Tendsto (fun n => kernel (k n) x y) atTop
      (𝓝 ((Metric.ball x r).indicator (fun _ => (1 : ℝ)) y)) := by
  by_cases h : ‖y-x‖ < r
  · have he : ∀ᶠ n in atTop, kernel (k n) x y = 1 := by
      filter_upwards [hδ.eventually_lt_const (sub_pos.mpr h)] with n hn
      exact kernel_one (k n) x (by
        simp only [Metric.mem_ball, dist_eq_norm]
        linarith)
    have hmem : y ∈ Metric.ball x r := by simpa only [Metric.mem_ball, dist_eq_norm] using h
    rw [indicator_of_mem hmem]
    exact tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm)
  · have hh : r < ‖y-x‖ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hy)
    have he : ∀ᶠ n in atTop, kernel (k n) x y = 0 := by
      filter_upwards [hδ.eventually_lt_const (sub_pos.mpr hh)] with n hn
      exact kernel_zero (k n) x (by
        simp only [Metric.mem_ball, dist_eq_norm, not_lt]
        linarith)
    have hmem : y ∉ Metric.ball x r := by simpa only [Metric.mem_ball, dist_eq_norm] using h
    rw [indicator_of_notMem hmem]
    exact tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm)
lemma tendsto_kernel_pairing {r : ℝ} {δ : ℕ → ℝ} {M : ℕ → ℝ≥0}
    (k : ∀ n, RadiusDensity (r-δ n) (r+δ n) (M n))
    (hδ : Tendsto δ atTop (𝓝 0)) (x : ℂ) {b : ℂ → ℂ} (hb : Integrable b) :
    Tendsto (fun n => ∫ y, (kernel (k n) x y : ℂ)*b y) atTop
      (𝓝 (∫ y in Metric.ball x r, b y)) := by
  rw [← integral_indicator measurableSet_ball]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖b y‖)
  · intro n
    exact (complex_kernel_lipschitz (k n) x).continuous.aestronglyMeasurable.mul hb.aestronglyMeasurable
  · exact hb.norm
  · intro n
    filter_upwards with y
    change ‖(kernel (k n) x y : ℂ)*b y‖ ≤ ‖b y‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (complex_kernel_bound (k n) x y)
  · have hcircle : ∀ᵐ y : ℂ, ‖y-x‖ ≠ r := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume x r))
    filter_upwards [hcircle] with y hy
    have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_kernel k hδ x y hy)
    have hm := h.mul_const (b y)
    convert! hm using 1
    by_cases hmem : y ∈ Metric.ball x r
    · simp only [indicator_of_mem hmem, Complex.ofReal_one, one_mul]
    · simp only [indicator_of_notMem hmem, Complex.ofReal_zero, zero_mul]
end DiskKernels
namespace LocalCancellation
open DiskGeometry
variable {ι : Type*} [Fintype ι]
theorem size_step {Cs α δ ρ U : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hα : α ≤ 1) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδρ : δ ≤ ρ^2/1600) (hU : 0 < U) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤
        (ENNReal.ofReal U)⁻¹ ^ 2 *
          (ENNReal.ofReal (156*δ/ρ)*ENNReal.ofReal (coarseMass b δ univ)*ENNReal.ofReal (coarseMass b δ univ)) +
        (ENNReal.ofReal U)⁻¹ *
          ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal (2*(200*δ/ρ^2)))*ENNReal.ofReal (coarseMass b δ univ)) ∧
      ∀ x ∉ E, ∀ r ∈ Icc (1 : ℝ) 2, ∀ (L : ℝ≥0) (F : ℂ → ℂ),
        LipschitzWith L F → (∀ y, ‖F y‖ ≤ 1) →
        (∀ y, F y ≠ 0 → y ∈ thinShell x r δ) →
        (U ≤ coarseMass b δ (thinShell x r δ) →
          (∑ d, ∫ y, star (y-x)*F y*(b d).density y) = 0) →
        ‖∑ d, ∫ y, F y*(b d).density y‖ ≤
          2*ρ*coarseMass b δ univ+14*U+
            ((L : ℝ)+2*(3*(L : ℝ)+1))*Cs*δ^(2*(1-α))*errorPrice b α := by
  obtain ⟨E, hE, hEv, hcap⟩ := shell_concentration (coarseMeasure b δ) (0 : Measure ℂ)
    hρ hρ1 hδ hδρ (le_refl 0) hU
  refine ⟨E, hE, ?_, ?_⟩
  · simpa only [coarseMeasure_apply b δ MeasurableSet.univ, zero_div, add_zero, mul_one] using hEv
  · intro x hx r hr L F hF hFb hFD hzero
    have hδ1 : δ ≤ 1 := by nlinarith [sq_nonneg (ρ-1)]
    have hδq : δ ≤ 1/4 := by nlinarith [sq_nonneg (ρ-1)]
    have hM0 : 0 ≤ coarseMass b δ univ := by
      rw [coarseMass_univ]
      exact Finset.sum_nonneg (fun d _ => (b d).mass_nonneg)
    have hf0 : 0 ≤ Cs*δ^(2*(1-α))*errorPrice b α :=
      mul_nonneg (mul_nonneg hCs (Real.rpow_nonneg hδ.le _)) (errorPrice_nonneg b α)
    by_cases hactive : U ≤ coarseMass b δ (thinShell x r δ)
    · have hact : ENNReal.ofReal U ≤ coarseMeasure b δ (thinShell x r δ) := by
        rw [coarseMeasure_apply b δ (measurableSet_thinShell x r δ)]
        exact ENNReal.ofReal_le_ofReal hactive
      obtain ⟨z, hz, hzc⟩ := hcap x hx r hr hact (by simp)
      have hzc' : coarseMass b δ (thinShell x r δ \ Metric.ball z ρ) ≤ 2*U := by
        rw [zero_add, coarseMeasure_apply b δ ((measurableSet_thinShell x r δ).diff measurableSet_ball)] at hzc
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hzc
      have hzbound : 1/2 ≤ ‖z-x‖ := by
        simpa only [norm_sub_rev] using (shell_center_bounds hr hδq hz).1
      have hD3 : ∀ y ∈ thinShell x r δ, ‖y-x‖ ≤ 3 := by
        intro y hy
        simpa only [norm_sub_rev] using (shell_center_bounds hr hδq hy).2
      have hc := corrected_increment_bound b hCs hα hδ.le hδ1 hρ.le hF
        (measurableSet_thinShell x r δ) hFb hFD x z hzbound hD3 (hzero hactive)
      nlinarith
    · have hi := increment_bound b hCs hα hδ.le hδ1 hF
        (measurableSet_thinShell x r δ) hFb hFD
      have hx0 : 0 ≤ 2*ρ*coarseMass b δ univ := by positivity
      have hL : (L : ℝ) ≤ (L : ℝ)+2*(3*(L : ℝ)+1) := by linarith [L.coe_nonneg]
      have hh := mul_le_mul_of_nonneg_right hL hf0
      nlinarith
end LocalCancellation
namespace DiskGeometry
lemma thinShell_eq_diff {x : ℂ} {r δ : ℝ} :
    thinShell x r δ = Metric.closedBall x (r+δ) \ Metric.ball x (r-δ) := by
  ext y
  simp only [thinShell, mem_ofPred_eq, abs_le, Set.mem_sdiff, Metric.mem_closedBall,
    Metric.mem_ball, dist_eq_norm, not_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
lemma volume_thinShell (x : ℂ) {r δ : ℝ} (hδ : 0 ≤ δ) (hr : δ ≤ r) :
    volume (thinShell x r δ) = ENNReal.ofReal (4*Real.pi*r*δ) := by
  have hi : 0 ≤ r-δ := sub_nonneg.mpr hr
  have ho : 0 ≤ r+δ := by linarith
  rw [thinShell_eq_diff, measure_sdiff (fun y hy => Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith) hy)) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow ho, ← ENNReal.ofReal_pow hi]
  rw [← (ENNReal.ofReal_coe_nnreal : ENNReal.ofReal (NNReal.pi : ℝ) = (NNReal.pi : ℝ≥0∞))]
  change ENNReal.ofReal ((r+δ)^2) * ENNReal.ofReal Real.pi -
    ENNReal.ofReal ((r-δ)^2) * ENNReal.ofReal Real.pi = ENNReal.ofReal (4*Real.pi*r*δ)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) Real.pi_pos.le)]
  congr 1
  ring
lemma measurableSet_shellPairs (r δ : ℝ) :
    MeasurableSet {p : ℂ × ℂ | p.2 ∈ thinShell p.1 r δ} := by
  exact measurableSet_le (by fun_prop : Measurable (fun p : ℂ × ℂ => |‖p.2-p.1‖-r|)) measurable_const
public def shellMass (ν : Measure ℂ) (r δ : ℝ) (x : ℂ) : ℝ≥0∞ := ν (thinShell x r δ)
lemma measurable_shellMass (ν : Measure ℂ) [IsFiniteMeasure ν] (r δ : ℝ) :
    Measurable (shellMass ν r δ) :=
  measurable_measure_prodMk_left (measurableSet_shellPairs r δ)
lemma shell_symm (x y : ℂ) (r δ : ℝ) : y ∈ thinShell x r δ ↔ x ∈ thinShell y r δ := by
  simp only [thinShell, mem_ofPred_eq, norm_sub_rev x y]
lemma lintegral_shellMass (ν : Measure ℂ) [IsFiniteMeasure ν] {r δ : ℝ}
    (hδ : 0 ≤ δ) (hr : δ ≤ r) :
    (∫⁻ x, shellMass ν r δ x) = ENNReal.ofReal (4*Real.pi*r*δ)*ν univ := by
  let A : Set (ℂ × ℂ) := {p | p.2 ∈ thinShell p.1 r δ}
  have hA : MeasurableSet A := measurableSet_shellPairs r δ
  have he (x : ℂ) : shellMass ν r δ x = ∫⁻ y, A.indicator 1 (x,y) ∂ν := by
    rw [show (fun y : ℂ => A.indicator 1 (x,y)) = (thinShell x r δ).indicator 1 by
      ext y; exact (indicator_comp_right (fun y : ℂ => (x,y))).symm]
    exact (lintegral_indicator_one (measurableSet_thinShell x r δ)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x y : ℂ => A.indicator 1 (x,y))
    (measurable_const.indicator hA).aemeasurable]
  have hei (y : ℂ) : (fun x : ℂ => A.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x,y)) =
      (thinShell y r δ).indicator 1 := by
    ext x
    by_cases h : y ∈ thinShell x r δ
    · rw [indicator_of_mem (show (x,y) ∈ A from h), indicator_of_mem ((shell_symm x y r δ).mp h)]
      rfl
    · rw [indicator_of_notMem (show (x,y) ∉ A from h), indicator_of_notMem (fun hx => h ((shell_symm x y r δ).mpr hx))]
  simp_rw [hei, lintegral_indicator_one (measurableSet_thinShell _ r δ), volume_thinShell _ hδ hr]
  exact lintegral_const _
lemma shellMass_exception (ν : Measure ℂ) [IsFiniteMeasure ν] {r δ U : ℝ}
    (hδ : 0 ≤ δ) (hr : δ ≤ r) (hU : 0 < U) :
    MeasurableSet {x | ENNReal.ofReal U ≤ shellMass ν r δ x} ∧
    volume {x | ENNReal.ofReal U ≤ shellMass ν r δ x} ≤
      ENNReal.ofReal (4*Real.pi*r*δ)*ν univ / ENNReal.ofReal U := by
  refine ⟨measurableSet_le measurable_const (measurable_shellMass ν r δ), ?_⟩
  have h := meas_ge_le_lintegral_div (μ := (volume : Measure ℂ))
    (measurable_shellMass ν r δ).aemeasurable (ENNReal.ofReal_pos.mpr hU).ne' ENNReal.ofReal_ne_top
  rwa [lintegral_shellMass ν hδ hr] at h
lemma thinShell_subset_endpoint {x : ℂ} {r a δ : ℝ} (hra : |r-a| ≤ δ) :
    thinShell x r δ ⊆ thinShell x a (2*δ) := by
  intro y hy
  change |‖y-x‖-r| ≤ δ at hy
  change |‖y-x‖-a| ≤ 2*δ
  calc
    _ = |(‖y-x‖-r)+(r-a)| := by congr 1; ring
    _ ≤ |‖y-x‖-r|+|r-a| := abs_add_le _ _
    _ ≤ 2*δ := by linarith
end DiskGeometry
end
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m29 : Prop := OAI.CircleDomainRigidity.PlanarSobolevCoarea
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m29
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → OAI.CD_SM.m27 → OAI.CD_SM.m28 → OAI.CD_SM.m29 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
