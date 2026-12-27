import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Elliptic.GrowthFraction ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_fraction_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        delta * μ.real (Metric.ball (0 : E) 1) ≤ μ.real {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  obtain ⟨M, C, hM, hC, hest⟩ := uniform_sublevel_growth_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  let q : ℝ := (1 / (4 * R) : ℝ) ^ Module.finrank ℝ E
  have hq : 0 < q := by dsimp [q]; positivity
  let delta : ℝ := min (1 / 2) (q / C)
  have hd : 0 < delta := lt_min (by norm_num) (div_pos hq hC)
  refine ⟨M, delta, hM, hd, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  have h := hest A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let S : Set E := {x | ‖x‖ < 1 ∧ u x ≤ M}
  have hSsub : S ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  have hSfinite : μ S ≠ ⊤ := ne_of_lt ((measure_mono hSsub).trans_lt measure_ball_lt_top)
  have hfinite : ENNReal.ofReal C * μ S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfinite
  have hr : μ.real (Metric.ball (0 : E) (1 / (4 * R))) ≤ C * μ.real S := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono hfinite h
  have hscale : μ.real (Metric.ball (0 : E) (1 / (4 * R))) = q * μ.real (Metric.ball (0 : E) 1) := by
    have he := congrArg ENNReal.toReal (addHaar_ball_of_pos μ (0 : E)
      (by positivity : (0 : ℝ) < 1 / (4 * R)))
    simpa only [measureReal_def, q, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] using he
  rw [hscale] at hr
  calc
    delta * μ.real (Metric.ball (0 : E) 1) ≤ (q / C) * μ.real (Metric.ball (0 : E) 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (measureReal_nonneg)
    _ ≤ μ.real S := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hC).mpr (by nlinarith only [hr])
theorem uniform_sublevel_growth_fraction (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) 2, 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) 2, ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) 2, ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) 2), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) 1, u x₀ ≤ 1 →
        delta * μ.real (Metric.ball (0 : E) 1) ≤ μ.real {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  simpa using uniform_sublevel_growth_fraction_large μ hlam hL (R := 1) le_rfl
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.RescaleMeasure ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_inverse (z x : E) {r : ℝ} (hr : r ≠ 0) :
    rescalePoint z r (r⁻¹ • (x - z)) = x := by
  simp [rescalePoint, smul_smul, hr]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_surjective (z : E) {r : ℝ} (hr : r ≠ 0) :
    Function.Surjective (rescalePoint z r) :=
  fun x ↦ ⟨r⁻¹ • (x - z), rescalePoint_inverse z x hr⟩
omit [FiniteDimensional ℝ E] in
theorem dist_rescalePoint (z x : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (rescalePoint z r x) z = r * ‖x‖ := by
  simp [dist_eq_norm, rescalePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_image_ball (z : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    rescalePoint z r '' Metric.ball (0 : E) R = Metric.ball z (r * R) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le]
    exact mul_lt_mul_of_pos_left (by simpa using hx) hr
  · intro hy
    obtain ⟨x, rfl⟩ := rescalePoint_surjective z hr.ne' y
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_ball, dist_rescalePoint z x hr.le] at hy
    have hx : ‖x‖ < R := by nlinarith
    simpa using hx
variable [MeasurableSpace E] [BorelSpace E]
theorem measure_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ (rescalePoint z r '' S) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ S := by
  have heq : rescalePoint z r '' S = (fun y : E ↦ -z + y) ⁻¹' (r • S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change -z + (z + r • x) ∈ r • S
      simpa using smul_mem_smul_set hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨x, hx, ?_⟩
      change z + r • x = y
      change r • x = -z + y at hxy
      rw [hxy]
      abel
  rw [heq, measure_preimage_add, addHaar_smul_of_nonneg μ hr]
theorem measureReal_rescalePoint_image (μ : Measure E) [IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    μ.real (rescalePoint z r '' S) = r ^ Module.finrank ℝ E * μ.real S := by
  simp only [measureReal_def, measure_rescalePoint_image μ z hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GrowthBalls ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_balls_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall z (R * r), u x₀ ≤ t →
        delta * μ.real (Metric.ball z r) ≤
          μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_fraction_large μ hlam hL hR
  have hRpos : 0 < R := by linarith
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu x₀ hx₀ hux₀
  let v : E → ℝ := fun y ↦ t⁻¹ • u (rescalePoint z r y)
  let B : E → E →L[ℝ] E := fun y ↦ A (rescalePoint z r y)
  have hcomp : ContDiff ℝ 2 (fun y ↦ u (rescalePoint z r y)) :=
    hu.comp ((rescalePoint_contDiff z r).of_le (by simp))
  have hv : ContDiff ℝ 2 v := hcomp.const_smul t⁻¹
  have hmap (y : E) (hy : y ∈ Metric.closedBall (0 : E) (2 * R)) :
      rescalePoint z r y ∈ Metric.closedBall z (2 * R * r) := by
    rw [Metric.mem_closedBall, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ ≤ 2 * R := by simpa using hy
    nlinarith
  have hmap' (y : E) (hy : y ∈ interior (Metric.closedBall (0 : E) (2 * R))) :
      rescalePoint z r y ∈ Metric.ball z (2 * R * r) := by
    rw [interior_closedBall _ (by positivity : 2 * R ≠ 0)] at hy
    rw [Metric.mem_ball, dist_rescalePoint z y hr.le]
    have hn : ‖y‖ < 2 * R := by simpa using hy
    nlinarith
  obtain ⟨y₀, hy₀⟩ := rescalePoint_surjective z hr.ne' x₀
  have hy₀ball : y₀ ∈ Metric.closedBall (0 : E) R := by
    have hdist := dist_rescalePoint z y₀ hr.le
    rw [hy₀] at hdist
    have hnorm : ‖y₀‖ ≤ R := by
      have hh : dist x₀ z ≤ R * r := hx₀
      nlinarith
    simpa using hnorm
  have hv₀ : v y₀ ≤ 1 := by
    dsimp [v]
    rw [hy₀]
    calc
      t⁻¹ * u x₀ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hux₀ (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  have hest := hg B v hv
    (fun y hy ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg _ (hmap y hy)))
    (fun y hy w ↦ hlo _ (hmap y hy) w)
    (fun y hy w ↦ hhi _ (hmap y hy) w)
    (fun y hy ↦ by
      change ellipticTrace B (fun y ↦ t⁻¹ • u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_smul B hcomp]
      change t⁻¹ * ellipticTrace (fun y ↦ A (rescalePoint z r y))
        (fun y ↦ u (rescalePoint z r y)) y ≤ 0
      rw [ellipticTrace_rescalePoint A hu]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hLu _ (hmap' y hy))))
    y₀ hy₀ball hv₀
  let S : Set E := {y | ‖y‖ < 1 ∧ v y ≤ M}
  have himage : rescalePoint z r '' S = {x : E | dist x z < r ∧ u x ≤ t * M} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_rescalePoint z y hr.le]
        nlinarith [hy.1]
      · have hh : u (rescalePoint z r y) / t ≤ M := by
          simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hy.2
        have hh' := (div_le_iff₀ ht).mp hh
        simpa only [mul_comm] using hh'
    · intro hx
      obtain ⟨y, rfl⟩ := rescalePoint_surjective z hr.ne' x
      change dist (rescalePoint z r y) z < r ∧ u (rescalePoint z r y) ≤ t * M at hx
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · rw [dist_rescalePoint z y hr.le] at hx
        nlinarith [hx.1]
      · have hh : u (rescalePoint z r y) / t ≤ M :=
          (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hx.2)
        simpa only [v, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  calc
    delta * μ.real (Metric.ball z r) =
        r ^ Module.finrank ℝ E * (delta * μ.real (Metric.ball (0 : E) 1)) := by
      have hh := measureReal_rescalePoint_image μ z hr.le (Metric.ball (0 : E) 1)
      rw [rescalePoint_image_ball z hr, mul_one] at hh
      rw [hh]
      ring
    _ ≤ r ^ Module.finrank ℝ E * μ.real S :=
      mul_le_mul_of_nonneg_left hest (pow_nonneg hr.le _)
    _ = μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
      rw [← measureReal_rescalePoint_image μ z hr.le S, himage]
theorem uniform_sublevel_growth_balls (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * r), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall z r, u x₀ ≤ t →
        delta * μ.real (Metric.ball z r) ≤
          μ.real {x : E | dist x z < r ∧ u x ≤ t * M} := by
  simpa using uniform_sublevel_growth_balls_large μ hlam hL (R := 1) le_rfl
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LaminarCover ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X I : Type*}
public def maximalMembers (Q : I → Set X) (S : Set I) : Set I :=
  {i | i ∈ S ∧ ∀ j ∈ S, Q i ⊆ Q j → j = i}
theorem exists_maximal_member (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {i : I} (hi : i ∈ S) :
    ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j := by
  suffices h : ∀ n i, rank i = n → i ∈ S → ∃ j ∈ maximalMembers Q S, Q i ⊆ Q j by
    exact h (rank i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hir hi
    by_cases hm : ∀ j ∈ S, Q i ⊆ Q j → j = i
    · exact ⟨i, ⟨hi, hm⟩, Subset.rfl⟩
    · push Not at hm
      obtain ⟨j, hj, hij, hji⟩ := hm
      have hlt : rank j < n := hir ▸ hrank i j hij hji
      obtain ⟨k, hk, hjk⟩ := ih (rank j) hlt j rfl hj
      exact ⟨k, hk, hij.trans hjk⟩
theorem maximalMembers_pairwiseDisjoint (Q : I → Set X) (S : Set I)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) :
    (maximalMembers Q S).PairwiseDisjoint Q := by
  intro i hi j hj hne
  rcases hlaminar i j with hdisj | hij | hji
  · exact hdisj
  · exact (hne (hi.2 j hj.1 hij).symm).elim
  · exact (hne (hj.2 i hi.1 hji)).elim
theorem maximalMembers_cover (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    {A : Set X} (hcover : A ⊆ ⋃ i ∈ S, Q i) :
    A ⊆ ⋃ i : maximalMembers Q S, Q i := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨j, hj, hij⟩ := exists_maximal_member Q rank S hrank hi
  exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
theorem measure_le_mul_of_ranked_laminar_cover [MeasurableSpace X] [Countable I]
    (μ : Measure X) (Q : I → Set X) (rank : I → ℕ) (S : Set I)
    (hrank : ∀ i j, Q i ⊆ Q j → j ≠ i → rank j < rank i)
    (hlaminar : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i)
    (hmeas : ∀ i, MeasurableSet (Q i)) {A B : Set X} {theta : ℝ≥0∞}
    (hcover : A ⊆ ⋃ i ∈ S, Q i)
    (hsub : ∀ i ∈ S, Q i ⊆ B)
    (hdensity : ∀ i ∈ S, μ (A ∩ Q i) ≤ theta * μ (Q i)) :
    μ A ≤ theta * μ B := by
  let M := maximalMembers Q S
  have hc : A ⊆ ⋃ i : M, A ∩ Q i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (maximalMembers_cover Q rank S hrank hcover hx)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hp : Pairwise (fun i j : M ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    exact maximalMembers_pairwiseDisjoint Q S hlaminar i.property j.property
      (fun h ↦ hij (Subtype.ext h))
  have hU : (⋃ i : M, Q i) ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hsub i i.property.1 hi
  calc
    μ A ≤ μ (⋃ i : M, A ∩ Q i) := measure_mono hc
    _ ≤ ∑' i : M, μ (A ∩ Q i) := measure_iUnion_le _
    _ ≤ ∑' i : M, theta * μ (Q i) := ENNReal.tsum_le_tsum fun i ↦ hdensity i i.property.1
    _ = theta * (∑' i : M, μ (Q i)) := ENNReal.tsum_mul_left
    _ = theta * μ (⋃ i : M, Q i) := by rw [measure_iUnion hp (fun i ↦ hmeas i)]
    _ ≤ theta * μ B := mul_le_mul_of_nonneg_left (measure_mono hU) zero_le
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicBoxes ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
public def dyadicBox (B : Box ι) : List (Set ι) → Box ι
  | [] => B
  | s :: w => dyadicBox (B.splitCenterBox s) w
theorem dyadicBox_le (B : Box ι) (w : List (Set ι)) : dyadicBox B w ≤ B := by
  induction w generalizing B with
  | nil => exact le_rfl
  | cons s w ih => exact (ih _).trans (B.splitCenterBox_le s)
theorem dyadicBox_width (B : Box ι) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      (B.upper i - B.lower i) / 2 ^ w.length := by
  induction w generalizing B with
  | nil => simp [dyadicBox]
  | cons s w ih =>
    simp only [dyadicBox, ih, Box.upper_sub_lower_splitCenterBox, List.length_cons,
      pow_succ, div_div]
    rw [mul_comm (2 : ℝ)]
theorem not_le_splitCenterBox [Nonempty ι] (B : Box ι) (s : Set ι) :
    ¬B ≤ B.splitCenterBox s := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hl := (Box.le_iff_bounds.mp h).1 i
  have hu := (Box.le_iff_bounds.mp h).2 i
  have hw := B.upper_sub_lower_splitCenterBox s i
  have hp := B.lower_lt_upper i
  linarith
theorem dyadicBox_disjoint_of_first_ne (B : Box ι) {s t : Set ι}
    (hst : s ≠ t) (v w : List (Set ι)) :
    Disjoint (dyadicBox B (s :: v) : Set (ι → ℝ)) (dyadicBox B (t :: w)) :=
  (B.disjoint_splitCenterBox hst).mono (dyadicBox_le _ v) (dyadicBox_le _ w)
theorem dyadicBox_laminar (B : Box ι) (v w : List (Set ι)) :
    Disjoint (dyadicBox B v : Set (ι → ℝ)) (dyadicBox B w) ∨
      dyadicBox B v ≤ dyadicBox B w ∨ dyadicBox B w ≤ dyadicBox B v := by
  induction v generalizing B w with
  | nil => exact Or.inr (Or.inr (dyadicBox_le B w))
  | cons s v ih =>
    cases w with
    | nil => exact Or.inr (Or.inl (dyadicBox_le B (s :: v)))
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact ih (B.splitCenterBox s) w
      · exact Or.inl (dyadicBox_disjoint_of_first_ne B hst v w)
theorem dyadicBox_subset_length_lt [Nonempty ι] (B : Box ι)
    (v w : List (Set ι)) (hsub : dyadicBox B v ≤ dyadicBox B w) (hne : w ≠ v) :
    w.length < v.length := by
  induction v generalizing B w with
  | nil =>
    cases w with
    | nil => exact (hne rfl).elim
    | cons t w =>
      exact (not_le_splitCenterBox B t (hsub.trans (dyadicBox_le _ w))).elim
  | cons s v ih =>
    cases w with
    | nil => simp
    | cons t w =>
      by_cases hst : s = t
      · subst t
        exact Nat.succ_lt_succ (ih (B.splitCenterBox s) w hsub
          (fun h ↦ hne (congrArg (List.cons s) h)))
      · have hd := dyadicBox_disjoint_of_first_ne B hst v w
        obtain ⟨x, hx⟩ := (dyadicBox B (s :: v)).nonempty_coe
        exact (Set.disjoint_left.mp hd hx (hsub hx)).elim
theorem exists_dyadic_good_parent (P : Box ι → Prop) (B : Box ι)
    (w : List (Set ι)) (hroot : P B) (hleaf : ¬P (dyadicBox B w)) :
    ∃ (v : List (Set ι)) (s : Set ι), P (dyadicBox B v) ∧
      ¬P ((dyadicBox B v).splitCenterBox s) ∧
      dyadicBox B w ≤ (dyadicBox B v).splitCenterBox s := by
  induction w generalizing B with
  | nil => exact (hleaf hroot).elim
  | cons s w ih =>
    by_cases hs : P (B.splitCenterBox s)
    · obtain ⟨v, t, hv, ht, hsub⟩ := ih (B.splitCenterBox s) hs hleaf
      exact ⟨s :: v, t, hv, ht, hsub⟩
    · exact ⟨[], s, hroot, hs, dyadicBox_le _ w⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods ===
section
open Set BoxIntegral Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
theorem exists_dyadicBox_mem_length (B : Box ι) {x : ι → ℝ} (hx : x ∈ B) (n : ℕ) :
    ∃ w : List (Set ι), w.length = n ∧ x ∈ dyadicBox B w := by
  induction n generalizing B with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := Box.exists_mem_splitCenterBox.mpr hx
    obtain ⟨w, hw, hxw⟩ := ih (B.splitCenterBox s) hs
    exact ⟨s :: w, by simp [hw], hxw⟩
theorem dyadicBox_distortion [Fintype ι] (B : Box ι) (w : List (Set ι)) :
    (dyadicBox B w).distortion = B.distortion :=
  Box.distortion_eq_of_sub_eq_div (dyadicBox_width B w)
theorem dyadicBox_dist_le [Fintype ι] (B : Box ι) (w : List (Set ι)) (i : ι)
    {x y : ι → ℝ} (hx : x ∈ dyadicBox B w) (hy : y ∈ dyadicBox B w) :
    dist x y ≤ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ w.length) := by
  calc
    dist x y ≤ dist (dyadicBox B w).lower (dyadicBox B w).upper :=
      Real.dist_le_of_mem_pi_Icc (Box.coe_subset_Icc hx) (Box.coe_subset_Icc hy)
    _ ≤ (dyadicBox B w).distortion *
        ((dyadicBox B w).upper i - (dyadicBox B w).lower i) :=
      (dyadicBox B w).dist_le_distortion_mul i
    _ = _ := by rw [dyadicBox_distortion, dyadicBox_width]
theorem exists_dyadicBox_subset_open [Fintype ι] [Nonempty ι]
    (B : Box ι) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : x ∈ B) (hxU : x ∈ U) :
    ∃ w : List (Set ι), x ∈ dyadicBox B w ∧ (dyadicBox B w : Set (ι → ℝ)) ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht : Tendsto (fun n : ℕ ↦ (B.distortion : ℝ) * ((B.upper i - B.lower i) / 2 ^ n))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  obtain ⟨w, hw, hxw⟩ := exists_dyadicBox_mem_length B hx n
  refine ⟨w, hxw, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hd := dyadicBox_dist_le B w i hy hxw
  rw [hw] at hd
  exact hd.trans_lt hn
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicCover ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
theorem ennreal_mul_lt_self_of_lt_one {a b : ℝ≥0∞}
    (ha : a < 1) (hb : b ≠ 0) (hbt : b ≠ ⊤) : a * b < b := by
  have hat : a ≠ ⊤ := ne_of_lt (ha.trans (by simp))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hat hbt) hbt).mp
  rw [ENNReal.toReal_mul]
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb hbt
  have ha' : a.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hat (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha
  nlinarith
theorem dyadic_open_cover_measure [Fintype ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hpos : ∀ w : List (Set ι), μ (dyadicBox B w : Set (ι → ℝ)) ≠ 0)
    (hroot : μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ B)
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * μ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        μ (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    μ (A ∩ (B : Set (ι → ℝ))) ≤ theta * μ D := by
  let P : Box ι → Prop := fun Q ↦ μ (A ∩ (Q : Set (ι → ℝ))) ≤ theta * μ Q
  let S : Set (List (Set ι)) :=
    {w | P (dyadicBox B w) ∧ ∃ s : Set ι, ¬P ((dyadicBox B w).splitCenterBox s)}
  have hcover : A ∩ (B : Set (ι → ℝ)) ⊆ ⋃ w ∈ S, (dyadicBox B w : Set (ι → ℝ)) := by
    intro x hx
    obtain ⟨w, hxw, hwA⟩ := exists_dyadicBox_subset_open B hA hx.2 hx.1
    have hbad : ¬P (dyadicBox B w) := by
      dsimp [P]
      rw [inter_eq_right.mpr hwA]
      exact not_le_of_gt (ennreal_mul_lt_self_of_lt_one htheta (hpos w)
        ((dyadicBox B w).measure_coe_lt_top μ).ne)
    obtain ⟨v, s, hv, hs, hsub⟩ := exists_dyadic_good_parent P B w hroot hbad
    exact mem_iUnion₂.mpr ⟨v, ⟨hv, s, hs⟩,
      (dyadicBox B v).splitCenterBox_le s (hsub hxw)⟩
  apply measure_le_mul_of_ranked_laminar_cover μ
    (fun w : List (Set ι) ↦ (dyadicBox B w : Set (ι → ℝ))) List.length S
    (fun v w hsub hne ↦ dyadicBox_subset_length_lt B v w hsub hne)
    (dyadicBox_laminar B) (fun w ↦ (dyadicBox B w).measurableSet_coe) hcover
  · intro w hw
    obtain ⟨s, hs⟩ := hw.2
    exact hparent w s (lt_of_not_ge hs)
  · intro w hw
    have heq : (A ∩ (B : Set (ι → ℝ))) ∩ (dyadicBox B w : Set (ι → ℝ)) =
        A ∩ (dyadicBox B w : Set (ι → ℝ)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩,
        fun hx ↦ ⟨⟨hx.1, dyadicBox_le B w hx.2⟩, hx.2⟩⟩
    rw [heq]
    exact hw.1
theorem box_volume_ne_zero [Fintype ι] (B : Box ι) :
    volume (B : Set (ι → ℝ)) ≠ 0 := by
  have hp : 0 < (volume (B : Set (ι → ℝ))).toReal := by
    rw [Box.volume_apply']
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)
  intro hz
  simp [hz] at hp
theorem dyadic_open_cover_volume [Fintype ι] [Nonempty ι] (B : Box ι)
    {A D : Set (ι → ℝ)} (hA : IsOpen A) {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume (B : Set (ι → ℝ)))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ)) <
        volume (A ∩ ((dyadicBox B w).splitCenterBox s : Set (ι → ℝ))) →
      (dyadicBox B w : Set (ι → ℝ)) ⊆ D) :
    volume (A ∩ (B : Set (ι → ℝ))) ≤ theta * volume D :=
  dyadic_open_cover_measure volume B hA htheta
    (fun w ↦ box_volume_ne_zero (dyadicBox B w)) hroot hparent
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeGeometry ===
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def euclideanBox (B : Box ι) : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (B : Set (ι → ℝ))
public def cubeCenter (B : Box ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)
theorem norm_euclidean_le_card_mul (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ (Fintype.card ι : ℝ) * r := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hs : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = _ := by simp
  have hdd : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hdd (sq_nonneg r)
  have hp : 0 ≤ (Fintype.card ι : ℝ) * r := by positivity
  nlinarith [norm_nonneg x]
omit [Nonempty ι] in
theorem ball_subset_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    Metric.ball (cubeCenter B) r ⊆ euclideanBox B := by
  intro x hx
  have hn : ‖x - cubeCenter B‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  change ∀ i, B.lower i < x i ∧ x i ≤ B.upper i
  intro i
  have ha := PiLp.norm_apply_le (x - cubeCenter B) i
  change |x i - (B.lower i + B.upper i) / 2| ≤ ‖x - cubeCenter B‖ at ha
  have hab := abs_lt.mp (ha.trans_lt hn)
  constructor <;> linarith [hwidth i, hab.1, hab.2]
theorem euclideanBox_subset_closedBall (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter B) ((Fintype.card ι : ℝ) * r) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply norm_euclidean_le_card_mul _ hr
  intro i
  change |x i - (B.lower i + B.upper i) / 2| ≤ r
  have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
  rw [abs_le]
  constructor <;> linarith [hwidth i, hxi.1, hxi.2]
omit [Nonempty ι] in
theorem volume_euclideanBox (B : Box ι) :
    volume (euclideanBox B) = volume (B : Set (ι → ℝ)) :=
  (PiLp.volume_preserving_ofLp ι).measure_preimage B.measurableSet_coe.nullMeasurableSet
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeParents ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Fintype ι] [Nonempty ι] in
theorem euclideanBox_mono {B C : Box ι} (h : B ≤ C) : euclideanBox B ⊆ euclideanBox C :=
  fun _ hx ↦ h hx
omit [Fintype ι] [Nonempty ι] in
theorem cubeCenter_mem_euclideanBox (B : Box ι) : cubeCenter B ∈ euclideanBox B := by
  change ∀ i, B.lower i < (B.lower i + B.upper i) / 2 ∧
    (B.lower i + B.upper i) / 2 ≤ B.upper i
  intro i
  constructor <;> linarith [B.lower_lt_upper i]
omit [Fintype ι] in
theorem cube_halfwidth_le_of_le {B C : Box ι} {r R : ℝ} (h : B ≤ C)
    (hB : ∀ i, B.upper i - B.lower i = 2 * r)
    (hC : ∀ i, C.upper i - C.lower i = 2 * R) : r ≤ R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hlo := (Box.le_iff_bounds.mp h).1 i
  have hhi := (Box.le_iff_bounds.mp h).2 i
  linarith [hB i, hC i]
omit [Fintype ι] [Nonempty ι] in
theorem splitCenterBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) (i : ι) :
    (B.splitCenterBox s).upper i - (B.splitCenterBox s).lower i = 2 * r := by
  rw [Box.upper_sub_lower_splitCenterBox, hB]
  ring
theorem parent_subset_child_ball (B : Box ι) {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ i, B.upper i - B.lower i = 4 * r) (s : Set ι) :
    euclideanBox B ⊆ Metric.closedBall (cubeCenter (B.splitCenterBox s))
      (3 * (Fintype.card ι : ℝ) * r) := by
  intro x hx
  have hn : ‖x - cubeCenter (B.splitCenterBox s)‖ ≤
      (Fintype.card ι : ℝ) * (3 * r) := by
    apply norm_euclidean_le_card_mul _ (by positivity)
    intro i
    change |x i - ((B.splitCenterBox s).lower i + (B.splitCenterBox s).upper i) / 2| ≤ 3 * r
    have hxi : B.lower i < x i ∧ x i ≤ B.upper i := hx i
    by_cases hi : i ∈ s
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_true]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
    · simp only [Box.splitCenterBox, Set.piecewise, hi, ite_false]
      rw [abs_le]
      constructor <;> linarith [hB i, hxi.1, hxi.2]
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeDomains ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem cube_growth_domain_subset {B C : Box ι} {r R : ℝ} (hCB : C ≤ B)
    (_ : 0 < r) (hR : 0 < R)
    (hC : ∀ i, C.upper i - C.lower i = 2 * r)
    (hB : ∀ i, B.upper i - B.lower i = 2 * R) :
    Metric.closedBall (cubeCenter C) (2 * (3 * (Fintype.card ι : ℝ)) * r) ⊆
      Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcenter := euclideanBox_subset_closedBall B hR.le hB
    (euclideanBox_mono hCB (cubeCenter_mem_euclideanBox C))
  have hrr := cube_halfwidth_le_of_le hCB hC hB
  have hscale := mul_le_mul_of_nonneg_left hrr
    (show 0 ≤ 6 * (Fintype.card ι : ℝ) by positivity)
  intro x hx
  rw [Metric.mem_ball]
  rw [Metric.mem_closedBall] at hx hcenter
  have htri := dist_triangle x (cubeCenter C) (cubeCenter B)
  have hdR := mul_pos hd hR
  nlinarith
omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      2 * (r / (2 : ℝ) ^ w.length) := by
  rw [dyadicBox_width, hB]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem dyadicBox_parent_halfwidth (B : Box ι) {r : ℝ}
    (hB : ∀ i, B.upper i - B.lower i = 2 * r) (w : List (Set ι)) (i : ι) :
    (dyadicBox B w).upper i - (dyadicBox B w).lower i =
      4 * (r / (2 : ℝ) ^ (w.length + 1)) := by
  rw [dyadicBox_halfwidth B hB, pow_succ]
  ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.EuclideanCover ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem measurableSet_euclideanBox (B : Box ι) : MeasurableSet (euclideanBox B) :=
  B.measurableSet_coe.preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).continuous.measurable
omit [Nonempty ι] in
theorem volume_coordinate_intersection (B : Box ι) {A : Set (EuclideanSpace ℝ ι)}
    (hA : MeasurableSet A) :
    volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) = volume (A ∩ euclideanBox B) := by
  have heq : WithLp.toLp 2 ⁻¹' (A ∩ euclideanBox B) =
      (WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ)) := by
    ext x
    simp [euclideanBox]
  rw [← heq]
  exact (PiLp.volume_preserving_toLp ι).measure_preimage
    (hA.inter (measurableSet_euclideanBox B)).nullMeasurableSet
theorem euclidean_dyadic_open_cover (B : Box ι)
    {A D : Set (EuclideanSpace ℝ ι)} (hA : IsOpen A) (hD : MeasurableSet D)
    {theta : ℝ≥0∞} (htheta : theta < 1)
    (hroot : volume (A ∩ euclideanBox B) ≤ theta * volume (euclideanBox B))
    (hparent : ∀ (w : List (Set ι)) (s : Set ι),
      theta * volume (euclideanBox ((dyadicBox B w).splitCenterBox s)) <
        volume (A ∩ euclideanBox ((dyadicBox B w).splitCenterBox s)) →
      euclideanBox (dyadicBox B w) ⊆ D) :
    volume (A ∩ euclideanBox B) ≤ theta * volume D := by
  have ht : Continuous (@WithLp.toLp 2 (ι → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  have hroot' : volume ((WithLp.toLp 2 ⁻¹' A) ∩ (B : Set (ι → ℝ))) ≤
      theta * volume (B : Set (ι → ℝ)) := by
    rw [volume_coordinate_intersection B hA.measurableSet, ← volume_euclideanBox B]
    exact hroot
  have h := dyadic_open_cover_volume B (hA.preimage ht) htheta hroot'
    (D := WithLp.toLp 2 ⁻¹' D) (fun w s hd ↦ by
      rw [volume_coordinate_intersection _ hA.measurableSet, ← volume_euclideanBox] at hd
      intro x hx
      exact hparent w s hd hx)
  rw [volume_coordinate_intersection B hA.measurableSet,
    (PiLp.volume_preserving_toLp ι).measure_preimage hD.nullMeasurableSet] at h
  exact h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeMeasure ===
section
open Set BoxIntegral _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem real_volume_euclideanBox (B : Box ι) {r : ℝ}
    (hwidth : ∀ i, B.upper i - B.lower i = 2 * r) :
    volume.real (euclideanBox B) = (2 * r) ^ Fintype.card ι := by
  simp only [measureReal_def, volume_euclideanBox, Box.volume_apply', hwidth,
    Finset.prod_const, Finset.card_univ]
omit [Nonempty ι] in
theorem exists_cube_measure_fraction {delta : ℝ} (hd : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧ ∀ (B : Box ι) (r : ℝ), 0 < r →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      eta * volume.real (euclideanBox B) ≤
        delta * volume.real (Metric.ball (cubeCenter B) r) := by
  let omega : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1)
  have hw : 0 < omega := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume _ (by norm_num))) measure_ball_lt_top.ne
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : 0 < c := by dsimp [c]; positivity
  let eta : ℝ := min (1 / 2) (delta * omega / c)
  have he : 0 < eta := lt_min (by norm_num) (div_pos (mul_pos hd hw) hc)
  refine ⟨eta, he, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro B r hr hwidth
  have hcoef : eta * c ≤ delta * omega :=
    (le_div_iff₀ hc).mp (min_le_right _ _)
  have hball : volume.real (Metric.ball (cubeCenter B) r) =
      r ^ Fintype.card ι * omega := by
    have h := congrArg ENNReal.toReal (addHaar_ball_of_pos volume (cubeCenter B) hr)
    simpa only [measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace, omega] using h
  rw [real_volume_euclideanBox B hwidth, hball]
  calc
    eta * (2 * r) ^ Fintype.card ι = (eta * c) * r ^ Fintype.card ι := by
      dsimp [c]
      rw [mul_pow]
      ring
    _ ≤ (delta * omega) * r ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le _)
    _ = delta * (r ^ Fintype.card ι * omega) := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Superlevel ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem small_sublevel_forces_lower_bound (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M delta : ℝ, 1 < M ∧ 0 < delta ∧ delta < 1 ∧
      ∀ (z : E) (r t : ℝ), 0 < r → 0 < t →
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall z (2 * R * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall z (2 * R * r), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball z (2 * R * r), ellipticTrace A u x ≤ 0) →
      μ.real {x : E | dist x z < r ∧ u x ≤ t * M} < delta * μ.real (Metric.ball z r) →
      ∀ x ∈ Metric.closedBall z (R * r), t < u x := by
  obtain ⟨M, delta, hM, hd, hd1, hg⟩ := uniform_sublevel_growth_balls_large μ hlam hL hR
  refine ⟨M, delta, hM, hd, hd1, ?_⟩
  intro z r t hr ht A u hu hnonneg hlo hhi hLu hsmall x hx
  apply lt_of_not_ge
  intro hux
  exact (not_le_of_gt hsmall) (hg z r t hr ht A u hu hnonneg hlo hhi hLu x hx hux)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LevelMeasure ===
section
open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
theorem sublevel_add_superlevel (μ : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hfinite : μ S ≠ ⊤) {u : X → ℝ} (hu : Measurable u) (t : ℝ) :
    μ.real (S ∩ {x | u x ≤ t}) + μ.real (S ∩ {x | t < u x}) = μ.real S := by
  have hd : Disjoint (S ∩ {x | u x ≤ t}) (S ∩ {x | t < u x}) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (show u x ≤ t from hx.2) (show t < u x from hy.2)
  have hU : (S ∩ {x | u x ≤ t}) ∪ (S ∩ {x | t < u x}) = S := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      by_cases ht : t < u x
      · exact Or.inr ⟨hx, ht⟩
      · exact Or.inl ⟨hx, le_of_not_gt ht⟩
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hhigh : μ (S ∩ {x | t < u x}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have h := measureReal_union hd (hS.inter (measurableSet_lt measurable_const hu)) hlow hhigh
  rw [hU] at h
  exact h.symm
theorem sublevel_lt_of_superlevel_gt (μ : Measure X) {S T : Set X}
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hTS : T ⊆ S)
    {u : X → ℝ} (hu : Measurable u) {t eta : ℝ}
    (hhigh : (1 - eta) * μ.real S < μ.real (S ∩ {x | t < u x})) :
    μ.real (T ∩ {x | u x ≤ t}) < eta * μ.real S := by
  have hadd := sublevel_add_superlevel μ hS hfinite hu t
  have hlow : μ (S ∩ {x | u x ≤ t}) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfinite))
  have hmono := measureReal_mono (inter_subset_inter_left _ hTS) hlow
  linarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeGrowth ===
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem cube_superlevel_ball {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M eta : ℝ, 1 < M ∧ 0 < eta ∧ eta < 1 ∧
      ∀ (B : Box ι) (r t : ℝ), 0 < r → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * r) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B)
        (2 * (3 * (Fintype.card ι : ℝ)) * r), ellipticTrace A u x ≤ 0) →
      (1 - eta) * volume.real (euclideanBox B) <
        volume.real (euclideanBox B ∩ {x | t * M < u x}) →
      ∀ x ∈ Metric.closedBall (cubeCenter B) (3 * (Fintype.card ι : ℝ) * r), t < u x := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := ι)))
  have hR : 1 ≤ 3 * (Fintype.card ι : ℝ) := by linarith
  obtain ⟨M, delta, hM, hdelta, _, hg⟩ := small_sublevel_forces_lower_bound
    (volume : Measure (EuclideanSpace ℝ ι)) hlam hL hR
  obtain ⟨eta, heta, heta1, he⟩ := exists_cube_measure_fraction (ι := ι) hdelta
  refine ⟨M, eta, hM, heta, heta1, ?_⟩
  intro B r t hr ht hwidth A u hu hnonneg hlo hhi hLu hhigh
  let C := B
  have hCwidth : ∀ i, C.upper i - C.lower i = 2 * r := hwidth
  have hCfinite : volume (euclideanBox C) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (C.measure_coe_lt_top volume).ne
  have hsmall := sublevel_lt_of_superlevel_gt volume (measurableSet_euclideanBox C) hCfinite
    (ball_subset_euclideanBox C hCwidth) hu.continuous.measurable hhigh
  have hsmall' : volume.real {x : EuclideanSpace ℝ ι |
      dist x (cubeCenter C) < r ∧ u x ≤ t * M} <
      delta * volume.real (Metric.ball (cubeCenter C) r) :=
    hsmall.trans_le (he C r hr hCwidth)
  exact hg (cubeCenter C) r t hr ht A u hu hnonneg hlo hhi hLu hsmall'
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.MeasureDecay ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι] in
theorem cube_density_toReal (B : Box ι) {theta : ℝ} (htheta : 0 ≤ theta)
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ euclideanBox B)
    (h : ENNReal.ofReal theta * volume (euclideanBox B) < volume S) :
    theta * volume.real (euclideanBox B) < volume.real S := by
  have hB : volume (euclideanBox B) ≠ ⊤ := by
    rw [volume_euclideanBox]
    exact (B.measure_coe_lt_top volume).ne
  have hSf : volume S ≠ ⊤ := ne_of_lt ((measure_mono hS).trans_lt hB.lt_top)
  have hprod : ENNReal.ofReal theta * volume (euclideanBox B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hreal := (ENNReal.toReal_lt_toReal hprod hSf).mpr h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal htheta] using hreal
theorem uniform_superlevel_measure_decay {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ t : ℝ, 1 ≤ t →
      volume ({x | t * M < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta * volume ({x | t < u x} ∩ euclideanBox B) := by
  obtain ⟨M, eta, hM, heta, heta1, hg⟩ := cube_superlevel_ball (ι := ι) hlam hL
  have htpos : 0 < 1 - eta := sub_pos.mpr heta1
  have htlt : 1 - eta < 1 := by linarith
  refine ⟨M, 1 - eta, hM, htpos, htlt, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hx0 t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hdomain := cube_growth_domain_subset (B := B) (C := B) le_rfl hR hR hB hB
  have hroot : volume ({x | t * M < u x} ∩ euclideanBox B) ≤
      ENNReal.ofReal (1 - eta) * volume (euclideanBox B) := by
    by_contra hn
    have hdensity := cube_density_toReal B htpos.le inter_subset_right (lt_of_not_ge hn)
    rw [inter_comm] at hdensity
    have hpoint := hg B R t hR ht' hB A u hu
      (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdomain hx)))
      (fun x hx ↦ hLu x (hdomain (Metric.ball_subset_closedBall hx))) hdensity
    obtain ⟨x0, hx0, hu0⟩ := hx0
    have hrad : (Fintype.card ι : ℝ) * R ≤ 3 * (Fintype.card ι : ℝ) * R := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
    have hmem := Metric.closedBall_subset_closedBall hrad
      (euclideanBox_subset_closedBall B hR.le hB hx0)
    exact (not_lt_of_ge (hu0.trans ht)) (hpoint x0 hmem)
  apply euclidean_dyadic_open_cover B (isOpen_lt continuous_const hu.continuous)
    ((isOpen_lt continuous_const hu.continuous).measurableSet.inter (measurableSet_euclideanBox B))
    (ENNReal.ofReal_lt_one.mpr htlt) hroot
  intro w s hdensity x hx
  let P := dyadicBox B w
  let C := P.splitCenterBox s
  let r : ℝ := R / 2 ^ (w.length + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hP : ∀ i, P.upper i - P.lower i = 4 * r := dyadicBox_parent_halfwidth B hB w
  have hC : ∀ i, C.upper i - C.lower i = 2 * r := splitCenterBox_halfwidth P hP s
  have hCB : C ≤ B := (P.splitCenterBox_le s).trans (dyadicBox_le B w)
  have hdom := cube_growth_domain_subset hCB hr hR hC hB
  have hreal := cube_density_toReal C htpos.le inter_subset_right hdensity
  rw [inter_comm] at hreal
  have hpoint := hg C r t hr ht' hC A u hu
    (fun x hx ↦ hnonneg x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hlo x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hhi x (Metric.ball_subset_closedBall (hdom hx)))
    (fun x hx ↦ hLu x (hdom (Metric.ball_subset_closedBall hx))) hreal
  exact ⟨hpoint x (parent_subset_child_ball P hr.le hP s hx),
    euclideanBox_mono (dyadicBox_le B w) hx⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GeometricTail ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_superlevel_geometric_tail {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M theta : ℝ, 1 < M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∀ k : ℕ, volume ({x | M ^ k < u x} ∩ euclideanBox B) ≤
        ENNReal.ofReal theta ^ k * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, hdecay⟩ :=
    uniform_superlevel_measure_decay (ι := ι) hlam hL
  refine ⟨M, theta, hM, htheta, htheta1, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint k
  induction k with
  | zero => simpa only [pow_zero, one_mul] using (measure_mono inter_subset_right :
      volume ({x | (1 : ℝ) < u x} ∩ euclideanBox B) ≤ volume (euclideanBox B))
  | succ k ih =>
      have hstep := hdecay B R hR hB A u hu hnonneg hlo hhi hLu hpoint
        (M ^ k) (one_le_pow₀ hM.le)
      calc
        volume ({x | M ^ (k + 1) < u x} ∩ euclideanBox B) ≤
            ENNReal.ofReal theta * volume ({x | M ^ k < u x} ∩ euclideanBox B) := by
          simpa only [pow_succ] using hstep
        _ ≤ ENNReal.ofReal theta * (ENNReal.ofReal theta ^ k * volume (euclideanBox B)) :=
          mul_le_mul_of_nonneg_left ih zero_le
        _ = ENNReal.ofReal theta ^ (k + 1) * volume (euclideanBox B) := by
          rw [pow_succ]
          ac_rfl
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailPointwise ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem exists_power_strict_lower {M t : ℝ} (hM : 1 < M) (ht : 1 < t) :
    ∃ k : ℕ, M ^ k < t ∧ t ≤ M ^ (k + 1) := by
  have hex : ∃ n : ℕ, t ≤ M ^ n := by
    obtain ⟨n, _, hn⟩ := exists_nat_pow_near ht.le hM
    exact ⟨n + 1, hn.le⟩
  have hn0 : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    exact not_le_of_gt ht hs
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  simpa only [hk] using Nat.find_spec hex
theorem exists_moment_exponent {M theta : ℝ} (hM : 1 < M) (htheta : theta < 1) :
    ∃ p : ℝ, 0 < p ∧ theta * M ^ p < 1 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hc : ContinuousAt (fun p : ℝ ↦ theta * M ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hM0.ne')
  have he : ∀ᶠ p : ℝ in 𝓝 0, theta * M ^ p < 1 :=
    hc.eventually (gt_mem_nhds (by simpa only [Real.rpow_zero, mul_one] using htheta))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith
theorem rpow_le_geometric_indicators {M p : ℝ} (hM : 1 < M) (hp : 0 ≤ p) (t : ℝ) :
    ENNReal.ofReal t ^ p ≤ 1 + ∑' k : ℕ,
      if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0 := by
  by_cases ht : t ≤ 1
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr ht) hp
    have h' : ENNReal.ofReal t ^ p ≤ 1 := by simpa only [ENNReal.one_rpow] using h
    exact h'.trans le_self_add
  · obtain ⟨k, hk, hk'⟩ := exists_power_strict_lower hM (lt_of_not_ge ht)
    have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
    have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk') hp
    have hb : ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := by
      simpa only [ENNReal.ofReal_pow hM0, ← ENNReal.rpow_natCast_mul,
        mul_comm (↑(k + 1) : ℝ) p, ENNReal.rpow_mul_natCast] using h
    calc
      ENNReal.ofReal t ^ p ≤ (ENNReal.ofReal M ^ p) ^ (k + 1) := hb
      _ = (if M ^ k < t then (ENNReal.ofReal M ^ p) ^ (k + 1) else 0) := by rw [if_pos hk]
      _ ≤ ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 :=
        ENNReal.le_tsum (f := fun j : ℕ ↦
          if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0) k
      _ ≤ 1 + ∑' j : ℕ, if M ^ j < t then (ENNReal.ofReal M ^ p) ^ (j + 1) else 0 := le_add_self
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailIntegral ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
theorem lintegral_rpow_le_geometric_tail (mu : Measure X) {u : X → ℝ}
    (hu : Measurable u) {M theta p : ℝ} (hM : 1 < M) (hp : 0 ≤ p)
    (htail : ∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) :
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤
      (1 + (ENNReal.ofReal M ^ p) *
        ∑' k : ℕ, ((ENNReal.ofReal M ^ p) * ENNReal.ofReal theta) ^ k) * mu univ := by
  let a := ENNReal.ofReal M ^ p
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ if M ^ k < u x then a ^ (k + 1) else 0
  have hf (k : ℕ) : Measurable (f k) := by
    change Measurable ({x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)))
    exact measurable_const.indicator (measurableSet_lt measurable_const hu)
  have hi (k : ℕ) : ∫⁻ x, f k x ∂mu = a ^ (k + 1) * mu {x | M ^ k < u x} := by
    change (∫⁻ x, {x | M ^ k < u x}.indicator (fun _ ↦ a ^ (k + 1)) x ∂mu) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hu), lintegral_const]
    simp only [Measure.restrict_apply_univ]
  calc
    ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ∫⁻ x, 1 + ∑' k : ℕ, f k x ∂mu :=
      lintegral_mono (fun x ↦ rpow_le_geometric_indicators hM hp (u x))
    _ = mu univ + ∑' k : ℕ, a ^ (k + 1) * mu {x | M ^ k < u x} := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
        lintegral_tsum (fun k ↦ (hf k).aemeasurable)]
      congr 1
      exact tsum_congr hi
    _ ≤ mu univ + ∑' k : ℕ, a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) := by
      exact add_le_add le_rfl
        (ENNReal.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (htail k) zero_le))
    _ = (1 + a * ∑' k : ℕ, (a * ENNReal.ofReal theta) ^ k) * mu univ := by
      have he (k : ℕ) : a ^ (k + 1) * (ENNReal.ofReal theta ^ k * mu univ) =
          (a * (a * ENNReal.ofReal theta) ^ k) * mu univ := by
        rw [pow_succ, mul_pow]
        ac_rfl
      simp_rw [he]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, add_mul, one_mul]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailMoment ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
theorem geometric_tail_moment {M theta : ℝ} (hM : 1 < M)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (mu : Measure X) (u : X → ℝ), Measurable u →
      (∀ k : ℕ, mu {x | M ^ k < u x} ≤ ENNReal.ofReal theta ^ k * mu univ) →
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu ≤ ENNReal.ofReal C * mu univ := by
  obtain ⟨p, hp, hqreal⟩ := exists_moment_exponent hM htheta1
  have hM0 : 0 < M := zero_lt_one.trans hM
  let a : ℝ≥0∞ := ENNReal.ofReal M ^ p
  let q : ℝ≥0∞ := a * ENNReal.ofReal theta
  have hqeq : q = ENNReal.ofReal (theta * M ^ p) := by
    dsimp [q, a]
    rw [ENNReal.ofReal_mul htheta.le, ENNReal.ofReal_rpow_of_pos hM0]
    exact mul_comm _ _
  have hq : q < 1 := by
    rw [hqeq]
    exact ENNReal.ofReal_lt_one.mpr hqreal
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hs : (∑' k : ℕ, q ^ k) ≠ ⊤ := (tsum_geometric_lt_top.mpr hq).ne
  let K : ℝ≥0∞ := 1 + a * ∑' k : ℕ, q ^ k
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top ha hs⟩
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one le_self_add
  refine ⟨p, K.toReal, hp, ENNReal.toReal_pos hKpos.ne' hK, ?_⟩
  intro mu u hu htail
  rw [ENNReal.ofReal_toReal hK]
  exact lintegral_rpow_le_geometric_tail mu hu hM hp.le htail
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.WeakHarnack ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_normalized_weak_harnack {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R : ℝ), 0 < R →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ 1) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal C * volume (euclideanBox B) := by
  obtain ⟨M, theta, hM, htheta, htheta1, htail⟩ :=
    uniform_superlevel_geometric_tail (ι := ι) hlam hL
  obtain ⟨p, C, hp, hC, hm⟩ := geometric_tail_moment
    (X := EuclideanSpace ℝ ι) hM htheta htheta1
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R hR hB A u hu hnonneg hlo hhi hLu hpoint
  have h := hm (volume.restrict (euclideanBox B)) u hu.continuous.measurable (fun k ↦ by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hu.continuous.measurable),
      Measure.restrict_apply_univ]
    exact htail B R hR hB A u hu hnonneg hlo hhi hLu hpoint k)
  simpa only [Measure.restrict_apply_univ] using h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HarnackScaling ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem lintegral_rpow_amplitude {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (u : X → ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂mu) =
      ENNReal.ofReal t ^ p * ∫⁻ x, ENNReal.ofReal (t⁻¹ * u x) ^ p ∂mu := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  have he : ENNReal.ofReal (u x) = ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ * u x) := by
    rw [← ENNReal.ofReal_mul ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ hp]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_weak_harnack_at_level {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t : ℝ), 0 < R → 0 < t →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 0) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hmain⟩ := uniform_normalized_weak_harnack (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t hR ht hB A u hu hnonneg hlo hhi hLu hpoint
  have hnonneg' : ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      0 ≤ t⁻¹ • u x := fun x hx ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg x hx)
  have hLu' : ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
      ellipticTrace A (fun y ↦ t⁻¹ • u y) x ≤ 0 := by
    intro x hx
    rw [ellipticTrace_smul A hu]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hLu x hx)
  have hpoint' : ∃ x ∈ euclideanBox B, t⁻¹ • u x ≤ 1 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using (div_le_one ht).mpr hux
  have hn := hmain B R hR hB A (fun y ↦ t⁻¹ • u y) (hu.const_smul t⁻¹)
    hnonneg' hlo hhi hLu' hpoint'
  calc
    (∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p) = ENNReal.ofReal t ^ p *
        ∫⁻ x in euclideanBox B, ENNReal.ofReal (t⁻¹ * u x) ^ p :=
      lintegral_rpow_amplitude _ u ht hp.le
    _ ≤ ENNReal.ofReal t ^ p * (ENNReal.ofReal C * volume (euclideanBox B)) :=
      mul_le_mul_of_nonneg_left hn zero_le
    _ = ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos ht]
      ac_rfl
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HarnackSource ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem uniform_weak_harnack_bounded_source {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ (B : Box ι) (R t K : ℝ), 0 < R → 0 < t → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace A u x ≤ 2 * K * lam * Fintype.card ι) →
      (∃ x ∈ euclideanBox B, u x ≤ t) →
      ∫⁻ x in euclideanBox B, ENNReal.ofReal (u x) ^ p ≤
        ENNReal.ofReal (C * (t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) ^ p) *
          volume (euclideanBox B) := by
  obtain ⟨p, C, hp, hC, hh⟩ := uniform_weak_harnack_at_level (ι := ι) hlam hL
  refine ⟨p, C, hp, hC, ?_⟩
  intro B R t K hR ht hK hB A u hu hnonneg hlo hhi hLu hpoint
  let D : ℝ := 8 * (Fintype.card ι : ℝ) * R
  let w := fun x ↦ u x + K • quadraticBarrier (cubeCenter B) D x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 < t + K * D ^ 2 := by nlinarith [mul_nonneg hK (sq_nonneg D)]
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hw : ContDiff ℝ 2 w :=
    hu.add (((quadraticBarrier_contDiff (cubeCenter B) D).of_le (by simp)).const_smul K)
  have hwn : ∀ x ∈ Metric.closedBall (cubeCenter B) D, 0 ≤ w x := by
    intro x hx
    exact add_nonneg (hnonneg x hx) (mul_nonneg hK (quadraticBarrier_nonneg hD hx))
  have hwL : ∀ x ∈ Metric.ball (cubeCenter B) D, ellipticTrace A w x ≤ 0 := by
    intro x hx
    apply ellipticTrace_quadratic_correction A hu (cubeCenter B) x D hK
      (hlo x (Metric.ball_subset_closedBall hx))
    simpa only [finrank_euclideanSpace] using hLu x hx
  have hwp : ∃ x ∈ euclideanBox B, w x ≤ t + K * D ^ 2 := by
    obtain ⟨x, hx, hux⟩ := hpoint
    refine ⟨x, hx, ?_⟩
    have hqb := mul_le_mul_of_nonneg_left (quadraticBarrier_le (cubeCenter B) x D) hK
    change u x + K * quadraticBarrier (cubeCenter B) D x ≤ _
    linarith
  have hbound := hh B R (t + K * D ^ 2) hR hT hB A w hw hwn hlo hhi hwL hwp
  apply le_trans (lintegral_mono_ae ?_) hbound
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBox B)] with x hx
  apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  have hq := mul_nonneg hK (quadraticBarrier_nonneg hD (hQ hx))
  change u x ≤ u x + K * quadraticBarrier (cubeCenter B) D x
  linarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CommonPoint ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem exists_lt_of_setLIntegral_lt_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ≥0∞)
    {a : ℝ≥0∞} (h : (∫⁻ x in S, f x ∂μ) < a * μ S) :
    ∃ x ∈ S, f x < a := by
  by_contra! hn
  have hlo : a * μ S ≤ ∫⁻ x in S, f x ∂μ := by
    calc
      _ = ∫⁻ _x in S, a ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem hS] with x hx
        exact hn x hx)
  exact (not_lt_of_ge hlo) h
theorem finite_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (hμ0 : μ S ≠ 0) (hμfin : μ S ≠ ∞)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    {A : ℝ} (hA : 0 < A)
    (hbound : ∀ i, (∫⁻ x in S, f i x ∂μ) ≤ ENNReal.ofReal A * μ S) :
    ∃ x ∈ S, ∀ i, f i x < ENNReal.ofReal (2 * (Fintype.card I : ℝ) * A) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hsum : (∫⁻ x in S, ∑ i, f i x ∂μ) ≤ ENNReal.ofReal (N * A) * μ S := by
    calc
      _ = ∑ i, ∫⁻ x in S, f i x ∂μ := by
        exact lintegral_finsetSum _ (fun i _ ↦ hf i)
      _ ≤ ∑ _i : I, ENNReal.ofReal A * μ S := Finset.sum_le_sum (fun i _ ↦ hbound i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [ENNReal.ofReal_mul hN.le]
        congr 2
        simp [N]
  have hstrict : ENNReal.ofReal (N * A) * μ S <
      ENNReal.ofReal (2 * N * A) * μ S := by
    apply (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ N * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * N * A)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (ENNReal.toReal_pos hμ0 hμfin)
  obtain ⟨x, hx, hxsum⟩ := exists_lt_of_setLIntegral_lt_const μ hS
    (fun x ↦ ∑ i, f i x) (hsum.trans_lt hstrict)
  refine ⟨x, hx, fun i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)).trans_lt hxsum
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.MomentPoint ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem finite_rpow_moments_common_point {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ K > 0, ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ D : ℝ, 0 < D → ∀ v : I → X → ℝ,
      (∀ i, Measurable (v i)) → (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (C * D ^ p) * μ S) →
      ∃ x ∈ S, ∀ i, v i x ≤ K * D := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let K := (2 * N * C) ^ p⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hKpow : K ^ p = 2 * N * C := Real.rpow_inv_rpow (by positivity) hp.ne'
  refine ⟨K, hK, ?_⟩
  intro μ S hS hμ0 hμfin D hD v hv hnonneg hbound
  have hf (i : I) : Measurable (fun x ↦ ENNReal.ofReal (v i x) ^ p) := by
    fun_prop
  obtain ⟨x, hx, hpoint⟩ := finite_moments_common_point μ hS hμ0 hμfin
    (fun i x ↦ ENNReal.ofReal (v i x) ^ p) hf (by positivity : 0 < C * D ^ p) hbound
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hi := hpoint i
  rw [ENNReal.ofReal_rpow_of_nonneg (hnonneg i x hx) hp.le] at hi
  have hreal : (v i x) ^ p < 2 * N * (C * D ^ p) := by
    by_contra! hn
    exact (not_le_of_gt hi) (ENNReal.ofReal_le_ofReal hn)
  apply (Real.rpow_le_rpow_iff (hnonneg i x hx) (mul_nonneg hK.le hD.le) hp).mp
  rw [Real.mul_rpow hK.le hD.le, hKpow]
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
theorem weak_harnack_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : Box ι) (R K s : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (v : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (v j)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ v j x) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ w,
        inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R),
        ellipticTrace (A j) (v j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ euclideanBox B, s ≤ v 0 x + v 1 x) →
      ∃ j : Fin 2, ∀ x ∈ euclideanBox B,
        c * s - K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 ≤ v j x := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  obtain ⟨J, hJ, hj⟩ := finite_rpow_moments_common_point
    (X := EuclideanSpace ℝ ι) (I := Fin 2) hp hH
  let c := 1 / (4 * J)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro B R K s hR hK hB A v hv hnonneg hlo hhi hLu hsum
  let D := 8 * (Fintype.card ι : ℝ) * R
  let t := c * s - K * D ^ 2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) D := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    dsimp [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  by_cases ht : t ≤ 0
  · exact ⟨0, fun x hx => ht.trans (hnonneg 0 x (hQ hx))⟩
  have htpos : 0 < t := lt_of_not_ge ht
  have hcs : 0 < c * s := by
    have he : 0 ≤ K * D ^ 2 := mul_nonneg hK (sq_nonneg _)
    dsimp only [t] at htpos
    linarith
  have hs : 0 < s := (mul_pos_iff_of_pos_left hc).mp hcs
  by_contra! hn
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hmoment (j : Fin 2) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (c * s) ^ p) * volume (euclideanBox B) := by
    obtain ⟨x, hx, hvx⟩ := hn j
    have h := hh B R t K hR htpos hK hB (A j) (v j) (hv j)
      (hnonneg j) (hlo j) (hhi j) (hLu j) ⟨x, hx, hvx.le⟩
    have he : t + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2 = c * s := by dsimp [t, D]; ring
    simpa only [he] using h
  obtain ⟨x, hx, hpoint⟩ := hj volume (euclideanBox B) (measurableSet_euclideanBox B)
    hQ0 hQfin (c * s) hcs v (fun j => (hv j).continuous.measurable)
    (fun j x hx => hnonneg j x (hQ hx)) hmoment
  have hzero := hpoint 0
  have hone := hpoint 1
  have he : J * (c * s) = s / 4 := by dsimp [c]; field_simp
  rw [he] at hzero hone
  linarith [hsum x hx]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.RankOneFrame ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem rankOne_signed_pair (u v : E) (a b : ℝ) :
    ((a + b) / 2) • rankOne ℝ (u + v) (u + v) +
      ((a - b) / 2) • rankOne ℝ (u - v) (u - v) =
    a • rankOne ℝ u u + a • rankOne ℝ v v +
      b • rankOne ℝ u v + b • rankOne ℝ v u := by
  ext x
  simp only [add_apply, smul_apply,
    rankOne_apply, inner_add_left, inner_sub_left]
  module
omit [FiniteDimensional ℝ E] in
theorem rankOne_signed_pair_sum (u v : E) :
    rankOne ℝ (u + v) (u + v) + rankOne ℝ (u - v) (u - v) =
      (2 : ℝ) • rankOne ℝ u u + (2 : ℝ) • rankOne ℝ v v := by
  simpa only [add_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, zero_smul, add_zero] using rankOne_signed_pair u v 2 0
omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]
omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]
omit [FiniteDimensional ℝ E] in
theorem signed_basis_frame_sum {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) :
    (∑ i, rankOne ℝ (b i) (b i)) +
      ∑ i, ∑ j, (rankOne ℝ (b i + b j) (b i + b j) +
        rankOne ℝ (b i - b j) (b i - b j)) =
      (1 + 4 * (Fintype.card I : ℝ)) • ContinuousLinearMap.id ℝ E := by
  simp_rw [rankOne_signed_pair_sum, Finset.sum_add_distrib]
  have hleft : (∑ i : I, ∑ _j : I, (2 : ℝ) • rankOne ℝ (b i) (b i)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ i, rankOne ℝ (b i) (b i)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  have hright : (∑ _i : I, ∑ j : I, (2 : ℝ) • rankOne ℝ (b j) (b j)) =
      (Fintype.card I : ℝ) • ((2 : ℝ) • ∑ j, rankOne ℝ (b j) (b j)) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hleft, hright, b.sum_rankOne_eq_id]
  module
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameCompletion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem finite_frame_positive_completion
    {B J V : Type*} [Fintype B] [Nonempty B] [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (v : B → J → V) (P : V) (hframe : ∀ b, ∑ j, v b j = P)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ δ > 0, ∀ b₀ : B, ∀ a : J → ℝ,
      (∀ j, m ≤ a j ∧ a j ≤ M) →
      ∃ c : B → J → ℝ,
        (∀ b j, δ ≤ c b j ∧ c b j ≤ M) ∧
        (∑ b, ∑ j, c b j • v b j) = ∑ j, a j • v b₀ j := by
  classical
  let N : ℝ := Fintype.card B
  have hN : 1 ≤ N := by
    have hn : 1 ≤ Fintype.card B := Fintype.card_pos
    dsimp [N]
    exact_mod_cast hn
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  let δ := m / (2 * N)
  have hδ : 0 < δ := div_pos hm (by positivity)
  have hδeq : δ * (2 * N) = m := div_mul_cancel₀ _ (by positivity)
  have hδN : δ ≤ δ * N := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro b₀ a ha
  let c : B → J → ℝ := fun b j ↦ δ + if b = b₀ then a j - δ * N else 0
  refine ⟨c, ?_, ?_⟩
  · intro b j
    by_cases hb : b = b₀
    · simp only [c, hb, ite_true]
      constructor <;> nlinarith [(ha j).1, (ha j).2]
    · simp only [c, hb, ite_false, add_zero]
      exact ⟨le_rfl, by nlinarith⟩
  · have hs (b : B) : (∑ j, c b j • v b j) =
        δ • P + if b = b₀ then (∑ j, a j • v b₀ j) - (δ * N) • P else 0 := by
      by_cases hb : b = b₀
      · subst b
        simp only [c, ite_true, add_smul, sub_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.smul_sum, hframe]
      · simp only [c, hb, ite_false, add_zero, ← Finset.smul_sum, hframe]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Nat.cast_smul_eq_nsmul ℝ]
    change N • (δ • P) + ((∑ j, a j • v b₀ j) - (δ * N) • P) = _
    rw [smul_smul, mul_comm N δ]; abel
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem weighted_deficit_comparison {I : Type*} [Fintype I]
    (a M x y : I → ℝ) {δ C e : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, δ ≤ a i ∧ a i ≤ C)
    (hx : ∀ i, x i ≤ M i) (hy : ∀ i, y i ≤ M i)
    (hrel : -e ≤ ∑ i, a i * (x i - y i)) (k : I) :
    δ * (M k - x k) ≤ C * (∑ i, (M i - y i)) + e := by
  classical
  have ha0 (i) : 0 ≤ a i := hδ.trans (ha i).1
  have hfirst : δ * (M k - x k) ≤ ∑ i, a i * (M i - x i) := by
    calc
      _ ≤ a k * (M k - x k) :=
        mul_le_mul_of_nonneg_right (ha k).1 (sub_nonneg.mpr (hx k))
      _ ≤ ∑ i, a i * (M i - x i) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha0 i) (sub_nonneg.mpr (hx i)))
          (Finset.mem_univ k)
  have hsecond : (∑ i, a i * (M i - y i)) ≤ C * (∑ i, (M i - y i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr (hy i))
  have hid : (∑ i, a i * (M i - x i)) + (∑ i, a i * (x i - y i)) =
      ∑ i, a i * (M i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem oscillation_contraction_of_moments {X I : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] {p H δ C E : ℝ}
    (hp : 0 < p) (hH : 0 < H) (hδ : 0 < δ) (hC : 0 < C) (hE : 0 ≤ E) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (μ : Measure X) (S : Set X), MeasurableSet S → μ S ≠ 0 → μ S ≠ ∞ →
      ∀ (v : I → X → ℝ) (d : I → ℝ) (r small large : ℝ),
      0 < r → (∀ i, 0 ≤ d i) → (∀ i, Measurable (v i)) →
      (∀ i x, x ∈ S → 0 ≤ v i x) →
      (∀ i, (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
        ENNReal.ofReal (H * (d i + r) ^ p) * μ S) →
      (∀ y ∈ S, δ * small ≤ C * (∑ i, v i y) + E * r) →
      (∑ i, d i) ≤ large - small → small ≤ θ * large + r := by
  classical
  obtain ⟨K, hK, hpoint⟩ := finite_rpow_moments_common_point (X := X) (I := I) hp hH
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let A := (C * N * K + E) / δ
  have hA : 0 < A := div_pos (by positivity) hδ
  let θ := A / (1 + A)
  have hθ : 0 < θ := div_pos hA (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro μ S hS hμ0 hμfin v d r small large hr hd hv hnonneg hmom hcomp hdiff
  let D := (∑ i, d i) + r
  have hsumd : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  have hD : 0 < D := by dsimp [D]; linarith
  have hrD : r ≤ D := by dsimp [D]; linarith
  have hdi (i : I) : d i + r ≤ D := by
    have h := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    dsimp [D]
    linarith
  have hmomD (i : I) : (∫⁻ x in S, ENNReal.ofReal (v i x) ^ p ∂μ) ≤
      ENNReal.ofReal (H * D ^ p) * μ S := by
    apply (hmom i).trans
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [hd i]) (hdi i) hp.le) hH.le
  obtain ⟨y, hy, hyv⟩ := hpoint μ S hS hμ0 hμfin D hD v hv hnonneg hmomD
  have hvsum : (∑ i, v i y) ≤ N * (K * D) := by
    calc
      _ ≤ ∑ _i : I, K * D := Finset.sum_le_sum (fun i _ ↦ hyv i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hraw : δ * small ≤ (C * N * K + E) * D := by
    have hc := hcomp y hy
    have hcv := mul_le_mul_of_nonneg_left hvsum hC.le
    have he := mul_le_mul_of_nonneg_left hrD hE
    nlinarith
  have hcontrol : small ≤ A * D := by
    calc
      small ≤ ((C * N * K + E) * D) / δ :=
        (le_div_iff₀ hδ).mpr (by nlinarith [hraw])
      _ = A * D := by dsimp [A]; ring
  have hcontrol' : small ≤ A * (large - small + r) := by
    apply hcontrol.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    dsimp [D]
    linarith
  have hlast : small ≤ θ * (large + r) := by
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + A)).mpr
    nlinarith
  apply hlast.trans
  nlinarith [mul_le_mul_of_nonneg_right hθ1.le hr.le]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
theorem cube_oscillation_contraction {lam L δ C F : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hC : 0 < C) (hF : 0 ≤ F) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (B : Box ι) (R K : ℝ), 0 < R → 0 ≤ K →
      (∀ i, B.upper i - B.lower i = 2 * R) →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (w : J → EuclideanSpace ℝ ι → ℝ) (M m Msmall msmall : J → ℝ),
      (∀ j, ContDiff ℝ 2 (w j)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        lam * ‖z‖ ^ 2 ≤ inner ℝ z (A x z)) →
      (∀ x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ z,
        inner ℝ z (A x z) ≤ L * ‖z‖ ^ 2) →
      (∀ j x, x ∈ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        m j ≤ w j x ∧ w j x ≤ M j) →
      (∀ j x, x ∈ Metric.ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) →
        -(2 * K * lam * Fintype.card ι) ≤ ellipticTrace A (w j) x) →
      (∀ j, m j ≤ msmall j ∧ msmall j ≤ Msmall j ∧ Msmall j ≤ M j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = Msmall j) →
      (∀ j, ∃ x ∈ euclideanBox B, w j x = msmall j) →
      (∀ x ∈ euclideanBox B, ∀ y ∈ euclideanBox B,
        ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
          -(F * R) ≤ ∑ j, a j * (w j x - w j y)) →
      (∑ j, (Msmall j - msmall j)) ≤ θ * (∑ j, (M j - m j)) +
        (R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2) := by
  classical
  obtain ⟨p, H, hp, hH, hh⟩ := uniform_weak_harnack_bounded_source (ι := ι) hlam hL
  let N : ℝ := Fintype.card J
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  obtain ⟨θ, hθ, hθ1, hosc⟩ := oscillation_contraction_of_moments
    (X := EuclideanSpace ℝ ι) (I := J) hp hH hδ (mul_pos hN hC) (mul_nonneg hN.le hF)
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro B R K hR hK hB A w M m Msmall msmall hw hlo hhi houter hsource hlevels hmax hmin hrel
  let r := R + K * (8 * (Fintype.card ι : ℝ) * R) ^ 2
  let d : J → ℝ := fun j ↦ M j - Msmall j
  let v : J → EuclideanSpace ℝ ι → ℝ := fun j x ↦ M j - w j x
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R ≤ r := by dsimp [r]; nlinarith [mul_nonneg hK (sq_nonneg (8 * (Fintype.card ι : ℝ) * R))]
  have hd (j : J) : 0 ≤ d j := sub_nonneg.mpr (hlevels j).2.2
  have hQ : euclideanBox B ⊆ Metric.closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) := by
    apply (euclideanBox_subset_closedBall B hR.le hB).trans
    apply Metric.closedBall_subset_closedBall
    nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) hR.le]
  have hQ0 : volume (euclideanBox B) ≠ 0 := ne_of_gt
    ((Metric.measure_ball_pos volume (cubeCenter B) hR).trans_le
      (measure_mono (ball_subset_euclideanBox B hB)))
  have hQfin : volume (euclideanBox B) ≠ ∞ := ne_of_lt
    ((measure_mono hQ).trans_lt measure_closedBall_lt_top)
  have hv (j : J) : ContDiff ℝ 2 (v j) := contDiff_const.sub (hw j)
  have hvnonneg (j : J) (x) (hx : x ∈ euclideanBox B) : 0 ≤ v j x :=
    sub_nonneg.mpr (houter j x (hQ hx)).2
  have hmom (j : J) : (∫⁻ x in euclideanBox B, ENNReal.ofReal (v j x) ^ p) ≤
      ENNReal.ofReal (H * (d j + r) ^ p) * volume (euclideanBox B) := by
    have ht : 0 < d j + R := add_pos_of_nonneg_of_pos (hd j) hR
    have hpoint : ∃ x ∈ euclideanBox B, v j x ≤ d j + R := by
      obtain ⟨x, hx, hxw⟩ := hmax j
      refine ⟨x, hx, ?_⟩
      dsimp [v, d]
      rw [hxw]
      linarith
    have hs := hh B R (d j + R) K hR ht hK hB A (v j) (hv j)
      (fun x hx ↦ sub_nonneg.mpr (houter j x hx).2) hlo hhi (by
        intro x hx
        change ellipticTrace A (fun y ↦ M j - w j y) x ≤ _
        rw [ellipticTrace_const_sub A (hw j)]
        linarith [hsource j x hx]) hpoint
    simpa only [r, add_assoc] using hs
  have hcomp (y) (hy : y ∈ euclideanBox B) :
      δ * (∑ j, (Msmall j - msmall j)) ≤ (N * C) * (∑ j, v j y) + (N * F) * r := by
    have hk (j : J) : δ * (Msmall j - msmall j) ≤ C * (∑ i, v i y) + F * R := by
      obtain ⟨x, hx, hxw⟩ := hmin j
      obtain ⟨a, ha, har⟩ := hrel x hx y hy
      have hc := weighted_deficit_comparison a M (fun i ↦ w i x) (fun i ↦ w i y)
        hδ.le ha (fun i ↦ (houter i x (hQ hx)).2) (fun i ↦ (houter i y (hQ hy)).2) har j
      rw [hxw] at hc
      apply le_trans _ hc
      exact mul_le_mul_of_nonneg_left (by linarith [(hlevels j).2.2]) hδ.le
    calc
      _ = ∑ j, δ * (Msmall j - msmall j) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : J, (C * (∑ i, v i y) + F * R) := Finset.sum_le_sum (fun j _ ↦ hk j)
      _ = (N * C) * (∑ i, v i y) + (N * F) * R := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hRr (mul_nonneg hN.le hF))
  have hdiff : (∑ j, d j) ≤ (∑ j, (M j - m j)) - ∑ j, (Msmall j - msmall j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [d]
    linarith [(hlevels j).1]
  exact hosc volume (euclideanBox B) (measurableSet_euclideanBox B) hQ0 hQfin v d r
    (∑ j, (Msmall j - msmall j)) (∑ j, (M j - m j)) hr hd
    (fun j ↦ (hv j).continuous.measurable) hvnonneg hmom hcomp hdiff
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.BallExtrema ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [MetricSpace E] [ProperSpace E]
public def ballUpper (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sSup (w '' closedBall z r)
public def ballLower (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sInf (w '' closedBall z r)
theorem ballLower_le_le_ballUpper {w : E → ℝ} (hw : Continuous w)
    {z x : E} {r : ℝ} (hx : x ∈ closedBall z r) :
    ballLower w z r ≤ w x ∧ w x ≤ ballUpper w z r := by
  exact ⟨csInf_le ((isCompact_closedBall z r).bddBelow_image hw.continuousOn)
      (mem_image_of_mem w hx),
    le_csSup ((isCompact_closedBall z r).bddAbove_image hw.continuousOn)
      (mem_image_of_mem w hx)⟩
theorem exists_ballUpper {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballUpper w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm (ballLower_le_le_ballUpper hw hx).2 ?_⟩
  apply csSup_le (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmax hy
theorem exists_ballLower {w : E → ℝ} (hw : Continuous w) (z : E) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x ∈ closedBall z r, w x = ballLower w z r := by
  have hne : (closedBall z r).Nonempty := ⟨z, by simp [hr]⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn hne hw.continuousOn
  refine ⟨x, hx, le_antisymm ?_ (ballLower_le_le_ballUpper hw hx).1⟩
  apply le_csInf (hne.image w)
  rintro a ⟨y, hy, rfl⟩
  exact hmin hy
theorem ball_extrema_mono {w : E → ℝ} (hw : Continuous w) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    ballLower w z s ≤ ballLower w z r ∧ ballUpper w z r ≤ ballUpper w z s := by
  obtain ⟨x, hx, hxw⟩ := exists_ballLower hw z hr
  obtain ⟨y, hy, hyw⟩ := exists_ballUpper hw z hr
  constructor
  · rw [← hxw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hx)).1
  · rw [← hyw]
    exact (ballLower_le_le_ballUpper hw (closedBall_subset_closedBall hrs hy)).2
public def familyOscillation {J : Type*} [Fintype J] (w : J → E → ℝ) (z : E) (r : ℝ) : ℝ :=
  ∑ j, (ballUpper (w j) z r - ballLower (w j) z r)
theorem familyOscillation_nonneg {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ familyOscillation w z r := by
  apply Finset.sum_nonneg
  intro j _
  obtain ⟨hlo, hhi⟩ := ballLower_le_le_ballUpper (hw j) (show z ∈ closedBall z r by simp [hr])
  linarith
theorem familyOscillation_mono {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    familyOscillation w z r ≤ familyOscillation w z s := by
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨hlo, hhi⟩ := ball_extrema_mono (hw j) z hr hrs
  linarith
theorem abs_sub_le_ball_oscillation {w : E → ℝ} (hw : Continuous w)
    {z x y : E} {r : ℝ} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |w x - w y| ≤ ballUpper w z r - ballLower w z r := by
  obtain ⟨hxl, hxu⟩ := ballLower_le_le_ballUpper hw hx
  obtain ⟨hyl, hyu⟩ := ballLower_le_le_ballUpper hw hy
  rw [abs_le]
  constructor <;> linarith
theorem familyOscillation_le_of_abs_le {J : Type*} [Fintype J]
    {w : J → E → ℝ} (hw : ∀ j, Continuous (w j)) (z : E) {r W : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ j x, x ∈ closedBall z r → |w j x| ≤ W) :
    familyOscillation w z r ≤ 2 * W * Fintype.card J := by
  calc
    _ ≤ ∑ _j : J, 2 * W := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨x, hx, hxw⟩ := exists_ballUpper (hw j) z hr
      obtain ⟨y, hy, hyw⟩ := exists_ballLower (hw j) z hr
      have hxu := (abs_le.mp (hbound j x hx)).2
      have hyl := (abs_le.mp (hbound j y hy)).1
      rw [← hxw, ← hyw]
      linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CenteredCube ===
section
open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def centeredCube (z : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) : Box ι where
  lower i := z i - r
  upper i := z i + r
  lower_lt_upper i := by linarith
omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_width (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) (i : ι) :
    (centeredCube z r hr).upper i - (centeredCube z r hr).lower i = 2 * r := by
  dsimp [centeredCube]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem centeredCube_center (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    cubeCenter (centeredCube z r hr) = z := by
  ext i
  change (z i - r + (z i + r)) / 2 = z i
  ring
omit [Nonempty ι] in
theorem closedBall_subset_centeredCube (z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    closedBall z r ⊆ euclideanBox (centeredCube z (2 * r) (by positivity)) := by
  have h := ball_subset_euclideanBox (centeredCube z (2 * r) (by positivity))
    (centeredCube_width z (by positivity))
  rw [centeredCube_center] at h
  exact (closedBall_subset_ball (by linarith : r < 2 * r)).trans h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace BoxIntegral
theorem half_ball_pair_lower
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r q C : ℝ, 0 < r ∧ r < 1 ∧ 0 < q ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K s : ℝ), 0 ≤ K → 0 ≤ s →
      ∀ (A : Fin 2 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : Fin 2 → EuclideanSpace ℝ ι → ℝ),
      (∀ j, ContDiff ℝ 2 (u j)) →
      (∀ j, ∀ x ∈ closedHalfBall v, 0 ≤ u j x) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A j x w)) →
      (∀ j, ∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A j x w) ≤ L * ‖w‖ ^ 2) →
      (∀ j, ∀ x ∈ openHalfBall v,
        ellipticTrace (A j) (u j) x ≤ 2 * K * lam * Fintype.card ι) →
      (∀ x ∈ closedHalfBall v, s * inner ℝ v x ≤ u 0 x + u 1 x) →
      ∃ j : Fin 2, ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        (q * s - C * K) * inner ℝ v x ≤ u j x := by
  classical
  obtain ⟨c, hc, hpair⟩ := weak_harnack_pair_lower (ι := ι) hlam hL
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let r : ℝ := 1 / (1024 * (d + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : 1024 * (d + 1) * r = 1 := by dsimp [r]; field_simp
  have hrsmall : r ≤ 1 / 1024 := by nlinarith [mul_pos hd hr]
  let H := 32 * d * r
  have hH : 0 < H := by dsimp [H]; positivity
  have hHsmall : H ≤ 1 / 8 := by dsimp [H]; nlinarith
  let a := L * d / (lam * r ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hae : a * (lam * r ^ 2) = L * d := div_mul_cancel₀ _ (by positivity)
  let P := a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2)
  have hP : 0 < P := by dsimp [P]; positivity
  let q := c / 8 * P
  let C := H ^ 2 * P + 1 / 2
  refine ⟨r, q, C, hr, by linarith, by dsimp [q]; positivity,
    by dsimp [C]; positivity, ?_⟩
  intro v hv K s hK hs A u hu hpos hlo hhi hLu hsum
  let z := (1 / 4 : ℝ) • v
  let B := centeredCube z (4 * r) (by positivity)
  have hz : ‖z‖ = 1 / 4 := by simp [z, norm_smul, hv]
  have hzv : inner ℝ v z = 1 / 4 := by simp [z, real_inner_smul_right, hv]
  have hcenter : cubeCenter B = z := centeredCube_center z (by positivity)
  have hheight (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      1 / 8 ≤ inner ℝ v x := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hinner := abs_real_inner_le_norm v (x - z)
    rw [hv, one_mul, inner_sub_right, hzv, abs_le] at hinner
    linarith [hinner.1]
  have hnorm (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) : ‖x‖ < 1 := by
    have hdist : ‖x - z‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hh := norm_add_le (x - z) z
    rw [sub_add_cancel] at hh
    linarith
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall z H) :
      x ∈ closedHalfBall v := ⟨(hnorm x hx).le, (by linarith [hheight x hx])⟩
  have hopen (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.ball z H) :
      x ∈ openHalfBall v :=
    ⟨hnorm x (Metric.ball_subset_closedBall hx), by linarith [hheight x (Metric.ball_subset_closedBall hx)]⟩
  have hrad : 8 * (Fintype.card ι : ℝ) * (4 * r) = H := by dsimp [H, d]; ring
  have hQ : euclideanBox B ⊆ Metric.closedBall z H := by
    have hh := euclideanBox_subset_closedBall B (by positivity : (0 : ℝ) ≤ 4 * r)
      (centeredCube_width z (by positivity))
    rw [hcenter] at hh
    apply hh.trans
    apply Metric.closedBall_subset_closedBall
    dsimp [H, d]
    nlinarith [mul_pos hd hr]
  obtain ⟨j, hj⟩ := hpair B (4 * r) K (s / 8) (by positivity) hK
    (centeredCube_width z (by positivity)) A u hu
    (fun j x hx => hpos j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hlo j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hhi j x (hclosed x (by simpa only [hcenter, hrad] using hx)))
    (fun j x hx => hLu j x (hopen x (by simpa only [hcenter, hrad] using hx)))
    (fun x hx => (by
      have hh := mul_le_mul_of_nonneg_left (hheight x (hQ hx)) hs
      exact (by nlinarith : s / 8 ≤ s * inner ℝ v x).trans (hsum x (hclosed x (hQ hx)))))
  let l := max (c * (s / 8) - K * H ^ 2) 0
  have hl : 0 ≤ l := le_max_right _ _
  have hinner : ∀ x ∈ Metric.closedBall z (2 * r), l ≤ u j x := by
    intro x hx
    have hxQ : x ∈ euclideanBox B := by
      have hh := closedBall_subset_centeredCube z (by positivity : (0 : ℝ) < 2 * r) hx
      convert hh using 1 ; simp only [B]; congr 2 ; ring
    apply max_le
    · simpa only [hrad] using hj x hxQ
    · exact hpos j x (hclosed x (hQ hxQ))
  have hhopf := half_ball_hopf_lower v hv (A j) (hu j) ha.le
    (by norm_num : (0 : ℝ) < 1 / 4) (le_refl _) hr (by linarith)
    hl hK hlam (by simpa only [finrank_euclideanSpace] using (by nlinarith [hae] : L * d ≤ 2 * a * lam * r ^ 2))
    (hpos j) (hlo j) (hhi j)
    (by simpa only [finrank_euclideanSpace] using hLu j) hinner
  refine ⟨j, ?_⟩
  intro x hx ht
  have hcoeff : q * s - C * K ≤ l * a * (1 / 4) * Real.exp (-a * (1 / 4) ^ 2) - 2 * K * (1 / 4) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_left (c * (s / 8) - K * H ^ 2) 0) hP.le
    dsimp only [q, C, l, P] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff ht).trans (hhopf x hx ht)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Slope ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section LinearHeight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem gradient_linear_height (v : E) : gradient (fun x => inner ℝ v x) = fun _ => v := by
  funext x
  change (toDual ℝ E).symm (fderiv ℝ (toDual ℝ E v) x) = v
  rw [(toDual ℝ E v).fderiv]
  exact (toDual ℝ E).symm_apply_apply v
theorem ellipticTrace_linear_height (A : E → E →L[ℝ] E) (v x : E) :
    ellipticTrace A (fun y => inner ℝ v y) x = 0 := by
  unfold ellipticTrace
  rw [gradient_linear_height]
  simp
theorem ellipticTrace_sub_linear_height (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => u y - m * inner ℝ v y) x = ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have he : (fun y => u y - m * inner ℝ v y) = fun y => u y + (-m) • inner ℝ v y := by
    funext y; simp [sub_eq_add_neg]
  rw [he, ellipticTrace_add_smul A hu hh, ellipticTrace_linear_height]
  ring
theorem ellipticTrace_linear_height_sub (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (v : E) (m : ℝ) (x : E) :
    ellipticTrace A (fun y => m * inner ℝ v y - u y) x = -ellipticTrace A u x := by
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ E v).contDiff
  have hn : ContDiff ℝ 2 (fun y => (0 : ℝ) - u y) := contDiff_const.sub hu
  have he : (fun y => m * inner ℝ v y - u y) = fun y => (0 - u y) + m • inner ℝ v y := by
    funext y; simp only [smul_eq_mul]; ring
  rw [he, ellipticTrace_add_smul A hn hh, ellipticTrace_linear_height,
    ellipticTrace_const_sub A hu]
  ring
end LinearHeight
theorem boundary_slope_contraction
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ r θ C : ℝ, 0 < r ∧ r < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (K m M : ℝ), 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K ∧
        ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  classical
  obtain ⟨r, q, C, hr, hr1, hq, hC, hpair⟩ := half_ball_pair_lower (ι := ι) hlam hL
  let θ := min q (1 / 2)
  have ht : 0 < θ := lt_min hq (by norm_num)
  have htq : θ ≤ q := min_le_left _ _
  have ht1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r, θ, C, hr, hr1, ht, ht1, hC, ?_⟩
  intro v hv K m M hK hmM A u hu hbound hlo hhi hLu
  let w : Fin 2 → EuclideanSpace ℝ ι → ℝ :=
    ![fun x => u x - m * inner ℝ v x, fun x => M * inner ℝ v x - u x]
  have hh : ContDiff ℝ 2 (fun y => inner ℝ v y) := (toDual ℝ (EuclideanSpace ℝ ι) v).contDiff
  have hw (j : Fin 2) : ContDiff ℝ 2 (w j) := by
    fin_cases j
    · exact hu.sub (contDiff_const.mul hh)
    · exact (contDiff_const.mul hh).sub hu
  have hwpos (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) : 0 ≤ w j x := by
    have hh := hbound x hx
    fin_cases j <;> dsimp [w] <;> linarith
  have hweq (j : Fin 2) (x : EuclideanSpace ℝ ι) (hx : x ∈ openHalfBall v) :
      ellipticTrace A (w j) x ≤ 2 * K * lam * Fintype.card ι := by
    have hh := abs_le.mp (hLu x hx)
    fin_cases j
    · change ellipticTrace A (fun y => u y - m * inner ℝ v y) x ≤ _
      rw [ellipticTrace_sub_linear_height A hu]
      exact hh.2
    · change ellipticTrace A (fun y => M * inner ℝ v y - u y) x ≤ _
      rw [ellipticTrace_linear_height_sub A hu]
      linarith
  obtain ⟨j, hj⟩ := hpair v hv K (M - m) hK (sub_nonneg.mpr hmM)
    (fun _ => A) w hw hwpos (fun _ => hlo) (fun _ => hhi) hweq
    (fun x _ => by dsimp [w]; ring_nf; rfl)
  let δ := max (θ * (M - m) - C * K) 0
  have hd0 : 0 ≤ δ := le_max_right _ _
  have hdW : δ ≤ M - m := by
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right ht1.le (sub_nonneg.mpr hmM)
      nlinarith [mul_nonneg hC.le hK]
    · linarith
  have hdcore : θ * (M - m) - C * K ≤ δ := le_max_left _ _
  have hsmall (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      x ∈ closedHalfBall v := ⟨hx.trans hr1.le, htx⟩
  have hraise (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ r) (htx : 0 ≤ inner ℝ v x) :
      δ * inner ℝ v x ≤ w j x := by
    by_cases hcore : 0 ≤ θ * (M - m) - C * K
    · have hd : δ = θ * (M - m) - C * K := max_eq_left hcore
      rw [hd]
      apply le_trans _ (hj x hx htx)
      apply mul_le_mul_of_nonneg_right _ htx
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right htq (sub_nonneg.mpr hmM)) _
    · have hd : δ = 0 := max_eq_right (le_of_not_ge hcore)
      rw [hd, zero_mul]
      exact hwpos j x (hsmall x hx htx)
  fin_cases j
  · refine ⟨m + δ, M, by linarith, by linarith, le_refl _, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
  · refine ⟨m, M - δ, le_refl _, by linarith, by linarith, by nlinarith, ?_⟩
    intro x hx htx
    have hb := hbound x (hsmall x hx htx)
    have hh := hraise x hx htx
    dsimp [w] at hh
    constructor <;> nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Quotient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def boundaryQuotientSet (v : E) (u : E → ℝ) (r : ℝ) : Set ℝ :=
  (fun x => u x / inner ℝ v x) '' {x | ‖x‖ ≤ r ∧ 0 < inner ℝ v x}
public def boundarySlopeInf (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sInf (boundaryQuotientSet v u r)
public def boundarySlopeSup (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sSup (boundaryQuotientSet v u r)
public def boundarySlopeOsc (v : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  boundarySlopeSup v u r - boundarySlopeInf v u r
theorem boundaryQuotientSet_nonempty (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r : ℝ} (hr : 0 < r) : (boundaryQuotientSet v u r).Nonempty := by
  refine ⟨u (r • v) / inner ℝ v (r • v), r • v, ?_, rfl⟩
  constructor
  · simp [norm_smul, hv, abs_of_pos hr]
  · simpa [real_inner_smul_right, hv] using hr
theorem boundaryQuotientSet_mono (v : E) (u : E → ℝ) {r R : ℝ} (hrR : r ≤ R) :
    boundaryQuotientSet v u r ⊆ boundaryQuotientSet v u R := by
  rintro t ⟨x, hx, rfl⟩
  exact ⟨x, ⟨hx.1.trans hrR, hx.2⟩, rfl⟩
theorem boundaryQuotientSet_bounds (v : E) (u : E → ℝ) {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ t ∈ boundaryQuotientSet v u r, m ≤ t ∧ t ≤ M := by
  rintro t ⟨x, hx, rfl⟩
  have h := hb x hx.1 hx.2.le
  exact ⟨(le_div_iff₀ hx.2).mpr h.1, (div_le_iff₀ hx.2).mpr h.2⟩
theorem boundarySlope_extrema_bounds (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    m ≤ boundarySlopeInf v u r ∧ boundarySlopeInf v u r ≤ boundarySlopeSup v u r ∧
      boundarySlopeSup v u r ≤ M := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  refine ⟨le_csInf hne (fun t ht => (hs t ht).1), ?_, csSup_le hne (fun t ht => (hs t ht).2)⟩
  obtain ⟨t, ht⟩ := hne
  exact (csInf_le hbelow ht).trans (le_csSup habove ht)
theorem boundarySlope_pointwise_bounds (v : E) (u : E → ℝ)
    {r m M : ℝ}
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      boundarySlopeInf v u r * inner ℝ v x ≤ u x ∧
        u x ≤ boundarySlopeSup v u r * inner ℝ v x := by
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u r) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u r) := ⟨M, fun t ht => (hs t ht).2⟩
  intro x hx ht
  obtain he | he := ht.eq_or_lt
  · have hh := hb x hx ht
    simp only [← he, mul_zero] at hh ⊢
    exact hh
  · have hm : u x / inner ℝ v x ∈ boundaryQuotientSet v u r := ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨(le_div_iff₀ he).mp (csInf_le hbelow hm), (div_le_iff₀ he).mp (le_csSup habove hm)⟩
theorem boundarySlopeOsc_mono (v : E) (hv : ‖v‖ = 1) (u : E → ℝ)
    {r R m M : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeOsc v u r ≤ boundarySlopeOsc v u R := by
  have hne := boundaryQuotientSet_nonempty v hv u hr
  have hs := boundaryQuotientSet_bounds v u hb
  have hbelow : BddBelow (boundaryQuotientSet v u R) := ⟨m, fun t ht => (hs t ht).1⟩
  have habove : BddAbove (boundaryQuotientSet v u R) := ⟨M, fun t ht => (hs t ht).2⟩
  have hsub := boundaryQuotientSet_mono v u hrR
  have hsup : boundarySlopeSup v u r ≤ boundarySlopeSup v u R :=
    csSup_le hne (fun t ht => le_csSup habove (hsub ht))
  have hinf : boundarySlopeInf v u R ≤ boundarySlopeInf v u r :=
    le_csInf hne (fun t ht => csInf_le hbelow (hsub ht))
  exact sub_le_sub hsup hinf
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
theorem ellipticTrace_slope_rescale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (R • y)) (fun y => R⁻¹ * u (R • y)) x =
      R * ellipticTrace A u (R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (R • y)) := hu.comp (contDiff_id.const_smul R)
  have hs := ellipticTrace_smul (fun y => A (R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu (0 : E) R x
  simp only [rescalePoint, zero_add] at he
  rw [he]
  field_simp
theorem boundary_slope_contraction_scaled
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ ρ θ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (R K m M : ℝ), 0 < R → 0 ≤ K → m ≤ M →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x, ‖x‖ ≤ R → 0 ≤ inner ℝ v x → ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x, ‖x‖ < R → 0 < inner ℝ v x → |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∃ m' M' : ℝ, m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧
        M' - m' ≤ (1 - θ) * (M - m) + C * K * R ∧
        ∀ x, ‖x‖ ≤ ρ * R → 0 ≤ inner ℝ v x →
          m' * inner ℝ v x ≤ u x ∧ u x ≤ M' * inner ℝ v x := by
  obtain ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, hstep⟩ := boundary_slope_contraction (ι := ι) hlam hL
  refine ⟨ρ, θ, C, hρ, hρ1, ht, ht1, hC, ?_⟩
  intro v hv R K m M hR hK hmM A u hu hbound hlo hhi hLu
  let ur := fun x : EuclideanSpace ℝ ι => R⁻¹ * u (R • x)
  have hur : ContDiff ℝ 2 ur := contDiff_const.mul (hu.comp (contDiff_id.const_smul R))
  have hnorm (x : EuclideanSpace ℝ ι) : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hheight (x : EuclideanSpace ℝ ι) : inner ℝ v (R • x) = R * inner ℝ v x :=
    real_inner_smul_right _ _ _
  have hclosed (x : EuclideanSpace ℝ ι) (hx : x ∈ closedHalfBall v) :
      ‖R • x‖ ≤ R ∧ 0 ≤ inner ℝ v (R • x) := by
    rw [hnorm, hheight]
    exact ⟨by nlinarith [hx.1], mul_nonneg hR.le hx.2⟩
  obtain ⟨m', M', hml, hmM', hMu, hwidth, hnew⟩ := hstep v hv (K * R) m M
    (mul_nonneg hK hR.le) hmM (fun x => A (R • x)) ur hur
    (fun x hx => by
      have hh := hbound (R • x) (hclosed x hx).1 (hclosed x hx).2
      rw [hheight] at hh
      dsimp [ur]
      constructor
      · have h := mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ m R, hR.ne'] using h
      · have h := mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr hR.le)
        simpa [← mul_assoc, mul_right_comm R⁻¹ M R, hR.ne'] using h)
    (fun x hx => hlo (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => hhi (R • x) (hclosed x hx).1 (hclosed x hx).2)
    (fun x hx => by
      have hh := hLu (R • x) (by rw [hnorm]; nlinarith [hx.1])
        (by rw [hheight]; exact mul_pos hR hx.2)
      rw [ellipticTrace_slope_rescale _ hu hR.ne', abs_mul, abs_of_pos hR]
      nlinarith)
  refine ⟨m', M', hml, hmM', hMu, by nlinarith [hwidth], ?_⟩
  intro x hx htx
  have hy : ‖R⁻¹ • x‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by nlinarith)
  have hty : 0 ≤ inner ℝ v (R⁻¹ • x) := by
    rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hR.le) htx
  have hh := hnew (R⁻¹ • x) hy hty
  dsimp [ur] at hh
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, real_inner_smul_right] at hh
  constructor
  · have h := mul_le_mul_of_nonneg_left hh.1 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R m'] using h
  · have h := mul_le_mul_of_nonneg_left hh.2 hR.le
    simpa [← mul_assoc, hR.ne', mul_comm R M'] using h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem exists_oscillation_exponent {ρ θ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ max ρ θ < ρ ^ α := by
  have hc : ContinuousAt (fun α : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_const_rpow hρ.ne'
  have he : ∀ᶠ α : ℝ in 𝓝 0, max ρ θ < ρ ^ α :=
    hc.eventually (lt_mem_nhds (by simpa only [Real.rpow_zero] using max_lt hρ1 hθ1))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  let α := min (r / 2) (1 / 2)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  refine ⟨α, hα, lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hα]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
theorem geometric_inhomogeneous_bound {ρ θ q B C : ℝ}
    (hρ : 0 ≤ ρ) (hρq : ρ ≤ q) (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hsize : θ * C + B ≤ C * q) (ω : ℕ → ℝ) (hstart : ω 0 ≤ C)
    (hstep : ∀ k, ω (k + 1) ≤ θ * ω k + B * ρ ^ k) :
    ∀ k, ω k ≤ C * q ^ k := by
  intro k
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
      calc
        ω (k + 1) ≤ θ * ω k + B * ρ ^ k := hstep k
        _ ≤ θ * (C * q ^ k) + B * q ^ k := add_le_add
          (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρq k) hB)
        _ = (θ * C + B) * q ^ k := by ring
        _ ≤ (C * q) * q ^ k := mul_le_mul_of_nonneg_right hsize (pow_nonneg (hρ.trans hρq) k)
        _ = C * q ^ (k + 1) := by rw [pow_succ]; ring
theorem exists_geometric_radius {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, ρ ^ (k + 1) < r ∧ r ≤ ρ ^ k := by
  have ht : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1
  have hex : ∃ k : ℕ, ρ ^ k < r := (ht.eventually (gt_mem_nhds hr)).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have hs := Nat.find_spec hex
    rw [hn, pow_zero] at hs
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨k, ?_, ?_⟩
  · simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (by omega))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.HolderDecay ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem holder_decay_of_oscillation_contraction {ρ θ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∃ C > 0, ∀ ω : ℝ → ℝ, ω 1 ≤ A →
        (∀ r s, 0 < r → r ≤ s → s ≤ 1 → ω r ≤ ω s) →
        (∀ r, 0 < r → r ≤ 1 → ω (ρ * r) ≤ θ * ω r + B * r) →
        ∀ r, 0 < r → r ≤ 1 → ω r ≤ C * r ^ α := by
  obtain ⟨α, hα, hα1, hgap⟩ := exists_oscillation_exponent hρ hρ1 hθ1
  let q := ρ ^ α
  have hq : 0 < q := Real.rpow_pos_of_pos hρ _
  have hρq : ρ ≤ q := (le_max_left _ _).trans hgap.le
  have hθq : θ < q := (le_max_right _ _).trans_lt hgap
  refine ⟨α, hα, hα1, ?_⟩
  intro A B hA hB
  let D := A + B / (q - θ) + 1
  have hdiv : 0 ≤ B / (q - θ) := div_nonneg hB (sub_nonneg.mpr hθq.le)
  have hD : 0 < D := by dsimp [D]; linarith
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ D * (q - θ) := (div_le_iff₀ (sub_pos.mpr hθq)).mp (by
    dsimp [D]
    linarith)
  have hsize : θ * D + B ≤ D * q := by nlinarith
  refine ⟨D / q, div_pos hD hq, ?_⟩
  intro ω hstart hmono hstep
  have hseq : ∀ k : ℕ, ω (ρ ^ k) ≤ D * q ^ k := by
    apply geometric_inhomogeneous_bound hρ.le hρq hθ hB hsize
      (fun k ↦ ω (ρ ^ k))
    · simpa using hstart.trans hAD
    · intro k
      have hs := hstep (ρ ^ k) (pow_pos hρ k) (pow_le_one₀ hρ.le hρ1.le)
      simpa only [pow_succ, mul_comm (ρ ^ k) ρ] using hs
  have hpowers (k : ℕ) : (ρ ^ k) ^ α = q ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Real.mul_rpow (pow_nonneg hρ.le k) hρ.le, ih, pow_succ]
  intro r hr hr1
  obtain ⟨k, hklo, hkhi⟩ := exists_geometric_radius hρ hρ1 hr hr1
  have hpow : q ^ k * q ≤ r ^ α := by
    have h := Real.rpow_le_rpow (pow_nonneg hρ.le (k + 1)) hklo.le hα.le
    rwa [hpowers, pow_succ] at h
  calc
    ω r ≤ ω (ρ ^ k) := hmono r (ρ ^ k) hr hkhi (pow_le_one₀ hρ.le hρ1.le)
    _ ≤ D * q ^ k := hseq k
    _ ≤ D * (r ^ α / q) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mpr hpow) hD.le
    _ = (D / q) * r ^ α := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
theorem boundary_quotient_holder_oscillation
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → boundarySlopeOsc v u r ≤ C * r ^ α := by
  obtain ⟨ρ, θ, D, hρ, hρ1, ht, ht1, hD, hstep⟩ := boundary_slope_contraction_scaled (ι := ι) hlam hL
  obtain ⟨α, hα, hα1, hholder⟩ := holder_decay_of_oscillation_contraction hρ hρ1
    (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ < 1)
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder (M - m) (D * K) (sub_nonneg.mpr hmM) (mul_nonneg hD.le hK)
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu
  have hb (r : ℝ) (hr1 : r ≤ 1) : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x :=
    fun x hx htx => hbound x ⟨hx.trans hr1, htx⟩
  apply hCbound (boundarySlopeOsc v u)
  · have hh := boundarySlope_extrema_bounds v hv u (by norm_num : (0 : ℝ) < 1) (hb 1 le_rfl)
    dsimp [boundarySlopeOsc]
    linarith [hh.1, hh.2.2]
  · intro r s hr hrs hs1
    exact boundarySlopeOsc_mono v hv u hr hrs (hb s hs1)
  · intro r hr hr1
    have hext := boundarySlope_extrema_bounds v hv u hr (hb r hr1)
    obtain ⟨m', M', _, _, _, hwidth, hnew⟩ := hstep v hv r K
      (boundarySlopeInf v u r) (boundarySlopeSup v u r) hr hK hext.2.1 A u hu
      (boundarySlope_pointwise_bounds v u (hb r hr1))
      (fun x hx ht => hlo x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hhi x ⟨hx.trans hr1, ht⟩)
      (fun x hx ht => hLu x ⟨hx.trans_le hr1, ht⟩)
    have hext' := boundarySlope_extrema_bounds v hv u (mul_pos hρ hr) hnew
    dsimp [boundarySlopeOsc] at *
    nlinarith [hext'.1, hext'.2.2]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Holder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_normal_derivative_between
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ = 1) (u : E → ℝ) (hu : DifferentiableAt ℝ u 0)
    {r m M : ℝ} (hr : 0 < r)
    (hb : ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) :
    boundarySlopeInf v u r ≤ fderiv ℝ u 0 v ∧ fderiv ℝ u 0 v ≤ boundarySlopeSup v u r := by
  have hb0 := hb 0 (by simpa using hr.le) (by simp)
  simp only [inner_zero_right, mul_zero] at hb0
  have hu0 : u 0 = 0 := le_antisymm hb0.2 hb0.1
  have hd : HasDerivAt (fun t : ℝ => u (t • v)) (fderiv ℝ u 0 v) 0 := by
    have hf : HasFDerivAt u (fderiv ℝ u 0) (id (0 : ℝ) • v) := by simpa using hu.hasFDerivAt
    simpa using! hf.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hlim : Tendsto (fun t : ℝ => u (t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u 0 v)) := by
    simpa [hu0, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (t • v) / t ∈ Icc (boundarySlopeInf v u r) (boundarySlopeSup v u r) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht htr
    have ht0 : 0 < t := ht
    have hn : ‖t • v‖ ≤ r := by simp [norm_smul, hv, abs_of_pos ht0]; exact htr.le
    have hh : inner ℝ v (t • v) = t := by simp [real_inner_smul_right, hv]
    have hpoint := boundarySlope_pointwise_bounds v u hb (t • v) hn (by rw [hh]; exact ht0.le)
    rw [hh] at hpoint
    exact ⟨(le_div_iff₀ ht0).mpr hpoint.1, (div_le_iff₀ ht0).mpr hpoint.2⟩
  exact isClosed_Icc.mem_of_tendsto hlim hev
theorem boundary_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_quotient_holder_oscillation (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu r hr hr1 x hx ht
  have hb : ∀ y, ‖y‖ ≤ r → 0 ≤ inner ℝ v y →
      m * inner ℝ v y ≤ u y ∧ u y ≤ M * inner ℝ v y :=
    fun y hy hty => hbound y ⟨hy.trans hr1, hty⟩
  have hpoint := boundarySlope_pointwise_bounds v u hb x hx ht
  have hderiv := boundary_normal_derivative_between v hv u
    (hu.differentiable (by norm_num) 0) hr hb
  have hlow := mul_le_mul_of_nonneg_right hderiv.1 ht
  have hhigh := mul_le_mul_of_nonneg_right hderiv.2 ht
  have herror : |u x - (fderiv ℝ u 0 v) * inner ℝ v x| ≤
      boundarySlopeOsc v u r * inner ℝ v x := by
    rw [abs_le]
    dsimp [boundarySlopeOsc]
    constructor <;> nlinarith [hpoint.1, hpoint.2]
  exact herror.trans (mul_le_mul_of_nonneg_right (hCbound v hv A u hu hbound hlo hhi hLu r hr hr1) ht)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Translate ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem ellipticTrace_slope_rescale_center (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    ellipticTrace (fun y => A (z + R • y)) (fun y => R⁻¹ * u (z + R • y)) x =
      R * ellipticTrace A u (z + R • x) := by
  have hh : ContDiff ℝ 2 (fun y : E => u (z + R • y)) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hs := ellipticTrace_smul (fun y => A (z + R • y)) hh R⁻¹ x
  simp only [smul_eq_mul] at hs
  rw [hs]
  have he := ellipticTrace_rescalePoint A hu z R x
  change ellipticTrace (fun y => A (z + R • y)) (fun y => u (z + R • y)) x = _ at he
  rw [he]
  change R⁻¹ * (R ^ 2 * ellipticTrace A u (z + R • x)) = _
  field_simp
omit [FiniteDimensional ℝ E] in
theorem fderiv_slope_rescale_center {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z : E) {R : ℝ} (hR : R ≠ 0) (x w : E) :
    fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x w = fderiv ℝ u (z + R • x) w := by
  have hd := (((hu.differentiable (by norm_num) (z + R • x)).hasFDerivAt.comp x
    (hasFDerivAt_rescalePoint z R x)).const_smul R⁻¹).fderiv
  change fderiv ℝ (fun y => R⁻¹ * u (z + R • y)) x = _ at hd
  rw [hd]
  simp [smul_smul, hR]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
theorem boundary_centered_first_order_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u x - (fderiv ℝ u z v) * inner ℝ v x| ≤ C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z hz hzv
  let w := fun y => (1 / 2 : ℝ)⁻¹ * u (z + (1 / 2 : ℝ) • y)
  let Az := fun y => A (z + (1 / 2 : ℝ) • y)
  have hw : ContDiff ℝ 2 w :=
    contDiff_const.mul (hu.comp (contDiff_const.add (contDiff_id.const_smul _)))
  have hh (y : EuclideanSpace ℝ ι) : inner ℝ v (z + (1 / 2 : ℝ) • y) = inner ℝ v y / 2 := by
    rw [inner_add_right, hzv, real_inner_smul_right]; ring
  have hn (y : EuclideanSpace ℝ ι) (hy : ‖y‖ ≤ 1) : ‖z + (1 / 2 : ℝ) • y‖ < 1 := by
    have hb := norm_add_le z ((1 / 2 : ℝ) • y)
    rw [norm_smul] at hb
    norm_num at hb
    linarith
  have hclosed (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ closedHalfBall v :=
    ⟨(hn y hy.1).le, by rw [hh]; exact div_nonneg hy.2 (by norm_num)⟩
  have hopen (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      z + (1 / 2 : ℝ) • y ∈ openHalfBall v :=
    ⟨hn y hy.1.le, by rw [hh]; exact div_pos hy.2 (by norm_num)⟩
  have hwb (y : EuclideanSpace ℝ ι) (hy : y ∈ closedHalfBall v) :
      m * inner ℝ v y ≤ w y ∧ w y ≤ M * inner ℝ v y := by
    have hb := hbound _ (hclosed y hy)
    rw [hh] at hb
    dsimp [w]
    norm_num
    constructor <;> nlinarith [hb.1, hb.2]
  have hwL (y : EuclideanSpace ℝ ι) (hy : y ∈ openHalfBall v) :
      |ellipticTrace Az w y| ≤ 2 * K * lam * Fintype.card ι := by
    have ht := ellipticTrace_slope_rescale_center A hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) y
    change ellipticTrace Az w y = _ at ht
    rw [ht, abs_mul]
    norm_num
    have hb := hLu _ (hopen y hy)
    nlinarith [abs_nonneg (ellipticTrace A u (z + (1 / 2 : ℝ) • y))]
  have hD : fderiv ℝ w 0 v = fderiv ℝ u z v := by
    simpa only [smul_zero, add_zero] using
      fderiv_slope_rescale_center hu z (by norm_num : (1 / 2 : ℝ) ≠ 0) 0 v
  have hresult := hCbound v hv Az w hw hwb
    (fun y hy => hlo _ (hclosed y hy)) (fun y hy => hhi _ (hclosed y hy)) hwL
  intro r hr hr1 x hx htx
  let y := (2 : ℝ) • (x - z)
  have hyn : ‖y‖ ≤ r := by dsimp [y]; rw [norm_smul]; norm_num; linarith
  have hyh : inner ℝ v y = 2 * inner ℝ v x := by
    dsimp [y]; rw [real_inner_smul_right, inner_sub_right, hzv]; ring
  have hypos : 0 ≤ inner ℝ v y := by rw [hyh]; positivity
  have hypoint : z + (1 / 2 : ℝ) • y = x := by dsimp [y]; module
  have hb := hresult r hr hr1 y hyn hypos
  rw [hD, hyh] at hb
  dsimp [w] at hb
  rw [hypoint] at hb
  norm_num at hb
  have he : 2 * u x - (fderiv ℝ u z) v * (2 * inner ℝ v x) =
      2 * (u x - (fderiv ℝ u z) v * inner ℝ v x) := by ring
  rw [he, abs_mul] at hb
  norm_num at hb
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
theorem boundary_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_first_order_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hmM hK
  obtain ⟨C, hC, hCbound⟩ := hholder m M K hmM hK
  refine ⟨2 * C * (4 : ℝ) ^ α, by positivity, ?_⟩
  intro v hv A u hu hbound hlo hhi hLu z z' hz hz' hvz hvz'
  by_cases he : z = z'
  · subst z'
    simp [Real.zero_rpow hα.ne']
  let d := ‖z - z'‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdsmall : d ≤ 1 / 4 := (norm_sub_le z z').trans (by linarith)
  let x := z + d • v
  have hheight : inner ℝ v x = d := by simp [x, inner_add_right, hvz, real_inner_smul_right, hv]
  have hnorm : ‖x - z‖ ≤ (4 * d) / 2 := by
    have heq : x - z = d • v := by dsimp [x]; abel
    rw [heq, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd]
    linarith
  have hnorm' : ‖x - z'‖ ≤ (4 * d) / 2 := by
    have heq : x - z' = (z - z') + d • v := by dsimp [x]; abel
    rw [heq]
    have hn := norm_add_le (z - z') (d • v)
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hd] at hn
    dsimp [d] at *
    linarith
  have hfirst := hCbound v hv A u hu hbound hlo hhi hLu z (by linarith) hvz
    (4 * d) (by positivity) (by linarith) x hnorm (by rw [hheight]; exact hd.le)
  have hsecond := hCbound v hv A u hu hbound hlo hhi hLu z' (by linarith) hvz'
    (4 * d) (by positivity) (by linarith) x hnorm' (by rw [hheight]; exact hd.le)
  rw [hheight] at hfirst hsecond
  have htriangle := abs_sub_le (u x - fderiv ℝ u z' v * d) 0 (u x - fderiv ℝ u z v * d)
  have hid : (u x - fderiv ℝ u z' v * d) - (u x - fderiv ℝ u z v * d) =
      (fderiv ℝ u z v - fderiv ℝ u z' v) * d := by ring
  rw [hid, abs_mul, abs_of_pos hd] at htriangle
  simp only [sub_zero, zero_sub, abs_neg] at htriangle
  have hdiv : |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith
  calc
    |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ 2 * C * (4 * d) ^ α := hdiv
    _ = (2 * C * (4 : ℝ) ^ α) * ‖z - z'‖ ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hd.le]
      dsimp [d]
      ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_near_compact {K : Set E} (hK : IsCompact K)
    {f : E → F} {k : ℕ} (hf : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∃ g : E → F, ContDiff ℝ k g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U : Set E := {x | ContDiffAt ℝ k f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ k f x from hx).eventually (by simp)
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hf (k := (k : ℕ∞))
  refine ⟨fun x => χ x • f x, OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero
    (fun x hx => (show ContDiffAt ℝ k f x from hx).contDiffWithinAt), ?_⟩
  intro x hx
  filter_upwards [hχone x hx] with y hy
  simp only [hy, one_smul]
theorem ellipticTrace_congr_germ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : ellipticTrace A f x = ellipticTrace A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [ellipticTrace, hgrad.fderiv_eq (𝕜 := ℝ)]
theorem boundary_normal_holder_local
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ m M K : ℝ, m ≤ M → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (u : EuclideanSpace ℝ ι → ℝ),
      (∀ x ∈ closedHalfBall v, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ closedHalfBall v, m * inner ℝ v x ≤ u x ∧ u x ≤ M * inner ℝ v x) →
      (∀ x ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) →
      (∀ x ∈ closedHalfBall v, ∀ w, inner ℝ w (A x w) ≤ L * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall v, |ellipticTrace A u x| ≤ 2 * K * lam * Fintype.card ι) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u z v - fderiv ℝ u z' v| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hbound⟩ := boundary_normal_holder (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro m M K hm hK
  obtain ⟨C, hC, hbound⟩ := hbound m M K hm hK
  refine ⟨C, hC, ?_⟩
  intro v hv A u hu hb hlo hhi hLu z z' hz hz' hvz hvz'
  have hc : IsCompact (closedHalfBall v) := by
    have he : closedHalfBall v = Metric.closedBall 0 1 ∩ {x | 0 ≤ inner ℝ v x} := by
      ext x
      simp [closedHalfBall, Metric.mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_extension_near_compact hc hu
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  rw [← (hgu z hzmem).fderiv_eq (𝕜 := ℝ), ← (hgu z' hzmem').fderiv_eq (𝕜 := ℝ)]
  apply hbound v hv A g hg _ hlo hhi _ z z' hz hz' hvz hvz'
  · intro x hx
    rw [(hgu x hx).eq_of_nhds]
    exact hb x hx
  · intro x hx
    rw [ellipticTrace_congr_germ A (hgu x ⟨hx.1.le, hx.2.le⟩)]
    exact hLu x hx
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ComparisonLocal ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionHessian_congr_germ {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hfg : f =ᶠ[𝓝 x] g) : quaternionHessian e f x = quaternionHessian e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (coordinateVector i) (coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (coordinateVector i) (coordinateVector j))
  rw [hD]
theorem exists_contDiff_extension_near_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩
theorem quaternionHessian_gap_posDef_of_barrier_at {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx : (f' x + (-1 : ℝ) • g' x) + ε • r' x =
        (f x + (-1 : ℝ) • g x) + ε • r x := heq.self_of_nhds
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r' x)).PosDef := by
    rwa [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hreq]
  have hh := quaternionHessian_gap_posDef_of_barrier hf' hg' hr' hε hR hm
  simpa only [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hgeq,
    quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hfeq] using hh
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ContinuousComparison ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionic_dirichlet_comparison_continuous_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := quaternionHessian_gap_posDef_of_barrier_at
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.LinearAlgebra.Moore.complexify, OAI.LinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.LinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem quaternionic_dirichlet_comparison_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_continuous_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr hfc hgc
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
theorem quaternionic_dirichlet_uniqueness_continuous_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hf hg hr hfc hgc hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_continuous_lattice hn e b hC hg hf hr hgc hfc hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx
end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.DirichletComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
theorem slots_hessian_gap {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef := by
  let F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef e (OAI.Analysis.PDE.Dirichlet.realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap e (-OAI.Analysis.PDE.Dirichlet.realHessian F x) = -OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x := by
    rw [← neg_one_smul ℝ (OAI.Analysis.PDE.Dirichlet.realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x + (-1 : ℝ) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x +
        ε • OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x := by
    dsimp only [F]
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e (hf.add (hg.const_smul (-1 : ℝ))) hr,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hf hg]
  have hgap : OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x =
      -OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x + ε • OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x := by
    rw [hHF]; simp only [neg_one_smul]; abel
  rw [hgap, OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)
theorem slots_hessian_gap_at {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx := heq.self_of_nhds
    dsimp only at heqx
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r' x)).PosDef := by
    rwa [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hreq]
  have hh := slots_hessian_gap e hf' hg' hr' hε hR hm
  simpa only [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hgeq, OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hfeq] using hh
theorem slots_dirichlet_comparison_representatives {n s : ℕ} (hn : 1 ≤ n)
    (e : Fin s → Quaternion ℝ) {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef)
    (hdet : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := OAI.Analysis.PDE.Dirichlet.localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := slots_hessian_gap_at e
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : OAI.Analysis.PDE.Dirichlet.quaternionHessian e g y ≠ OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hrr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.LinearAlgebra.Moore.complexify, OAI.LinearAlgebra.Moore.quaternionMatrix] at hrr
      have hlt := OAI.LinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x) (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 := le_of_tendsto ht
    (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle
theorem slots_dirichlet_comparison_lattice {n s : ℕ} (hn : 1 ≤ n)
    (slots : Fin s → Quaternion ℝ)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x)).PosDef)
    (hdet : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x) ≤
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact slots_dirichlet_comparison_representatives hn slots (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b)
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr.continuous) Set.inter_subset_right hf hg hr hfc hgc
    (fun x hx => OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ => hrper.representative x) (fun x _ => hfper.representative x)
    (fun x _ => hgper.representative x) hrpos hfpos hdet hbd
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder
theorem quaternionHessian_linear_combination_at {n s : ℕ} (slots : Fin s → Quaternion ℝ)
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => a * f y + b * g y) x =
      a • OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x + b • OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x := by
  obtain ⟨f', hf', hfeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hg
  have heq : (fun y => a * f' y + b * g' y) =ᶠ[𝓝 x] (fun y => a * f y + b * g y) := by
    filter_upwards [hfeq, hgeq] with y hy hz
    rw [hy, hz]
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots heq]
  simp only [← smul_eq_mul]
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul slots (hf'.const_smul a) hg',
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul slots hf', OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots hfeq,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ slots hgeq]
theorem spatial_functions_contDiffAt (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ 2 (spatialDefiningFunction d a τ) x ∧
      ContDiffAt ℝ 2 (spatialBackgroundFunction d τ) x := by
  constructor
  · exact (((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).of_le (by norm_num)).contDiffAt
      ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hx)).comp x (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff.contDiffAt
  · have hp := (OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hx.1).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
      (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).contDiffAt
    exact ((hp.norm_sq ℂ).of_le (by norm_num)).comp x (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff.contDiffAt
theorem spatial_input_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → spatialDefiningFunction (n + 1) a τ x ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * (c / a ^ 2)) ^ (n + 1) ≤ OAI.LinearAlgebra.Moore.mooreDet (n + 2)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1) τ y +
          b * spatialDefiningFunction (n + 1) a τ y) x) := by
  obtain ⟨c, hc, hb⟩ := physical_input_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ x ha ht ht' hr b lam hbp hlam
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt (n + 1) a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction (n + 1) τ x hreg.1,
    quaternionHessian_spatialDefiningFunction (n + 1) a τ x hreg]
  exact hb a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) ha ht ht' hr b lam hbp hlam
theorem spatial_defining_matrix_posDef (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (OAI.LinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q)).PosDef := by
  obtain ⟨c, hc, hb⟩ := physical_defining_matrix_lower d
  have hs := spatial_defining_shift d a τ q (c / a ^ 2) (hb a τ q ha ht ht' hr)
  have hp := OAI.LinearAlgebra.Moore.complexify_add_pos_identity _ hs (show 0 < c / a ^ 2 by positivity)
  simpa only [sub_add_cancel] using hp
theorem spatial_input_barrier_posDef (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : spatialDefiningFunction d a τ x ≤ 0) {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * spatialBackgroundFunction d τ y + b * spatialDefiningFunction d a τ y) x)).PosDef := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ≤ 1
      from hr.trans (by norm_num))
  obtain ⟨hrc, hBc⟩ := spatial_functions_contDiffAt d a τ x hreg
  rw [quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hBc hrc,
    quaternionHessian_spatialBackgroundFunction d τ x hreg.1,
    quaternionHessian_spatialDefiningFunction d a τ x hreg]
  apply OAI.Analysis.PDE.Dirichlet.moore_barrier_matrix_posDef _ _ _ (spatial_defining_matrix_posDef d a τ _ ha ht ht' hr) hb
  obtain ⟨v, hv⟩ := spatial_background_outer d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) hreg.1
  rw [hv, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.LinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder
theorem physical_spatial_comparison (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | spatialDefiningFunction d a τ x < 0})
    (hg : ContDiffOn ℝ 2 g {x | spatialDefiningFunction d a τ x < 0})
    (hfc : ContinuousOn f {x | spatialDefiningFunction d a τ x ≤ 0})
    (hgc : ContinuousOn g {x | spatialDefiningFunction d a τ x ≤ 0})
    (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b g)
    (hfpos : ∀ x, spatialDefiningFunction d a τ x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x)).PosDef)
    (hdet : ∀ x, spatialDefiningFunction d a τ x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots g x) ≤
        OAI.LinearAlgebra.Moore.mooreDet (d + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f x))
    (hbd : ∀ x, spatialDefiningFunction d a τ x = 0 → f x ≤ g x) :
    ∀ x, spatialDefiningFunction d a τ x ≤ 0 → f x ≤ g x := by
  obtain ⟨R, V, hR, _, heq, hneg, hle⟩ := OAI.Analysis.PDE.Green.exists_physical_global_extensions (d := d) a τ ha ht
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ := fun x => R (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection d).contDiff
  have hD : {x | r x < 0} = {x | spatialDefiningFunction d a τ x < 0} := by
    ext x
    exact hneg _
  have hDc : {x | r x ≤ 0} = {x | spatialDefiningFunction d a τ x ≤ 0} := by
    ext x
    exact hle _
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (((hle _).mp hx).trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x ≤ 0) :
      r =ᶠ[𝓝 x] spatialDefiningFunction d a τ :=
    ((heq _ ((hle _).mp hx)).1).comp_tendsto (OAI.Analysis.PDE.Green.physicalSpatialProjection d).continuous.continuousAt
  have hzero (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : r x = 0) :
      spatialDefiningFunction d a τ x = 0 := by
    rw [← (hgerm x hx.le).self_of_nhds]
    exact hx
  have hresult := slots_dirichlet_comparison_lattice (by omega : 1 ≤ d + 1) OAI.Analysis.Calculus.Quaternion.threeSlots
    (physicalSpatialSplit d) b
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel (d := d) a τ ha ht (0 : ℝ) (by norm_num))
    (hD.symm ▸ hf) (hD.symm ▸ hg) hr (hDc.symm ▸ hfc) (hDc.symm ▸ hgc)
    (fun x hx => by simpa only [physicalSpatialSplit_snd, Set.mem_ofPred_eq] using (hle _).mp hx)
    (transverse_latticePeriodic b R) hfper hgper
    (fun x hx => by
      rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots (hgerm x hx.le),
        quaternionHessian_spatialDefiningFunction d a τ x (hreg x hx.le)]
      exact spatial_defining_matrix_posDef d a τ _ ha ht ht' ((hle _).mp hx.le))
    (fun x hx => hfpos x ((hneg _).mp hx))
    (fun x hx => hdet x ((hneg _).mp hx))
    (fun x hx => hbd x (hzero x hx))
  intro x hx
  exact hresult x ((hle _).mpr hx)
theorem physical_input_solution_bound (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (b lam : ℝ),
      0 < b → 0 ≤ lam →
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) a τ x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ x, spatialDefiningFunction (n + 1) a τ x = 0 → u x = 0) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y) x) = lam * μ x) →
      (∀ x, spatialDefiningFunction (n + 1) a τ x < 0 → μ x ≤ (b * (c / a ^ 2)) ^ (n + 1)) →
      ∀ x, spatialDefiningFunction (n + 1) a τ x ≤ 0 →
        b * spatialDefiningFunction (n + 1) a τ x ≤ u x ∧ -u x ≤ b := by
  obtain ⟨c, hc, hbar⟩ := spatial_input_barrier_determinant n
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' basis u μ b lam hb hlam hu huc huper hubd hPDE hμ
  have hc2 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) a τ x ≤ 0) :=
    spatial_functions_contDiffAt (n + 1) a τ x
      (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
        (hx.trans (show (0 : ℝ) ≤ 1 by norm_num)))
  have hr2 : ContDiffOn ℝ 2 (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).1.contDiffWithinAt
  have hB2 : ContDiffOn ℝ 2 (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x < 0} :=
    fun x hx => (hc2 x hx.le).2.contDiffWithinAt
  have hrc : ContinuousOn (spatialDefiningFunction (n + 1) a τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn (spatialBackgroundFunction (n + 1) τ)
      {x | spatialDefiningFunction (n + 1) a τ x ≤ 0} :=
    fun x hx => (hc2 x hx).2.continuousAt.continuousWithinAt
  have hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialBackgroundFunction (n + 1) τ) :=
    transverse_latticePeriodic basis (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2)
  have hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis
      (spatialDefiningFunction (n + 1) a τ) :=
    transverse_latticePeriodic basis (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ)
  have hcmp := physical_spatial_comparison (n + 1) a τ ha ht ht' basis
    (f := fun y => lam * spatialBackgroundFunction (n + 1) τ y + b * spatialDefiningFunction (n + 1) a τ y)
    (g := fun y => lam * spatialBackgroundFunction (n + 1) τ y + u y)
    ((contDiffOn_const.mul hB2).add (contDiffOn_const.mul hr2))
    ((contDiffOn_const.mul hB2).add hu)
    ((hBc.const_mul lam).add (hrc.const_mul b)) ((hBc.const_mul lam).add huc)
    (fun x l => by simp only [hBp x l, hrp x l])
    (fun x l => by simp only [hBp x l, huper x l])
    (fun x hx => spatial_input_barrier_posDef (n + 1) a τ x ha ht ht' hx.le hb hlam)
    (fun x hx => by
      rw [hPDE x hx]
      exact (mul_le_mul_of_nonneg_left (hμ x hx) hlam).trans
        (hbar a τ x ha ht ht' hx.le b lam hb hlam))
    (fun x hx => by rw [hx, hubd x hx]; simp)
  intro x hx
  have hbnd : b * spatialDefiningFunction (n + 1) a τ x ≤ u x := by
    have := hcmp x hx
    linarith
  refine ⟨hbnd, ?_⟩
  have hrbound := OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ
    (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x)
  change -1 ≤ spatialDefiningFunction (n + 1) a τ x at hrbound
  nlinarith
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Solution ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
theorem packet_input_solution_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      ∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        -u y ≤ C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
  obtain ⟨Cs, hCs, hsup⟩ := packet_sector_input_sup hK hpos A hA
  obtain ⟨c, hc, hsolution⟩ := physical_input_solution_bound n
  obtain ⟨C, hC, hcoef⟩ := exists_input_barrier_coefficient (n + 1) (by omega) hCs hc
  refine ⟨C, hC, ?_⟩
  intro R h L hh hh1 hL ι _ κ cR cI v hκ hm hfreq hsector hnorm z hz ht ht'
    basis u lam hlam hu huc huper hubd hPDE y hy
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let b : ℝ := C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1))
  have hb : 0 < b := mul_pos hC (Real.rpow_pos_of_pos hL0 _)
  have hdensity (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hw : spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) w < 0) :
      (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re ≤
        (b * (c / (h * L) ^ 2)) ^ (n + 1) := by
    rw [physicalLatticeCurrent_input_density R h (h * L) κ cR cI v z hz]
    have hs' := hsup R h L hh hL κ cR cI v hκ hm hfreq hsector 0 1 hnorm
      (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht' (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) w) hw.le
      (physicalSpatialRealVector (n + 1) w)
    simp only [one_pow, mul_one] at hs'
    exact hs'.trans (by simpa only [b, Nat.cast_add, Nat.cast_one] using hcoef h L hh hh1 hL)
  exact (hsolution (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (mul_pos hh hL0) ht ht'
    basis u (fun w => (physicalLatticeCurrent R h (h * L) κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) 0 0).re) b lam hb hlam hu huc huper hubd hPDE hdensity y hy).2
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Integrability ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  (fun q => spatialCellMap R (spatialFromCoordinates q)) '' Icc (0 : Option (Fin d) → ℝ) 1
theorem isCompact_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    IsCompact (closedPhysicalSpatialCell R) :=
  isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)
theorem physicalSpatialCell_subset_closed {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialCell R ⊆ closedPhysicalSpatialCell R := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.ofLp, ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩, rfl⟩
theorem integrable_packet_input_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    Integrable (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)))
      ((volume.restrict {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}).prod
        (volume.restrict (physicalSpatialCell R))) := by
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}
  have hS : IsCompact S := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 0 (by norm_num)
  have htc : Continuous (OAI.Analysis.Calculus.Current.timeComponent (d := d)) := by
    unfold OAI.Analysis.Calculus.Current.timeComponent
    apply Continuous.div_const
    apply Quaternion.continuous_re.comp
    fun_prop
  have hf : ContinuousOn (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)))
      (S ×ˢ closedPhysicalSpatialCell R) := by
    intro p hp
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hp.1.trans (show (0 : ℝ) ≤ 1 by norm_num))
    have hm : Continuous (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) :=
      (continuous_const.sub ((continuous_nullSpatialShift d).comp continuous_snd)).prodMk
        ((OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).continuous.comp continuous_fst)
    have hA := (latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)
        (show (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1) ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d
          from hreg.1)).continuousAt
    have hcomp : ContinuousAt (fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        latticeRegularizedCurrent R h a κ cR cI v
          (x - nullSpatialShift p.2) (OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) p :=
      hA.comp (x := p) (f := fun p : (Option (Fin d) → ℂ) × OAI.Analysis.Calculus.Current.SpatialSpace d =>
        (x - nullSpatialShift p.2, OAI.Analysis.Calculus.Current.physicalEmbedding τ p.1)) hm.continuousAt
    exact (htc.continuousAt.comp hcomp).continuousWithinAt
  have hi := (hf.integrableOn_compact (μ := volume) (hS.prod (isCompact_closedPhysicalSpatialCell R))).mono_set
    (Set.prod_mono (show {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ⊆ S from
      by intro q hq; exact (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 from hq).le)
      (physicalSpatialCell_subset_closed R))
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hi
theorem weighted_double_integral_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    {f : E × F → ℝ} (hf : Integrable f (μ.prod ν))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f (x, y)) {w : E → F → ℝ} {B : ℝ}
    (hw : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ w x y ∧ w x y ≤ B) :
    (∫ x, ∫ y, w x y * f (x, y) ∂ν ∂μ) ≤ B * ∫ x, ∫ y, f (x, y) ∂ν ∂μ := by
  have hle : ∀ᵐ x ∂μ, (∫ y, w x y * f (x, y) ∂ν) ≤ B * ∫ y, f (x, y) ∂ν := by
    filter_upwards [hf.prod_right_ae, hn, hw] with x hx hnx hwx
    have h := integral_mono_of_nonneg
      (by filter_upwards [hnx, hwx] with y hny hwy; exact mul_nonneg hwy.1 hny)
      (hx.const_mul B)
      (by filter_upwards [hnx, hwx] with y hny hwy; exact mul_le_mul_of_nonneg_right hwy.2 hny)
    simpa only [integral_const_mul] using h
  have h := integral_mono_of_nonneg
    (by
      filter_upwards [hn, hw] with x hnx hwx
      apply integral_nonneg_of_ae
      filter_upwards [hnx, hwx] with y hny hwy
      exact mul_nonneg hwy.1 hny)
    (hf.integral_prod_left.const_mul B) hle
  simpa only [integral_const_mul] using h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedInput ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
theorem packet_weighted_input_density {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ (w : (Option (Fin d) → ℂ) → OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) (B : ℝ), 0 ≤ B →
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0 →
        ∀ y, 0 ≤ w q y ∧ w q y ≤ B) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R, w q y *
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * B * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨C, hC, hbound⟩ := packet_sector_input_density hK hpos A hA
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht' w B hB hw
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0}
  have hS : MeasurableSet S := (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
  have hi := integrable_packet_input_density R h (h * L) hh κ cR cI v x τ ha ht
  have hweighted := weighted_double_integral_le hi
    (by
      filter_upwards [ae_restrict_mem hS] with q hq
      filter_upwards [] with y
      have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
      have hy := (physical_input_height (h * L) τ q ha ht ht' hr).1
      exact (latticeRegularizedCurrent_time_pos R h (h * L) hh ha.ne' κ cR cI v _ _
        (norm_ne_zero_iff.mp (ha.trans_le hy).ne') hr).le)
    (by
      filter_upwards [ae_restrict_mem hS] with q hq
      exact Filter.Eventually.of_forall fun y => hw q hq y)
  have hraw := hbound R h L hh hL κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht'
  apply hweighted.trans
  convert mul_le_mul_of_nonneg_left hraw hB using 1 ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.X0 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
theorem packet_input_X0_bound {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0},
        ∫ y in physicalSpatialCell R,
          (-u (spatialPacketEmbedding (n + 1) y q)) *
            (physicalLatticeCurrent R h (h * L) κ cR cI v
              (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re) ≤
        C * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (h ^ 2 * L ^ (n + 3) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) +
            volume.real (physicalSpatialCell R) * h ^ (50 * (n + 2))) := by
  obtain ⟨Cu, hCu, hsol⟩ := packet_input_solution_bound hK hpos A hA
  obtain ⟨Cw, hCw, hweight⟩ := packet_weighted_input_density hK hpos A hA
  refine ⟨Cw * Cu, mul_pos hCw hCu, ?_⟩
  intro R h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm z hz ht ht'
    basis u lam hlam hu huc huper hubd hu0 hPDE
  have hb := hsol R h L hh hh1 hL κ cR cI v hκ (fun k i => ⟨m k i, hm k i⟩)
    hfreq hsector hnorm z hz ht ht' basis u lam hlam hu huc huper hubd hPDE
  let B := Cu * L ^ (1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1))
  have hB : 0 ≤ B := mul_nonneg hCu.le (Real.rpow_nonneg (by linarith) _)
  have hw (q : Option (Fin (n + 1)) → ℂ)
      (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0)
      (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) :
      0 ≤ -u (spatialPacketEmbedding (n + 1) y q) ∧ -u (spatialPacketEmbedding (n + 1) y q) ≤ B := by
    have he := spatialPacketEmbedding_defining (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y q
    have hr : spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z)
        (spatialPacketEmbedding (n + 1) y q) < 0 := he ▸ hq
    exact ⟨neg_nonneg.mpr (hu0 _ hr), hb _ hr.le⟩
  have hfinal := hweight R h L hh hL κ cR cI v m hinj hκ hm hfreq hsector 0
    (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht' (fun q y => -u (spatialPacketEmbedding (n + 1) y q)) B hB hw
  simp_rw [physicalLatticeCurrent_input_density_embedding R h (h * L) κ cR cI v z hz]
  convert hfinal using 1 ; dsimp only [B] ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FrequencyCount ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current
theorem integer_frequency_count {ι J : Type*} [Fintype ι] [Fintype J]
    (m : ι → J → ℤ) (hm : Function.Injective m) {B h : ℝ}
    (hB : 0 ≤ B) (hh : 0 < h) (hh1 : h ≤ 1)
    (hbound : ∀ i j, |(m i j : ℝ)| ≤ B / h) :
    (Fintype.card ι : ℝ) * h ^ Fintype.card J ≤ (2 * B + 3) ^ Fintype.card J := by
  classical
  let N : ℕ := ⌈B / h⌉₊
  have hN (i : ι) (j : J) : -(N : ℤ) ≤ m i j ∧ m i j ≤ N := by
    have hb : |(m i j : ℝ)| ≤ (N : ℝ) := (hbound i j).trans (Nat.le_ceil _)
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  let enc : ι → J → Fin (2 * N + 1) := fun i j =>
    ⟨(m i j + (N : ℤ)).toNat, by have := hN i j; omega⟩
  have he : Function.Injective enc := by
    intro i k hik
    apply hm
    funext j
    have hhij := congrArg (fun f : J → Fin (2 * N + 1) => (f j).val) hik
    dsimp only [enc] at hhij
    have hi := hN i j
    have hk := hN k j
    omega
  have hc : Fintype.card ι ≤ (2 * N + 1) ^ Fintype.card J := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective enc he
  have hceil : (N : ℝ) ≤ B / h + 1 := (Nat.ceil_lt_add_one (div_nonneg hB hh.le)).le
  have hscalar : ((2 * N + 1 : ℕ) : ℝ) * h ≤ 2 * B + 3 := by
    have hmul := mul_le_mul_of_nonneg_right hceil hh.le
    have hdiv : B / h * h = B := div_mul_cancel₀ B hh.ne'
    push_cast
    nlinarith
  calc
    _ ≤ (((2 * N + 1 : ℕ) : ℝ) ^ Fintype.card J) * h ^ Fintype.card J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hh.le _)
    _ = ((((2 * N + 1 : ℕ) : ℝ) * h) ^ Fintype.card J) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hh.le) hscalar _
theorem finiteWave_norm_sq_le_card {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖finiteWave ξ a x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
  have h := norm_finiteWave_le ξ a x
  have hs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa only [Finset.card_univ] using hs)
theorem finiteWave_energy_lower {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) {h C : ℝ} (hh : 0 < h)
    (hcount : (Fintype.card ι : ℝ) * h ^ (d + 1) ≤ C)
    (hnorm : ∀ b < (1 : ℝ), ∃ x, b < ‖finiteWave ξ a x‖ ^ 2) :
    h ^ (d + 1) ≤ C * ∑ i, ‖a i‖ ^ 2 := by
  have hs : 1 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖a i‖ ^ 2 := by
    by_contra hc
    obtain ⟨x, hx⟩ := hnorm _ (lt_of_not_ge hc)
    exact (not_lt_of_ge (finiteWave_norm_sq_le_card ξ a x)) hx
  have hsum : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hs (pow_nonneg hh.le (d + 1))
  have h2 := mul_le_mul_of_nonneg_right hcount hsum
  nlinarith
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Normalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current _root_.MeasureTheory
theorem physicalSpatialCell_volume {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    volume.real (physicalSpatialCell R) = |LinearMap.det (spatialCellMap R).toLinearMap| := by
  have h := integral_sq_physicalSpatialCell R (fun _ : Fin 1 => (0 : OAI.Analysis.Calculus.Current.SpatialSpace d))
    (fun _ : Fin 1 => (0 : Option (Fin d) → ℤ))
    (Function.injective_of_subsingleton _) (fun _ => (1 : ℂ)) (by intro j i; simp)
  simpa [finiteWave, planeWave, integral_const, measureReal_restrict_apply_univ] using h
theorem compact_angular_frequency_count {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ {ι : Type} [Fintype ι]
      (ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ i, h • ω i ∈ K) →
      (∀ i j, inner ℝ (ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) * (2 * Real.pi) / 100) →
      (Fintype.card ι : ℝ) * h ^ (d + 1) ≤ C := by
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  let B := max D 0
  have hB : 0 ≤ B := le_max_right D 0
  let P := 100 * B / (2 * Real.pi)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg (by norm_num) hB) (by positivity)
  refine ⟨(2 * P + 3) ^ (d + 1), pow_pos (by positivity) _, ?_⟩
  intro R hR h hh hh1 ι _ ω m hinj hfreq hm
  have hbound (i : ι) (j : Option (Fin d)) : |(m i j : ℝ)| ≤ P / h := by
    have hnorm : ‖h • ω i‖ ≤ B := (hD _ (hfreq i)).trans (le_max_left D 0)
    have hi : |inner ℝ (h • ω i) (R (EuclideanSpace.single j 1))| ≤ B :=
      (abs_real_inner_le_norm _ _).trans (by
        calc
          _ ≤ ‖h • ω i‖ * 1 := mul_le_mul_of_nonneg_left (hR j) (norm_nonneg _)
          _ ≤ B := by simpa using hnorm)
    have hp : 0 < 2 * Real.pi := by positivity
    rw [real_inner_smul_left, hm] at hi
    simp only [abs_mul, abs_div, abs_of_pos hh, abs_of_pos hp,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hi
    apply (le_div_iff₀ hh).mpr
    apply (le_div_iff₀ hp).mpr
    nlinarith
  simpa only [Fintype.card_option, Fintype.card_fin] using
    integer_frequency_count m hinj hP hh hh1 hbound
theorem compact_angular_energy_lower {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ {ι : Type} [Fintype ι]
      (ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → ℤ) (a : ι → ℂ),
      Function.Injective m → (∀ i, h • ω i ∈ K) →
      (∀ i j, inner ℝ (ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) * (2 * Real.pi) / 100) →
      (∀ b < (1 : ℝ), ∃ x, b < ‖finiteWave (fun i => (2 * Real.pi)⁻¹ • ω i) a x‖ ^ 2) →
      volume.real (physicalSpatialCell R) * h ^ (d + 1) ≤
        C * ∫ x in physicalSpatialCell R, ‖finiteWave (fun i => (2 * Real.pi)⁻¹ • ω i) a x‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := compact_angular_frequency_count hK
  refine ⟨C, hC, ?_⟩
  intro R hR h hh hh1 ι _ ω m a hinj hfreq hm hnorm
  have he := finiteWave_energy_lower (fun i => (2 * Real.pi)⁻¹ • ω i) a hh
    (hc R hR h hh hh1 ω m hinj hfreq hm) hnorm
  have hcycles (i : ι) (j : Option (Fin d)) :
      inner ℝ ((2 * Real.pi)⁻¹ • ω i) (R (EuclideanSpace.single j 1)) = (m i j : ℝ) / 100 := by
    rw [real_inner_smul_left, hm]
    field_simp
  rw [integral_sq_physicalSpatialCell R _ m hinj a hcycles, physicalSpatialCell_volume]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg (LinearMap.det (spatialCellMap R).toLinearMap))).trans_eq (by ring)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Normalized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
theorem input_regularization_absorb (d : ℕ) {h L V E C : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) (hV : 0 ≤ V) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hlower : V * h ^ (d + 1) ≤ C * E) :
    V * h ^ (50 * (d + 1)) ≤ C * (h ^ 2 * L ^ (d + 2) * E) := by
  have hp := pow_le_pow_of_le_one hh.le hh1 (by omega : (d + 1) + 2 ≤ 50 * (d + 1))
  calc
    _ ≤ V * h ^ ((d + 1) + 2) := mul_le_mul_of_nonneg_left hp hV
    _ = h ^ 2 * (V * h ^ (d + 1)) := by rw [pow_add]; ring
    _ ≤ h ^ 2 * (C * E) := mul_le_mul_of_nonneg_left hlower (sq_nonneg h)
    _ ≤ C * (h ^ 2 * L ^ (d + 2) * E) := by
      have hpow : 1 ≤ L ^ (d + 2) := one_le_pow₀ hL
      have := mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hC (sq_nonneg h)) hE)
      nlinarith
theorem packet_input_X0_normalized {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      (∀ b < (1 : ℝ), ∃ y, b < ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) →
      ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), z (0, 0) = 0 →
      h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (basis : Basis (Fin (n + 2)) ℝ (Fin (n + 2) → ℝ))
        (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ) (lam : ℝ), 0 ≤ lam →
      ContDiffOn ℝ 2 u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ContinuousOn u {y | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} →
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit (n + 1)) basis u →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 → u y ≤ 0) →
      (∀ y, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0},
        ∫ y in physicalSpatialCell R,
          (-u (spatialPacketEmbedding (n + 1) y q)) *
            (physicalLatticeCurrent R h (h * L) κ cR cI v
              (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re) ≤
        C * h ^ 2 * L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by
  obtain ⟨CX, hCX, hX⟩ := packet_input_X0_bound hK hpos A hA
  obtain ⟨CN, hCN, hN⟩ := compact_angular_energy_lower hK
  refine ⟨CX * (1 + CN), by positivity, ?_⟩
  intro R hR h L hh hh1 hL ι _ κ cR cI v m hinj hκ hm hfreq hsector hnorm hnorm'
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have hlower := hN R hR h hh hh1 (fun i => packetSpatialFrequency (κ i) (v i)) m
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0)
    hinj hfreq hm hnorm'
  change volume.real (physicalSpatialCell R) * h ^ (n + 2) ≤
    CN * ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 at hlower
  have herr := input_regularization_absorb (n + 1) hh hh1 hL
    (show 0 ≤ volume.real (physicalSpatialCell R) from ENNReal.toReal_nonneg)
    (show 0 ≤ ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2 from
      integral_nonneg fun y => sq_nonneg _) hCN.le hlower
  have hx := hX R h L hh hh1 hL κ cR cI v m hinj hκ hm hfreq hsector hnorm
    z hz ht ht' basis u lam hlam hu huc huper hubd hu0 hPDE
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let p : ℝ := 1 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)
  have hpow : L ^ p * L ^ (n + 3) =
      L ^ ((n : ℝ) + 4 + (gaussianDerivativeOrder (n + 1) : ℝ) / (n + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    congr 1
    dsimp only [p]
    push_cast
    ring
  apply hx.trans
  calc
    _ ≤ CX * L ^ p * ((1 + CN) *
        (h ^ 2 * L ^ (n + 3) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCX.le (Real.rpow_nonneg hL0.le _))
      nlinarith
    _ = CX * (1 + CN) * h ^ 2 * (L ^ p * L ^ (n + 3)) *
        (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v 0 y‖ ^ 2) := by ring
    _ = _ := by rw [hpow]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CellBoundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
theorem physicalSpatialCell_ae_eq_closed {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalSpatialCell R =ᵐ[volume] closedPhysicalSpatialCell R := by
  let e : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
    R.trans ((LinearEquiv.smulOfNeZero ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d) 100 (by norm_num)).toContinuousLinearEquiv)
  have he (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : e x = spatialCellMap R x := rfl
  have hq := (PiLp.volume_preserving_ofLp (Option (Fin d))).quasiMeasurePreserving.comp
    (Measure.ContinuousLinearMap.quasiMeasurePreserving volume e.symm.toContinuousLinearMap
      e.symm.toLinearEquiv.isUnit_det'.ne_zero)
  have hraw : {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1} =ᵐ[volume]
      Icc (0 : Option (Fin d) → ℝ) 1 := by
    simpa [MeasureTheory.volume_pi, Set.pi, Pi.zero_apply, Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Option (Fin d) => (volume : Measure ℝ))
        (f := 0) (g := 1))
  filter_upwards [hq.ae hraw] with x hx
  apply propext
  have hleft : x ∈ physicalSpatialCell R ↔ ∀ i, (e.symm x) i ∈ Ioc 0 1 := by
    change x ∈ e '' spatialUnitCell d ↔ _
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.symm_apply_apply, spatialUnitCell, Set.mem_ofPred_eq] using hy
    · intro hy
      exact ⟨e.symm x, hy, e.apply_symm_apply x⟩
  have hright : x ∈ closedPhysicalSpatialCell R ↔ (e.symm x).ofLp ∈ Icc 0 1 := by
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hh : e.symm x = spatialFromCoordinates q := by
        rw [← hqx]
        exact e.symm_apply_apply _
      rw [hh]
      exact hq
    · intro hx
      refine ⟨(e.symm x).ofLp, hx, ?_⟩
      exact e.apply_symm_apply x
  exact hleft.trans ((iff_of_eq hx).trans hright.symm)
theorem integral_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in closedPhysicalSpatialCell R, f x) = ∫ x in physicalSpatialCell R, f x :=
  setIntegral_congr_set (physicalSpatialCell_ae_eq_closed R).symm
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Piola ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
public def coordinateDivergence {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i 1)) i
theorem coordinateDivergence_eq_trace {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    coordinateDivergence F x = LinearMap.trace ℝ (Fin m → ℝ) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m))]
  simp [coordinateDivergence, Matrix.trace]
theorem coordinateDivergence_eq_components {m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x) :
    coordinateDivergence F x = ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv
  exact (congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h).symm
public def linearPiola {m : ℕ} (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) : (Fin m → ℝ) → (Fin m → ℝ) :=
  L.symm ∘ F ∘ L
theorem coordinateDivergence_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (L x)) :
    coordinateDivergence (linearPiola L F) x = coordinateDivergence F (L x) := by
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt)
  have he : fderiv ℝ (linearPiola L F) x =
      L.symm.toContinuousLinearMap.comp ((fderiv ℝ F (L x)).comp L.toContinuousLinearMap) :=
    hd.fderiv
  rw [coordinateDivergence_eq_trace, coordinateDivergence_eq_trace]
  rw [he]
  exact LinearMap.trace_conj' (fderiv ℝ F (L x)).toLinearMap L.symm.toLinearEquiv
theorem contDiff_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (linearPiola L F) :=
  L.symm.contDiff.comp (hF.comp L.contDiff)
theorem sum_fderiv_coordinate_mul {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    (∑ i, fderiv ℝ f x (Pi.single i 1) * v i) = fderiv ℝ f x v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ f x (∑ i, v i • Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg (fderiv ℝ f x) hv
theorem fderiv_linearPiola_normal {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) (F : (Fin m → ℝ) → (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x)) :
    fderiv ℝ (r ∘ L) x (linearPiola L F x) = fderiv ℝ r (L x) (F (L x)) := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  simp [linearPiola, Function.comp_def]
theorem fderiv_comp_equiv_ne_zero {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x))
    (hne : fderiv ℝ r (L x) ≠ 0) : fderiv ℝ (r ∘ L) x ≠ 0 := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  intro hz
  apply hne
  ext v
  have hh := congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (L.symm v)) (hd.symm.trans hz)
  simpa using hh
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Parallelepiped ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
theorem integral_divergence_parallelepiped_sublevel_zero {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ L '' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → fderiv ℝ r x (F x) = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (L (i.insertNth (b i) y)) = r (L (i.insertNth (a i) y)) ∧
        linearPiola L F (i.insertNth (b i) y) i =
          linearPiola L F (i.insertNth (a i) y) i) ∨
      (0 ≤ r (L (i.insertNth (b i) y)) ∧ 0 ≤ r (L (i.insertNth (a i) y))) ∨
      (linearPiola L F (i.insertNth (b i) y) i = 0 ∧
        linearPiola L F (i.insertNth (a i) y) i = 0)) :
    (∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x) = 0 := by
  let G := linearPiola L F
  have hG : ContDiff ℝ 1 G := contDiff_linearPiola L hF
  have hrL : ContDiff ℝ 2 (r ∘ L) := hr.comp L.contDiff
  have hbase := OAI.Analysis.PDE.Green.integral_divergence_cell_sublevel_zero a b hab (fun i x => G x i)
    (fun i => (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG)
    hrL (by
      intro x hx hz
      exact fderiv_comp_equiv_ne_zero L (hr.differentiable (by norm_num) _)
        (hrne _ (mem_image_of_mem L hx) hz))
    (by
      intro x hx
      rw [sum_fderiv_coordinate_mul, fderiv_linearPiola_normal L F
        (hr.differentiable (by norm_num) _)]
      exact hzero _ hx) hface
  have hbzero : (∫ x in Icc a b ∩ {x | r (L x) < 0}, coordinateDivergence F (L x)) = 0 := by
    convert hbase using 1
    apply setIntegral_congr_fun
      (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    intro x hx
    dsimp only
    rw [← coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)]
    exact coordinateDivergence_eq_components (hG.differentiable (by norm_num) _)
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap)
    (s := Icc a b ∩ {x | r (L x) < 0})
    (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn (coordinateDivergence F)
  rw [← hset, hJ]
  simp only [smul_eq_mul]
  rw [integral_const_mul, hbzero, mul_zero]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Faces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
theorem linearPiola_add_period {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (v : Fin m → ℝ)
    (hF : ∀ x, F (x + L v) = F x) (x : Fin m → ℝ) :
    linearPiola L F (x + v) = linearPiola L F x := by
  simp [linearPiola, Function.comp_def, map_add, hF]
theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    (i.insertNth b y : Fin (m + 1) → ℝ) = i.insertNth a y + Pi.single i (b - a) := by
  have h := Fin.insertNth_sub_same (α := fun _ => ℝ) i b a y
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
theorem parallelepiped_face_match_of_periodic {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (r : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (a b : ℝ)
    (hF : ∀ x, F (x + L (Pi.single i (b - a))) = F x)
    (hr : ∀ x, r (x + L (Pi.single i (b - a))) = r x) (y : Fin m → ℝ) :
    r (L (i.insertNth b y)) = r (L (i.insertNth a y)) ∧
      linearPiola L F (i.insertNth b y) i = linearPiola L F (i.insertNth a y) i := by
  rw [insertNth_eq_add_single i a b y]
  exact ⟨by simpa only [map_add] using hr (L (i.insertNth a y)),
    congrFun (linearPiola_add_period L F _ hF _) i⟩
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.EuclideanLattice ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
public def euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Set (EuclideanSpace ℝ ι) :=
  OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' (L '' Icc a b)
public def latticeCoordinateField {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (F : ι → EuclideanSpace ℝ ι → ℝ)
    (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  F (c.symm i) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)
public def CompatibleLatticeFaces {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) =
        r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i =
        linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i) ∨
    (0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i = 0 ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i = 0)
theorem measurableSet_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : MeasurableSet (euclideanLatticeCell c L a b) :=
  ((isCompact_Icc.image L.continuous).isClosed.preimage
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet
theorem isBounded_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Bornology.IsBounded (euclideanLatticeCell c L a b) := by
  apply ((isCompact_Icc.image L.continuous).image
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨OAI.Analysis.PDE.Green.euclideanCoordinates c x, hx, (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm_apply_apply x⟩
theorem integral_divergence_euclidean_lattice_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y v : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y v = fderiv ℝ r (e.symm y) (e.symm v) := by
    exact OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hr.of_le (by norm_num)) y v
  have hdf (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      change fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) = _
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      rw [heq]
      exact congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i)
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  have hz := integral_divergence_parallelepiped_sublevel_zero L a b hab G hG
    (hr.comp e.symm.contDiff) (by
      intro y hy hyr heq
      apply hrne (e.symm y) (by simpa [euclideanLatticeCell, e] using hy) hyr
      ext v
      have hh := congrArg (fun D : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => D (e v)) heq
      simpa only [hdr, e.symm_apply_apply, zero_apply] using hh)
    (by
      intro y hy
      change fderiv ℝ (r ∘ e.symm) y (G y) = 0
      rw [← sum_fderiv_coordinate_mul]
      simp_rw [hdr]
      have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
        OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
      simp_rw [hs]
      change (∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
        F (c.symm i) (e.symm y)) = 0
      rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) *
        F i (e.symm y))]
      exact hzero _ hy) hface
  simp_rw [hdf] at hz
  have hz' : (∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1)) = 0 := by
    simpa only [Function.comp_def] using hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hfin := hm.trans hz'
  simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq,
    e.symm_apply_apply] using hfin
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Chart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
public abbrev RealSlotCoordinates (d : ℕ) := Fin (d + 2) × Fin 3 → ℝ
public def spatialRealChange {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (p : Fin (d + 2) × Fin 3) : ℝ :=
  if p.2 = 0 then Fin.cases (x (0, 0)) (fun i => L (fun j => x (j.succ, 0)) i) p.1
  else x p
@[simp] theorem spatialRealChange_time {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealChange L x (0, 0) = x (0, 0) := by simp [spatialRealChange]
@[simp] theorem spatialRealChange_spatial {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 1)) :
    spatialRealChange L x (i.succ, 0) = L (fun j => x (j.succ, 0)) i := by
  simp [spatialRealChange]
@[simp] theorem spatialRealChange_other {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    spatialRealChange L x (i, α) = x (i, α) := by simp [spatialRealChange, hα]
public def spatialRealLinearEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃ₗ[ℝ] RealSlotCoordinates d where
  toFun := spatialRealChange L
  invFun := spatialRealChange L.symm
  left_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  right_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  map_add' x y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => x (k.succ, 0) + y (k.succ, 0)) j =
          L (fun k => x (k.succ, 0)) j + L (fun k => y (k.succ, 0)) j
        exact congrFun (L.map_add (fun k => x (k.succ, 0)) (fun k => y (k.succ, 0))) j
    · simp [spatialRealChange, hα]
  map_smul' c x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => c * x (k.succ, 0)) j = c * L (fun k => x (k.succ, 0)) j
        exact congrFun (L.map_smul c (fun k => x (k.succ, 0))) j
    · simp [spatialRealChange, hα]
public def spatialRealEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃L[ℝ] RealSlotCoordinates d :=
  (spatialRealLinearEquiv L).toContinuousLinearEquiv
theorem spatialRealEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealEquiv L x = spatialRealChange L x := rfl
public def physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).trans
    ((spatialRealEquiv L).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm)
theorem physicalLatticeEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (p : Fin (d + 2) × Fin 3) :
    physicalLatticeEquiv L x p = spatialRealChange L (fun q => x q) p := rfl
theorem fullPhysicalProjection_latticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d (physicalLatticeEquiv L x) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d x := by
  apply Prod.ext
  · change ((physicalLatticeEquiv L x (0, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (0, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl
  · funext i
    change ((physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl
theorem physicalFullDefining_latticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (physicalLatticeEquiv L x) =
      OAI.Analysis.PDE.Green.physicalFullDefining d a x := by
  unfold OAI.Analysis.PDE.Green.physicalFullDefining
  rw [fullPhysicalProjection_latticeEquiv]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
public def sideHundredLattice {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  R.trans ((LinearEquiv.smulOfNeZero ℝ (Fin (d + 1) → ℝ) 100 (by norm_num)).toContinuousLinearEquiv)
@[simp] theorem sideHundredLattice_apply {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : Fin (d + 1) → ℝ) :
    sideHundredLattice R x = (100 : ℝ) • R x := rfl
theorem sideHundredLattice_period {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (i : Fin (d + 1)) :
    sideHundredLattice R (Pi.single i 1) = (100 : ℝ) • R (Pi.single i 1) := rfl
theorem sideHundred_physical_defining {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a
      (physicalLatticeEquiv (sideHundredLattice R) x) =
        OAI.Analysis.PDE.Green.physicalFullDefining d a x :=
  physicalFullDefining_latticeEquiv _ _ _
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialPiCoordinates (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm)
@[simp] theorem spatialPiCoordinates_apply {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 1)) :
    spatialPiCoordinates d y i = y (finSuccEquiv d i) := by
  simp [spatialPiCoordinates, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]
public def spatialFramePi {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (spatialPiCoordinates d).symm.trans (R.trans (spatialPiCoordinates d))
@[simp] theorem spatialFramePi_apply {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : spatialFramePi R (spatialPiCoordinates d y) = spatialPiCoordinates d (R y) := by
  simp [spatialFramePi]
theorem physicalLatticeEquiv_timeProjection {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalLatticeEquiv L x) = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change physicalLatticeEquiv L x (0, α) = x (0, α)
  rw [physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    exact spatialRealChange_time L _
  · exact spatialRealChange_other L _ _ _ hα
public def physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans
    ((physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))
@[simp] theorem physicalCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x) =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  simp [physicalCellLatticeMap]
theorem physicalCellLatticeMap_fullProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, fullPhysicalProjection_latticeEquiv]
theorem physicalCellLatticeMap_timeProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, physicalLatticeEquiv_timeProjection]
theorem physicalCellLatticeMap_cutoff_weight {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (k : ℕ) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d
      ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))‖ =
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))‖ := by
  rw [physicalCellLatticeMap_fullProjection, physicalCellLatticeMap_timeProjection]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Measure ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem measurePreserving_spatialPiCoordinates (d : ℕ) :
    MeasurePreserving (spatialPiCoordinates d) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm).comp
    (PiLp.volume_preserving_ofLp (Option (Fin d)))
  have heq : (spatialPiCoordinates d : _ → _) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm) ∘ WithLp.ofLp := by
    funext y i
    simp [spatialPiCoordinates_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  exact heq.symm ▸ h
public def physicalPacketSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    (OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ)) :=
  (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).trans
    (((spatialPiCoordinates d).symm.toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl _))
theorem physicalPacketSplit_symm (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalPacketSplit d).symm (y, q) = spatialPacketEmbedding d y q := by
  change OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q = _
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact spatialPiCoordinates_apply y i
theorem physicalPacketSplit_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalPacketSplit d y = (physicalSpatialRealVector d y, OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  apply (physicalPacketSplit d).symm.injective
  rw [MeasurableEquiv.symm_apply_apply, physicalPacketSplit_symm]
  apply (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).injective
  change OAI.Analysis.PDE.Green.physicalSpatialEquiv d y =
    OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _)
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, physicalSpatialRealVector]
  · exact (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d y).symm
theorem measurePreserving_physicalPacketSplit (d : ℕ) :
    MeasurePreserving (physicalPacketSplit d) := by
  have hi := MeasurePreserving.symm (spatialPiCoordinates d).toHomeomorph.toMeasurableEquiv
    (measurePreserving_spatialPiCoordinates d)
  apply (OAI.Analysis.PDE.Green.measurePreserving_physicalSpatialEquiv d).trans
  simp only [Measure.volume_eq_prod]
  convert hi.prod (MeasurePreserving.id (volume : Measure (Option (Fin d) → ℂ))) using 1
  ext p
  all_goals rfl
theorem physicalPacketSplit_setIntegral {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f ((physicalPacketSplit d) ⁻¹' (S ×ˢ T))) :
    (∫ y in (physicalPacketSplit d) ⁻¹' (S ×ˢ T), f y) =
      ∫ q in T, ∫ x in S, f (spatialPacketEmbedding d x q) := by
  let e := physicalPacketSplit d
  have hST : MeasurableSet (S ×ˢ T) := hS.prod hT
  have hpre : MeasurableSet (e ⁻¹' (S ×ˢ T)) := hST.preimage e.measurable
  have hmp := (measurePreserving_physicalPacketSplit d).symm
  have hi := hmp.integrable_comp_of_integrable ((integrable_indicator_iff hpre).mpr hf)
  have heq : (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) =
      (S ×ˢ T).indicator (fun p => f (spatialPacketEmbedding d p.1 p.2)) := by
    ext p
    have hp : e.symm p ∈ e ⁻¹' (S ×ˢ T) ↔ p ∈ S ×ˢ T := by
      change e (e.symm p) ∈ S ×ˢ T ↔ _
      rw [e.apply_symm_apply]
    by_cases h : p ∈ S ×ˢ T
    · rw [Set.indicator_of_mem (hp.mpr h), Set.indicator_of_mem h]
      congr 1
      exact physicalPacketSplit_symm d p.1 p.2
    · rw [Set.indicator_of_notMem (fun hc => h (hp.mp hc)), Set.indicator_of_notMem h]
  change Integrable (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) volume at hi
  rw [heq] at hi
  have hip := (integrable_indicator_iff hST).mp hi
  rw [← integral_indicator hpre, ← hmp.integral_comp e.symm.measurableEmbedding, heq,
    integral_indicator hST]
  rw [Measure.volume_eq_prod] at hip ⊢
  rw [setIntegral_prod _ hip]
  exact integral_integral_swap (by simpa only [Measure.prod_restrict, IntegrableOn, Function.uncurry_def] using hip)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
theorem weighted_normalCutoff_bound_of_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z k) (norm_nonneg (η z))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.FiberCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
theorem weighted_normalCutoff_bound_of_active_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, η z ≠ 0 → ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : η z = 0
  · simp only [hz, norm_zero, zero_mul, mul_zero, le_refl]
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z hz k) (norm_nonneg (η z))
theorem exists_uniform_physical_spatial_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ y in euclideanCoordinates c ⁻¹'
          Icc (physicalBoxLower (physicalOptionCoordinates c))
            (physicalBoxUpper (physicalOptionCoordinates c)),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (physicalSpatialProjection d y)) k) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_cutoff_bound d (physicalOptionCoordinates c)
  refine ⟨M, hM, ?_⟩
  intro a τ ha ht ht' k
  have heq := (measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
    (euclideanCoordinates c).toHomeomorph.measurableEmbedding
    (fun x => normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
      (complexSpatialProjection (physicalOptionCoordinates c) x)) k)
    (Icc (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c)))
  simp only [complexSpatialProjection_euclidean] at heq
  rw [heq]
  exact hbound a τ ha ht ht' k
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.LocalizedCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology
theorem normalCutoffWeight_eq_of_sublevel {r R : ℝ}
    (heq : r < 0 → R = r) (hneg : R < 0 ↔ r < 0) (k : ℕ) :
    normalCutoffWeight R k = normalCutoffWeight r k := by
  by_cases h : r < 0
  · rw [heq h]
  · rw [normalCutoffWeight_zero (le_of_not_gt h),
      normalCutoffWeight_zero (le_of_not_gt (fun hR => h (hneg.mp hR)))]
theorem physical_extension_cutoff_weight {d : ℕ}
    (a : ℝ) (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hneg : ∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : energyComplexTime z ∈ T)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (k : ℕ) :
    normalCutoffWeight (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) k =
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection d y)) k := by
  rw [fullPhysicalProjection_fiber]
  exact normalCutoffWeight_eq_of_sublevel
    (fun h => (heq _ hz _ h.le).eq_of_nhds) (hneg _ hz _) k
theorem exists_uniform_physical_weighted_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ), 0 < a →
      ∀ (T : Set ℂ), (∀ τ ∈ T, a ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4) →
      ∀ (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ), Continuous R →
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) →
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) →
      ∀ (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)), MeasurableSet S → Bornology.IsBounded S →
      (∀ z, (fiberEmbedding (d + 1) 3 z) ⁻¹' S ⊆
        euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) →
      ∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ), Continuous η → Integrable η →
      (energyComplexTime '' tsupport η ⊆ T) → ∀ k : ℕ,
      (∫ x in S, normalCutoffWeight (R (fullPhysicalProjection d x)) k *
        ‖η (timeProjection (d + 1) 3 x)‖) ≤ M * ∫ z, ‖η z‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_spatial_cutoff_bound c
  refine ⟨M, hM, ?_⟩
  intro a ha T hT R hR heq hneg S hS hSb hsubset η hη hηi hsupport k
  apply weighted_normalCutoff_bound_of_active_fibers hS hSb
    (hR.comp (fullPhysicalProjection d).continuous) hη hηi _ k
  intro z hz j
  have hzT : energyComplexTime z ∈ T :=
    hsupport (mem_image_of_mem energyComplexTime (subset_tsupport _ hz))
  let V := euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
    (physicalBoxUpper (physicalOptionCoordinates c))
  have hw : Continuous (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) :=
    (continuous_normalCutoffWeight j).comp
      (hR.comp ((fullPhysicalProjection d).continuous.comp
        ((continuous_fiberEmbedding (d + 1) 3).comp
          (continuous_const.prodMk continuous_id))))
  have hi : IntegrableOn (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (isBounded_euclidean_cell c _ _) hw
  calc
    _ ≤ ∫ y in V, normalCutoffWeight
        (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall (fun y => normalCutoffWeight_nonneg _ _)
      · exact Filter.Eventually.of_forall (hsubset z)
    _ = ∫ y in V, normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a
        (energyComplexTime z) (physicalSpatialProjection d y)) j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => physical_extension_cutoff_weight a R heq hneg hzT y j)
    _ ≤ M := hbound a _ ha (hT _ hzT).1 (hT _ hzT).2 j
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.TimeBox ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
public def physicalTimeBoxLower {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then -L else if (c.symm j).2 = 0 then 0 else -29
public def physicalTimeBoxUpper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then L else if (c.symm j).2 = 0 then 1 else 29
theorem physicalTimeBoxLower_le_upper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) {L : ℝ} (hL : 0 ≤ L) :
    physicalTimeBoxLower c L ≤ physicalTimeBoxUpper c L := by
  intro j
  simp only [physicalTimeBoxLower, physicalTimeBoxUpper]
  split_ifs <;> linarith
theorem fiberEmbedding_apply_zero {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (j : Fin s) :
    fiberEmbedding n s z y (0, j) = z (0, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]
theorem fiberEmbedding_apply_succ {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (j : Fin s) :
    fiberEmbedding n s z y (i.succ, j) = y (i, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]
theorem physicalTimeBox_fiber_subset {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ⊆
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  intro y hy
  constructor
  · intro j
    have h := hy.1 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxLower, physicalOptionCoordinates_slot, Prod.mk.eta] using! h
  · intro j
    have h := hy.2 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxUpper, physicalOptionCoordinates_slot, Prod.mk.eta] using! h
theorem physicalTimeBox_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) =
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  apply Subset.antisymm (physicalTimeBox_fiber_subset c b L z)
  intro y hy
  constructor
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, ite_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).1
    · have h := hy.1 (b (i, s))
      simpa only [physicalTimeBoxLower, physicalBoxLower, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, ite_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).2
    · have h := hy.2 (b (i, s))
      simpa only [physicalTimeBoxUpper, physicalBoxUpper, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h
theorem physicalTimeBox_sublevel_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) =
      physicalSpatialFiber d a (energyComplexTime z) := by
  rw [Set.preimage_inter, physicalTimeBox_fiber_eq c b L z hz]
  rw [physicalSpatialFiber_eq_cell b a (energyComplexTime z) ha ht ht' hneg]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, fullPhysicalProjection_fiber]
theorem physicalTimeBox_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) A B u z =
    setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z := by
  unfold setFiberCombinedEnergy
  rw [physicalEnergyCell_fiber, physicalTimeBox_sublevel_fiber_eq c b L a ha z ht ht' hz R hneg]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.TimeSupport ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology
theorem laplacian_nonzero_mem_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hx : Laplacian.laplacian f x ≠ 0) : x ∈ tsupport f := by
  by_contra hn
  have hz : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hh := (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds
  apply hx
  simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using hh
theorem exists_time_test_box {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : HasCompactSupport η) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ tsupport η, ∀ j : Fin 3, -L < z (0, j) ∧ z (0, j) < L := by
  obtain ⟨C, hC⟩ := hη.isBounded.exists_norm_le
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz j
  have hh : ‖z (0, j)‖ ≤ C := (PiLp.norm_apply_le z (0, j)).trans (hC z hz)
  rw [Real.norm_eq_abs, abs_le] at hh
  constructor <;> linarith [le_abs_self C]
theorem physicalTimeBox_weak_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (ht : ∀ z ∈ tsupport η, a ≤ ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ z ∈ tsupport η, ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ z ∈ tsupport η, ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) A B u z) =
    ∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  by_cases hΔ : Laplacian.laplacian η z = 0
  · simp only [hΔ, zero_mul]
  · have hzs := laplacian_nonzero_mem_tsupport hΔ
    rw [physicalTimeBox_energy_eq c b L a ha z (ht z hzs).1 (ht z hzs).2 (hz z hzs)
      R (hneg z hzs) e lam A B u]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.EnergyCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem fiberEmbedding_timeSpace {n s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Green.fiberEmbedding n s (OAI.Analysis.PDE.Green.timeProjection n s x) (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 = x := by
  rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, ← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply]
  exact (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm_apply_apply x
theorem fiber_image_congr {n s : ℕ}
    (L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hL : ∀ x, OAI.Analysis.PDE.Green.timeProjection n s (L x) = OAI.Analysis.PDE.Green.timeProjection n s x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hST : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' T) :
    (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' S) = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' T) := by
  have hm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) (hx : OAI.Analysis.PDE.Green.timeProjection n s x = z) :
      x ∈ S ↔ x ∈ T := by
    have hh := Set.ext_iff.mp hST (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2
    simpa only [Set.mem_preimage, ← hx, fiberEmbedding_timeSpace] using hh
  ext y
  have ht : OAI.Analysis.PDE.Green.timeProjection n s (L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) = z := by
    rw [← hL, ContinuousLinearEquiv.apply_symm_apply, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
  have him (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)) :
      OAI.Analysis.PDE.Green.fiberEmbedding n s z y ∈ L '' V ↔ L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) ∈ V := by
    constructor
    · rintro ⟨x, hx, heq⟩
      rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
      exact hx
    · intro hx
      exact ⟨_, hx, L.apply_symm_apply _⟩
  exact (him S).trans ((hm _ ht).trans (him T).symm)
public def physicalLatticeEnergyCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalEnergyCell d a
theorem physicalLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (lo hi : Fin (m + 1) → ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) :
    euclideanLatticeCell c (physicalCellLatticeMap c R) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0} =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · have hx : physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))
          ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
        rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
      change r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0 at hr
      rw [← hx, fullPhysicalProjection_latticeEquiv] at hr
      exact hr
    · rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, fullPhysicalProjection_latticeEquiv] using hr
theorem physicalLatticeTimeBox_weak_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H a : ℝ) (ha : 0 < a)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (ht : ∀ z ∈ tsupport η, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    (hz : ∀ z ∈ tsupport η, ∀ j : Fin 3, -H ≤ z (0, j) ∧ z (0, j) ≤ H)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ z ∈ tsupport η, ∀ q, r (OAI.Analysis.PDE.Green.energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      (euclideanLatticeCell c (physicalCellLatticeMap c R)
        (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H) ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) A B u z) =
      ∫ z, Laplacian.laplacian η z *
        OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z := by
  rw [physicalLattice_sublevel_image]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hΔ : Laplacian.laplacian η z = 0
  · simp only [hΔ, zero_mul]
  · have hzs := OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hΔ
    have hs := OAI.Analysis.PDE.Green.physicalTimeBox_sublevel_fiber_eq c b H a ha z
      (ht z hzs).1 (ht z hzs).2 (hz z hzs) r (hneg z hzs)
    have heq := fiber_image_congr (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)))
      (physicalLatticeEquiv_timeProjection _) z (hs.trans (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z).symm)
    simp only [OAI.Analysis.PDE.Green.setFiberCombinedEnergy, physicalLatticeEnergyCell, heq]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FiberMap ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialFiberChange {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : Fin n × Fin 3 → ℝ) (p : Fin n × Fin 3) : ℝ :=
  if p.2 = 0 then L (fun i => y (i, 0)) p.1 else y p
public def spatialFiberLinearEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (Fin n × Fin 3 → ℝ) ≃ₗ[ℝ] (Fin n × Fin 3 → ℝ) where
  toFun := spatialFiberChange L
  invFun := spatialFiberChange L.symm
  left_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  right_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  map_add' y z := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_add (fun k => y (k, 0)) (fun k => z (k, 0))) i
    · simp [spatialFiberChange, hα]
  map_smul' r y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_smul r (fun k => y (k, 0))) i
    · simp [spatialFiberChange, hα]
public def spatialFiberEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).trans
    ((spatialFiberLinearEquiv L).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).symm)
theorem spatialFiberEquiv_apply {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (p : Fin n × Fin 3) :
    spatialFiberEquiv L y p = spatialFiberChange L (fun q => y q) p := rfl
theorem physicalLatticeEquiv_fiberEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalLatticeEquiv L (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L y) := by
  ext ⟨i, α⟩
  rw [physicalLatticeEquiv_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · by_cases hα : α = 0 <;> simp [spatialRealChange, hα, OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero]
  · by_cases hα : α = 0 <;>
      simp [spatialRealChange, spatialFiberEquiv_apply, spatialFiberChange, hα,
        OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ]
theorem physicalLatticeEnergyCell_fiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
  let L := sideHundredLattice (spatialFramePi R)
  have hs : ∀ y, OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y ∈ OAI.Analysis.PDE.Green.physicalEnergyCell d a ↔
      y ∈ OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
    intro y
    exact Set.ext_iff.mp (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z) y
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have ht : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x = z := by
      rw [← physicalLatticeEquiv_timeProjection L, hxy, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
    have hx' : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 = x := by
      rw [← ht, fiberEmbedding_timeSpace]
    have hmem : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 ∈
        OAI.Analysis.PDE.Green.physicalEnergyCell d a := by
      rw [hx']
      exact hx
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2, (hs _).mp hmem, ?_⟩
    have he : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2) =
        OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y := by
      rw [← physicalLatticeEquiv_fiberEmbedding, hx']
      exact hxy
    have hp := congrArg (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3) he
    simpa only [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq,
      true_and] using hp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y, (hs y).mpr hy, ?_⟩
    exact physicalLatticeEquiv_fiberEmbedding L z y
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def cellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (euclideanCoordinates c).symm (Pi.single i (b i - a i))
theorem cell_face_translate {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (y : Fin m → ℝ) :
    (euclideanCoordinates c).symm (i.insertNth (b i) y) =
      (euclideanCoordinates c).symm (i.insertNth (a i) y) + cellPeriod c a b i := by
  rw [insertNth_eq_add_single i (a i) (b i) y, map_add]
  rfl
public def CompatiblePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + cellPeriod c a b i) = r x ∧
      B (x + cellPeriod c a b i) = B x ∧
      u (x + cellPeriod c a b i) = u x ∧
      v (x + cellPeriod c a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)
theorem pencil_compatible_faces {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ)
    (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hdata : CompatiblePencilData c a b r B u v)
    (t : ℝ) :
    CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v) := by
  intro i y hy
  rcases hdata i with hp | ho | hv
  · left
    constructor
    · rw [cell_face_translate c a b i y]
      exact (hp _).1
    · rw [cell_face_translate c a b i y]
      apply cofactor_secondGreenFlux_periodic_add e _ u v (cellPeriod c a b i)
      · intro x
        rw [(hp x).2.1, (hp x).2.2.1]
      · exact fun x => (hp x).2.2.1
      · exact fun x => (hp x).2.2.2
  · exact Or.inr (Or.inl (ho y hy))
  · right
    right
    obtain ⟨hvu, hdvu, hvl, hdvl⟩ := hv y hy
    exact ⟨secondGreenFlux_zero_of_test_jet _ _ _ _ _ hvu hdvu _,
      secondGreenFlux_zero_of_test_jet _ _ _ _ _ hvl hdvl _⟩
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def latticeCellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (Pi.single i (b i - a i)))
theorem lattice_face_translate {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (y : Fin m → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y)) =
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)) + latticeCellPeriod c L a b i := by
  rw [insertNth_eq_add_single i (a i) (b i) y, map_add, map_add]
  rfl
theorem latticeCoordinateField_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (F : ι → EuclideanSpace ℝ ι → ℝ)
    (hF : ∀ j x, F j (x + latticeCellPeriod c L a b i) = F j x)
    (x : Fin (m + 1) → ℝ) :
    latticeCoordinateField c F (x + L (Pi.single i (b i - a i))) =
      latticeCoordinateField c F x := by
  funext j
  simp only [latticeCoordinateField, map_add]
  exact hF _ _
public def CompatibleLatticePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + latticeCellPeriod c L a b i) = r x ∧
      B (x + latticeCellPeriod c L a b i) = B x ∧
      u (x + latticeCellPeriod c L a b i) = u x ∧
      v (x + latticeCellPeriod c L a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0)
theorem pencil_compatible_lattice_faces {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ)
    (hdata : CompatibleLatticePencilData c L a b r B u v) (t : ℝ) :
    CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v) := by
  intro i y hy
  let F := OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v
  rcases hdata i with hp | ho | hv
  · left
    apply parallelepiped_face_match_of_periodic L (latticeCoordinateField c F)
      (fun z => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm z)) i (a i) (b i)
    · apply latticeCoordinateField_periodic c L a b i F
      intro j x
      apply OAI.Analysis.PDE.Green.cofactor_secondGreenFlux_periodic_add e _ u v (latticeCellPeriod c L a b i)
      · intro x
        rw [(hp x).2.1, (hp x).2.2.1]
      · exact fun x => (hp x).2.2.1
      · exact fun x => (hp x).2.2.2
    · intro x
      simp only [map_add]
      exact (hp _).1
  · exact Or.inr (Or.inl (ho y hy))
  · right
    right
    obtain ⟨hvu, hdvu, hvl, hdvl⟩ := hv y hy
    have hz (z : Fin (m + 1) → ℝ)
        (hzv : v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L z)) = 0)
        (hzdv : fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L z)) = 0) :
        linearPiola L (latticeCoordinateField c F) z = 0 := by
      have hf : latticeCoordinateField c F (L z) = 0 := by
        funext j
        exact OAI.Analysis.PDE.Green.secondGreenFlux_zero_of_test_jet _ _ _ _ _ hzv hzdv _
      simp only [linearPiola, Function.comp_apply, hf, map_zero]
    exact ⟨congrFun (hz _ hvu hdvu) i, congrFun (hz _ hvl hdvl) i⟩
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FluxPullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.PDE.Green
public def pulledLatticeFlux {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (p : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearPiola L (latticeCoordinateField c F) (OAI.Analysis.PDE.Green.euclideanCoordinates c x) (c p)
theorem compatibleLatticeFaces_iff_pullback {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) :
    CompatibleLatticeFaces c L a b r F ↔
      OAI.Analysis.PDE.Green.CompatibleCellFaces c a b
        (fun x => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))
        (pulledLatticeFlux c L F) := by
  simp only [CompatibleLatticeFaces, OAI.Analysis.PDE.Green.CompatibleCellFaces, pulledLatticeFlux,
    ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem pulledLatticeFlux_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι)
    (hF : ∀ p x, F p (x + (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c w))) = F p x)
    (p : ι) (x : EuclideanSpace ℝ ι) :
    pulledLatticeFlux c L F p (x + w) = pulledLatticeFlux c L F p x := by
  have hp (y : Fin (m + 1) → ℝ) :
      latticeCoordinateField c F (y + L (OAI.Analysis.PDE.Green.euclideanCoordinates c w)) = latticeCoordinateField c F y := by
    funext j
    simp only [latticeCoordinateField, map_add]
    exact hF _ _
  simp only [pulledLatticeFlux, map_add]
  exact congrFun (linearPiola_add_period L (latticeCoordinateField c F) _ hp _) (c p)
theorem pulledLatticeFlux_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hF : ∀ p, F p ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))) = 0)
    (p : ι) : pulledLatticeFlux c L F p x = 0 := by
  have hz : latticeCoordinateField c F (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x)) = 0 := funext (fun j => hF _)
  simp only [pulledLatticeFlux, linearPiola, Function.comp_apply, hz, map_zero, Pi.zero_apply]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialLatticeCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem physicalSpatialProjection_fiberEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialFiberEquiv L y) = OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
  ext i
  simp only [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange]
  rfl
public def spatialCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans ((spatialFiberEquiv L).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))
@[simp] theorem spatialCellLatticeMap_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (y : Fin (m + 1) → ℝ) :
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (spatialCellLatticeMap c L y) =
      spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) := by
  simp [spatialCellLatticeMap]
theorem spatialLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (lo hi : Fin (m + 1) → ℝ)
    (r : (Option (Fin d) → ℂ) → ℝ) :
    euclideanLatticeCell c (spatialCellLatticeMap c L) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0} =
      spatialFiberEquiv L ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    have hx : spatialFiberEquiv L ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
      rw [← spatialCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, hx⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · change r (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0 at hr
      rw [← hx, physicalSpatialProjection_fiberEquiv] at hr
      exact hr
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, physicalSpatialProjection_fiberEquiv] using hr
theorem physical_spatial_lattice_faces {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (r : (Option (Fin d) → ℂ) → ℝ)
    (hbounded : ∀ q, r q ≤ 0 → ‖q‖ ≤ 28)
    (F : (Fin (d + 1) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ)
    (hperiod : ∀ p j y, F p (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) = F p y) :
    CompatibleLatticeFaces c (spatialCellLatticeMap c L)
      (OAI.Analysis.PDE.Green.physicalBoxLower (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (OAI.Analysis.PDE.Green.physicalBoxUpper (OAI.Analysis.PDE.Green.physicalOptionCoordinates c))
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (spatialCellLatticeMap c L (OAI.Analysis.PDE.Green.euclideanCoordinates c y))))) =
      (fun y => r (OAI.Analysis.PDE.Green.physicalSpatialProjection d y)) := by
    funext y
    rw [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
      physicalSpatialProjection_fiberEquiv]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_cell_compatible_faces c r hbounded
  intro p j y
  apply pulledLatticeFlux_periodic
  intro q x
  simpa only [spatialCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply] using hperiod q j x
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Cell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem spatialPacketEmbedding_eq_coordinates (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (q : Option (Fin d) → ℂ) :
    spatialPacketEmbedding d y q = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q := by
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact (spatialPiCoordinates_apply y i).symm
theorem spatialFiberEquiv_physicalEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv L (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (L x) q := by
  ext ⟨i, α⟩
  fin_cases α <;>
    simp [spatialFiberEquiv_apply, spatialFiberChange, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]
theorem spatialPacketEmbedding_lattice {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (spatialPacketEmbedding d y q) =
      spatialPacketEmbedding d ((100 : ℝ) • R y) q := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialFiberEquiv_physicalEmbedding,
    sideHundredLattice_apply, spatialFramePi_apply, spatialPacketEmbedding_eq_coordinates, map_smul]
theorem spatialPiCoordinates_mem_unitCube {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    spatialPiCoordinates d y ∈ Icc (0 : Fin (d + 1) → ℝ) 1 ↔
      y.ofLp ∈ Icc (0 : Option (Fin d) → ℝ) 1 := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hl ((finSuccEquiv d).symm i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hu ((finSuccEquiv d).symm i)
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply] using hl (finSuccEquiv d i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply] using hu (finSuccEquiv d i)
theorem physicalPacketSplit_latticeCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ =
      (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
        {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}) := by
  let L := sideHundredLattice (spatialFramePi R)
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    let x := (physicalPacketSplit d v).1
    let q := (physicalPacketSplit d v).2
    have hv' : v = spatialPacketEmbedding d x q := by
      rw [← physicalPacketSplit_symm]
      exact ((physicalPacketSplit d).symm_apply_apply v).symm
    change physicalPacketSplit d (spatialFiberEquiv L v) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
    rw [hv', spatialPacketEmbedding_lattice, physicalPacketSplit_apply,
      spatialPacketEmbedding_real, spatialPacketEmbedding_projection]
    have hc : spatialPiCoordinates d x ∈ Icc 0 1 ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 := by
      rw [hv', spatialPacketEmbedding_eq_coordinates] at hv
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈
        Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hv
      simpa only [MeasurableEquiv.apply_symm_apply, Set.mem_prod, Set.mem_ofPred_eq] using hv
    exact ⟨⟨x.ofLp, (spatialPiCoordinates_mem_unitCube x).mp hc.1, rfl⟩, hc.2⟩
  · intro hw
    change physicalPacketSplit d w ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hw
    rw [physicalPacketSplit_apply] at hw
    obtain ⟨⟨x, hx, hxeq⟩, hq⟩ := hw
    let v := spatialPacketEmbedding d (spatialFromCoordinates x) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
    refine ⟨v, ?_, ?_⟩
    · change OAI.Analysis.PDE.Green.physicalSpatialEquiv d v ∈ Icc 0 1 ×ˢ _
      rw [show v = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d
        (spatialPiCoordinates d (spatialFromCoordinates x)) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
        from spatialPacketEmbedding_eq_coordinates _ _ _]
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈ _
      rw [MeasurableEquiv.apply_symm_apply]
      exact ⟨(spatialPiCoordinates_mem_unitCube _).mpr hx, hq⟩
    · change spatialFiberEquiv L (spatialPacketEmbedding d (spatialFromCoordinates x)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)) = w
      rw [spatialPacketEmbedding_lattice, show (100 : ℝ) • R (spatialFromCoordinates x) =
        physicalSpatialRealVector d w from hxeq, ← physicalPacketSplit_symm,
        ← physicalPacketSplit_apply, MeasurableEquiv.symm_apply_apply]
theorem integral_physicalLatticeFiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    (hT : MeasurableSet {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) :
    (∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ, f y) =
      ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0},
        ∫ x in physicalSpatialCell R, f (spatialPacketEmbedding d x q) := by
  rw [physicalPacketSplit_latticeCell] at hf ⊢
  rw [physicalPacketSplit_setIntegral (isCompact_closedPhysicalSpatialCell R).measurableSet hT hf]
  apply integral_congr_ae
  filter_upwards [] with q
  exact integral_closedPhysicalSpatialCell R _
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Jacobian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def timeSpatialSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ₗ[ℝ]
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := {
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [Prod.snd_add, PiLp.add_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).1 = c • (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).2 (i, α) = c * (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α)
        simp only [PiLp.smul_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, smul_eq_mul]
  }
theorem timeSpatialSplit_symm (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpatialSplit n s).symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding n s z y :=
  OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply n s z y
theorem det_spatialFiberEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (spatialFiberEquiv L).toLinearEquiv.toLinearMap.det = L.toLinearEquiv.toLinearMap.det := by
  let e := physicalSpatialSplit d
  have he : e.toLinearEquiv.toLinearMap.comp
      ((spatialFiberEquiv L).toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap) =
      LinearMap.prodMap L.toLinearEquiv.toLinearMap (LinearMap.id :
        (Option (Fin d) → ℂ) →ₗ[ℝ] (Option (Fin d) → ℂ)) := by
    apply LinearMap.ext
    rintro ⟨x, q⟩
    change e (spatialFiberEquiv L (e.symm (x, q))) = (L x, q)
    rw [show e.symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q from rfl,
      spatialFiberEquiv_physicalEmbedding]
    exact e.apply_symm_apply (L x, q)
  have hd := LinearMap.det_conj (spatialFiberEquiv L).toLinearEquiv.toLinearMap e.toLinearEquiv
  rw [he, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at hd
  exact hd.symm
theorem det_physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (physicalLatticeEquiv L).toLinearEquiv.toLinearMap.det = L.toLinearEquiv.toLinearMap.det := by
  let e := timeSpatialSplit (d + 1) 3
  have he : e.toLinearMap.comp
      ((physicalLatticeEquiv L).toLinearEquiv.toLinearMap.comp e.symm.toLinearMap) =
      LinearMap.prodMap (LinearMap.id : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
        (spatialFiberEquiv L).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨z, y⟩
    change e (physicalLatticeEquiv L (e.symm (z, y))) = (z, spatialFiberEquiv L y)
    rw [show e.symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y from timeSpatialSplit_symm _ _ _ _,
      physicalLatticeEquiv_fiberEmbedding]
    simpa only [e, timeSpatialSplit_symm] using e.apply_symm_apply (z, spatialFiberEquiv L y)
  have hd := LinearMap.det_conj (physicalLatticeEquiv L).toLinearEquiv.toLinearMap e
  rw [he, LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_spatialFiberEquiv] at hd
  exact hd.symm
theorem det_sideHundred_spatialFrame {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (sideHundredLattice (spatialFramePi R)).toLinearEquiv.toLinearMap.det =
      (spatialCellMap R).toLinearMap.det := by
  let e := spatialPiCoordinates d
  have he : e.toLinearEquiv.toLinearMap.comp
      ((spatialCellMap R).toLinearMap.comp e.toLinearEquiv.symm.toLinearMap) =
      (sideHundredLattice (spatialFramePi R)).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    funext i
    change (e ((100 : ℝ) • R (e.symm y))) i = (100 : ℝ) * spatialFramePi R y i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hd := LinearMap.det_conj (spatialCellMap R).toLinearMap e.toLinearEquiv
  rw [he] at hd
  exact hd
theorem det_physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det =
      (spatialCellMap R).toLinearMap.det := by
  have hd := LinearMap.det_conj
    (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toLinearEquiv
  change (physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det =
    (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap.det at hd
  exact hd.trans ((det_physicalLatticeEquiv _).trans (det_sideHundred_spatialFrame R))
theorem abs_det_physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| =
      volume.real (physicalSpatialCell R) := by
  rw [det_physicalCellLatticeMap, physicalSpatialCell_volume]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
public def latticeWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.cutoffCurrent OAI.Analysis.Calculus.Current.phaseCutoff a
    (OAI.Analysis.Calculus.Current.averagedWaveCurrent (latticeKernelMeasure L h) (latticeCubeShift L) κ cR cI v) x z
theorem latticeWavePart_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C k : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  by_cases hg : OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)) = 0
  · simp only [latticeWavePart, OAI.Analysis.Calculus.Current.cutoffCurrent, hg, zero_smul, norm_zero]
    positivity
  let := latticeKernelMeasure_isProbability L h hh
  apply (OAI.Analysis.Calculus.Current.cutoffCurrent_norm_le a _ x z).trans
  have hn := norm_integral_le_of_norm_le_const (μ := latticeKernelMeasure L h)
    (Filter.Eventually.of_forall fun t => OAI.Analysis.Calculus.Current.waveCurrent_lateral_norm_le a R C k hR0 hC0
      κ cR cI v hκ hk (x + latticeCubeShift L t) z hY hR hC hv hr hg)
  simpa [OAI.Analysis.Calculus.Current.averagedWaveCurrent, measureReal_def] using! hn
theorem latticeWavePart_lateral_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C k b M : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ h ^ M := by
  have he := OAI.Analysis.Calculus.Current.exp_neg_le_rpow_of_log_bound h (b + M / 2) _ hh hlog
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) := by positivity
  have hp := mul_le_mul hpoly he (Real.exp_nonneg _) (Real.rpow_nonneg hh.le _)
  have hpow : h ^ (-b) * h ^ (b + M / 2) = h ^ (M / 2) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  rw [hpow] at hp
  have hsq := pow_le_pow_left₀ (mul_nonneg hnonneg (Real.exp_nonneg _)) hp 2
  have hsqpow : (h ^ (M / 2)) ^ 2 = h ^ M := by
    rw [pow_two, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hsqpow] at hsq
  refine (latticeWavePart_lateral_norm_le L h a R C k hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr).trans ?_
  convert hsq using 1 ; ring
theorem latticeRegularizedCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    ‖star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeRegularizedCurrent L h a κ cR cI v x z‖ ≤
      ((d : ℝ) + 2) * ‖OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z‖ * ‖latticeWavePart L h a κ cR cI v x z‖ := by
  have he : star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeRegularizedCurrent L h a κ cR cI v x z =
      star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z) ᵥ* latticeWavePart L h a κ cR cI v x z := by
    change _ ᵥ* (latticeWavePart L h a κ cR cI v x z +
      h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) = _
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, OAI.Analysis.Calculus.Current.fiberCofactor_normal_row_zero _ _ _ hY,
      smul_zero, add_zero]
  rw [he]
  simpa [OAI.Analysis.Calculus.Current.Index, norm_star, add_assoc] using OAI.Analysis.Calculus.Current.quaternion_vecMul_norm_le
    (star (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z)) (latticeWavePart L h a κ cR cI v x z)
theorem physicalLatticeCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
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
      physicalLatticeCurrent L h a κ cR cI v x‖ ≤
        (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  let z := (physicalToNullCurrentPoint d x).2
  let q := (physicalToNullCurrentPoint d x).1
  have ha := hh.trans_le hha
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z = 0 :=
    (congrFun (physicalFullDefining_eq_null d a) x).symm.trans hr
  have hw := latticeWavePart_lateral_power_bound L h a R C k b M hh hR0 hC0
    κ cR cI v hκ hk q z hY hR hC hv hr' hpoly hlog
  have hg : ‖OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / h :=
    (OAI.Analysis.Calculus.Current.fiberGradient_norm_le a ha z hay hr'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh hha)
  have hn := latticeRegularizedCurrent_normal_flux_bound L h a κ cR cI v q z hY
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (d : ℝ) + 2 by positivity)) hw (norm_nonneg _) (by positivity)
  have hb := hn.trans hp
  rw [physicalFullDefining_gradient d a x hY, physicalLatticeCurrent_eq_physicalMatrix]
  have hm := physicalMatrix_normal_row_bound
    (latticeRegularizedCurrent_isHermitian L h a hh κ cR cI v q z hY) (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a z)
  refine hm.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  rw [Real.rpow_sub hh, Real.rpow_one]
  ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Crude ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
theorem latticeWavePart_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a R C : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C)) ^ 2 := by
  let := latticeKernelMeasure_isProbability L h hh
  apply (OAI.Analysis.Calculus.Current.cutoffCurrent_norm_le a _ x z).trans
  have hpoint (t : OAI.Analysis.Calculus.Current.SpatialCube d) := OAI.Analysis.Calculus.Current.waveCurrent_norm_le_parameters
    κ cR cI v R C 0 hκ hR0 hC0 (x + latticeCubeShift L t) z hY hR hC
    (fun j i => OAI.Analysis.Calculus.Current.velocity_coordinate_le_one (v j) (hv j) i)
    (OAI.Analysis.Calculus.Current.fiber_ratio_coordinate_le_one a z hr)
    (fun j => mul_nonneg (div_nonneg (mul_nonneg (hκ j).le (norm_nonneg _)) (by norm_num))
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hn := norm_integral_le_of_norm_le_const (μ := latticeKernelMeasure L h)
    (Filter.Eventually.of_forall hpoint)
  simpa [latticeWavePart, OAI.Analysis.Calculus.Current.averagedWaveCurrent, measureReal_def] using! hn
theorem latticeWavePart_crude_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a N K C : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (_ : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hy : h ≤ ‖z none‖)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1))
    (hfreq : ∀ j, κ j ≤ K / h) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    ‖latticeWavePart L h a κ cR cI v x z‖ ≤
      (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (5 * (d + 1)) := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (hh.trans_le hy)
  have hb := latticeWavePart_norm_le L h a (K / h ^ 2) C hh (by positivity) hC0
    κ cR cI v hκ x z hY (fun j => OAI.Analysis.Calculus.Current.frequency_over_height_bound h K (κ j) _ hh
      (hκ j).le (hfreq j) hy) hC hv hr
  rw [OAI.Analysis.Calculus.Current.scale_rpow_half h K d hh hK] at hb
  have hcount' := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C) by positivity)
  have hbase : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (K ^ ((d : ℝ) / 2) / h ^ d * C) ≤
      N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) :=
    calc (Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)
        = (Fintype.card ι : ℝ) * (((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)) := by ring
      _ ≤ N / h ^ (d + 1) * (((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)) := hcount'
      _ = N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) := by
          rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]; ring
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  have hpow : h ^ (5 * (d + 1)) ≤ h ^ (2 * (2 * d + 1)) :=
    pow_le_pow_of_le_one hh.le hh1 (by omega)
  calc
    _ ≤ (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1)) ^ 2 := hb.trans hsq
    _ = (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (2 * (2 * d + 1)) := by
      rw [div_pow, ← pow_mul, Nat.mul_comm (2 * d + 1) 2]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hh _) hpow
theorem latticeRegularizedCurrent_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖z none‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 →
      ‖latticeRegularizedCurrent L h a κ cR cI v x z‖ ≤ D / h ^ (5 * (d + 1)) := by
  obtain ⟨B, hB, hcof⟩ := OAI.Analysis.Calculus.Current.regularizingCofactor_norm_bound d
  let W := (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2
  refine ⟨W + B, add_pos_of_nonneg_of_pos (sq_nonneg _) hB, ?_⟩
  intro L ι inst h a κ cR cI v x z hh hh1 hha hay hκ hcount hfreq hC hv hr
  have hw := latticeWavePart_crude_bound L h a N K C hh hh1 hN hK hC0
    κ cR cI v hκ x z (hha.trans hay) hcount hfreq hC hv hr
  have hc := hcof h a z hh hha hay hr
  have hp₁ : h ^ (48 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hp₂ : h ^ (5 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hc' : ‖h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z‖ ≤ B / h ^ (5 * (d + 1)) := by
    apply hc.trans
    calc
      _ ≤ B := mul_le_of_le_one_right hB.le hp₁
      _ ≤ B / h ^ (5 * (d + 1)) := (le_div_iff₀ (pow_pos hh _)).mpr
        (mul_le_of_le_one_right hB.le hp₂)
  change ‖latticeWavePart L h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hw hc').trans_eq (by simp [W, add_div]))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CrudeDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
theorem timeComponent_le_two_norm {d : ℕ}
    (A : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) : OAI.Analysis.Calculus.Current.timeComponent A ≤ 2 * ‖A‖ := by
  have hre (q : Quaternion ℝ) : |q.re| ≤ ‖q‖ := by
    have he := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, norm_nonneg q]
  have he (i j : OAI.Analysis.Calculus.Current.Index d) : |(A i j).re| ≤ ‖A‖ :=
    (hre _).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))
  have h00 := abs_le.mp (he none none)
  have h01 := abs_le.mp (he none (some none))
  have h10 := abs_le.mp (he (some none) none)
  have h11 := abs_le.mp (he (some none) (some none))
  simp only [OAI.Analysis.Calculus.Current.timeComponent, Quaternion.re_add, Quaternion.re_sub]
  linarith [h00.2, h01.1, h10.1, h11.2]
theorem physical_packet_density_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x) 0 0).re ≤
        D / h ^ (5 * (d + 1)) := by
  obtain ⟨D, hD, hb⟩ := latticeRegularizedCurrent_crude_bound d N K C hN hK hC0
  refine ⟨2 * D, by positivity, ?_⟩
  intro R ι _ h a κ cR cI v z x hh hh1 hha ht hκ hcount hfreq hC hv hr
  let q := physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x)
  have ha : 0 < a := hh.trans_le hha
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a q.2 ≤ 0 := by
    dsimp only [q]
    rw [physicalToNullCurrentPoint_fiber_imaginary]
    exact hr
  have hay : a ≤ ‖q.2 none‖ := by
    dsimp only [q]
    rw [physicalToNullCurrentPoint_fiber_imaginary]
    exact (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a _ ha
      (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  rw [physicalLatticeCurrent_time_entry]
  have hu := (timeComponent_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left (hb R h a κ cR cI v q.1 q.2 hh hh1 hha hay
      hκ hcount hfreq hC hv hr') (by norm_num : (0 : ℝ) ≤ 2))
  exact hu.trans_eq (by ring)
theorem exists_crude_absorption_scale (p q : ℕ) (hpq : p + 1 ≤ q) {D : ℝ} (hD : 0 ≤ D) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      D / h ^ p ≤ 1 / h ^ q := by
  let h₀ := min 1 (1 / (D + 1))
  have hden : 0 < D + 1 := by positivity
  refine ⟨h₀, lt_min zero_lt_one (one_div_pos.mpr hden), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hdh : D * h ≤ 1 := by
    have hs := (le_div_iff₀ hden).mp (hsmall.trans (min_le_right _ _))
    nlinarith
  have hp : h ^ q ≤ h ^ p * h := by
    simpa only [pow_succ] using pow_le_pow_of_le_one hh.le hh1 hpq
  apply (div_le_div_iff₀ (pow_pos hh p) (pow_pos hh q)).mpr
  calc
    D * h ^ q ≤ D * (h ^ p * h) := mul_le_mul_of_nonneg_left hp hD
    _ = (D * h) * h ^ p := by ring
    _ ≤ 1 * h ^ p := mul_le_mul_of_nonneg_right hdh (pow_nonneg hh.le _)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Normalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
theorem physicalSpatialCell_volume_pos {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    0 < volume.real (physicalSpatialCell R) := by
  rw [physicalSpatialCell_volume]
  let e : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
    R.trans ((LinearEquiv.smulOfNeZero ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d) 100 (by norm_num)).toContinuousLinearEquiv)
  exact abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero
theorem packet_coefficient_le_one {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (hnorm : ∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) (k : ι) :
    ‖(⟨cR k, cI k⟩ : ℂ)‖ ≤ 1 := by
  have hfinite : volume (physicalSpatialCell R) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedPhysicalSpatialCell R).measure_ne_top
      (measure_mono (physicalSpatialCell_subset_closed R))
  have hi : Integrable (fun _ : OAI.Analysis.Calculus.Current.SpatialSpace d => (1 : ℝ)) (volume.restrict (physicalSpatialCell R)) :=
    integrableOn_const hfinite
  have hb := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖packetBaseWave κ cR cI v 0 y‖) hi
    (Filter.Eventually.of_forall fun y => by nlinarith [hnorm y, norm_nonneg (packetBaseWave κ cR cI v 0 y)])
  rw [integral_sq_packetBaseWave R κ cR cI v m hinj hm 0, integral_const] at hb
  simp only [smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hb
  rw [← physicalSpatialCell_volume] at hb
  have hsum : (∑ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ^ 2) ≤ 1 := by
    nlinarith [physicalSpatialCell_volume_pos R]
  have hk := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖(⟨cR j, cI j⟩ : ℂ)‖)
    (Finset.mem_univ k)
  nlinarith [norm_nonneg (⟨cR k, cI k⟩ : ℂ)]
theorem compact_packet_frequency_bound {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hK : IsCompact K) :
    ∃ F : ℝ, 0 < F ∧ ∀ {h κ : ℝ} (v : Fin d → ℝ), 0 < h → 0 < κ →
      h • packetSpatialFrequency κ v ∈ K → κ ≤ F / h := by
  obtain ⟨D, hD⟩ := (hK.image continuous_gaussianFrequencyK).isBounded.exists_norm_le
  refine ⟨max D 0 + 1, by positivity, ?_⟩
  intro h κ v hh hκ hf
  have hb := hD _ (Set.mem_image_of_mem gaussianFrequencyK hf)
  rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le] at hb
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hh hκ)] at hb
  apply (le_div_iff₀ hh).mpr
  nlinarith [le_max_left D 0]
theorem packet_velocity_bound {d : ℕ} {h κ : ℝ} (v : Fin d → ℝ)
    (hh : 0 < h) (hκ : 0 < κ)
    (hv : ‖gaussianVelocity (h • packetSpatialFrequency κ v)‖ ≤ 1 / 40) :
    (∑ i, |v i| ^ 2) ≤ 1 / 1600 := by
  rw [gaussianVelocity_smul hh.ne' hh.le] at hv
  have he : ‖gaussianVelocity (packetSpatialFrequency κ v)‖ ^ 2 = ∑ i, |v i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [gaussianVelocity_packet_apply hκ, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg (gaussianVelocity (packetSpatialFrequency κ v))]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AwayZeroExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
public def awayZeroBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℂ) where
  rIn := a / 4
  rOut := a / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
public def awayZeroCutoff (a : ℝ) (ha : 0 < a) (z : ℂ) : ℝ := 1 - awayZeroBump a ha z
theorem contDiff_awayZeroCutoff (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (awayZeroCutoff a ha) :=
  contDiff_const.sub (awayZeroBump a ha).contDiff
theorem awayZeroCutoff_nonneg (a : ℝ) (ha : 0 < a) (z : ℂ) :
    0 ≤ awayZeroCutoff a ha z := sub_nonneg.mpr (awayZeroBump a ha).le_one
theorem awayZeroCutoff_eq_zero_near (a : ℝ) (ha : 0 < a) :
    awayZeroCutoff a ha =ᶠ[𝓝 (0 : ℂ)] 0 := by
  filter_upwards [(awayZeroBump a ha).eventuallyEq_one] with z hz
  simp only [awayZeroCutoff, hz, Pi.one_apply, sub_self, Pi.zero_apply]
theorem awayZeroCutoff_eq_one_near (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : a ≤ ‖z‖) :
    awayZeroCutoff a ha =ᶠ[𝓝 z] 1 := by
  have hnorm : a / 2 < ‖z‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnorm)] with w hw
  have hb : awayZeroBump a ha w = 0 := (awayZeroBump a ha).zero_of_le_dist
    (by simpa only [dist_zero_right, awayZeroBump] using hw.le)
  simp only [awayZeroCutoff, hb, sub_zero, Pi.one_apply]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def awayZeroExtension (a : ℝ) (ha : 0 < a) (Y : E → ℂ) (f : E → F) : E → F :=
  fun x => awayZeroCutoff a ha (Y x) • f x
theorem contDiff_awayZeroExtension (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : ContDiff ℝ ∞ Y) {f : E → F}
    (hf : ∀ x, Y x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (awayZeroExtension a ha Y f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Y x = 0
  · apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x from contDiffAt_const).congr_of_eventuallyEq
    have hzero : Tendsto Y (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt, hx] using (hY.continuous.continuousAt : ContinuousAt Y x)
    filter_upwards [(awayZeroCutoff_eq_zero_near a ha).comp_tendsto hzero] with y hy
    change awayZeroCutoff a ha (Y y) = 0 at hy
    simp only [awayZeroExtension, hy, zero_smul]
  · exact ((contDiff_awayZeroCutoff a ha).comp hY).contDiffAt.smul (hf x hx)
omit [NormedSpace ℝ E] in
theorem awayZeroExtension_eq_near (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : Continuous Y) (f : E → F) {x : E} (hx : a ≤ ‖Y x‖) :
    awayZeroExtension a ha Y f =ᶠ[𝓝 x] f := by
  filter_upwards [(awayZeroCutoff_eq_one_near a ha hx).comp_tendsto hY.continuousAt] with y hy
  change awayZeroCutoff a ha (Y y) = 1 at hy
  simp only [awayZeroExtension, hy, one_smul]
omit [NormedSpace ℝ E] in
theorem awayZeroExtension_periodic (a : ℝ) (ha : 0 < a) {Y : E → ℂ} {f : E → F} (p : E)
    (hY : ∀ x, Y (x + p) = Y x) (hf : ∀ x, f (x + p) = f x) (x : E) :
    awayZeroExtension a ha Y f (x + p) = awayZeroExtension a ha Y f x := by
  simp only [awayZeroExtension, hY, hf]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Extension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
local instance physicalExtensionMatrixNormedAddCommGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance physicalExtensionMatrixNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def physicalNullHeight (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℂ :=
  (physicalToNullCurrentPoint d x).2 none
theorem contDiff_physicalNullHeight (d : ℕ) : ContDiff ℝ ∞ (physicalNullHeight d) := by
  unfold physicalNullHeight physicalToNullCurrentPoint
  fun_prop
theorem physicalNullHeight_spatialTranslate (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalNullHeight d (x + physicalSpatialTranslate y) = physicalNullHeight d x := by
  simp only [physicalNullHeight, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]
theorem physicalNullHeight_on_closed_fiber (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : a ≤ ‖physicalNullHeight d x‖ := by
  apply (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (physicalToNullCurrentPoint d x).2 ha _ _).1
  · rwa [imaginaryTime_physicalToNullCurrentPoint]
  · rw [physicalFullDefining_eq_null] at hr
    exact hr.trans (by norm_num)
public def extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalLatticeCurrent R h a κ cR cI v)
public def extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalBackground d)
theorem contDiff_extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiff ℝ ∞ (extendedPhysicalLatticeCurrent R h a ha κ cR cI v) := by
  apply contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
  intro x hx
  exact contDiffAt_physicalLatticeCurrent R h a hh κ cR cI v x hx
theorem contDiffAt_physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) : ContDiffAt ℝ ∞ (physicalBackground d) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hx).norm_sq ℂ).of_le (by simp)).comp x hc.contDiffAt
theorem contDiff_extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (extendedPhysicalBackground d a ha) :=
  contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
    (contDiffAt_physicalBackground d)
theorem extendedPhysical_fields_eq_near {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  exact ⟨awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy,
    awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy⟩
theorem extendedPhysicalBackground_periodic (d : ℕ) (a : ℝ) (ha : 0 < a)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalSpatialTranslate y) =
      extendedPhysicalBackground d a ha x := by
  apply awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d y) _ x
  intro x
  simp only [physicalBackground, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]
theorem extendedPhysicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x :=
  awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d _)
    (physicalLatticeCurrent_periodic_of_dual_lattice R h a κ cR cI v i hfreq) x
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise
theorem compact_packet_frequency_lower {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) :
    ∃ k : ℝ, 0 < k ∧ ∀ {h κ : ℝ} (v : Fin d → ℝ), 0 < h → 0 < κ →
      h • packetSpatialFrequency κ v ∈ K → k / h ≤ κ := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro h κ v hh hκ hmem
    simp only [hK0, mem_empty_iff_false] at hmem
  obtain ⟨η, hη, hmin⟩ := hK.exists_isMinOn hKne continuous_gaussianFrequencyK.continuousOn
  refine ⟨gaussianFrequencyK η, hpos η hη, ?_⟩
  intro h κ v hh hκ hmem
  have hb := hmin hmem
  change gaussianFrequencyK η ≤ gaussianFrequencyK (h • packetSpatialFrequency κ v) at hb
  rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le] at hb
  exact (div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hb)
theorem packet_flux_prefactor_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h N F : ℝ) (hh : 0 < h) (_ : 0 ≤ N) (hF : 0 ≤ F)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1)) :
    (Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (F / h ^ 2) ^ ((d : ℝ) / 2) ≤
      (N * ((d : ℝ) + 1) * F ^ ((d : ℝ) / 2)) / h ^ (2 * d + 1) := by
  rw [OAI.Analysis.Calculus.Current.scale_rpow_half h F d hh hF]
  have hb := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (F ^ ((d : ℝ) / 2) / h ^ d) by positivity)
  calc (Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (F ^ ((d : ℝ) / 2) / h ^ d)
      = (Fintype.card ι : ℝ) * (((d : ℝ) + 1) * (F ^ ((d : ℝ) / 2) / h ^ d)) := by ring
    _ ≤ N / h ^ (d + 1) * (((d : ℝ) + 1) * (F ^ ((d : ℝ) / 2) / h ^ d)) := hb
    _ = (N * ((d : ℝ) + 1) * F ^ ((d : ℝ) / 2)) / h ^ (2 * d + 1) := by
        rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]; ring
theorem normalized_packet_boundary_flux {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (J : ℕ) :
    ∃ h₀ B : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < B ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ {ι : Type} [Fintype ι] (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (m : ι → Option (Fin d) → ℤ),
      0 < h → h ≤ h₀ → 1 ≤ L → B * Real.log h⁻¹ ≤ L →
      Function.Injective m → (∀ j, 0 < κ j) →
      (∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
        (m j i : ℝ) * (2 * Real.pi) / 100) →
      (∀ j, h • packetSpatialFrequency (κ j) (v j) ∈ K) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ x, h * L ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ → OAI.Analysis.PDE.Green.physicalFullDefining d (h * L) x = 0 →
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d (h * L)) x) ᵥ*
          physicalLatticeCurrent R h (h * L) κ cR cI v x‖ ≤
            (40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ J := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  obtain ⟨k, hk, hlow⟩ := compact_packet_frequency_lower hK hpos
  let P := N * ((d : ℝ) + 1) * F ^ ((d : ℝ) / 2)
  obtain ⟨h₀, hh₀, hh₀1, habs⟩ := exists_crude_absorption_scale (2 * d + 1) (2 * d + 2)
    (by omega) (show 0 ≤ P by dsimp [P]; positivity)
  let b : ℝ := (2 * d + 2 : ℕ)
  let M : ℝ := (J : ℝ) + 1
  let B := 3200 * (b + M / 2) / k
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨h₀, B, hh₀, hh₀1, hB, ?_⟩
  intro R hR ι inst h L κ cR cI v m hh hsmall hL hlog hinj hκ hm hf hnorm x ht hr
  have hh1 := hsmall.trans hh₀1
  have hha : h ≤ h * L := by nlinarith
  have ha : 0 < h * L := hh.trans_le hha
  have hy := physicalNullHeight_on_closed_fiber d (h * L) ha x ht hr.le
  have hcard : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) := by
    apply (le_div_iff₀ (pow_pos hh _)).mpr
    exact hcount R hR h hh hh1 _ m hinj hf hm
  have hpref : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      ((F / h ^ 2) ^ ((d : ℝ) / 2) * 1) ≤ h ^ (-b) := by
    rw [mul_one]
    have hp := (packet_flux_prefactor_bound h N F hh hN.le hF.le hcard).trans (habs h hh hsmall)
    simpa only [b, Real.rpow_neg hh.le, Real.rpow_natCast, one_div] using hp
  have hdecay : (b + M / 2) * Real.log h⁻¹ ≤
      (k / h) * ‖(physicalToNullCurrentPoint d x).2 none‖ / 3200 := by
    have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ k / 3200 by positivity)
    have he : k / 3200 * (B * Real.log h⁻¹) = (b + M / 2) * Real.log h⁻¹ := by
      dsimp only [B]
      field_simp
    rw [he] at hs
    have ht' := mul_le_mul_of_nonneg_left hy (show 0 ≤ k / h / 3200 by positivity)
    have he' : k / h / 3200 * (h * L) = k / 3200 * L := by field_simp
    rw [he'] at ht'
    exact hs.trans (by convert ht' using 1 ; dsimp only [physicalNullHeight] ; ring)
  have hflux := physicalLatticeCurrent_lateral_power_flux_bound R h (h * L) (F / h ^ 2) 1
    (k / h) b M hh hha (by positivity) (by norm_num) κ cR cI v hκ
    (fun j => hlow (v j) hh (hκ j) (hf j)) x hy
    (fun j => OAI.Analysis.Calculus.Current.frequency_over_height_bound h F (κ j) _ hh (hκ j).le
      (hfreq (v j) hh (hκ j) (hf j)) (hha.trans hy))
    (packet_coefficient_le_one R κ cR cI v m hinj hm hnorm)
    (fun j => packet_velocity_bound (v j) hh (hκ j) (hcap _ (hf j))) hr hpref hdecay
  simpa only [M, add_sub_cancel_right, Real.rpow_natCast] using hflux
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Divergence ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem regular_or_locally_zero_compact_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hreg : ∀ x ∈ K, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0))
    (hz : ∀ x, r x = 0 → q x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hreg x hx hrx with h | h
    · exact regular_zero_local_bound hr hq h hrx hz
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [h] with y hy
      simp only [hy, norm_zero, zero_mul, le_refl]
  · exact nonzero_local_bound hr.continuous hq.continuous hrx
theorem integral_divergence_cell_of_normal_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Icc a b,
      ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤ C * ‖r x‖)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : CompatibleBoxFaces a b r F) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let β := fun x => q x / r x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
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
theorem integral_divergence_cell_localized {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0 ∨
      ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x = 0)
    (hface : CompatibleBoxFaces a b r F) :
    (∫ x in Icc a b ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hregq : ∀ x ∈ Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hz
    rcases hreg x hx hz with h | h
    · exact Or.inl h
    · apply Or.inr
      filter_upwards [h] with y hy
      simp only [q, hy, mul_zero, Finset.sum_const_zero]
  obtain ⟨C, hC0, hC⟩ := regular_or_locally_zero_compact_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq hregq hzero
  exact integral_divergence_cell_of_normal_bound a b hab F hF hr hC0 hC hzero hface
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeightedFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem regular_product_boundary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q₀ q₁ v : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) (hrne : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖v x * q₀ x + q₁ x‖ ≤ ε * ‖v x‖ + C * ‖r x‖ := by
  obtain ⟨C₀, hC₀, hc₀⟩ := regular_boundary_compact_bound hK hε hr hq₀ hrne hbound
  obtain ⟨C₁, hC₁, hc₁⟩ := regular_zero_compact_bound hK hr hq₁ hrne hzero
  obtain ⟨V, hV⟩ := (hK.image hv).isBounded.exists_norm_le
  refine ⟨C₀ * max V 0 + C₁, by positivity, ?_⟩
  intro x hx
  have hvx : ‖v x‖ ≤ max V 0 := (hV _ (mem_image_of_mem v hx)).trans (le_max_left _ _)
  calc
    ‖v x * q₀ x + q₁ x‖ ≤ ‖v x‖ * ‖q₀ x‖ + ‖q₁ x‖ := by
      simpa only [norm_mul] using norm_add_le (v x * q₀ x) (q₁ x)
    _ ≤ ‖v x‖ * (ε + C₀ * ‖r x‖) + C₁ * ‖r x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hc₀ x hx) (norm_nonneg _)) (hc₁ x hx)
    _ ≤ _ := by nlinarith [norm_nonneg (r x), mul_le_mul_of_nonneg_left hvx hC₀]
theorem normalCutoffWeight_weighted_flux_bound {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {r q v : (Fin (m + 1) → ℝ) → ℝ} (hr : Continuous r) (hv : Continuous v)
    {ε C W : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (k : ℕ) :
    ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ε * W + ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C := by
  have hw : Continuous (fun x => ε * (normalCutoffWeight (r x) k * ‖v x‖)) :=
    continuous_const.mul (((continuous_normalCutoffWeight k).comp hr).mul hv.norm)
  have hs : Continuous (fun x => transitionSlope (-((k : ℝ) + 1) * r x) * C) :=
    (continuous_transitionSlope.comp (continuous_const.mul hr)).mul continuous_const
  have hbound : ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ∫ x in Icc a b, ε * (normalCutoffWeight (r x) k * ‖v x‖) +
        transitionSlope (-((k : ℝ) + 1) * r x) * C := by
    apply norm_integral_le_of_norm_le (hw.add hs).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg (r x) k)]
    calc
      _ ≤ normalCutoffWeight (r x) k * (ε * ‖v x‖ + C * ‖r x‖) :=
        mul_le_mul_of_nonneg_left (hq x hx) (normalCutoffWeight_nonneg (r x) k)
      _ = _ := by
        dsimp only [Pi.add_apply]
        rw [← normalCutoffWeight_mul_norm]
        ring
  rw [integral_add hw.integrableOn_Icc hs.integrableOn_Icc, integral_const_mul] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hW k) hε) le_rfl)
theorem weighted_small_normal_divergence_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : (Fin (m + 1) → ℝ) → ℝ}
    (hr : ContDiff ℝ 2 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) (hrne : ∀ x ∈ Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) = v x * q₀ x + q₁ x)
    (hface : CompatibleBoxFaces a b r F) :
    ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * W := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  obtain ⟨C, _, hC⟩ := regular_product_boundary_bound isCompact_Icc
    (hr.of_le (by norm_num)) hq₀ hq₁ hv hrne hε hzero hbound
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
  have hright : Tendsto (fun k : ℕ => ε * W +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  apply le_of_tendsto_of_tendsto' hnorm hright
  intro k
  apply normalCutoffWeight_weighted_flux_bound a b hr.continuous hv hε _ hW k
  intro x hx
  dsimp only [q]
  rw [hdecomp]
  exact hC x hx
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem regular_boundary_eventual_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r q : E → ℝ} {x : E} {B : ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B := by
    change ∀ᶠ y in 𝓝 x, r y = r x → ‖q y‖ ≤ B
    exact hz.mono (fun y hy hyr => hy (hyr.trans hrx))
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_boundary_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero
theorem compact_offset_local_bound
    {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) {q r g : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ g y + C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ g y + C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ g y + C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property) (fun z _ => hC z z.property) hx
  exact hxy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
theorem localized_product_boundary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q₀ q₁ v : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ x ∈ K, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, r y = 0 → ‖q₀ y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → q₁ y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧ (q₁ =ᶠ[𝓝 x] (fun _ => 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖v x * q₀ x + q₁ x‖ ≤ ε * ‖v x‖ + C * ‖r x‖ := by
  apply compact_offset_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hloc x hx hrx with ⟨hreg, hzero, hone⟩ | ⟨hzero, hone⟩
    · obtain ⟨C₀, hC₀, hc₀⟩ := regular_boundary_eventual_bound hr hq₀ hreg hrx hzero
      have hone' : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q₁ y‖ ≤ 0 := by
        filter_upwards [hone] with y hy hyr
        simp only [hy hyr, norm_zero, le_refl]
      obtain ⟨C₁, hC₁, hc₁⟩ := regular_boundary_eventual_bound hr hq₁ hreg hrx hone'
      have hV : ∀ᶠ y in 𝓝 x, ‖v y‖ < ‖v x‖ + 1 :=
        hv.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
      refine ⟨C₀ * (‖v x‖ + 1) + C₁, by positivity, ?_⟩
      filter_upwards [hc₀, hc₁, hV] with y hy₀ hy₁ hyV
      calc
        ‖v y * q₀ y + q₁ y‖ ≤ ‖v y‖ * ‖q₀ y‖ + ‖q₁ y‖ := by
          simpa only [norm_mul] using norm_add_le (v y * q₀ y) (q₁ y)
        _ ≤ ‖v y‖ * (ε + C₀ * ‖r y‖) + (0 + C₁ * ‖r y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hy₀ (norm_nonneg _)) hy₁
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_right hyV.le (mul_nonneg hC₀ (norm_nonneg (r y)))]
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [hzero, hone] with y hyv hyq
      simp only [hyv, hyq, zero_mul, add_zero, norm_zero, mul_zero, le_refl]
  · obtain ⟨C, hC, hc⟩ := nonzero_local_bound hr.continuous
      ((hv.mul hq₀.continuous).add hq₁.continuous) hrx
    refine ⟨C, hC, hc.mono (fun y hy => ?_)⟩
    exact hy.trans (le_add_of_nonneg_left (mul_nonneg hε (norm_nonneg _)))
theorem weighted_small_divergence_of_normal_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ Icc a b, ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤
      ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleBoxFaces a b r F) :
    ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * W := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF hr hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * W +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  exact le_of_tendsto_of_tendsto' hnorm hright
    (fun k => normalCutoffWeight_weighted_flux_bound a b hr.continuous hv hε hbound hW k)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeightedCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
theorem coordinate_weighted_small_divergence_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁) (hv : Continuous v)
    (hrne : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in e ⁻¹' Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x) =
      v x * q₀ x + q₁ x)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
    ‖∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))‖ ≤ ε * W := by
  have hc : ContDiff ℝ 2 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y w = fderiv ℝ r (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap
      (hr.of_le (by norm_num)) y w
  have hdf (i) (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y w =
        fderiv ℝ (F i) (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y w
  have hreg : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 := by
    intro y hy hyr hz
    apply hrne (e.symm y) (by simpa using hy) hyr
    ext w
    have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e w)) hz
    simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
  have hweight (k : ℕ) : (∫ y in Icc a b,
      normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) ≤ W := by
    have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y => normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) (Icc a b)
    rw [← hm]
    simpa only [e.symm_apply_apply] using hW k
  have hdec (y : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y)) =
        v (e.symm y) * q₀ (e.symm y) + q₁ (e.symm y) := by
    simpa only [hdr] using hdecomp (e.symm y)
  have hz := weighted_small_normal_divergence_bound a b hab (fun i y => F i (e.symm y))
    hfc hc (hq₀.comp e.symm.contDiff) (hq₁.comp e.symm.contDiff) (hv.comp e.symm.continuous)
    hreg hε hweight (fun y => hzero (e.symm y)) (fun y => hbound (e.symm y)) hdec hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) =
      ∫ y in Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)) := by
    simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.FluxCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
theorem coordinate_weighted_divergence_of_normal_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : E → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in e ⁻¹' Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ e ⁻¹' Icc a b,
      ‖∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
    ‖∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))‖ ≤ ε * W := by
  have hc : ContDiff ℝ 1 (fun y => r (e.symm y)) := hr.comp e.symm.contDiff
  have hfc : ∀ i, ContDiff ℝ 1 (fun y => F i (e.symm y)) :=
    fun i => (hF i).comp e.symm.contDiff
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => r (e.symm z)) y w = fderiv ℝ r (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap hr y w
  have hdf (i) (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun z => F i (e.symm z)) y w = fderiv ℝ (F i) (e.symm y) (e.symm w) := by
    simpa only using! fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF i) y w
  have hweight (k : ℕ) : (∫ y in Icc a b,
      normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) ≤ W := by
    have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y => normalCutoffWeight (r (e.symm y)) k * ‖v (e.symm y)‖) (Icc a b)
    rw [← hm]
    simpa only [e.symm_apply_apply] using hW k
  have hbound' (y : Fin (m + 1) → ℝ) (hy : y ∈ Icc a b) :
      ‖∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y)‖ ≤
        ε * ‖v (e.symm y)‖ + C * ‖r (e.symm y)‖ := by
    simpa only [hdr] using hbound (e.symm y) (by simpa using hy)
  have hz := weighted_small_divergence_of_normal_bound a b hab
    (fun i y => F i (e.symm y)) hfc hc (hv.comp e.symm.continuous) hε hweight hbound' hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in (e ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (e.symm (Pi.single i 1))) =
      ∫ y in Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)) := by
    simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz
theorem euclidean_weighted_divergence_of_normal_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b,
      ‖∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleCellFaces c a b r F) :
    ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤ ε * W := by
  have hbound' (x : EuclideanSpace ℝ ι) (hx : x ∈ euclideanCoordinates c ⁻¹' Icc a b) :
      ‖∑ i, fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x‖ ≤
        ε * ‖v x‖ + C * ‖r x‖ := by
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hbound x hx
  have hz := coordinate_weighted_divergence_of_normal_bound (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hv hε hW hbound' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Green ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem integral_divergence_coordinate_cell_localized
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {m : ℕ}
    (e : E ≃L[ℝ] (Fin (m + 1) → ℝ)) (he : MeasurePreserving e)
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : E → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ e ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0 ∨
      ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (e.symm (Pi.single i 1)) * F i x = 0)
    (hface : CompatibleBoxFaces a b (fun y => r (e.symm y)) (fun i y => F i (e.symm y))) :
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
  have hreg' : ∀ y ∈ Icc a b, r (e.symm y) = 0 →
      fderiv ℝ (fun z => r (e.symm z)) y ≠ 0 ∨
      ∀ᶠ z in 𝓝 y, ∀ i, F i (e.symm z) = 0 := by
    intro y hy hyr
    rcases hreg (e.symm y) (by simpa using hy) hyr with h | h
    · apply Or.inl
      intro hz
      apply h
      ext v
      have hh := congrArg (fun Q : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => Q (e v)) hz
      simpa only [hdr, e.symm_apply_apply, zero_apply] using hh
    · exact Or.inr ((e.symm.continuous.tendsto y).eventually h)
  have htang : ∀ y, r (e.symm y) = 0 →
      ∑ i, fderiv ℝ (fun z => r (e.symm z)) y (Pi.single i 1) * F i (e.symm y) = 0 := by
    intro y hy
    simpa only [hdr] using hzero (e.symm y) hy
  have hz := integral_divergence_cell_localized a b hab
    (fun i y => F i (e.symm y)) hfc hc hreg' htang hface
  simp_rw [hdf] at hz
  have hm := he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (e.symm (Pi.single i 1)))
    (Icc a b ∩ {y | r (e.symm y) < 0})
  simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply, hz] using hm
theorem integral_divergence_euclidean_cell_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleCellFaces c a b r F) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  have hzero' : ∀ x, r x = 0 → ∑ i : Fin (m + 1),
      fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x = 0 := by
    intro x hx
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hzero x hx
  have hreg' : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F (c.symm i) y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (h.mono (fun y hy i => hy (c.symm i)))
  have hz := integral_divergence_coordinate_cell_localized (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hreg' hzero' hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz
theorem secondGreenFlux_eventually_zero
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v =ᶠ[𝓝 x] (fun _ => 0)) :
    ∀ᶠ y in 𝓝 x, ∀ i, secondGreenFlux d K u v i y = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, v =ᶠ[𝓝 y] (fun _ => 0) := eventually_eventually_nhds.mpr hv
  filter_upwards [hloc] with y hy i
  apply secondGreenFlux_zero_of_test_jet d K u v y hy.eq_of_nhds
  rw [hy.fderiv_eq]
  simp
theorem real_operator_second_green_cell_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) *
      secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v i x = 0)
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
  have hreg' : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, secondGreenFlux d K u v i y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (secondGreenFlux_eventually_zero d K u v x h)
  have he := integral_divergence_euclidean_cell_localized c a b hab
    (secondGreenFlux d K u v) (contDiff_secondGreenFlux d K hK hu hv) hr hreg' hzero hface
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

-- === MOD: OAI.Analysis.PDE.Green.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
theorem euclidean_weighted_small_divergence_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r q₀ q₁ v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁) (hv : Continuous v)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hzero : ∀ x, r x = 0 → q₁ x = 0)
    (hbound : ∀ x, r x = 0 → ‖q₀ x‖ ≤ ε)
    (hdecomp : ∀ x, (∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x) =
      v x * q₀ x + q₁ x)
    (hface : CompatibleCellFaces c a b r F) :
    ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤ ε * W := by
  have hdec (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ r x ((euclideanCoordinates c).symm (Pi.single i 1)) * F (c.symm i) x) =
        v x * q₀ x + q₁ x := by
    simp only [euclideanCoordinates_symm_single]
    rw [c.symm.sum_comp (fun j => fderiv ℝ r x (EuclideanSpace.single j 1) * F j x)]
    exact hdecomp x
  have hz := coordinate_weighted_small_divergence_bound (euclideanCoordinates c)
    (measurePreserving_euclideanCoordinates c) a b hab (fun i => F (c.symm i))
    (fun i => hF (c.symm i)) hr hq₀ hq₁ hv hrne hε hW hzero hbound hdec hface
  have hsum (x : EuclideanSpace ℝ ι) :=
    c.symm.sum_comp (fun j => fderiv ℝ (F j) x (EuclideanSpace.single j 1))
  simpa only [euclideanCoordinates_symm_single, hsum] using hz
section NormalFlux
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
public def normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ) (r u : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ r x (d i) * realFlux d K u i x
theorem contDiff_normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ)
    {r u : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (normalRealFlux d K r u) :=
  ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
      (contDiff_realFlux d K hK hu i))
theorem secondGreenFlux_normal_decomposition (d : ι → E) (K : ι → ι → E → ℝ)
    (r u v : E → ℝ) (x : E) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) =
      v x * (-normalRealFlux d K r u x) + u x * normalRealFlux d K r v x := by
  calc
    _ = u x * normalRealFlux d K r v x - v x * normalRealFlux d K r u x := by
      simp only [normalRealFlux, secondGreenFlux, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by ring
end NormalFlux
theorem real_operator_second_green_cell_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hnormal : ∀ x, r x = 0 →
      ‖normalRealFlux (fun i => EuclideanSpace.single i 1) K r u x‖ ≤ ε)
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ ε * W := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -normalRealFlux d K r u x) :=
    (contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (contDiff_normalRealFlux d K hK hr hv)
  have he := euclidean_weighted_small_divergence_bound c a b hab (secondGreenFlux d K u v)
    (contDiff_secondGreenFlux d K hK hu hv) hr hq₀ hq₁ hv.continuous hrne hε hW
    (by intro x hx; rw [huz x hx, zero_mul])
    (by intro x hx; simpa only [norm_neg] using hnormal x hx)
    (secondGreenFlux_normal_decomposition d K r u v) hface
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)‖ ≤ ε * W at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  simpa only [realFlux_divergence d K hK hv hdiv,
    realFlux_divergence d K hK hu hdiv] using he
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem realFlux_divergence_at
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (x : E)
    (hdiv : ∀ j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]
theorem real_operator_second_green_localized_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖normalRealFlux (fun i => EuclideanSpace.single i 1) K r u y‖ ≤ ε) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r
      (secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ ε * W := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -normalRealFlux d K r u x) :=
    (contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (contDiff_normalRealFlux d K hK hr hv)
  have hloc : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → ‖-normalRealFlux d K r u y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → u y * normalRealFlux d K r v y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ((fun y => u y * normalRealFlux d K r v y) =ᶠ[𝓝 x] (fun _ => 0)) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_, ?_⟩
      · filter_upwards [hlocal] with y hy hyr
        simpa only [norm_neg] using (hy hyr).2
      · filter_upwards [hlocal] with y hy hyr
        simp only [(hy hyr).1, zero_mul]
    · refine Or.inr ⟨hz, ?_⟩
      filter_upwards [hz, secondGreenFlux_eventually_zero d K u v x hz] with y hyv hyF
      have hh := secondGreenFlux_normal_decomposition d K r u v y
      simp only [hyF, mul_zero, Finset.sum_const_zero, hyv, zero_mul, zero_add] at hh
      exact hh.symm
  have hcompact : IsCompact (euclideanCoordinates c ⁻¹' Icc a b) :=
    (euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  obtain ⟨C, hC, hbound⟩ := localized_product_boundary_bound hcompact
    (hr.of_le (by norm_num)) hq₀ hq₁ hv.continuous hε hloc
  have he := euclidean_weighted_divergence_of_normal_bound c a b hab
    (secondGreenFlux d K u v) (contDiff_secondGreenFlux d K hK hu hv)
    (hr.of_le (by norm_num)) hv.continuous hε hW
    (fun x hx => by
      rw [secondGreenFlux_normal_decomposition]
      exact hbound x hx) hface
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)‖ ≤ ε * W at he
  simp_rw [secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have hS : MeasurableSet ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hvEq : (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
        u x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => u x * t) (realFlux_divergence_at d K hK hv x hd)
    · have hfirst : fderiv ℝ v x = 0 := by simpa using hz.fderiv_eq (𝕜 := ℝ)
      have hsecond : fderiv ℝ (fderiv ℝ v) x = 0 := by
        simpa using (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      simp [fderiv_realFlux d K hK hv, hfirst, hsecond]
  have huEq : (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * ∑ i, fderiv ℝ (realFlux d K u i) x (d i)) =
      ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
        v x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => v x * t) (realFlux_divergence_at d K hK hu x hd)
    · simp only [hz.eq_of_nhds, zero_mul]
  rw [hvEq, huEq] at he
  exact he
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.NormalPairing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem realCoefficients_bilinear {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ η : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * η q)) =
      ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) ᵥ* A) ⬝ᵥ OAI.Analysis.Calculus.Quaternion.gradientMap e η).re := by
  simp only [dotProduct, Matrix.vecMul, OAI.Analysis.Calculus.Quaternion.gradientMap, Pi.star_apply, star_sum,
    Quaternion.star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul, OAI.Analysis.Calculus.Quaternion.realCoefficients,
    Fintype.sum_prod_type, smul_eq_mul]
  symm
  calc
    _ = ∑ j, ∑ i, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    _ = ∑ i, ∑ j, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ α, ∑ j, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring
theorem normalRealFlux_quaternion {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
      ((star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) ⬝ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x).re := by
  change normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
    ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))) ᵥ* A x) ⬝ᵥ
      OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ u x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))).re
  rw [← realCoefficients_bilinear]
  simp only [normalRealFlux, realFlux, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring
theorem norm_quaternion_re_le (q : Quaternion ℝ) : ‖q.re‖ ≤ ‖q‖ := by
  simpa only [Quaternion.inner_def, star_one, mul_one, norm_one, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) q (1 : Quaternion ℝ)
theorem quaternion_dotProduct_norm_le {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    ‖u ⬝ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  classical
  calc
    _ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]
theorem normalRealFlux_norm_le {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ * ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ := by
  rw [normalRealFlux_quaternion]
  exact (norm_quaternion_re_le _).trans (by
    simpa using quaternion_dotProduct_norm_le
      (star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x))
theorem normalRealFlux_bound {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    {ε G : ℝ} (hrow : ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ε * G := by
  apply (normalRealFlux_norm_le e A r u x).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrow hgrad (norm_nonneg _) ((norm_nonneg _).trans hrow)) (Nat.cast_nonneg n)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Current ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology
theorem quaternion_current_second_green_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ (n : ℝ) * ε * G * W := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ q, (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    rcases hdiv x hx with h | h
    · apply Or.inl
      intro q
      simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
      exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ h q
    · exact Or.inr h
  have hlocal : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u y‖ ≤
          (n : ℝ) * ε * G) ∨ v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_⟩
      filter_upwards [hlocal] with y hy hyr
      exact ⟨(hy hyr).1, normalRealFlux_bound e A r u y (hy hyr).2.1 (hy hyr).2.2⟩
    · exact Or.inr hz
  have h := real_operator_second_green_localized_bound c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hlocal hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem current_time_test_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x)))) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        (n + 1 : ℕ) * ε * G * W := by
  have h := quaternion_current_second_green_localized_bound e c a b hab hA hAh hdiv hu
    (hη.comp (timeProjection n s).contDiff) hr hε hG hW hboundary hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
        Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Boundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
theorem secondGreenFlux_tangent_local
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {r u v : E → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (x : E) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hnormal : (∑ i, ∑ j, K i j x *
      (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · simp only [hd, _root_.zero_apply, zero_mul, Finset.sum_const_zero]
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (hr.hasStrictFDerivAt (by norm_num)) hd (hu.differentiable (by norm_num) x) hz
  have hux : u x = 0 := huz.self_of_nhds hx
  have hflux (i : I) : secondGreenFlux d K u v i x =
      -v x * (∑ j, K i j x * (a * fderiv ℝ r x (d j))) := by
    unfold secondGreenFlux
    rw [hux, zero_mul, zero_sub]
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
    _ = 0 := by rw [hnormal]; ring
theorem boundary_pencil_tangential_kernel_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hrne : fderiv ℝ r x ≠ 0) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) (v : Fin n → Quaternion ℝ)
    (hRv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0)
    (hBv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0)
    (horth : star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    ∃ a : Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x *ᵥ v =
      fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a := by
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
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
theorem boundary_pencil_normal_cofactor_zero_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hcommon : ∃ v : Fin n → Quaternion ℝ, v ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x))
      (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · have hg : OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x = 0 := by
      funext i
      simp [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd]
    simp [hg, OAI.Analysis.PDE.Dirichlet.quaternionForm]
  obtain ⟨v, hv, hRv, hBv, horth⟩ := hcommon
  obtain ⟨a, ha⟩ := boundary_pencil_tangential_kernel_local e hr hu hB t x hd hx huz v hRv hBv horth
  exact OAI.LinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add (contDiff_const.mul hu)).contDiffAt)
    _ v hv horth a ha
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Pencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem quaternion_current_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) u v p x = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) : ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_second_green_cell_localized c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hreg hzero hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem moore_cofactor_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q) u v p x = 0)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_localized e c a b hab hA
    (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hreg hzero hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h
theorem pencil_second_green_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_localized e c a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hreg _ hface
  intro x hx
  rcases hboundary x hx with ⟨hz, hc⟩ | hz
  · apply secondGreenFlux_tangent_local OAI.Analysis.PDE.Dirichlet.coordinateVector _ hr (hu.of_le (by norm_num)) x hx hz
    rw [realCoefficients_quadratic]
    exact boundary_pencil_normal_cofactor_zero_local e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t x hx hz hc
  · have hf := (secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v x hz).self_of_nhds
    simp only [hf, mul_zero, Finset.sum_const_zero]
theorem determinant_pencil_variation_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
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
  have hgreen (t : ℝ) := pencil_second_green_localized e c a b hab hr hu hB
    (hv.of_le (by norm_num)) t hreg hboundary (hface t)
  simp_rw [quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Laplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem mooreDifferential_zero_direction (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : OAI.LinearAlgebra.Moore.mooreDifferential n A 0 = 0 :=
  (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).map_zero
theorem determinant_energy_weak_time_laplacian_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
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
  have hv := determinant_pencil_variation_localized e c a b hab hr hu hB htest
    hreg hboundary hface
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
  by_cases hΔ : Laplacian.laplacian η (timeProjection n s x) = 0
  · rw [quaternionHessian_time_only e he (hη.of_le (by norm_num)), hΔ, zero_smul,
      mooreDifferential_zero_direction]
    ring
  · rw [mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx hΔ t ht')]
    ring
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SmallQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem quaternion_current_second_green_cell_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ (n : ℝ) * ε * G * W := by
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
      ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
        (n : ℝ) * ε * G := normalRealFlux_bound e A r u x (hrow x hx) (hgrad x hx)
  have h := real_operator_second_green_cell_bound c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CurrentTime ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem current_time_test_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hface : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x)))) :
    ‖(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        (n + 1 : ℕ) * ε * G * W := by
  have h := quaternion_current_second_green_cell_bound e c a b hab hA hAh hdiv hu
    (hη.comp (timeProjection n s).contDiff) hr hrne huz hε hG hW hrow hgrad hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
        Laplacian.laplacian η (timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeakPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem reverse_sub_le_of_norm_sub_le {x y c : ℝ} (h : ‖x - y‖ ≤ c) : y - x ≤ c := by
  have hh := neg_le_abs (x - y)
  rw [← Real.norm_eq_abs] at hh
  linarith
theorem combined_fiber_energy_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηi : Integrable η) (hηpos : ∀ z, 0 ≤ η z)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hcommon : ∀ x, r x = 0 → ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G M : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hM : ∀ z k, (∫ y in (fiberEmbedding n s z) ⁻¹' (euclideanCoordinates c ⁻¹' Icc a b),
      normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (hrow : ∀ x, r x = 0 → ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ∀ x, r x = 0 → ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    (hfaceA : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) A B u z) ≤
        (n + 1 : ℕ) * ε * G * M * ∫ z, ‖η z‖ := by
  let S := (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}
  let P := spatialPencilEnergyDensity e B u
  let D := fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanCoordinates c ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclidean_cell c a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (timeProjection n s x)) :=
    (continuous_time_laplacian e he hη).comp (timeProjection n s).continuous
  have hηc : Continuous (fun x => η (timeProjection n s x)) :=
    hη.continuous.comp (timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hW (k : ℕ) : (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ M * ∫ z, ‖η z‖ :=
    weighted_normalCutoff_bound_of_fibers hbox (isBounded_euclidean_cell c a b)
      hr.continuous hη.continuous hηi hM k
  have hgreen := current_time_test_bound e he c a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hrne huz hε hG hW hrow hgrad hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) -
    ∫ x in S, η (timeProjection n s x) * J x‖ ≤
      (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) =
      ∫ x in S, η (timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_cell e he c a b hab hr hu hB hη
      hrne huz hcommon (fun x hx t ht => spatial_hessian_segment_posSemidef e hB2 hu2 x
        (hBpos x hx) (hDpos x hx).posSemidef ht) hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    dsimp only [D]
    rw [hBdet x hx, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (timeProjection n s x) * D x) ≤
      ∫ x in S, η (timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx) x
      (hDpos x hx) hlam (hequation x hx) (hann x hx)
    change lam⁻¹ * (η (timeProjection n s x) * D x) ≤ η (timeProjection n s x) * J x
    calc
      _ = η (timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) ≤ (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) := by
    rw [hsplit, henergy]
    have hnorm : (∫ x in S, η (timeProjection n s x) * J x) -
        (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) ≤
          (n + 1 : ℕ) * ε * G * (M * ∫ z, ‖η z‖) :=
      reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)) ≤ _
  rw [← integral_set_time_weight hS _ hIF]
  simpa only [mul_assoc] using hfull
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem combined_fiber_energy_localized_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηpos : ∀ z, 0 ≤ η z)
    (hreg : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hcommon : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 →
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 →
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      η (timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hspatial : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc a b,
      normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hfaceA : CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) A B u z) ≤
        (n + 1 : ℕ) * ε * G * W := by
  let S := (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}
  let P := spatialPencilEnergyDensity e B u
  let D := fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanCoordinates c ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclidean_cell c a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (timeProjection n s x)) :=
    (continuous_time_laplacian e he hη).comp (timeProjection n s).continuous
  have hηc : Continuous (fun x => η (timeProjection n s x)) :=
    hη.continuous.comp (timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hgreen := current_time_test_localized_bound e he c a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hε hG hW hboundary hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) -
    ∫ x in S, η (timeProjection n s x) * J x‖ ≤ (n + 1 : ℕ) * ε * G * W at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) =
      ∫ x in S, η (timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_localized e he c a b hab
      hr hu hB hη hreg hcommon hspatial hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    by_cases hz : η (timeProjection n s x) = 0
    · simp only [hz, zero_mul]
    · dsimp only [D]
      rw [hBdet x hx hz, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (timeProjection n s x) * D x) ≤
      ∫ x in S, η (timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    by_cases hz : η (timeProjection n s x) = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx hz) x
      (hDpos x hx hz) hlam (hequation x hx hz) (hann x hx hz)
    change lam⁻¹ * (η (timeProjection n s x) * D x) ≤ η (timeProjection n s x) * J x
    calc
      _ = η (timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) ≤ (n + 1 : ℕ) * ε * G * W := by
    rw [hsplit, henergy]
    have hnorm := reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (timeProjection n s x) *
      combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)) ≤ _
  rw [← integral_set_time_weight hS _ hIF]
  exact hfull
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Faces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology
theorem fullPhysicalProjection_spatial_coordinate_norm {d : ℕ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 1)) (j : Fin 3) (hj : j ≠ 0) :
    ‖x (i.succ, j)‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
  let q := (fullPhysicalProjection d x).2 (finSuccEquiv d i)
  have hr : q.re = x (i.succ, 1) := by simp [q, fullPhysicalProjection]
  have hi : q.im = x (i.succ, 2) := by simp [q, fullPhysicalProjection]
  have hb : ‖q‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
    exact norm_le_pi_norm ((fullPhysicalProjection d x).2) (finSuccEquiv d i)
  fin_cases j
  · exact (hj rfl).elim
  · change ‖x (i.succ, 1)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hr, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm q).trans hb
  · change ‖x (i.succ, 2)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hi, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm q).trans hb
theorem physical_face_coordinate {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    (euclideanCoordinates c).symm (i.insertNth t y) (c.symm i) = t := by
  have h := physical_euclideanCoordinates_apply c
    ((euclideanCoordinates c).symm (i.insertNth t y)) i
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Fin.insertNth_apply_same] using h.symm
theorem euclideanCoordinates_symm_single_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (i : Fin (m + 1)) (t : ℝ) :
    (euclideanCoordinates c).symm (Pi.single i t) = t • EuclideanSpace.single (c.symm i) 1 := by
  have h : (Pi.single i t : Fin (m + 1) → ℝ) = t • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [h, map_smul, euclideanCoordinates_symm_single]
theorem physical_spatial_faces_time_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (a b : ℝ)
    (j : Fin (d + 1)) (s : Fin 3) (hci : c.symm i = (j.succ, s)) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth b y)) =
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth a y)) := by
  rw [insertNth_eq_add_single, map_add, euclideanCoordinates_symm_single_scalar, map_add,
    map_smul, hci]
  change _ + (b - a) • timeProjection (d + 1) 3 (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, s)) = _
  rw [timeProjection_coordinate_succ, smul_zero, add_zero]
theorem physical_time_face_notMem_tsupport {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (s : Fin 3) (hci : c.symm i = (0, s))
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {L : ℝ}
    (hL : ∀ z ∈ tsupport η, -L < z (0, s) ∧ z (0, s) < L) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth L y)) ∉ tsupport η ∧
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth (-L) y)) ∉ tsupport η := by
  have hp (t : ℝ) :
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth t y)) (0, s) = t := by
    change (euclideanCoordinates c).symm (i.insertNth t y) (0, s) = t
    rw [← hci]
    exact physical_face_coordinate c i y t
  constructor
  · intro h
    have hh := (hL _ h).2
    rw [hp] at hh
    exact (lt_irrefl _ hh)
  · intro h
    have hh := (hL _ h).1
    rw [hp] at hh
    exact (lt_irrefl _ hh)
theorem physical_time_box_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbounded : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = F p x)
    (hzero : ∀ x, timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x)) F := by
  intro i y hy
  by_cases hi : (c.symm i).1 = 0
  · apply Or.inr ∘ Or.inr
    have hci : c.symm i = (0, (c.symm i).2) := Prod.ext hi rfl
    have hz := physical_time_face_notMem_tsupport c i y (c.symm i).2 hci
      (fun z hz => hL z hz (c.symm i).2)
    constructor
    · simpa only [physicalTimeBoxUpper, hi, ite_true] using hzero _ hz.1 (c.symm i)
    · simpa only [physicalTimeBoxLower, hi, ite_true] using hzero _ hz.2 (c.symm i)
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have hci : c.symm i = (j.succ, (c.symm i).2) := Prod.ext hj.symm rfl
    let xu := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxUpper c L i) y)
    let xl := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxLower c L i) y)
    have ht : timeProjection (d + 1) 3 xu = timeProjection (d + 1) 3 xl :=
      physical_spatial_faces_time_eq c i y _ _ j _ hci
    by_cases hs : (c.symm i).2 = 0
    · have hc0 : c.symm i = (j.succ, 0) := hci.trans (Prod.ext rfl hs)
      have hd : physicalTimeBoxUpper c L i - physicalTimeBoxLower c L i = 1 := by
        simp [physicalTimeBoxUpper, physicalTimeBoxLower, hi, hs]
      have hxeq : xu = xl + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0) := by
        dsimp only [xu, xl]
        rw [insertNth_eq_add_single, hd, map_add, euclideanCoordinates_symm_single, hc0]
        rfl
      apply Or.inl
      change R (fullPhysicalProjection d xu) = R (fullPhysicalProjection d xl) ∧
        F (c.symm i) xu = F (c.symm i) xl
      rw [hxeq, fullPhysicalProjection_real_translation, hperiod]
      exact ⟨rfl, rfl⟩
    · by_cases hz : timeProjection (d + 1) 3 xu ∈ tsupport η
      · apply Or.inr ∘ Or.inl
        change 0 ≤ R (fullPhysicalProjection d xu) ∧ 0 ≤ R (fullPhysicalProjection d xl)
        have hxl : timeProjection (d + 1) 3 xl ∈ tsupport η := ht ▸ hz
        have hcu : xu (j.succ, (c.symm i).2) = 29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxUpper c L i)
          change xu (c.symm i) = physicalTimeBoxUpper c L i at h
          have h' : xu (c.symm i) = 29 := by
            simpa only [physicalTimeBoxUpper, hi, hs, ite_false] using h
          rw [hci] at h'
          exact h'
        have hcl : xl (j.succ, (c.symm i).2) = -29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxLower c L i)
          change xl (c.symm i) = physicalTimeBoxLower c L i at h
          have h' : xl (c.symm i) = -29 := by
            simpa only [physicalTimeBoxLower, hi, hs, ite_false] using h
          rw [hci] at h'
          exact h'
        constructor
        · by_contra hn
          have hb := hbounded xu hz (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xu j _ hs
          rw [hcu] at hc
          norm_num at hc
          linarith
        · by_contra hn
          have hb := hbounded xl hxl (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xl j _ hs
          rw [hcl] at hc
          norm_num at hc
          linarith
      · apply Or.inr ∘ Or.inr
        exact ⟨hzero xu hz _, hzero xl (fun h => hz (ht.symm ▸ h)) _⟩
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.FluxFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
theorem time_test_zero_off_tsupport {n s : ℕ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s} (hx : timeProjection n s x ∉ tsupport η) :
    (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hz : η =ᶠ[𝓝 (timeProjection n s x)] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz.comp_tendsto ((timeProjection n s).continuous.tendsto x)
theorem time_test_spatial_periodic {n s : ℕ} (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (j : Fin n) (k : Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    η (timeProjection n s (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, k))) = η (timeProjection n s x) := by
  rw [map_add, timeProjection_coordinate_succ, add_zero]
theorem physical_time_box_secondGreen_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbound : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (K : (Fin (d + 2) × Fin 3) → (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hK : ∀ p q (j : Fin (d + 1)) x, K p q (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = K p q x)
    (hu : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x))
      (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u (fun x => η (timeProjection (d + 1) 3 x))) := by
  apply physical_time_box_compatible_faces c L R η hL hbound
  · intro p j x
    exact secondGreenFlux_periodic_add OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))
      (fun p q => hK p q j) (hu j) (time_test_spatial_periodic η j 0) p x
  · intro x hx p
    exact (secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ x
      (time_test_zero_off_tsupport hx)).self_of_nhds p
theorem physical_time_box_cofactor_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbound : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (e : Fin 3 → Quaternion ℝ) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hB : ∀ (j : Fin (d + 1)) x, B (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = B x)
    (hu : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x) (t : ℝ) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x))
      (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (d + 2)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q)
        u (fun x => η (timeProjection (d + 1) 3 x))) := by
  apply physical_time_box_secondGreen_faces c L R η hL hbound _ u _ hu
  intro p q j x
  rw [quaternionHessian_periodic_add e (fun y => B y + t * u y)
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) (fun y => by rw [hB j y, hu j y])]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def physicalCutoffConstant {d k : ℕ} (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : ℝ :=
  Classical.choose (exists_uniform_physical_weighted_cutoff_bound c)
theorem physicalCutoffConstant_nonneg {d k : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : 0 ≤ physicalCutoffConstant c :=
  (Classical.choose_spec (exists_uniform_physical_weighted_cutoff_bound c)).1
public def physicalPropagationDomain (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {x | (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) ∧
    physicalFullDefining d a x < 0}
theorem physical_combined_energy_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = A x)
    (hdiv : ∀ x ∈ physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = u x)
    (hcommon : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ physicalPropagationDomain d a, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖energyComplexTime z‖ ∧ ‖energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam (physicalEnergyCell d a) A B u z) ≤
      (d + 2 : ℕ) * ε * G * physicalCutoffConstant b * ∫ z, η z := by
  let T := energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := exists_time_test_box hηs
  let lo := physicalTimeBoxLower c L
  let hi := physicalTimeBoxUpper c L
  let r := fun x => R (fullPhysicalProjection d x)
  let S := (euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : timeProjection (d + 1) 3 x ∈ tsupport η) : (fullPhysicalProjection d x).1 ∈ T := by
    rw [fullPhysicalProjection_fst]
    exact mem_image_of_mem energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (fullPhysicalProjection d x).1
      (fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hxT : (fullPhysicalProjection d x).1 ∈ T) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G :=
    physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G hboundary hxT hx
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hxT : (fullPhysicalProjection d x).1 ∈ T
    · refine Or.inl ⟨(hboundary' x hxT hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (time_test_eventually_zero_of_notMem (Subset.refl T) hxT)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (time_test_zero_off_tsupport hz)
  have hW : ∀ j : ℕ, (∫ x in euclideanCoordinates c ⁻¹' Icc lo hi,
      normalCutoffWeight (r x) j * ‖η (timeProjection (d + 1) 3 x)‖) ≤
      physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (isBounded_euclidean_cell c lo hi)
      (physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hfaceA : CompatibleCellFaces c lo hi r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (timeProjection (d + 1) 3 x))) := by
    apply physical_time_box_secondGreen_faces c L R η hLs hbound _ u _ hup
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_time_box_cofactor_faces c L R η hLs hbound e B u hBp hup
  have hweak := combined_fiber_energy_localized_weak_bound e he c lo hi
    (physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x
      (hBpos x (hactive x hx (laplacian_nonzero_mem_tsupport hz)))
      (hDpos x (hactive x hx (laplacian_nonzero_mem_tsupport hz))).posSemidef ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hxT : (fullPhysicalProjection d x).1 ∈ T
      · exact Or.inl ⟨fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hxT hx⟩
      · exact Or.inr (time_test_eventually_zero_of_notMem (Subset.refl T) hxT))
    hfaceA hfaceC
  have heq := physicalTimeBox_weak_energy_eq c b L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem energyComplexTime hz) q) e lam A B u
  change (∫ z, Laplacian.laplacian η z * setFiberCombinedEnergy e lam
    ((euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r x < 0}) A B u z) ≤
      (d + 2 : ℕ) * ε * G * (physicalCutoffConstant b * ∫ z, ‖η z‖) at hweak
  rw [heq] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BoundaryGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
theorem contDiffAt_physicalFullDefining (d : ℕ) (a : ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : physicalNullHeight d x ≠ 0) :
    ContDiffAt ℝ ∞ (OAI.Analysis.PDE.Green.physicalFullDefining d a) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 =>
      (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  rw [physicalFullDefining_eq_null]
  exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hx).of_le (by simp)).comp x hc.contDiffAt
theorem physicalFullDefining_fderiv_ne_zero (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (ht' : ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ≤ 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    fderiv ℝ (OAI.Analysis.PDE.Green.physicalFullDefining d a) x ≠ 0 := by
  let p := OAI.Analysis.PDE.Green.fullPhysicalProjection d x
  let f : ℂ × (Option (Fin d) → ℂ) → ℝ := fun q =>
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a q.1 q.2
  have hp : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 = 0 := hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hp.le.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have he : ContDiff ℝ ∞ (fun q : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2) := by
    have ht : ContDiff ℝ ∞ (OAI.Analysis.Calculus.Current.physicalTimeOffset (d := d)) := by
      apply contDiff_pi.mpr
      intro i
      cases i with
      | none => simpa only [OAI.Analysis.Calculus.Current.physicalTimeOffset, id_eq] using contDiff_id.const_smul ((Real.sqrt 2)⁻¹)
      | some i => cases i with
        | none => simpa only [OAI.Analysis.Calculus.Current.physicalTimeOffset, id_eq] using contDiff_id.const_smul (-(Real.sqrt 2)⁻¹)
        | some i => exact contDiff_const
    exact ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd).add (ht.comp contDiff_fst)
  have hf : DifferentiableAt ℝ f p :=
    (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hY).of_le (by simp)).comp p he.contDiffAt).differentiableAt (by simp)
  have hn : fderiv ℝ f p ≠ 0 := by
    intro hz
    have hs : fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1) p.2 = 0 := by
      have hd := (hf.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
      change fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1) p.2 =
        (fderiv ℝ f p).comp (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ _)) at hd
      rw [hz, ContinuousLinearMap.zero_comp] at hd
      exact hd
    have hl := OAI.Analysis.Calculus.Current.physicalFiberDefining_fderiv_norm_lower a p.1 p.2 ha ht ht' hp.le
      (by rw [hp]; norm_num)
    rw [hs, norm_zero] at hl
    norm_num at hl
  exact OAI.Analysis.PDE.Green.fderiv_comp_surjective_ne_zero (OAI.Analysis.PDE.Green.fullPhysicalProjection d)
    (OAI.Analysis.PDE.Green.fullPhysicalProjection_surjective d) hf hn
theorem physicalFullDefining_gradient_norm_le (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x‖ ≤
      40 * ((d : ℝ) + 1) ^ 2 / a := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  rw [physicalFullDefining_gradient d a x hY]
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 ≤ 0 := by
    rwa [physicalFullDefining_eq_null] at hr
  exact (norm_physicalVector_le _).trans
    ((mul_le_mul_of_nonneg_left (OAI.Analysis.Calculus.Current.fiberGradient_norm_le a ha _ hy hr') (by norm_num)).trans_eq (by ring))
theorem quaternionGradient_factor_of_fderiv {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {u r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} {b : ℝ}
    (hb : fderiv ℝ u x = b • fderiv ℝ r x) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x = b • OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x := by
  have he : OAI.Analysis.PDE.Dirichlet.realGradient u x = b • OAI.Analysis.PDE.Dirichlet.realGradient r x := by
    funext i
    simp only [OAI.Analysis.PDE.Dirichlet.realGradient, hb, smul_apply, Pi.smul_apply]
  funext i
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, he, OAI.Analysis.Calculus.Quaternion.gradientMap, Pi.smul_apply, smul_eq_mul,
    mul_smul, Finset.smul_sum]
theorem physical_boundary_gradient_of_barrier {d : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : Differentiable ℝ u)
    (hbar : ∀ y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, B * OAI.Analysis.PDE.Green.physicalFullDefining d a y ≤ u y ∧ u y ≤ 0)
    (hzero : ∀ y, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a y = 0 → u y = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ B * (40 * ((d : ℝ) + 1) ^ 2 / a) := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).continuous).norm
  have hn : ∀ᶠ y in 𝓝 x, OAI.Analysis.PDE.Green.physicalFullDefining d a y < 0 → y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact fun hyr => ⟨hy, hyr⟩
  obtain ⟨b, hb0, hbB, hfactor⟩ := OAI.Analysis.PDE.Dirichlet.boundary_gradient_factor_of_barriers (hu x)
    ((contDiffAt_physicalFullDefining d a x hY).differentiableAt (by simp))
    (hzero x ht hr) hr (physicalFullDefining_fderiv_ne_zero d a ha x ht.1.le ht.2.le hr)
    (le_refl (0 : ℝ)) hB (fun y hy => by simpa only [zero_mul] using hbar y hy) hn
  rw [quaternionGradient_factor_of_fderiv OAI.Analysis.Calculus.Quaternion.threeSlots hfactor, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hb0]
  exact mul_le_mul hbB (physicalFullDefining_gradient_norm_le d a ha x ht.1.le hr.le)
    (norm_nonneg _) hB
theorem physical_boundary_gradient_of_local_barrier {d : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → DifferentiableAt ℝ u x)
    (hbar : ∀ y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, B * OAI.Analysis.PDE.Green.physicalFullDefining d a y ≤ u y ∧ u y ≤ 0)
    (hzero : ∀ y, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a y = 0 → u y = 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
    ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ B * (40 * ((d : ℝ) + 1) ^ 2 / a) := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le
  have hY : physicalNullHeight d x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).continuous).norm
  have hn : ∀ᶠ y in 𝓝 x, OAI.Analysis.PDE.Green.physicalFullDefining d a y < 0 → y ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact fun hyr => ⟨hy, hyr⟩
  obtain ⟨b, hb0, hbB, hfactor⟩ := OAI.Analysis.PDE.Dirichlet.boundary_gradient_factor_of_barriers (hu x ht hr.le)
    ((contDiffAt_physicalFullDefining d a x hY).differentiableAt (by simp))
    (hzero x ht hr) hr (physicalFullDefining_fderiv_ne_zero d a ha x ht.1.le ht.2.le hr)
    (le_refl (0 : ℝ)) hB (fun y hy => by simpa only [zero_mul] using hbar y hy) hn
  rw [quaternionGradient_factor_of_fderiv OAI.Analysis.Calculus.Quaternion.threeSlots hfactor, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hb0]
  exact mul_le_mul hbB (physicalFullDefining_gradient_norm_le d a ha x ht.1.le hr.le)
    (norm_nonneg _) hB
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LargeBackground ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def largeBackground (d : ℕ) (h : ℝ) : ℝ := (h ^ (30 * (d + 1)))⁻¹
theorem largeBackground_pos (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 < largeBackground d h :=
  inv_pos.mpr (pow_pos hh _)
theorem physical_density_le_largeBackground (n : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < h → h ≤ h₀ → h ≤ a → a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re ≤
        largeBackground (n + 1) h ^ (n + 1) := by
  obtain ⟨D, hD, hb⟩ := physical_packet_density_crude_bound (n + 1) N K C hN hK hC0
  have hpq : 5 * (n + 2) + 1 ≤ 30 * (n + 2) * (n + 1) := by nlinarith
  obtain ⟨h₀, hh₀, hh₀1, habs⟩ :=
    exists_crude_absorption_scale (5 * (n + 2)) (30 * (n + 2) * (n + 1)) hpq hD.le
  refine ⟨h₀, hh₀, hh₀1, ?_⟩
  intro R ι _ h a κ cR cI v z x hh hsmall hha ht hκ hcount hfreq hC hv hr
  have hbound := (hb R h a κ cR cI v z x hh (hsmall.trans hh₀1) hha ht
    hκ hcount hfreq hC hv hr).trans (habs h hh hsmall)
  simpa only [largeBackground, inv_pow, ← pow_mul, one_div, Nat.add_assoc] using hbound
end OAI.Analysis.PDE.Concentration
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m7 : Prop := ∀ q : Quaternion ℝ, ‖q.re‖ ≤ ‖q‖
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m7
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 => h a0 a1 a2 a3 a4 a5 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
