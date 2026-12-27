import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.DiskMaximal.Scales ===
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
open MeasureTheory Set Filter
open scoped Topology NNReal Real
noncomputable section
namespace DiskScales
public def width (δ : ℝ) (n : ℕ) : ℝ := δ*(1/2 : ℝ)^n
lemma width_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < width δ n := by
  unfold width
  positivity
lemma width_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : width δ n ≤ δ := by
  unfold width
  exact mul_le_of_le_one_right hδ (pow_le_one₀ (by norm_num) (by norm_num))
lemma width_succ (δ : ℝ) (n : ℕ) : width δ (n+1) = width δ n / 2 := by
  simp only [width, pow_succ]
  ring
lemma width_antitone {δ : ℝ} (hδ : 0 ≤ δ) : Antitone (width δ) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [width_succ]
  have : 0 ≤ width δ n := mul_nonneg hδ (pow_nonneg (by norm_num) _)
  linarith
lemma tendsto_width (δ : ℝ) : Tendsto (width δ) atTop (𝓝 0) := by
  change Tendsto (fun n => δ*(1/2 : ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).const_mul δ
lemma width_rpow {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ) (n : ℕ) :
    (width δ n)^p = δ^p*((1/2 : ℝ)^p)^n := by
  rw [width, Real.mul_rpow hδ (pow_nonneg (by norm_num) n)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (n : ℝ) p, Real.rpow_mul (by norm_num), Real.rpow_natCast]
lemma ratio_norm_lt {p : ℝ} (hp : 0 < p) : ‖(1/2 : ℝ)^p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hp
lemma summable_width_rpow {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    Summable (fun n => (width δ n)^p) := by
  simp_rw [width_rpow hδ]
  exact (summable_geometric_of_norm_lt_one (ratio_norm_lt hp)).mul_left _
lemma tsum_width_rpow {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) :
    (∑' n, (width δ n)^p) = δ^p / (1-(1/2 : ℝ)^p) := by
  simp_rw [width_rpow hδ]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (ratio_norm_lt hp)]
  rfl
lemma scaled_increment {Cs A t δ M L : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A)
    (hAt : A ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : M ≤ A*δ^(-(1/50 : ℝ))) (hL : L ≤ 648/δ) :
    2*δ^(1/5 : ℝ)*M+14*(t*δ^(1/10 : ℝ))+
      (L+2*(3*L+1))*Cs*δ^(2*(1-(1/100 : ℝ)))*A ≤
      (16+4538*Cs)*t*δ^(1/10 : ℝ) := by
  have ht : 0 ≤ t := hA.trans hAt
  have hc : L+2*(3*L+1) ≤ 4538/δ := by
    have hh : L*δ ≤ 648 := (le_div_iff₀ hδ).mp hL
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have he1 : δ^(1/5 : ℝ)*δ^(-(1/50 : ℝ)) = δ^(9/50 : ℝ) := by
    rw [← Real.rpow_add hδ]
    norm_num
  have he2 : δ⁻¹*δ^(2*(1-(1/100 : ℝ))) = δ^(49/50 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hδ]
    norm_num
  have hb1 : δ^(9/50 : ℝ) ≤ δ^(1/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hb2 : δ^(49/50 : ℝ) ≤ δ^(1/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hm : 2*δ^(1/5 : ℝ)*M ≤ 2*t*δ^(1/10 : ℝ) := by
    calc
      _ ≤ 2*δ^(1/5 : ℝ)*(A*δ^(-(1/50 : ℝ))) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2*A*δ^(9/50 : ℝ) := by rw [← he1]; ring
      _ ≤ 2*t*δ^(1/10 : ℝ) := mul_le_mul (by linarith) hb1
        (Real.rpow_nonneg hδ.le _) (by positivity)
  have hf : (L+2*(3*L+1))*Cs*δ^(2*(1-(1/100 : ℝ)))*A ≤
      4538*Cs*t*δ^(1/10 : ℝ) := by
    calc
      _ ≤ (4538/δ)*Cs*δ^(2*(1-(1/100 : ℝ)))*A := by gcongr
      _ = 4538*Cs*A*δ^(49/50 : ℝ) := by rw [← he2]; ring
      _ ≤ 4538*Cs*t*δ^(1/10 : ℝ) := mul_le_mul (by gcongr) hb2
        (Real.rpow_nonneg hδ.le _) (by positivity)
  nlinarith
lemma exists_admissible_width : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1/4 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → δ ≤ (δ^(1/5 : ℝ))^2/1600 := by
  have ht : Tendsto (fun δ : ℝ => δ^(3/5 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3/5)).tendsto 0
  have hev := ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1600)
  obtain ⟨l,u,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  let d := min (u/2) (1/4)
  have hd : 0 < d := lt_min (by linarith [hu.2]) (by norm_num)
  refine ⟨d, hd, min_le_right _ _, fun δ hδ hδd => ?_⟩
  have hdltu : d < u := lt_of_le_of_lt (min_le_left _ _) (by linarith [hu.2])
  have hp : δ^(3/5 : ℝ) < 1/1600 := hs ⟨lt_trans hu.1 hδ, lt_of_le_of_lt hδd hdltu⟩
  have he : δ = δ^(3/5 : ℝ)*(δ^(1/5 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
    norm_num
  calc
    δ = δ^(3/5 : ℝ)*(δ^(1/5 : ℝ))^2 := he
    _ ≤ (δ^(1/5 : ℝ))^2/1600 :=
      (mul_le_mul_of_nonneg_right hp.le (sq_nonneg _)).trans_eq (by ring)
end DiskScales
namespace LocalCancellation
open DiskGeometry DiskKernels DiskScales
variable {ι : Type*} [Fintype ι]
theorem size_sequence {Cs d t : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4)
    (hgeom : ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ (δ^(1/5 : ℝ))^2/1600)
    (ht : 0 < t) (hAt : errorPrice b (1/100) ≤ t) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤ ∑' n : ℕ, (
        (ENNReal.ofReal (t*(width d n)^(1/10 : ℝ)))⁻¹ ^ 2 *
          (ENNReal.ofReal (156*width d n/(width d n)^(1/5 : ℝ))*
            ENNReal.ofReal (coarseMass b (width d n) univ)*ENNReal.ofReal (coarseMass b (width d n) univ)) +
        (ENNReal.ofReal (t*(width d n)^(1/10 : ℝ)))⁻¹ *
          ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal (2*(200*width d n/((width d n)^(1/5 : ℝ))^2)))*
            ENNReal.ofReal (coarseMass b (width d n) univ))) ∧
      ∀ x ∉ E, ∀ r ∈ Icc (1 : ℝ) 2,
        ∀ k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
          ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩,
        (∀ n, t*(width d n)^(1/10 : ℝ) ≤ coarseMass b (width d n) (thinShell x r (width d n)) →
          (∑ j, ∫ y, star (y-x)*((kernel (k (n+1)) x y : ℂ)-kernel (k n) x y)*(b j).density y) = 0) →
        ‖∑ j, ∫ y in Metric.ball x r, (b j).density y‖ ≤
          (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
          (16+4538*Cs)*t*d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  have hd1 : d ≤ 1 := by linarith
  have hwp (n : ℕ) : 0 < width d n := width_pos hd n
  have hw1 (n : ℕ) : width d n ≤ 1 := (width_le hd.le n).trans hd1
  have hρ (n : ℕ) : 0 < (width d n)^(1/5 : ℝ) := Real.rpow_pos_of_pos (hwp n) _
  have hρ1 (n : ℕ) : (width d n)^(1/5 : ℝ) ≤ 1 :=
    Real.rpow_le_one (hwp n).le (hw1 n) (by norm_num)
  have hs (n : ℕ) := size_step b hCs (by norm_num : (1/100 : ℝ) ≤ 1)
    (hwp n) (hρ n) (hρ1 n) (hgeom _ (hwp n) (width_le hd.le n))
    (mul_pos ht (Real.rpow_pos_of_pos (hwp n) (1/10 : ℝ)))
  choose E hE hEv hEst using hs
  refine ⟨⋃ n, E n, MeasurableSet.iUnion hE,
    (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum hEv), ?_⟩
  intro x hx r hr k hz
  have hxE (n : ℕ) : x ∉ E n := fun hn => hx (mem_iUnion.mpr ⟨n,hn⟩)
  let P (n : ℕ) : ℂ := ∑ j, ∫ y, (kernel (k n) x y : ℂ)*(b j).density y
  let B : ℂ := ∑ j, ∫ y in Metric.ball x r, (b j).density y
  have hPi (n : ℕ) (j : ι) : Integrable (fun y => (kernel (k n) x y : ℂ)*(b j).density y) :=
    integrable_bounded_pairing (b j).integrable (complex_kernel_lipschitz (k n) x).continuous.aestronglyMeasurable (complex_kernel_bound (k n) x)
  have hdist (n : ℕ) : dist (P n) (P (n+1)) ≤
      (16+4538*Cs)*t*(width d n)^(1/10 : ℝ) := by
    let F (y : ℂ) : ℂ := (kernel (k (n+1)) x y : ℂ)-kernel (k n) x y
    have hL : 216/width d (n+1)+216/width d n ≤ 648/width d n := by
      rw [width_succ]
      apply le_of_eq
      ring
    have hF := (complex_kernel_lipschitz (k (n+1)) x).sub (complex_kernel_lipschitz (k n) x)
    have hbnd := hEst n x (hxE n) r hr _ F hF
      (difference_bound (k n) (k (n+1)) x)
      (difference_support (k n) (k (n+1)) (width_antitone hd.le (Nat.le_succ n)) x)
      (hz n)
    have hM : coarseMass b (width d n) univ ≤
        errorPrice b (1/100)*(width d n)^(-(1/50 : ℝ)) := by
      have hh := coarseMass_bound b (by norm_num : (0 : ℝ) ≤ 1/100) (hwp n)
      norm_num at hh
      simpa only [Real.rpow_neg (hwp n).le, div_eq_mul_inv] using hh
    have hstep := scaled_increment hCs (errorPrice_nonneg b (1/100)) hAt (hwp n) (hw1 n) hM hL
    have he : P (n+1)-P n = ∑ j, ∫ y, F y*(b j).density y := by
      change (∑ j, ∫ y, (kernel (k (n+1)) x y : ℂ)*(b j).density y) -
        (∑ j, ∫ y, (kernel (k n) x y : ℂ)*(b j).density y) = _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_sub (hPi (n+1) j) (hPi n j)]
      congr 1
      ext y
      simp only [F, sub_mul]
    rw [dist_eq_norm, norm_sub_rev, he]
    exact hbnd.trans hstep
  have hlim : Tendsto P atTop (𝓝 B) :=
    tendsto_finsetSum Finset.univ (fun j _ => tendsto_kernel_pairing k (tendsto_width d) x (b j).integrable)
  have hsm : Summable (fun n => (16+4538*Cs)*t*(width d n)^(1/10 : ℝ)) :=
    (summable_width_rpow hd.le (by norm_num : (0 : ℝ) < 1/10)).mul_left _
  have htail := dist_le_tsum_of_dist_le_of_tendsto₀ _ hdist hsm hlim
  rw [tsum_mul_left, tsum_width_rpow hd.le (by norm_num : (0 : ℝ) < 1/10)] at htail
  have hstart : ‖P 0‖ ≤ (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100) := by
    have hh := total_pairing_discount b (by norm_num : (0 : ℝ) ≤ 1/100)
      (by norm_num : (1/100 : ℝ) ≤ 1) (hwp 0) (hw1 0)
      (show 1 ≤ 1+216*Cs by linarith)
      (complex_kernel_lipschitz (k 0) x) (complex_kernel_bound (k 0) x)
      (show (216/width d 0)*Cs ≤ (1+216*Cs)/width d 0 by
        apply (le_div_iff₀ (hwp 0)).mpr
        field_simp [(hwp 0).ne']
        linarith)
    simpa only [P, width, pow_zero, mul_one] using hh
  calc
    ‖B‖ = ‖P 0+(B-P 0)‖ := by congr 1; ring
    _ ≤ ‖P 0‖+‖B-P 0‖ := norm_add_le _ _
    _ = ‖P 0‖+dist (P 0) B := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
        (16+4538*Cs)*t*(d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) :=
      add_le_add hstart htail
    _ = _ := by ring
end LocalCancellation
namespace DiskGeometry
public def endpointFailure (ν : Measure ℂ) (δ U : ℝ) : Set ℂ :=
  {x | ENNReal.ofReal U ≤ shellMass ν 1 (2*δ) x} ∪
  {x | ENNReal.ofReal U ≤ shellMass ν 2 (2*δ) x}
lemma endpoint_failure_bound (ν : Measure ℂ) [IsFiniteMeasure ν]
    {δ U : ℝ} (hδ : 0 ≤ δ) (hδq : δ ≤ 1/4) (hU : 0 < U) :
    MeasurableSet (endpointFailure ν δ U) ∧
    volume (endpointFailure ν δ U) ≤ ENNReal.ofReal (24*Real.pi*δ)*ν univ/ENNReal.ofReal U := by
  obtain ⟨h1,hb1⟩ := shellMass_exception ν (show 0 ≤ 2*δ by positivity)
    (show 2*δ ≤ 1 by linarith) hU
  obtain ⟨h2,hb2⟩ := shellMass_exception ν (show 0 ≤ 2*δ by positivity)
    (show 2*δ ≤ 2 by linarith) hU
  refine ⟨h1.union h2, (measure_union_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)⟩
  simp only [div_eq_mul_inv]
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 3
  ring
lemma active_away_from_endpoints (ν : Measure ℂ) {x : ℂ} {δ U r : ℝ}
    (hx : x ∉ endpointFailure ν δ U) (hr : r ∈ Icc (1 : ℝ) 2)
    (ha : ENNReal.ofReal U ≤ ν (thinShell x r δ)) :
    1+δ ≤ r ∧ r+δ ≤ 2 := by
  constructor
  · by_contra hh
    have he : |r-1| ≤ δ := by rw [abs_of_nonneg (by linarith [hr.1])]; linarith
    exact hx (Or.inl (ha.trans (measure_mono (thinShell_subset_endpoint he))))
  · by_contra hh
    have he : |r-2| ≤ δ := by rw [abs_of_nonpos (by linarith [hr.2])]; linarith
    exact hx (Or.inr (ha.trans (measure_mono (thinShell_subset_endpoint he))))
end DiskGeometry
namespace DiskMoments
open DiskKernels DiskGeometry
public def EndpointRadius (g : ℂ → ℝ) (x : ℂ) (r : ℝ) : Prop :=
  r ∈ Icc (1 : ℝ) 2 ∧ (r = 1 ∨ r = 2 ∨
    ∀ t ∈ Icc (1 : ℝ) 2, signedAverage g x t ≤ signedAverage g x r)
lemma endpoint_kernel {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {x : ℂ} {r δ : ℝ}
    (hr : EndpointRadius g x r) (hδ : 0 < δ) (hδq : δ ≤ 1/4) :
    ∃ k : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩,
      (1+δ ≤ r ∧ r+δ ≤ 2 →
        (∫ y, kernel k x y • (star (y-x)*gradient g y)) = 0) := by
  by_cases hi : 1+δ ≤ r ∧ r+δ ≤ 2
  · have hm : ∀ t ∈ Icc (1 : ℝ) 2, signedAverage g x t ≤ signedAverage g x r := by
      rcases hr.2 with h | h | h
      · linarith [hi.1]
      · linarith [hi.2]
      · exact h
    obtain ⟨k,hk⟩ := balanced_kernel hg x hr.1 hδ hδq
      (hm _ ⟨by linarith [hi.1], by linarith [hr.1.2]⟩)
      (hm _ ⟨by linarith [hr.1.1], hi.2⟩)
    exact ⟨k, fun _ => hk⟩
  · have ha : (1 : ℝ)/2 ≤ r-δ := by linarith [hr.1.1]
    have hb : r+δ ≤ (3 : ℝ) := by linarith [hr.1.2]
    have hab : r-δ < r+δ := by linarith
    let k := inverseCubeDensity (r-δ) (r+δ) ha hb hab
    refine ⟨enlarge k le_rfl le_rfl ?_, fun h => (hi h).elim⟩
    change 216/(r+δ-(r-δ)) ≤ 216/δ
    apply div_le_div_of_nonneg_left (by norm_num) hδ
    linarith
end DiskMoments
namespace LocalCancellation
open DiskKernels DiskMoments DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma moment_pairing_integrable {Cs r δ : ℝ} (b : ErrorPiece Cs)
    {M : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M) (x : ℂ) (hr : r+δ ≤ 3) :
    Integrable (fun y => star (y-x)*(kernel k x y : ℂ)*b.density y) := by
  apply integrable_bounded_pairing b.integrable
    ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul
      (complex_kernel_lipschitz k x).continuous).aestronglyMeasurable
  apply position_bound (complex_kernel_bound k x) x (by norm_num : (0 : ℝ) ≤ 3)
  intro y hy
  have hyb : y ∈ Metric.ball x (r+δ) := by
    by_contra hh
    exact hy (by rw [kernel_zero k x hh, Complex.ofReal_zero])
  exact (show ‖y-x‖ < r+δ by simpa only [Metric.mem_ball, dist_eq_norm] using hyb).le.trans hr
lemma moment_pairing_decomposition {Cs r δ : ℝ} (b : ι → ErrorPiece Cs)
    {M : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M) (x : ℂ) {h : ℂ → ℂ}
    (hr : r+δ ≤ 3) (hh : ∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = h y) :
    (∑ j, ∫ y, star (y-x)*(kernel k x y : ℂ)*(b j).density y) =
      ∫ y, kernel k x y • (star (y-x)*h y) := by
  rw [← integral_finsetSum _ (fun j _ => moment_pairing_integrable (b j) k x hr)]
  apply integral_congr_ae
  filter_upwards [hh] with y hy
  simp only [← Finset.mul_sum]
  by_cases hmem : y ∈ Metric.ball x 3
  · rw [hy hmem, Complex.real_smul]
    ring
  · have hk : kernel k x y = 0 := kernel_zero k x
      (fun hb => hmem (lt_of_lt_of_le hb hr))
    rw [hk, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul]
lemma moment_difference_decomposition {Cs r δ ε : ℝ} (b : ι → ErrorPiece Cs)
    {M N : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M)
    (l : RadiusDensity (r-ε) (r+ε) N) (x : ℂ) {h : ℂ → ℂ}
    (hrδ : r+δ ≤ 3) (hrε : r+ε ≤ 3)
    (hh : ∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = h y)
    (hk : (∫ y, kernel k x y • (star (y-x)*h y)) = 0)
    (hl : (∫ y, kernel l x y • (star (y-x)*h y)) = 0) :
    (∑ j, ∫ y, star (y-x)*((kernel l x y : ℂ)-kernel k x y)*(b j).density y) = 0 := by
  have he : ∀ j, (∫ y, star (y-x)*((kernel l x y : ℂ)-kernel k x y)*(b j).density y) =
      (∫ y, star (y-x)*(kernel l x y : ℂ)*(b j).density y) -
      (∫ y, star (y-x)*(kernel k x y : ℂ)*(b j).density y) := by
    intro j
    rw [← integral_sub (moment_pairing_integrable (b j) l x hrε)
      (moment_pairing_integrable (b j) k x hrδ)]
    congr 1
    ext y
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, moment_pairing_decomposition b l x hrε hh,
    moment_pairing_decomposition b k x hrδ hh, hk, hl, sub_self]
lemma ball_pairing_decomposition {Cs r : ℝ} (b : ι → ErrorPiece Cs)
    (x : ℂ) {h : ℂ → ℂ} (hr : r ≤ 3)
    (hh : ∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = h y) :
    (∑ j, ∫ y in Metric.ball x r, (b j).density y) = ∫ y in Metric.ball x r, h y := by
  rw [← integral_finsetSum _ (fun j _ => (b j).integrable.integrableOn)]
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [hh] with y hy hyb
  exact hy (lt_of_lt_of_le hyb hr)
theorem size_endpoint_raw {Cs d t : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4)
    (hgeom : ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ (δ^(1/5 : ℝ))^2/1600)
    (ht : 0 < t) (hAt : errorPrice b (1/100) ≤ t)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤ ∑' n : ℕ, (
        (ENNReal.ofReal (t*(width d n)^(1/10 : ℝ)))⁻¹ ^ 2 *
          (ENNReal.ofReal (156*width d n/(width d n)^(1/5 : ℝ))*
            ENNReal.ofReal (coarseMass b (width d n) univ)*ENNReal.ofReal (coarseMass b (width d n) univ)) +
        (ENNReal.ofReal (t*(width d n)^(1/10 : ℝ)))⁻¹ *
          ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal (2*(200*width d n/((width d n)^(1/5 : ℝ))^2)))*
            ENNReal.ofReal (coarseMass b (width d n) univ)) +
        ENNReal.ofReal (24*Real.pi*width d n)*ENNReal.ofReal (coarseMass b (width d n) univ)/
          ENNReal.ofReal (t*(width d n)^(1/10 : ℝ))) ∧
      ∀ x ∉ E,
        (∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = gradient g y) →
        ∀ r, EndpointRadius g x r →
        ‖∫ y in Metric.ball x r, gradient g y‖ ≤
          (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
          (16+4538*Cs)*t*d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  have hwp (n : ℕ) : 0 < width d n := width_pos hd n
  have hwq (n : ℕ) : width d n ≤ 1/4 := (width_le hd.le n).trans hdq
  let F (n : ℕ) := endpointFailure (coarseMeasure b (width d n)) (width d n)
    (t*(width d n)^(1/10 : ℝ))
  have hF (n : ℕ) := endpoint_failure_bound (coarseMeasure b (width d n))
    (hwp n).le (hwq n) (mul_pos ht (Real.rpow_pos_of_pos (hwp n) (1/10 : ℝ)))
  obtain ⟨E,hE,hEv,hEst⟩ := size_sequence b hCs hd hdq hgeom ht hAt
  refine ⟨E ∪ ⋃ n, F n, hE.union (MeasurableSet.iUnion fun n => (hF n).1), ?_, ?_⟩
  · apply (measure_union_le _ _).trans
    apply (add_le_add hEv ((measure_iUnion_le F).trans (ENNReal.tsum_le_tsum (fun n => (hF n).2)))).trans_eq
    rw [← ENNReal.tsum_add]
    congr 1
    funext n
    rw [coarseMeasure_apply b (width d n) MeasurableSet.univ]
  · intro x hx hh r hr
    have hxE : x ∉ E := fun h => hx (Or.inl h)
    have hxF (n : ℕ) : x ∉ F n := fun h => hx (Or.inr (mem_iUnion.mpr ⟨n,h⟩))
    choose k hk using fun n => endpoint_kernel hg hr (hwp n) (hwq n)
    rw [← ball_pairing_decomposition b x (by linarith [hr.1.2]) hh]
    apply hEst x hxE r hr.1 k
    intro n ha
    have haway : 1+width d n ≤ r ∧ r+width d n ≤ 2 := by
      apply active_away_from_endpoints (coarseMeasure b (width d n)) (hxF n) hr.1
      rw [coarseMeasure_apply b (width d n) (measurableSet_thinShell x r (width d n))]
      exact ENNReal.ofReal_le_ofReal ha
    have haway' : 1+width d (n+1) ≤ r ∧ r+width d (n+1) ≤ 2 := by
      have hw := width_antitone hd.le (Nat.le_succ n)
      constructor <;> linarith [haway.1,haway.2]
    exact moment_difference_decomposition b (k n) (k (n+1)) x
      (by linarith [hr.1.2,hwq n]) (by linarith [hr.1.2,hwq (n+1)]) hh
      (hk n haway) (hk (n+1) haway')
end LocalCancellation
namespace DiskScales
lemma first_power_identity {δ : ℝ} (hδ : 0 < δ) :
    (δ^(1/10 : ℝ))⁻¹^2 * (δ / δ^(1/5 : ℝ) * δ^(-(1/50 : ℝ)) * δ^(-(1/50 : ℝ))) =
      δ^(14/25 : ℝ) := by
  rw [← Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
  have he (a : ℝ) : δ / δ^a = δ^(1-a) := by
    rw [Real.rpow_sub hδ, Real.rpow_one]
  rw [he]
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
  norm_num
lemma second_power_identity {δ : ℝ} (hδ : 0 < δ) :
    (δ^(1/10 : ℝ))⁻¹ * (δ / (δ^(1/5 : ℝ))^2 * δ^(-(1/50 : ℝ))) =
      δ^(12/25 : ℝ) := by
  rw [← Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
  have he (a : ℝ) : δ / δ^a = δ^(1-a) := by
    rw [Real.rpow_sub hδ, Real.rpow_one]
  rw [he]
  rw [← mul_assoc, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
  norm_num
lemma endpoint_power_identity {δ : ℝ} (hδ : 0 < δ) :
    δ * δ^(-(1/50 : ℝ)) / δ^(1/10 : ℝ) = δ^(22/25 : ℝ) := by
  have he : δ * δ^(-(1/50 : ℝ)) = δ^(1-(1/50 : ℝ)) := by
    simp only [Real.rpow_sub hδ, Real.rpow_one, Real.rpow_neg hδ.le, div_eq_mul_inv]
  rw [he, ← Real.rpow_sub hδ]
  norm_num
lemma shell_tail_scaled {A t δ M : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : M ≤ A*δ^(-(1/50 : ℝ))) :
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ ^ 2 *
      (ENNReal.ofReal (156*δ/δ^(1/5 : ℝ))*ENNReal.ofReal M*ENNReal.ofReal M) +
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ *
      ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal (2*(200*δ/(δ^(1/5 : ℝ))^2)))*ENNReal.ofReal M) ≤
    ENNReal.ofReal (156*(A/t)^2*δ^(14/25 : ℝ)+2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by
  have hU : 0 < t*δ^(1/10 : ℝ) := mul_pos ht (Real.rpow_pos_of_pos hδ _)
  rw [← ENNReal.ofReal_inv_of_pos hU, ← ENNReal.ofReal_pow (inv_nonneg.mpr hU.le)]
  have hp : 0 ≤ 156*δ/δ^(1/5 : ℝ) := by positivity
  have hp' : 0 ≤ 2*(200*δ/(δ^(1/5 : ℝ))^2) := by positivity
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (mul_nonneg hp hM0),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6*Real.pi by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hp'),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hU.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hfirst : (t*δ^(1/10 : ℝ))⁻¹^2 * (156*δ/δ^(1/5 : ℝ)*M*M) ≤
      156*(A/t)^2*δ^(14/25 : ℝ) := by
    calc
      _ ≤ (t*δ^(1/10 : ℝ))⁻¹^2 *
          (156*δ/δ^(1/5 : ℝ)*(A*δ^(-(1/50 : ℝ)))*(A*δ^(-(1/50 : ℝ)))) := by gcongr
      _ = 156*(A/t)^2*δ^(14/25 : ℝ) := by
        rw [← first_power_identity hδ]
        simp only [mul_inv_rev]
        ring
  have hsecond : (t*δ^(1/10 : ℝ))⁻¹ *
      (6*Real.pi*(2*(200*δ/(δ^(1/5 : ℝ))^2))*M) ≤
      2400*Real.pi*(A/t)*δ^(9/25 : ℝ) := by
    calc
      _ ≤ (t*δ^(1/10 : ℝ))⁻¹ *
          (6*Real.pi*(2*(200*δ/(δ^(1/5 : ℝ))^2))*(A*δ^(-(1/50 : ℝ)))) := by gcongr
      _ = 2400*Real.pi*(A/t)*δ^(12/25 : ℝ) := by
        rw [← second_power_identity hδ]
        simp only [mul_inv_rev]
        ring
      _ ≤ 2400*Real.pi*(A/t)*δ^(9/25 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)) (by positivity)
  exact add_le_add hfirst hsecond
lemma endpoint_tail_scaled {A t δ M : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : M ≤ A*δ^(-(1/50 : ℝ))) :
    ENNReal.ofReal (24*Real.pi*δ)*ENNReal.ofReal M / ENNReal.ofReal (t*δ^(1/10 : ℝ)) ≤
    ENNReal.ofReal (24*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (24*Real.pi*δ)*(A*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ)) := by gcongr
    _ = 24*Real.pi*(A/t)*δ^(22/25 : ℝ) := by
      rw [← endpoint_power_identity hδ]
      ring
    _ ≤ 24*Real.pi*(A/t)*δ^(9/25 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)) (by positivity)
end DiskScales
namespace DiskScales
lemma norm_geometric_rpow_lt {p : ℝ} (hp : 0 < p) : (1/2 : ℝ)^p < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hp
lemma raw_endpoint_tail_scaled {A t δ M : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M)
    (hM : M ≤ A*δ^(-(1/50 : ℝ))) :
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ ^ 2 *
      (ENNReal.ofReal (156*δ/δ^(1/5 : ℝ))*ENNReal.ofReal M*ENNReal.ofReal M) +
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ *
      ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal (2*(200*δ/(δ^(1/5 : ℝ))^2)))*ENNReal.ofReal M) +
    ENNReal.ofReal (24*Real.pi*δ)*ENNReal.ofReal M/ENNReal.ofReal (t*δ^(1/10 : ℝ)) ≤
    ENNReal.ofReal (156*(A/t)^2*δ^(14/25 : ℝ)+2424*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by
  calc
    _ ≤ ENNReal.ofReal (156*(A/t)^2*δ^(14/25 : ℝ)+2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) +
          ENNReal.ofReal (24*Real.pi*(A/t)*δ^(9/25 : ℝ)) :=
      add_le_add (shell_tail_scaled hA ht hδ hδ1 hM0 hM)
        (endpoint_tail_scaled hA ht hδ hδ1 hM)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
lemma geometric_tail_sum {A t d : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (hd : 0 ≤ d) :
    (∑' n : ℕ, ENNReal.ofReal
      (156*(A/t)^2*(width d n)^(14/25 : ℝ)+2424*Real.pi*(A/t)*(width d n)^(9/25 : ℝ))) =
    ENNReal.ofReal (156*(A/t)^2*d^(14/25 : ℝ)/(1-(1/2 : ℝ)^(14/25 : ℝ))+
      2424*Real.pi*(A/t)*d^(9/25 : ℝ)/(1-(1/2 : ℝ)^(9/25 : ℝ))) := by
  have h1 := (summable_width_rpow hd (by norm_num : (0 : ℝ) < 14/25)).mul_left (156*(A/t)^2)
  have h2 := (summable_width_rpow hd (by norm_num : (0 : ℝ) < 9/25)).mul_left (2424*Real.pi*(A/t))
  have hn (n : ℕ) : 0 ≤ width d n := mul_nonneg hd (pow_nonneg (by norm_num) n)
  have hc1 : 0 ≤ 156*(A/t)^2 := by positivity
  have hc2 : 0 ≤ 2424*Real.pi*(A/t) := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => add_nonneg
    (mul_nonneg hc1 (Real.rpow_nonneg (hn n) _))
    (mul_nonneg hc2 (Real.rpow_nonneg (hn n) _))) (h1.add h2),
    Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left,
    tsum_width_rpow hd (by norm_num : (0 : ℝ) < 14/25),
    tsum_width_rpow hd (by norm_num : (0 : ℝ) < 9/25)]
  congr 1
  ring
lemma starting_width_tail {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    156*(A/t)^2*(A/t)^(14/25 : ℝ)/(1-(1/2 : ℝ)^(14/25 : ℝ))+
      2424*Real.pi*(A/t)*(A/t)^(9/25 : ℝ)/(1-(1/2 : ℝ)^(9/25 : ℝ)) =
    (156/(1-(1/2 : ℝ)^(14/25 : ℝ)))*(A/t)^(64/25 : ℝ)+
      (2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ)))*(A/t)^(34/25 : ℝ) := by
  have hq : 0 < A/t := div_pos hA ht
  have he1 : (A/t)^2*(A/t)^(14/25 : ℝ) = (A/t)^(64/25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq]
    norm_num
  have he2 : (A/t)*(A/t)^(9/25 : ℝ) = (A/t)^(34/25 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (A/t)]
    rw [← Real.rpow_add hq]
    norm_num
  calc
    _ = (156/(1-(1/2 : ℝ)^(14/25 : ℝ)))*((A/t)^2*(A/t)^(14/25 : ℝ))+
      (2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ)))*((A/t)*(A/t)^(9/25 : ℝ)) := by ring
    _ = _ := by rw [he1,he2]
end DiskScales
namespace DiskScales
lemma size_start_identity {Cs A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    (1+216*Cs)/(A/t)^(1/100 : ℝ)*A+
      (16+4538*Cs)*t*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) =
    t*((1+216*Cs)*(A/t)^(99/100 : ℝ)+
      (16+4538*Cs)*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) := by
  have hq : 0 < A/t := div_pos hA ht
  have he : (A/t)/(A/t)^(1/100 : ℝ) = (A/t)^(99/100 : ℝ) := by
    have hh := Real.rpow_sub hq (1 : ℝ) (1/100 : ℝ)
    norm_num at hh
    exact hh.symm
  have hAt : t*(A/t) = A := by field_simp
  calc
    _ = t*((1+216*Cs)*((A/t)/(A/t)^(1/100 : ℝ))+
      (16+4538*Cs)*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) := by
        rw [mul_add]
        congr 1
        · calc
            _ = (1+216*Cs)/(A/t)^(1/100 : ℝ)*(t*(A/t)) := by rw [hAt]
            _ = _ := by ring
        · ring
    _ = _ := by rw [he]
lemma exists_size_parameters (Cs : ℝ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1/4 ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ d₀ → δ ≤ (δ^(1/5 : ℝ))^2/1600) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ d₀ →
        (1+216*Cs)*δ^(99/100 : ℝ)+
          (16+4538*Cs)*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) ≤ 1) := by
  obtain ⟨d,hd,hdq,hgeom⟩ := exists_admissible_width
  have ht : Tendsto (fun δ : ℝ => (1+216*Cs)*δ^(99/100 : ℝ)+
      (16+4538*Cs)*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) (𝓝 0) (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 99/100)).tendsto 0
    have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/10)).tendsto 0
    simpa using (h1.const_mul (1+216*Cs)).add ((h2.const_mul (16+4538*Cs)).div_const _)
  obtain ⟨l,u,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let d₀ := min d (u/2)
  have hd0 : 0 < d₀ := lt_min hd (by linarith [hu.2])
  refine ⟨d₀,hd0,(min_le_left _ _).trans hdq,fun δ hδ hδd => hgeom δ hδ (hδd.trans (min_le_left _ _)), ?_⟩
  intro δ hδ hδd
  apply le_of_lt
  apply hs
  exact ⟨lt_trans hu.1 hδ, lt_of_le_of_lt hδd ((min_le_right _ _).trans_lt (by linarith [hu.2]))⟩
end DiskScales
namespace DiskScales
public def sizeTailConstant : ℝ :=
  156/(1-(1/2 : ℝ)^(14/25 : ℝ))+2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ))
lemma sizeTailConstant_pos : 0 < sizeTailConstant := by
  have h1 : 0 < 1-(1/2 : ℝ)^(14/25 : ℝ) := sub_pos.mpr (norm_geometric_rpow_lt (by norm_num))
  have h2 : 0 < 1-(1/2 : ℝ)^(9/25 : ℝ) := sub_pos.mpr (norm_geometric_rpow_lt (by norm_num))
  unfold sizeTailConstant
  positivity
lemma collapse_size_tail {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (156/(1-(1/2 : ℝ)^(14/25 : ℝ)))*q^(64/25 : ℝ)+
      (2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ)))*q^(34/25 : ℝ) ≤
      sizeTailConstant*q^(34/25 : ℝ) := by
  have hc : 0 ≤ 156/(1-(1/2 : ℝ)^(14/25 : ℝ)) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr ((norm_geometric_rpow_lt (by norm_num)).le))
  have he := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hq hq1 (by norm_num : (34/25 : ℝ) ≤ 64/25)) hc
  unfold sizeTailConstant
  nlinarith
end DiskScales
namespace LocalCancellation
open DiskKernels DiskMoments DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
theorem size_tail {Cs : ℝ} (hCs : 0 ≤ Cs) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type*} [Fintype ι] (b : ι → ErrorPiece Cs),
      0 < errorPrice b (1/100) → ∀ t : ℝ, L*errorPrice b (1/100) ≤ t →
      ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      ∃ E : Set ℂ, MeasurableSet E ∧
        volume E ≤ ENNReal.ofReal (sizeTailConstant*(errorPrice b (1/100)/t)^(34/25 : ℝ)) ∧
        ∀ x ∉ E,
          (∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = gradient g y) →
          ∀ r, EndpointRadius g x r → ‖∫ y in Metric.ball x r, gradient g y‖ ≤ t := by
  obtain ⟨d₀,hd0,hdq,hgeom,hsmall⟩ := exists_size_parameters Cs
  have hL : 1 ≤ (1 : ℝ)/d₀ := (le_div_iff₀ hd0).mpr (by linarith)
  refine ⟨1/d₀,hL,?_⟩
  intro ι _ b hA t ht g hg
  let A := errorPrice b (1/100)
  have hAt : A ≤ t := (le_mul_of_one_le_left hA.le hL).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le hA hAt
  have hqd : A/t ≤ d₀ := by
    apply (div_le_iff₀ ht0).mpr
    have hh : A/d₀ ≤ t := by simpa only [A,one_div, div_eq_mul_inv, mul_comm, mul_one] using ht
    have hh' := (div_le_iff₀ hd0).mp hh
    linarith
  have hq0 : 0 < A/t := div_pos hA ht0
  have hq1 : A/t ≤ 1 := by linarith
  have hqq : A/t ≤ 1/4 := hqd.trans hdq
  obtain ⟨E,hE,hEv,hEst⟩ := size_endpoint_raw b hCs hq0 hqq
    (fun δ hδ hδq => hgeom δ hδ (hδq.trans hqd)) ht0 hAt hg
  refine ⟨E,hE,?_,?_⟩
  · apply hEv.trans
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (156*(A/t)^2*(width (A/t) n)^(14/25 : ℝ)+
            2424*Real.pi*(A/t)*(width (A/t) n)^(9/25 : ℝ)) := by
        apply ENNReal.tsum_le_tsum
        intro n
        have hw0 : 0 < width (A/t) n := width_pos hq0 n
        have hw1 : width (A/t) n ≤ 1 := (width_le hq0.le n).trans hq1
        apply raw_endpoint_tail_scaled hA.le ht0 hw0 hw1 (coarseMass_nonneg b _ _)
        have hh := coarseMass_bound b (by norm_num : (0 : ℝ) ≤ 1/100) hw0
        norm_num at hh
        rw [Real.rpow_neg hw0.le]
        exact hh
      _ = ENNReal.ofReal
          ((156/(1-(1/2 : ℝ)^(14/25 : ℝ)))*(A/t)^(64/25 : ℝ)+
            (2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ)))*(A/t)^(34/25 : ℝ)) := by
        rw [geometric_tail_sum hA.le ht0 hq0.le, starting_width_tail hA ht0]
      _ ≤ ENNReal.ofReal (sizeTailConstant*(A/t)^(34/25 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (collapse_size_tail hq0 hq1)
  · intro x hx hh r hr
    apply (hEst x hx hh r hr).trans
    rw [size_start_identity hA ht0]
    exact (mul_le_mul_of_nonneg_left (hsmall _ hq0 hqd) ht0.le).trans_eq (mul_one t)
end LocalCancellation
end
end


-- === MOD: OAI.Analysis.DiskMaximal.LocalPrices ===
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
open MeasureTheory Set Filter
open scoped Topology NNReal Real
noncomputable section
namespace DyadicMajorant
variable {X : Type*} [MeasurableSpace X]
public def price (t : ℝ) (E : ℕ → Set X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal t + ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (t*2^(n+1))) x
lemma measurable_price (t : ℝ) {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) :
    Measurable (price t E) := by
  unfold price
  have hs : Measurable (fun x => ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (t*2^(n+1))) x) := Measurable.tsum (fun n =>
    (measurable_const : Measurable (fun _ : X => ENNReal.ofReal (t*2^(n+1)))).indicator (hE n))
  exact measurable_const.add hs
omit [MeasurableSpace X] in
lemma majorizes {t v : ℝ} (ht : 0 < t) {E : ℕ → Set X} {x : X}
    (hv : ∀ n : ℕ, x ∉ E n → v ≤ t*2^n) :
    ENNReal.ofReal v ≤ price t E x := by
  by_cases hvt : v ≤ t
  · exact (ENNReal.ofReal_le_ofReal hvt).trans le_self_add
  · have he : ∃ n : ℕ, v ≤ t*2^n := by
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v/t) (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, le_of_lt ((div_lt_iff₀ ht).mp hn |> fun h => by simpa only [mul_comm] using h)⟩
    let n := Nat.find he
    have hn : v ≤ t*2^n := Nat.find_spec he
    have hn0 : n ≠ 0 := by
      intro hz
      have : v ≤ t := by simpa only [hz, pow_zero, mul_one] using hn
      exact hvt this
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hjn : j < n := by omega
    have hmem : x ∈ E j := by
      by_contra h
      exact Nat.find_min he hjn (hv j h)
    have hp : ENNReal.ofReal (t*2^(j+1)) ≤ price t E x := by
      have hs := ENNReal.le_tsum j (f := fun n : ℕ => (E n).indicator (fun _ => ENNReal.ofReal (t*2^(n+1))) x)
      rw [indicator_of_mem hmem] at hs
      exact hs.trans le_add_self
    apply le_trans (ENNReal.ofReal_le_ofReal hn)
    simpa only [hj, Nat.succ_eq_add_one] using hp
lemma lintegral_price (μ : Measure X) {Q : Set X}
    (t : ℝ) {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) :
    (∫⁻ x in Q, price t E x ∂μ) ≤
      ENNReal.ofReal t*μ Q + ∑' n : ℕ, ENNReal.ofReal (t*2^(n+1))*μ (E n) := by
  simp only [price]
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
    lintegral_tsum (fun n => (measurable_const.indicator (hE n)).aemeasurable)]
  apply add_le_add le_rfl
  apply ENNReal.tsum_le_tsum
  intro n
  rw [lintegral_indicator (hE n), lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply (hE n)]
  exact mul_le_mul_right (measure_mono inter_subset_left) _
end DyadicMajorant
namespace DyadicMajorant
lemma weighted_geometric_sum {t K c : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hc1 : 2*c < 1) :
    (∑' n : ℕ, ENNReal.ofReal (t*2^(n+1))*ENNReal.ofReal (K*c^n)) =
      ENNReal.ofReal (2*t*K/(1-2*c)) := by
  have he (n : ℕ) : ENNReal.ofReal (t*2^(n+1))*ENNReal.ofReal (K*c^n) =
      ENNReal.ofReal (2*t*K*(2*c)^n) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, pow_succ]
    ring
  simp_rw [he]
  have hc' : ‖2*c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hc1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_norm_lt_one hc').mul_left (2*t*K)),
    tsum_mul_left, tsum_geometric_of_norm_lt_one hc']
  rfl
variable {X : Type*} [MeasurableSpace X]
lemma lintegral_price_geometric (μ : Measure X) {Q : Set X} {q t K c : ℝ}
    (hq : 0 ≤ q) (hQ : μ Q ≤ ENNReal.ofReal q) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hc1 : 2*c < 1)
    {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (hEv : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (K*c^n)) :
    (∫⁻ x in Q, price t E x ∂μ) ≤
      ENNReal.ofReal (t*(q+2*K/(1-2*c))) := by
  apply (lintegral_price μ t hE).trans
  calc
    _ ≤ ENNReal.ofReal t*ENNReal.ofReal q+
        ∑' n : ℕ, ENNReal.ofReal (t*2^(n+1))*ENNReal.ofReal (K*c^n) :=
      add_le_add (mul_le_mul_right hQ _) (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hEv n) _)
    _ = ENNReal.ofReal (t*q)+ENNReal.ofReal (2*t*K/(1-2*c)) := by
      rw [← ENNReal.ofReal_mul ht, weighted_geometric_sum ht hK hc hc1]
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg ht hq) (by positivity [sub_pos.mpr hc1])]
      congr 1
      ring
end DyadicMajorant
namespace LocalCancellation
open DiskScales DiskMoments
lemma errorPrice_zero {ι : Type*} [Fintype ι] {Cs α : ℝ} (b : ι → ErrorPiece Cs)
    (hA : errorPrice b α = 0) : ∀ j, (b j).density =ᵐ[volume] 0 := by
  intro j
  have hterm : (b j).size^α*(b j).mass ≤ errorPrice b α :=
    Finset.single_le_sum (fun k _ => mul_nonneg (Real.rpow_nonneg (b k).size_pos.le _) (b k).mass_nonneg) (Finset.mem_univ j)
  have hm : (b j).mass = 0 := by
    have hp := Real.rpow_pos_of_pos (b j).size_pos α
    rw [hA] at hterm
    nlinarith [(b j).mass_nonneg]
  have hz := (integral_eq_zero_iff_of_nonneg (fun y => norm_nonneg ((b j).density y)) (b j).integrable.norm).mp hm
  filter_upwards [hz] with y hy
  exact norm_eq_zero.mp hy
lemma dyadic_ratio {A L : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (n : ℕ) :
    A/(L*A*2^n) ≤ (1/2 : ℝ)^n := by
  have hLA : 0 < L*A := mul_pos (by linarith) hA
  have hn : 0 < (2 : ℝ)^n := by positivity
  calc
    _ ≤ (L*A)/(L*A*2^n) := div_le_div_of_nonneg_right (le_mul_of_one_le_left hA.le hL) (mul_nonneg hLA.le hn.le)
    _ = (1/2 : ℝ)^n := by rw [div_pow]; field_simp; simp
theorem size_majorant {Cs : ℝ} (hCs : 0 ≤ Cs) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (b : ι → ErrorPiece Cs)
      (g : ℂ → ℝ), ContDiff ℝ 1 g → ∀ Q : Set ℂ, volume Q ≤ ENNReal.ofReal 1 →
      ∃ F : ℂ → ℝ≥0∞, Measurable F ∧
        (∫⁻ x in Q, F x) ≤ ENNReal.ofReal (C*errorPrice b (1/100)) ∧
        ∀ x, (∀ᵐ y, y ∈ Metric.ball x 3 → ∑ j, (b j).density y = gradient g y) →
          ∀ r, EndpointRadius g x r →
            ENNReal.ofReal ‖∫ y in Metric.ball x r, gradient g y‖ ≤ F x := by
  obtain ⟨L,hL,hsize⟩ := size_tail hCs
  let c : ℝ := (1/2 : ℝ)^(34/25 : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc1 : 2*c < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 34/25)
    norm_num at hh
    linarith
  let C := L*(1+2*sizeTailConstant/(1-2*c))
  have hC : 0 < C := mul_pos (by linarith) (by
    have := sizeTailConstant_pos
    have := sub_pos.mpr hc1
    positivity)
  refine ⟨C,hC,?_⟩
  intro ι _ b g hg Q hQ
  let A := errorPrice b (1/100)
  by_cases hAz : A = 0
  · refine ⟨0,measurable_const,?_,?_⟩
    · simp only [Pi.zero_apply, lintegral_zero, A, hAz, mul_zero, ENNReal.ofReal_zero, le_refl]
    · intro x hh r hr
      have hz := errorPrice_zero b hAz
      have hs : (∑ j, ∫ y in Metric.ball x r, (b j).density y) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact integral_eq_zero_of_ae ((ae_restrict_of_ae (hz j)))
      have he := ball_pairing_decomposition b x (by linarith [hr.1.2] : r ≤ 3) hh
      rw [← he,hs,norm_zero,ENNReal.ofReal_zero]
      exact le_refl _
  · have hA : 0 < A := lt_of_le_of_ne (errorPrice_nonneg b _) (Ne.symm hAz)
    have ht : 0 < L*A := mul_pos (by linarith) hA
    have hts (n : ℕ) : L*A ≤ L*A*2^n := le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))
    choose E hE hEv hbound using fun n : ℕ => hsize b hA (L*A*2^n) (hts n) g hg
    refine ⟨DyadicMajorant.price (L*A) E, DyadicMajorant.measurable_price _ hE,?_,?_⟩
    · have htail (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (sizeTailConstant*c^n) := by
        apply (hEv n).trans
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ sizeTailConstant_pos.le
        calc
          _ ≤ ((1/2 : ℝ)^n)^(34/25 : ℝ) := Real.rpow_le_rpow (by positivity) (dyadic_ratio hA hL n) (by norm_num)
          _ = c^n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hi := DyadicMajorant.lintegral_price_geometric volume (by norm_num : (0 : ℝ) ≤ 1) hQ ht.le
        sizeTailConstant_pos.le hc hc1 hE htail
      convert hi using 1
      congr 1
      dsimp [C,A]
      ring
    · intro x hh r hr
      apply DyadicMajorant.majorizes ht
      intro n hn
      exact hbound n x hn hh r hr
end LocalCancellation
namespace LocalCancellation
open DiskKernels DiskGeometry
public structure ConeDensity (e : ℂ) (κ : ℝ) where
  density : ℂ → ℂ
  integrable : Integrable density
  cone : ∀ᵐ y, κ*‖density y‖ ≤ inner ℝ e (density y)
lemma inner_unit_bound {e p : ℂ} (he : ‖e‖ = 1) : |inner ℝ e p| ≤ ‖p‖ := by
  simpa only [he,one_mul] using abs_real_inner_le_norm e p
lemma negative_projection_le_norm {e p : ℂ} (he : ‖e‖ = 1) :
    max 0 (-inner ℝ e p) ≤ ‖p‖ := by
  exact max_le (norm_nonneg _) ((neg_le_abs _).trans (inner_unit_bound he))
lemma negative_projection_change (e p q : ℂ) (he : ‖e‖ = 1) :
    max 0 (-inner ℝ e q) ≤ max 0 (-inner ℝ e p)+‖q-p‖ := by
  have h := inner_unit_bound (p := q-p) he
  rw [inner_sub_right] at h
  apply max_le
  · positivity
  · have hh := neg_le_abs (inner ℝ e q-inner ℝ e p)
    have hm := le_max_right (0 : ℝ) (-inner ℝ e p)
    linarith
lemma cone_pairing {e : ℂ} {κ : ℝ} (a : ConeDensity e κ)
    {K : ℂ → ℝ} (hK : AEStronglyMeasurable K) (hK0 : ∀ y, 0 ≤ K y)
    (hK1 : ∀ y, K y ≤ 1) :
    κ*(∫ y, K y*‖a.density y‖) ≤ inner ℝ e (∫ y, (K y : ℂ)*a.density y) := by
  have hKn (y : ℂ) : ‖K y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (hK0 y)]; exact hK1 y
  have hi : Integrable (fun y => K y*‖a.density y‖) := a.integrable.norm.bdd_mul hK (ae_of_all _ hKn)
  have hia : Integrable (fun y => (K y : ℂ)*a.density y) :=
    a.integrable.bdd_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hK)
      (ae_of_all _ (fun y => by simpa only [Complex.norm_real] using hKn y))
  rw [← integral_const_mul, ← integral_inner hia e]
  apply integral_mono_ae (hi.const_mul κ) ((innerSL ℝ e).integrable_comp hia)
  filter_upwards [a.cone] with y hy
  change κ*(K y*‖a.density y‖) ≤ inner ℝ e ((K y : ℂ)*a.density y)
  rw [← Complex.real_smul, inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hy (hK0 y)]
lemma cone_mass_of_nonpositive {e : ℂ} {κ : ℝ} (a : ConeDensity e κ)
    (he : ‖e‖ = 1) (hκ : 0 < κ) {K : ℂ → ℝ} (hK : AEStronglyMeasurable K)
    (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1) {p : ℂ}
    (hp : inner ℝ e ((∫ y, (K y : ℂ)*a.density y)+p) ≤ 0) :
    (∫ y, K y*‖a.density y‖) ≤ ‖p‖/κ := by
  apply (le_div_iff₀ hκ).mpr
  have hh := cone_pairing a hK hK0 hK1
  have hb := inner_unit_bound (p := p) he
  rw [inner_add_right] at hp
  have hn := neg_le_abs (inner ℝ e p)
  nlinarith
lemma crossing_interpolation (e p q : ℂ) (hq : inner ℝ e q < 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      inner ℝ e (θ • p+(1-θ) • q) ≤ 0 ∧
      max 0 (-inner ℝ e (θ • p+(1-θ) • q)) = max 0 (-inner ℝ e p) := by
  by_cases hp : inner ℝ e p ≤ 0
  · refine ⟨1,zero_le_one,le_rfl,?_,?_⟩
    · simpa using hp
    · simp
  · obtain ⟨θ,hθ0,hθ1,hzero⟩ := convex_zero (le_of_not_ge hp) hq.le
    refine ⟨θ,hθ0,hθ1,?_,?_⟩
    · simp only [inner_add_right, inner_smul_right, hzero, le_refl]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hzero,
        neg_zero, max_self, max_eq_left (by linarith : -inner ℝ e p ≤ 0)]
lemma cone_corrected_cap {a : ℂ → ℂ} (ha : Integrable a)
    {K L : ℂ → ℝ} (hK : AEStronglyMeasurable K) (hL : AEStronglyMeasurable L)
    (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1)
    (hL0 : ∀ y, 0 ≤ L y) (hL1 : ∀ y, L y ≤ 1)
    {D : Set ℂ} (hD : MeasurableSet D) (hsupp : ∀ y, L y-K y ≠ 0 → y ∈ D)
    (x z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : (1 : ℝ)/2 ≤ ‖z-x‖)
    (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3) :
    ‖∫ y, correction x z y*((L y : ℂ)-K y)*a y‖ ≤
      2*ρ*(∫ y, (L y+K y)*‖a y‖)+7*(∫ y in D \ Metric.ball z ρ, ‖a y‖) := by
  have hi : Integrable (fun y => (L y+K y)*‖a y‖) :=
    ha.norm.bdd_mul (c := 2) (hL.add hK) (ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hL0 y) (hK0 y))]
      linarith [hK1 y,hL1 y]))
  let B := D \ Metric.ball z ρ
  have hB : MeasurableSet B := hD.diff measurableSet_ball
  have hbi : Integrable (B.indicator (fun y => ‖a y‖)) := ha.norm.indicator hB
  have hmaj : ‖∫ y, correction x z y*((L y : ℂ)-K y)*a y‖ ≤
      ∫ y, 2*ρ*((L y+K y)*‖a y‖)+7*B.indicator (fun y => ‖a y‖) y := by
    apply norm_integral_le_of_norm_le ((hi.const_mul _).add (hbi.const_mul _))
    filter_upwards with y
    change ‖correction x z y*((L y : ℂ)-K y)*a y‖ ≤ 2*ρ*((L y+K y)*‖a y‖)+7*B.indicator (fun y => ‖a y‖) y
    have hk := hK0 y
    have hl := hL0 y
    have hb : 0 ≤ B.indicator (fun y => ‖a y‖) y := Set.indicator_nonneg (fun _ _ => norm_nonneg _) y
    have hf : ‖((L y : ℂ)-K y)‖ = |L y-K y| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsum : |L y-K y| ≤ L y+K y := abs_le.mpr ⟨by linarith [hL0 y], by linarith [hK0 y]⟩
    have hone : |L y-K y| ≤ 1 := abs_le.mpr ⟨by linarith [hL0 y,hK1 y],by linarith [hL1 y,hK0 y]⟩
    by_cases hzero : L y-K y = 0
    · have hc : (L y : ℂ)-K y = 0 := by exact_mod_cast hzero
      rw [hc, mul_zero, zero_mul, norm_zero]
      positivity
    · have hyD := hsupp y hzero
      by_cases hyB : y ∈ Metric.ball z ρ
      · have hc := correction_cap_bound hz (show ‖y-z‖ ≤ ρ from by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hyB).le)
        rw [indicator_of_notMem (show y ∉ B from fun h => h.2 hyB), mul_zero, add_zero,
          norm_mul, norm_mul, hf]
        have hh := mul_le_mul hc hsum (abs_nonneg _) (by positivity : 0 ≤ 2*ρ)
        nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (a y))]
      · rw [indicator_of_mem (show y ∈ B from ⟨hyD,hyB⟩),norm_mul,norm_mul,hf]
        have hc := mul_le_mul (correction_bounded hz (hD3 y hyD)) hone (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)
        have hh := mul_le_mul_of_nonneg_right hc (norm_nonneg (a y))
        have hn : 0 ≤ 2*ρ*((L y+K y)*‖a y‖) := by positivity
        nlinarith
  rw [integral_add (hi.const_mul _) (hbi.const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator hB] at hmaj
  exact hmaj
end LocalCancellation
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma corrected_error_bound {Cs α δ ρ : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D) (x z : ℂ)
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3) :
    ‖∑ d, ∫ y, correction x z y*F y*(b d).density y‖ ≤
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
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma increment_bound_general {Cs α δ M : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ M) (hFD : ∀ y, F y ≠ 0 → y ∈ D) :
    ‖∑ d, ∫ y, F y*(b d).density y‖ ≤
      M*coarseMass b δ D+(L : ℝ)*Cs*δ^(2*(1-α))*errorPrice b α := by
  classical
  have he : (∑ d, ∫ y, F y*(b d).density y) =
      (∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), ∫ y, F y*(b d).density y)+
      (∑ d ∈ Finset.univ.filter (fun d => (b d).size < δ^2), ∫ y, F y*(b d).density y) := by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun d => δ^2 ≤ (b d).size) (fun d => ∫ y, F y*(b d).density y)).symm
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), ‖∫ y, F y*(b d).density y‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.univ.filter (fun d => δ^2 ≤ (b d).size), M*(∫ y in D, ‖(b d).density y‖) := by
        apply Finset.sum_le_sum
        intro d _
        have hh := pairing_majorant (b d).integrable hD 0 M (fun y => by
          by_cases hy : y ∈ D
          · simpa only [indicator_of_mem hy, mul_one, zero_add] using hFb y
          · have hf : F y = 0 := by by_contra h; exact hy (hFD y h)
            simp only [hf,norm_zero,indicator_of_notMem hy,mul_zero,add_zero,le_refl])
        simpa only [zero_mul,zero_add] using hh
      _ = _ := by rw [← Finset.mul_sum]; rfl
  · exact fine_pairing_bound b hCs hα hδ hδ1 hF
lemma correction_kernel_bound {F : ℂ → ℂ} (hFb : ∀ y, ‖F y‖ ≤ 1)
    (x z : ℂ) (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ 3) :
    ∀ y, ‖correction x z y*F y‖ ≤ 7 := by
  intro y
  by_cases hy : F y = 0
  · simp only [hy,mul_zero,norm_zero]; norm_num
  · rw [norm_mul]
    simpa only [mul_one] using mul_le_mul (correction_bounded hz (hD3 y hy)) (hFb y) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7)
lemma corrected_inactive_bound {Cs α δ : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D) (x z : ℂ)
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3) :
    ‖∑ d, ∫ y, correction x z y*F y*(b d).density y‖ ≤
      7*coarseMass b δ D+((L : ℝ)+2*(3*(L : ℝ)+1))*Cs*δ^(2*(1-α))*errorPrice b α := by
  have hnorm : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ (3 : ℝ) := fun y hy => hD3 y (hFD y hy)
  have hH : ‖(star (z-x))⁻¹‖ ≤ (2 : ℝ) := by
    rw [norm_inv, norm_star]
    have hn : 0 < ‖z-x‖ := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hn]
    linarith
  have hcorr : LipschitzWith (L+2*(3*L+1)) (fun y => correction x z y*F y) :=
    corrected_lipschitz (M := 1) (R := 3) (H := 2) hF hFb x z hnorm hH
  exact increment_bound_general b hCs hα hδ hδ1 hcorr hD (correction_kernel_bound hFb x z hz hnorm)
    (fun y hy => hFD y (fun h => hy (by rw [h,mul_zero])))
end LocalCancellation
lemma last_active_bound (active : ℕ → Prop) (N a : ℕ → ℝ) (B : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hfirst : ∀ n, (∀ i < n, ¬active i) → N n ≤ B+∑ i ∈ Finset.range n, a i)
    (hgap : ∀ j n, j < n → active j → (∀ i, j < i → i < n → ¬active i) →
      N n ≤ N j+a j) : ∀ n, N n ≤ B+∑ i ∈ Finset.range n, a i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := (Finset.range n).filter active
    by_cases hS : S.Nonempty
    · let j := S.max' hS
      have hjmem : j ∈ S := Finset.max'_mem S hS
      have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
      have hjact : active j := (Finset.mem_filter.mp hjmem).2
      have hng : ∀ i, j < i → i < n → ¬active i := by
        intro i hji hin hi
        have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,hi⟩
        exact (not_lt_of_ge (Finset.le_max' S i his)) hji
      have hh := hgap j n hjn hjact hng
      have hb := ih j hjn
      have hs : (∑ i ∈ Finset.range (j+1), a i) ≤ ∑ i ∈ Finset.range n, a i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hjn)) (fun i _ _ => ha i)
      rw [Finset.sum_range_succ] at hs
      linarith
    · apply hfirst n
      intro i hi hai
      exact hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hai⟩⟩
lemma last_active_limit (active : ℕ → Prop) (N a : ℕ → ℝ) (B Z : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsm : Summable a) (hN : Tendsto N atTop (𝓝 Z))
    (hfirst : ∀ n, (∀ i < n, ¬active i) → N n ≤ B+∑ i ∈ Finset.range n, a i)
    (hgap : ∀ j n, j < n → active j → (∀ i, j < i → i < n → ¬active i) →
      N n ≤ N j+a j) : Z ≤ B+∑' i, a i := by
  apply le_of_tendsto hN
  filter_upwards with n
  exact (last_active_bound active N a B ha hfirst hgap n).trans
    (add_le_add le_rfl (hsm.sum_le_tsum (Finset.range n) (fun i _ => ha i)))
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
lemma real_weight_integrable {a : ℂ → ℂ} (ha : Integrable a) {K : ℂ → ℝ}
    (hK : AEStronglyMeasurable K) (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1) :
    Integrable (fun y => (K y : ℂ)*a y) :=
  integrable_bounded_pairing ha (Complex.continuous_ofReal.comp_aestronglyMeasurable hK)
    (fun y => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK0 y)]; exact hK1 y)
lemma real_weight_norm_integrable {a : ℂ → ℂ} (ha : Integrable a) {K : ℂ → ℝ}
    (hK : AEStronglyMeasurable K) (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1) :
    Integrable (fun y => K y*‖a y‖) :=
  ha.norm.bdd_mul hK (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hK0 y)]; exact hK1 y)
lemma convex_pairing {a : ℂ → ℂ} {K L : ℂ → ℝ}
    (hiK : Integrable (fun y => (K y : ℂ)*a y))
    (hiL : Integrable (fun y => (L y : ℂ)*a y)) (θ : ℝ) :
    (∫ y, ((θ*K y+(1-θ)*L y : ℝ) : ℂ)*a y) =
      θ • (∫ y, (K y : ℂ)*a y)+(1-θ) • (∫ y, (L y : ℂ)*a y) := by
  have he : (fun y => ((θ*K y+(1-θ)*L y : ℝ) : ℂ)*a y) =
      (fun y => θ • ((K y : ℂ)*a y)+(1-θ) • ((L y : ℂ)*a y)) := by
    ext y
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul]
    ring
  rw [he]
  calc
    _ = (∫ y, θ • ((K y : ℂ)*a y))+(∫ y, (1-θ) • ((L y : ℂ)*a y)) :=
      integral_add (hiK.smul θ) (hiL.smul (1-θ))
    _ = _ := by rw [integral_smul,integral_smul]
lemma negative_gap_cap {e : ℂ} {κ B ρ H : ℝ} (a : ConeDensity e κ)
    (he : ‖e‖ = 1) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    {K L : ℂ → ℝ} (hK : AEStronglyMeasurable K) (hL : AEStronglyMeasurable L)
    (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1)
    (hL0 : ∀ y, 0 ≤ L y) (hL1 : ∀ y, L y ≤ 1)
    {D : Set ℂ} (hD : MeasurableSet D) (hsupp : ∀ y, L y-K y ≠ 0 → y ∈ D)
    (x z : ℂ) (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3)
    (hcap : (∫ y in D \ Metric.ball z ρ, ‖a.density y‖) ≤ H)
    {p q R : ℂ} (hp : ‖p‖ ≤ B) (hq : ‖q‖ ≤ B)
    (hneg : inner ℝ e ((∫ y, (L y : ℂ)*a.density y)+q) < 0)
    (hcor : ((∫ y, (L y : ℂ)*a.density y)+q)-((∫ y, (K y : ℂ)*a.density y)+p) =
      (∫ y, correction x z y*((L y : ℂ)-K y)*a.density y)+R) :
    max 0 (-inner ℝ e ((∫ y, (L y : ℂ)*a.density y)+q)) ≤
      max 0 (-inner ℝ e ((∫ y, (K y : ℂ)*a.density y)+p))+
        4*ρ*(B/κ)+7*H+‖R‖ := by
  let P := (∫ y, (K y : ℂ)*a.density y)+p
  let Q := (∫ y, (L y : ℂ)*a.density y)+q
  obtain ⟨θ,hθ0,hθ1,hθneg,hθeq⟩ := crossing_interpolation e P Q hneg
  let J (y : ℂ) := θ*K y+(1-θ)*L y
  have hJ0 (y : ℂ) : 0 ≤ J y := add_nonneg (mul_nonneg hθ0 (hK0 y)) (mul_nonneg (sub_nonneg.mpr hθ1) (hL0 y))
  have hJ1 (y : ℂ) : J y ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hK1 y) hθ0
    have h2 := mul_le_mul_of_nonneg_left (hL1 y) (sub_nonneg.mpr hθ1)
    dsimp [J]
    nlinarith
  have hJ : AEStronglyMeasurable J := (hK.const_mul θ).add (hL.const_mul (1-θ))
  have hiK := real_weight_integrable a.integrable hK hK0 hK1
  have hiL := real_weight_integrable a.integrable hL hL0 hL1
  let pstar := θ • p+(1-θ) • q
  have hpstar : ‖pstar‖ ≤ B := by
    calc
      ‖pstar‖ ≤ ‖θ • p‖+‖(1-θ) • q‖ := norm_add_le _ _
      _ = θ*‖p‖+(1-θ)*‖q‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hθ0,abs_of_nonneg (sub_nonneg.mpr hθ1)]
      _ ≤ θ*B+(1-θ)*B := add_le_add (mul_le_mul_of_nonneg_left hp hθ0)
        (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hθ1))
      _ = B := by ring
  have hstar : (∫ y, (J y : ℂ)*a.density y)+pstar = θ • P+(1-θ) • Q := by
    rw [show (∫ y, (J y : ℂ)*a.density y) = _ from convex_pairing hiK hiL θ]
    dsimp [P,Q,pstar]
    ring
  have hsmass := cone_mass_of_nonpositive a he hκ hJ hJ0 hJ1
    (show inner ℝ e ((∫ y, (J y : ℂ)*a.density y)+pstar) ≤ 0 by rw [hstar]; exact hθneg)
  have hlmass := cone_mass_of_nonpositive a he hκ hL hL0 hL1 hneg.le
  have hweighted : (∫ y, (L y+J y)*‖a.density y‖) ≤ 2*(B/κ) := by
    have hiLn := real_weight_norm_integrable a.integrable hL hL0 hL1
    have hiJn := real_weight_norm_integrable a.integrable hJ hJ0 hJ1
    simp_rw [add_mul]
    rw [integral_add hiLn hiJn]
    have hs := hsmass.trans (div_le_div_of_nonneg_right hpstar hκ.le)
    have hl := hlmass.trans (div_le_div_of_nonneg_right hq hκ.le)
    linarith
  have hJdiff (y : ℂ) : L y-J y = θ*(L y-K y) := by dsimp [J]; ring
  have hJDs : ∀ y, L y-J y ≠ 0 → y ∈ D := by
    intro y hy
    apply hsupp y
    intro h
    exact hy (by rw [hJdiff,h,mul_zero])
  let G := ∫ y, correction x z y*((L y : ℂ)-J y)*a.density y
  have hG : ‖G‖ ≤ 4*ρ*(B/κ)+7*H := by
    have hh := cone_corrected_cap a.integrable hJ hL hJ0 hJ1 hL0 hL1 hD hJDs x z hρ hz hD3
    change ‖G‖ ≤ _ at hh
    have hg := mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ 2*ρ)
    have hc := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 7)
    nlinarith
  have hGid : G = θ • (∫ y, correction x z y*((L y : ℂ)-K y)*a.density y) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    change correction x z y*((L y : ℂ)-(θ*K y+(1-θ)*L y : ℝ))*a.density y =
      θ • (correction x z y*((L y : ℂ)-K y)*a.density y)
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.real_smul]
    ring
  have hdiff : Q-(θ • P+(1-θ) • Q) = G+θ • R := by
    have hh : Q-P = (∫ y, correction x z y*((L y : ℂ)-K y)*a.density y)+R := hcor
    rw [hGid, ← smul_add, ← hh]
    simp only [sub_smul,one_smul,smul_sub]
    abel
  have hR : ‖θ • R‖ ≤ ‖R‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ1
  have hn := negative_projection_change e (θ • P+(1-θ) • Q) Q he
  rw [hθeq,hdiff] at hn
  have hh := (norm_add_le G (θ • R)).trans (add_le_add hG hR)
  change max 0 (-inner ℝ e Q) ≤ max 0 (-inner ℝ e P)+4*ρ*(B/κ)+7*H+‖R‖
  linarith
end LocalCancellation
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
lemma cone_negative_le_error {e : ℂ} {κ : ℝ} (a : ConeDensity e κ)
    (he : ‖e‖ = 1) (hκ : 0 ≤ κ) {K : ℂ → ℝ}
    (hK : AEStronglyMeasurable K) (hK0 : ∀ y, 0 ≤ K y) (hK1 : ∀ y, K y ≤ 1) (p : ℂ) :
    max 0 (-inner ℝ e ((∫ y, (K y : ℂ)*a.density y)+p)) ≤ ‖p‖ := by
  have hh := cone_pairing a hK hK0 hK1
  have hi : 0 ≤ ∫ y, K y*‖a.density y‖ := integral_nonneg (fun y => mul_nonneg (hK0 y) (norm_nonneg _))
  have hproj : 0 ≤ inner ℝ e (∫ y, (K y : ℂ)*a.density y) := (mul_nonneg hκ hi).trans hh
  rw [inner_add_right]
  exact max_le (norm_nonneg _) (by linarith [(abs_le.mp (inner_unit_bound (p := p) he)).1])
lemma general_moment_integrable {a : ℂ → ℂ} (ha : Integrable a)
    {r δ : ℝ} {M : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M) (x : ℂ) (hr : r+δ ≤ 3) :
    Integrable (fun y => star (y-x)*(kernel k x y : ℂ)*a y) := by
  apply integrable_bounded_pairing ha
    ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).mul
      (complex_kernel_lipschitz k x).continuous).aestronglyMeasurable
  apply position_bound (complex_kernel_bound k x) x (by norm_num : (0 : ℝ) ≤ 3)
  intro y hy
  have hyb : y ∈ Metric.ball x (r+δ) := by
    by_contra hh
    exact hy (by rw [kernel_zero k x hh, Complex.ofReal_zero])
  exact (show ‖y-x‖ < r+δ by simpa only [Metric.mem_ball, dist_eq_norm] using hyb).le.trans hr
lemma correcting_pairing {a F : ℂ → ℂ} (ha : Integrable a)
    (hF : AEStronglyMeasurable F) (hFb : ∀ y, ‖F y‖ ≤ 1) (x z : ℂ)
    (hsupp : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ 3) :
    (∫ y, correction x z y*F y*a y) = (∫ y, F y*a y) -
      (star (z-x))⁻¹*(∫ y, star (y-x)*F y*a y) := by
  have hi := integrable_bounded_pairing ha hF hFb
  have him : Integrable (fun y => star (y-x)*F y*a y) :=
    integrable_bounded_pairing ha
      ((by fun_prop : Continuous (fun y : ℂ => star (y-x))).aestronglyMeasurable.mul hF)
      (position_bound hFb x (by norm_num : (0 : ℝ) ≤ 3) hsupp)
  have he : (fun y => correction x z y*F y*a y) =
      fun y => F y*a y-(star (z-x))⁻¹*(star (y-x)*F y*a y) := by
    ext y
    simp only [correction,div_eq_mul_inv]
    ring
  rw [he,integral_sub hi (him.const_mul _),integral_const_mul]
lemma general_kernel_pairing_sub {a : ℂ → ℂ} (ha : Integrable a)
    {u v u' v' : ℝ} {M N : ℝ≥0} (k : RadiusDensity u v M) (l : RadiusDensity u' v' N) (x : ℂ) :
    (∫ y, (kernel l x y : ℂ)*a y)-(∫ y, (kernel k x y : ℂ)*a y) =
      ∫ y, ((kernel l x y : ℂ)-kernel k x y)*a y := by
  rw [← integral_sub
    (integrable_bounded_pairing ha (complex_kernel_lipschitz l x).continuous.aestronglyMeasurable (complex_kernel_bound l x))
    (integrable_bounded_pairing ha (complex_kernel_lipschitz k x).continuous.aestronglyMeasurable (complex_kernel_bound k x))]
  congr 1
  ext y
  ring
lemma corrected_kernel_integrable {a : ℂ → ℂ} (ha : Integrable a)
    {r δ : ℝ} {M : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M) (x z : ℂ)
    (hr : r+δ ≤ 3) (hz : (1 : ℝ)/2 ≤ ‖z-x‖) :
    Integrable (fun y => correction x z y*(kernel k x y : ℂ)*a y) := by
  apply integrable_bounded_pairing ha
    ((by unfold correction; fun_prop : Continuous (correction x z)).mul (complex_kernel_lipschitz k x).continuous).aestronglyMeasurable
  apply correction_kernel_bound (complex_kernel_bound k x) x z hz
  intro y hy
  have hyb : y ∈ Metric.ball x (r+δ) := by
    by_contra hh
    exact hy (by rw [kernel_zero k x hh,Complex.ofReal_zero])
  exact (show ‖y-x‖ < r+δ by simpa only [Metric.mem_ball,dist_eq_norm] using hyb).le.trans hr
lemma corrected_kernel_pairing_sub {a : ℂ → ℂ} (ha : Integrable a)
    {r δ ε : ℝ} {M N : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M)
    (l : RadiusDensity (r-ε) (r+ε) N) (x z : ℂ)
    (hrδ : r+δ ≤ 3) (hrε : r+ε ≤ 3) (hz : (1 : ℝ)/2 ≤ ‖z-x‖) :
    (∫ y, correction x z y*(kernel l x y : ℂ)*a y)-
      (∫ y, correction x z y*(kernel k x y : ℂ)*a y) =
      ∫ y, correction x z y*((kernel l x y : ℂ)-kernel k x y)*a y := by
  rw [← integral_sub (corrected_kernel_integrable ha l x z hrε hz)
    (corrected_kernel_integrable ha k x z hrδ hz)]
  congr 1
  ext y
  ring
lemma interior_mass_le_kernel {a : ℂ → ℂ} (ha : Integrable a)
    {r δ ε : ℝ} {M : ℝ≥0} (k : RadiusDensity (r-ε) (r+ε) M) (x : ℂ) (hεδ : ε ≤ δ) :
    (∫ y in Metric.ball x (r-δ), ‖a y‖) ≤ ∫ y, kernel k x y*‖a y‖ := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_mono_ae (ha.norm.indicator measurableSet_ball)
    (ha.norm.bdd_mul (kernel_lipschitz k x).continuous.aestronglyMeasurable
      (ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg k x y)]; exact kernel_le_one k x y)))
  filter_upwards with y
  by_cases hy : y ∈ Metric.ball x (r-δ)
  · have hk : kernel k x y = 1 := kernel_one k x (by
      simp only [Metric.mem_ball] at hy ⊢
      linarith)
    simp only [indicator_of_mem hy,hk,one_mul,le_refl]
  · simp only [indicator_of_notMem hy]
    exact mul_nonneg (kernel_nonneg k x y) (norm_nonneg _)
end LocalCancellation
end
end


-- === MOD: OAI.Analysis.DiskMaximal.Telescoping ===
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
open MeasureTheory Set Filter
open scoped Topology NNReal Real
noncomputable section
namespace DiskScales
lemma width_add (d : ℝ) (j n : ℕ) : width d (j+n) = width (width d j) n := by
  simp only [width,pow_add]
  ring
lemma sum_width_tail {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (j n : ℕ) :
    (∑ i ∈ Finset.Ico j n, (width d i)^p) ≤ (width d j)^p/(1-(1/2 : ℝ)^p) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : Summable (fun i => (width (width d j) i)^p) :=
    summable_width_rpow (by dsimp [width]; positivity) hp
  have hh := hs.sum_le_tsum (Finset.range (n-j)) (fun i _ => Real.rpow_nonneg (by dsimp [width]; positivity) p)
  simp_rw [width_add]
  exact hh.trans_eq (tsum_width_rpow (by dsimp [width]; positivity) hp)
lemma dist_width_tail {α : Type*} [PseudoMetricSpace α] {d p C : ℝ} (hd : 0 ≤ d)
    (hp : 0 < p) (hC : 0 ≤ C) {f : ℕ → α} {j n : ℕ} (hjn : j ≤ n)
    (hincr : ∀ i, j ≤ i → i < n → dist (f i) (f (i+1)) ≤ C*(width d i)^p) :
    dist (f j) (f n) ≤ C*(width d j)^p/(1-(1/2 : ℝ)^p) := by
  have hh := dist_le_Ico_sum_of_dist_le hjn (fun {i} hi hin => hincr i hi hin)
  rw [← Finset.mul_sum] at hh
  exact hh.trans (by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (sum_width_tail hd hp j n) hC)
end DiskScales
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma moment_kernel_pairing_sub {a : ℂ → ℂ} (ha : Integrable a)
    {r δ ε : ℝ} {M N : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M)
    (l : RadiusDensity (r-ε) (r+ε) N) (x : ℂ) (hrδ : r+δ ≤ 3) (hrε : r+ε ≤ 3) :
    (∫ y, star (y-x)*(kernel l x y : ℂ)*a y)-
      (∫ y, star (y-x)*(kernel k x y : ℂ)*a y) =
      ∫ y, star (y-x)*((kernel l x y : ℂ)-kernel k x y)*a y := by
  rw [← integral_sub (general_moment_integrable ha l x hrε) (general_moment_integrable ha k x hrδ)]
  congr 1
  ext y
  ring
lemma total_correction {Cs : ℝ} (b : ι → ErrorPiece Cs) {a F : ℂ → ℂ} (ha : Integrable a)
    (hF : AEStronglyMeasurable F) (hFb : ∀ y, ‖F y‖ ≤ 1) (x z : ℂ)
    (hsupp : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ 3)
    (hzero : (∫ y, star (y-x)*F y*a y)+(∑ j, ∫ y, star (y-x)*F y*(b j).density y) = 0) :
    (∫ y, F y*a y)+(∑ j, ∫ y, F y*(b j).density y) =
      (∫ y, correction x z y*F y*a y)+(∑ j, ∫ y, correction x z y*F y*(b j).density y) := by
  rw [correcting_pairing ha hF hFb x z hsupp]
  simp_rw [correcting_pairing (b _).integrable hF hFb x z hsupp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination (star (z-x))⁻¹*hzero
lemma balanced_kernel_gap_identity {Cs : ℝ} (b : ι → ErrorPiece Cs) {a : ℂ → ℂ}
    (ha : Integrable a) {r δ ε : ℝ} {M N : ℝ≥0}
    (k : RadiusDensity (r-δ) (r+δ) M) (l : RadiusDensity (r-ε) (r+ε) N)
    (x z : ℂ) (hrδ : r+δ ≤ 3) (hrε : r+ε ≤ 3) (hεδ : ε ≤ δ)
    (hMk : (∫ y, star (y-x)*(kernel k x y : ℂ)*a y)+
      (∑ j, ∫ y, star (y-x)*(kernel k x y : ℂ)*(b j).density y) = 0)
    (hMl : (∫ y, star (y-x)*(kernel l x y : ℂ)*a y)+
      (∑ j, ∫ y, star (y-x)*(kernel l x y : ℂ)*(b j).density y) = 0) :
    ((∫ y, (kernel l x y : ℂ)*a y)+(∑ j, ∫ y, (kernel l x y : ℂ)*(b j).density y))-
      ((∫ y, (kernel k x y : ℂ)*a y)+(∑ j, ∫ y, (kernel k x y : ℂ)*(b j).density y)) =
    (∫ y, correction x z y*((kernel l x y : ℂ)-kernel k x y)*a y)+
      (∑ j, ∫ y, correction x z y*((kernel l x y : ℂ)-kernel k x y)*(b j).density y) := by
  let F (y : ℂ) := (kernel l x y : ℂ)-kernel k x y
  have hsupp : ∀ y, F y ≠ 0 → ‖y-x‖ ≤ 3 := by
    intro y hy
    have hh := (abs_le.mp (difference_support k l hεδ x y hy)).2
    linarith
  have hzero : (∫ y, star (y-x)*F y*a y)+
      (∑ j, ∫ y, star (y-x)*F y*(b j).density y) = 0 := by
    simp_rw [F, ← moment_kernel_pairing_sub ha k l x hrδ hrε,
      ← moment_kernel_pairing_sub (b _).integrable k l x hrδ hrε]
    rw [Finset.sum_sub_distrib]
    linear_combination hMl-hMk
  have hcorr := total_correction b ha
    ((complex_kernel_lipschitz l x).continuous.sub (complex_kernel_lipschitz k x).continuous).aestronglyMeasurable
    (difference_bound k l x) x z hsupp hzero
  calc
    _ = ((∫ y, (kernel l x y : ℂ)*a y)-(∫ y, (kernel k x y : ℂ)*a y))+
        ((∑ j, ∫ y, (kernel l x y : ℂ)*(b j).density y)-
          (∑ j, ∫ y, (kernel k x y : ℂ)*(b j).density y)) := by abel
    _ = (∫ y, F y*a y)+(∑ j, ∫ y, F y*(b j).density y) := by
      rw [general_kernel_pairing_sub ha k l x, ← Finset.sum_sub_distrib]
      simp_rw [general_kernel_pairing_sub (b _).integrable k l x]
      rfl
    _ = _ := hcorr
end LocalCancellation
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma kernel_error_bound {Cs δ r : ℝ} (b : ι → ErrorPiece Cs) (hCs : 0 ≤ Cs)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (k : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩) (x : ℂ) :
    ‖∑ j, ∫ y, (kernel k x y : ℂ)*(b j).density y‖ ≤
      (1+216*Cs)/δ^(1/100 : ℝ)*errorPrice b (1/100) := by
  exact total_pairing_discount b (by norm_num : (0 : ℝ) ≤ 1/100)
    (by norm_num : (1/100 : ℝ) ≤ 1) hδ hδ1 (by linarith)
    (complex_kernel_lipschitz k x) (complex_kernel_bound k x)
    (by change (216/δ)*Cs ≤ (1+216*Cs)/δ
        apply (le_div_iff₀ hδ).mpr
        field_simp [hδ.ne']
        linarith)
lemma coarse_bound_scaled {Cs δ : ℝ} (b : ι → ErrorPiece Cs) (hδ : 0 < δ) :
    coarseMass b δ univ ≤ errorPrice b (1/100)*δ^(-(1/50 : ℝ)) := by
  have hh := coarseMass_bound b (by norm_num : (0 : ℝ) ≤ 1/100) hδ
  norm_num at hh
  simpa only [Real.rpow_neg hδ.le,div_eq_mul_inv] using hh
lemma scaled_ordinary_inactive {Cs δ t : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hAt : errorPrice b (1/100) ≤ t)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D)
    (hL : (L : ℝ) ≤ 648/δ) (hsmall : coarseMass b δ D ≤ t*δ^(1/10 : ℝ)) :
    ‖∑ j, ∫ y, F y*(b j).density y‖ ≤ (16+4538*Cs)*t*δ^(1/10 : ℝ) := by
  have hi := increment_bound b hCs (by norm_num : (1/100 : ℝ) ≤ 1) hδ.le hδ1 hF hD hFb hFD
  have hs := scaled_increment hCs (errorPrice_nonneg b (1/100)) hAt hδ hδ1 (coarse_bound_scaled b hδ) hL
  have hM : 0 ≤ 2*δ^(1/5 : ℝ)*coarseMass b δ univ := by
    exact mul_nonneg (by positivity) (coarseMass_nonneg b δ univ)
  have hC : 0 ≤ 2*(3*(L : ℝ)+1)*Cs*δ^(2*(1-(1/100 : ℝ)))*errorPrice b (1/100) := by
    exact mul_nonneg (by positivity) (errorPrice_nonneg b (1/100))
  have hU : 0 ≤ t*δ^(1/10 : ℝ) := mul_nonneg ((errorPrice_nonneg b (1/100)).trans hAt) (by positivity)
  nlinarith
lemma scaled_corrected_inactive {Cs δ t : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hAt : errorPrice b (1/100) ≤ t)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D)
    (hL : (L : ℝ) ≤ 648/δ) (hsmall : coarseMass b δ D ≤ t*δ^(1/10 : ℝ))
    (x z : ℂ) (hz : (1 : ℝ)/2 ≤ ‖z-x‖) (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3) :
    ‖∑ j, ∫ y, correction x z y*F y*(b j).density y‖ ≤
      (16+4538*Cs)*t*δ^(1/10 : ℝ) := by
  have hi := corrected_inactive_bound b hCs (by norm_num : (1/100 : ℝ) ≤ 1) hδ.le hδ1 hF hD hFb hFD x z hz hD3
  have hs := scaled_increment hCs (errorPrice_nonneg b (1/100)) hAt hδ hδ1 (coarse_bound_scaled b hδ) hL
  have hM : 0 ≤ 2*δ^(1/5 : ℝ)*coarseMass b δ univ :=
    mul_nonneg (by positivity) (coarseMass_nonneg b δ univ)
  have hU : 0 ≤ t*δ^(1/10 : ℝ) := mul_nonneg ((errorPrice_nonneg b (1/100)).trans hAt) (by positivity)
  nlinarith
lemma scaled_corrected_active {Cs δ t : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hAt : errorPrice b (1/100) ≤ t)
    {L : ℝ≥0} {F : ℂ → ℂ} (hF : LipschitzWith L F) {D : Set ℂ} (hD : MeasurableSet D)
    (hFb : ∀ y, ‖F y‖ ≤ 1) (hFD : ∀ y, F y ≠ 0 → y ∈ D)
    (hL : (L : ℝ) ≤ 648/δ) (x z : ℂ) (hz : (1 : ℝ)/2 ≤ ‖z-x‖)
    (hD3 : ∀ y ∈ D, ‖y-x‖ ≤ 3)
    (hcap : coarseMass b δ (D \ Metric.ball z (δ^(1/5 : ℝ))) ≤ 2*(t*δ^(1/10 : ℝ))) :
    ‖∑ j, ∫ y, correction x z y*F y*(b j).density y‖ ≤
      (16+4538*Cs)*t*δ^(1/10 : ℝ) := by
  have hi := corrected_error_bound b hCs (by norm_num : (1/100 : ℝ) ≤ 1) hδ.le hδ1
    (Real.rpow_nonneg hδ.le (1/5)) hF hD hFb hFD x z hz hD3
  have hs := scaled_increment hCs (errorPrice_nonneg b (1/100)) hAt hδ hδ1 (coarse_bound_scaled b hδ) hL
  linarith
end LocalCancellation
namespace DiskScales
lemma successor_discount {δ : ℝ} (hδ : 0 < δ) :
    (δ/2)⁻¹^(1/100 : ℝ) ≤ 2*δ⁻¹^(1/100 : ℝ) := by
  rw [inv_div,Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le,Real.inv_rpow hδ.le]
  have hh : (2 : ℝ)^(1/100 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1/100 : ℝ) ≤ 1)
  exact div_le_div_of_nonneg_right hh (by positivity)
lemma geometric_den_pos {p : ℝ} (hp : 0 < p) : 0 < 1-(1/2 : ℝ)^p := by
  linarith [norm_geometric_rpow_lt hp]
lemma coarse_error_scale {Cs A t δ : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A)
    (hAt : A ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2*((1+216*Cs)/δ^(1/100 : ℝ)*A) +
      (16+4538*Cs)*t*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) ≤
    (2*(1+216*Cs)+(16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ)))*t*δ^(-(1/50 : ℝ)) := by
  have ht : 0 ≤ t := hA.trans hAt
  have hp1 : δ^(-(1/100 : ℝ)) ≤ δ^(-(1/50 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hp2 : δ^(1/10 : ℝ) ≤ δ^(-(1/50 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have h1 : 2*((1+216*Cs)/δ^(1/100 : ℝ)*A) ≤ 2*(1+216*Cs)*t*δ^(-(1/50 : ℝ)) := by
    rw [Real.rpow_neg hδ.le] at hp1
    calc
      _ = 2*(1+216*Cs)*A*(δ^(1/100 : ℝ))⁻¹ := by ring
      _ ≤ 2*(1+216*Cs)*t*δ^(-(1/50 : ℝ)) := mul_le_mul (by gcongr) hp1 (by positivity) (by positivity)
  have hd := geometric_den_pos (by norm_num : (0 : ℝ) < 1/10)
  have h2 := mul_le_mul_of_nonneg_left hp2
    (by positivity : 0 ≤ (16+4538*Cs)*t/(1-(1/2 : ℝ)^(1/10 : ℝ)))
  have h2' : (16+4538*Cs)*t*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) ≤
      ((16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ)))*t*δ^(-(1/50 : ℝ)) := by
    calc
      _ = ((16+4538*Cs)*t/(1-(1/2 : ℝ)^(1/10 : ℝ)))*δ^(1/10 : ℝ) := by ring
      _ ≤ ((16+4538*Cs)*t/(1-(1/2 : ℝ)^(1/10 : ℝ)))*δ^(-(1/50 : ℝ)) := h2
      _ = _ := by ring
  linarith
end DiskScales
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma inactive_kernel_distance {Cs d t r : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hd1 : d ≤ 1) (hAt : errorPrice b (1/100) ≤ t)
    (k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
      ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩) (x : ℂ) (n : ℕ)
    (hsmall : coarseMass b (width d n) (thinShell x r (width d n)) ≤ t*(width d n)^(1/10 : ℝ)) :
    dist (∑ j, ∫ y, (kernel (k n) x y : ℂ)*(b j).density y)
      (∑ j, ∫ y, (kernel (k (n+1)) x y : ℂ)*(b j).density y) ≤
      (16+4538*Cs)*t*(width d n)^(1/10 : ℝ) := by
  rw [dist_eq_norm,norm_sub_rev,← Finset.sum_sub_distrib]
  simp_rw [general_kernel_pairing_sub (b _).integrable (k n) (k (n+1)) x]
  apply scaled_ordinary_inactive b hCs (width_pos hd n) ((width_le hd.le n).trans hd1) hAt
    ((complex_kernel_lipschitz (k (n+1)) x).sub (complex_kernel_lipschitz (k n) x))
    (measurableSet_thinShell x r (width d n)) (difference_bound (k n) (k (n+1)) x)
    (difference_support (k n) (k (n+1)) (width_antitone hd.le (Nat.le_succ n)) x) ?_ hsmall
  change 216/width d (n+1)+216/width d n ≤ 648/width d n
  rw [width_succ]
  exact le_of_eq (by ring)
lemma kernel_gap_errors {Cs d t r : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hd1 : d ≤ 1) (hAt : errorPrice b (1/100) ≤ t)
    (k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
      ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩) (x : ℂ) {j n : ℕ} (hjn : j < n)
    (hsmall : ∀ i, j < i → i < n → coarseMass b (width d i) (thinShell x r (width d i)) ≤
      t*(width d i)^(1/10 : ℝ)) :
    let B := (2*(1+216*Cs)+(16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ)))*t*(width d j)^(-(1/50 : ℝ))
    ‖∑ v, ∫ y, (kernel (k j) x y : ℂ)*(b v).density y‖ ≤ B ∧
    ‖∑ v, ∫ y, (kernel (k n) x y : ℂ)*(b v).density y‖ ≤ B := by
  have ht : 0 ≤ t := (errorPrice_nonneg b (1/100)).trans hAt
  have hwp (i : ℕ) := width_pos hd i
  have hw1 (i : ℕ) := (width_le hd.le i).trans hd1
  have hjpos : 0 < width d j := hwp j
  let P (i : ℕ) := ∑ v, ∫ y, (kernel (k i) x y : ℂ)*(b v).density y
  have hind (i : ℕ) : ‖P i‖ ≤ (1+216*Cs)/(width d i)^(1/100 : ℝ)*errorPrice b (1/100) :=
    kernel_error_bound b hCs (hwp i) (hw1 i) (k i) x
  have hsuc : ‖P (j+1)‖ ≤ 2*((1+216*Cs)/(width d j)^(1/100 : ℝ)*errorPrice b (1/100)) := by
    have hh := successor_discount (hwp j)
    have hi := hind (j+1)
    rw [width_succ] at hi
    have ha := mul_le_mul_of_nonneg_left hh
      (mul_nonneg (show 0 ≤ 1+216*Cs by linarith) (errorPrice_nonneg b (1/100)))
    simp only [Real.inv_rpow (hwp j).le,Real.inv_rpow (by positivity : 0 ≤ width d j/2)] at ha
    exact hi.trans (by convert ha using 1 <;> ring)
  have htail := dist_width_tail hd.le (by norm_num : (0 : ℝ) < 1/10)
    (by positivity : 0 ≤ (16+4538*Cs)*t) (Nat.succ_le_of_lt hjn)
    (fun i hji hin => inactive_kernel_distance b hCs hd hd1 hAt k x i (hsmall i (by omega) hin))
  have hpow : (width d (j+1))^(1/10 : ℝ) ≤ (width d j)^(1/10 : ℝ) :=
    Real.rpow_le_rpow (hwp (j+1)).le (width_antitone hd.le (Nat.le_succ j)) (by norm_num)
  have hdg := geometric_den_pos (by norm_num : (0 : ℝ) < 1/10)
  have htail' : dist (P (j+1)) (P n) ≤
      (16+4538*Cs)*t*(width d j)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) :=
    htail.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hdg.le)
  have hn : ‖P n‖ ≤ ‖P (j+1)‖+dist (P (j+1)) (P n) := by
    calc
      ‖P n‖ = ‖P (j+1)+(P n-P (j+1))‖ := by congr 1; abel
      _ ≤ ‖P (j+1)‖+‖P n-P (j+1)‖ := norm_add_le _ _
      _ = _ := by rw [dist_eq_norm,norm_sub_rev]
  have hscale := coarse_error_scale hCs (errorPrice_nonneg b (1/100)) hAt (hwp j) (hw1 j)
  constructor
  · have hnon : 0 ≤ (1+216*Cs)/(width d j)^(1/100 : ℝ)*errorPrice b (1/100) :=
      mul_nonneg (by positivity) (errorPrice_nonneg b (1/100))
    have htailnon : 0 ≤ (16+4538*Cs)*t*(width d j)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by positivity
    exact (hind j).trans (by linarith)
  · change ‖P n‖ ≤ _
    linarith
lemma corrected_kernel_gap {Cs d t r : ℝ} (b : ι → ErrorPiece Cs)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4) (hr : r ∈ Icc (1 : ℝ) 2)
    (hAt : errorPrice b (1/100) ≤ t)
    (k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
      ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩) (x z : ℂ) {j n : ℕ} (hjn : j < n)
    (hz : (1 : ℝ)/2 ≤ ‖z-x‖)
    (hcap : coarseMass b (width d j) (thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ))) ≤
      2*(t*(width d j)^(1/10 : ℝ)))
    (hsmall : ∀ i, j < i → i < n → coarseMass b (width d i) (thinShell x r (width d i)) ≤
      t*(width d i)^(1/10 : ℝ)) :
    ‖∑ v, ∫ y, correction x z y*((kernel (k n) x y : ℂ)-kernel (k j) x y)*(b v).density y‖ ≤
      (16+4538*Cs)*t*(width d j)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  have ht : 0 ≤ t := (errorPrice_nonneg b (1/100)).trans hAt
  have hd1 : d ≤ 1 := by linarith
  have hwp (i : ℕ) := width_pos hd i
  have hw1 (i : ℕ) := (width_le hd.le i).trans hd1
  have hrw (i : ℕ) : r+width d i ≤ 3 := by linarith [width_le hd.le i,hr.2]
  let R (i : ℕ) := ∑ v, ∫ y, correction x z y*(kernel (k i) x y : ℂ)*(b v).density y
  have hid (i l : ℕ) : R l-R i =
      ∑ v, ∫ y, correction x z y*((kernel (k l) x y : ℂ)-kernel (k i) x y)*(b v).density y := by
    dsimp only [R]
    rw [← Finset.sum_sub_distrib]
    simp_rw [corrected_kernel_pairing_sub (b _).integrable (k i) (k l) x z (hrw i) (hrw l) hz]
  have hincr (i : ℕ) (hji : j ≤ i) (hin : i < n) :
      dist (R i) (R (i+1)) ≤ (16+4538*Cs)*t*(width d i)^(1/10 : ℝ) := by
    rw [dist_eq_norm,norm_sub_rev,hid]
    have hD3 : ∀ y ∈ thinShell x r (width d i), ‖y-x‖ ≤ 3 := by
      intro y hy
      have hh := (abs_le.mp (show |‖y-x‖-r| ≤ width d i from hy)).2
      linarith [hrw i]
    have hL : (216/width d (i+1)+216/width d i : ℝ) ≤ 648/width d i := by rw [width_succ]; exact le_of_eq (by ring)
    have hF := (complex_kernel_lipschitz (k (i+1)) x).sub (complex_kernel_lipschitz (k i) x)
    have hs := difference_support (k i) (k (i+1)) (width_antitone hd.le (Nat.le_succ i)) x
    by_cases hij : i = j
    · subst i
      exact scaled_corrected_active b hCs (hwp j) (hw1 j) hAt hF
        (measurableSet_thinShell x r (width d j)) (difference_bound (k j) (k (j+1)) x) hs hL x z hz hD3 hcap
    · exact scaled_corrected_inactive b hCs (hwp i) (hw1 i) hAt hF
        (measurableSet_thinShell x r (width d i)) (difference_bound (k i) (k (i+1)) x) hs hL
        (hsmall i (by omega) hin) x z hz hD3
  have hh := dist_width_tail hd.le (by norm_num : (0 : ℝ) < 1/10)
    (by positivity : 0 ≤ (16+4538*Cs)*t) hjn.le hincr
  rw [dist_eq_norm,norm_sub_rev,hid] at hh
  exact hh
end LocalCancellation
namespace DiskScales
public def errorGapConstant (Cs : ℝ) : ℝ :=
  2*(1+216*Cs)+(16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ))
public def directionGapConstant (Cs κ : ℝ) : ℝ :=
  (16+4538*Cs)+4*(errorGapConstant Cs/κ)+14+(16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ))
lemma errorGapConstant_pos {Cs : ℝ} (hCs : 0 ≤ Cs) : 0 < errorGapConstant Cs := by
  have hden : 0 < 1-(1/2 : ℝ)^(1/10 : ℝ) := by linarith [norm_geometric_rpow_lt (by norm_num : (0 : ℝ) < 1/10)]
  unfold errorGapConstant
  positivity
lemma directionGapConstant_ge {Cs κ : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ) :
    16+4538*Cs ≤ directionGapConstant Cs κ := by
  have hden : 0 < 1-(1/2 : ℝ)^(1/10 : ℝ) := by linarith [norm_geometric_rpow_lt (by norm_num : (0 : ℝ) < 1/10)]
  have he : 0 ≤ errorGapConstant Cs/κ := div_nonneg (errorGapConstant_pos hCs).le hκ.le
  have hn : 0 ≤ (16+4538*Cs)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by positivity
  unfold directionGapConstant
  linarith
lemma directionGapConstant_pos {Cs κ : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ) :
    0 < directionGapConstant Cs κ := by
  have hh := directionGapConstant_ge hCs hκ
  linarith
lemma direction_cap_scale {Cs κ δ t : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    4*δ^(1/5 : ℝ)*((errorGapConstant Cs*t*δ^(-(1/50 : ℝ)))/κ)+14*(t*δ^(1/10 : ℝ))+
      (16+4538*Cs)*t*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) ≤
      directionGapConstant Cs κ*t*δ^(1/10 : ℝ) := by
  have hp : δ^(1/5 : ℝ)*δ^(-(1/50 : ℝ)) ≤ δ^(1/10 : ℝ) := by
    rw [← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hp
    (by exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (errorGapConstant_pos hCs).le hκ.le)) ht :
      0 ≤ 4*(errorGapConstant Cs/κ)*t)
  have hb' : 4*δ^(1/5 : ℝ)*((errorGapConstant Cs*t*δ^(-(1/50 : ℝ)))/κ) ≤
      4*(errorGapConstant Cs/κ)*t*δ^(1/10 : ℝ) := by
    calc
      _ = 4*(errorGapConstant Cs/κ)*t*(δ^(1/5 : ℝ)*δ^(-(1/50 : ℝ))) := by ring
      _ ≤ _ := hb
  have hnon : 0 ≤ (16+4538*Cs)*t*δ^(1/10 : ℝ) := by positivity
  calc
    _ ≤ 4*(errorGapConstant Cs/κ)*t*δ^(1/10 : ℝ)+14*(t*δ^(1/10 : ℝ))+
        (16+4538*Cs)*t*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by linarith
    _ ≤ (16+4538*Cs)*t*δ^(1/10 : ℝ)+
        (4*(errorGapConstant Cs/κ)*t*δ^(1/10 : ℝ)+14*(t*δ^(1/10 : ℝ))+
        (16+4538*Cs)*t*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) := le_add_of_nonneg_left hnon
    _ = _ := by unfold directionGapConstant; ring
end DiskScales
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma direction_sequence_point {Cs κ d t r : ℝ} {e : ℂ} (a : ConeDensity e κ)
    (b : ι → ErrorPiece Cs) (he : ‖e‖ = 1) (hκ : 0 < κ)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4) (hr : r ∈ Icc (1 : ℝ) 2)
    (hAt : errorPrice b (1/100) ≤ t)
    (k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
      ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩) (x : ℂ)
    (hM : ∀ n, (∫ y, star (y-x)*(kernel (k n) x y : ℂ)*a.density y)+
      (∑ v, ∫ y, star (y-x)*(kernel (k n) x y : ℂ)*(b v).density y) = 0)
    (hcap : ∀ j, t*(width d j)^(1/10 : ℝ) ≤ coarseMass b (width d j) (thinShell x r (width d j)) →
      (∫ y in Metric.ball x (r-width d j), ‖a.density y‖) ≤
        (errorGapConstant Cs/κ)*t*(width d j)^(-(1/50 : ℝ)) →
      ∃ z ∈ thinShell x r (width d j),
        (∫ y in thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ)), ‖a.density y‖)+
        coarseMass b (width d j) (thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ))) ≤
          2*(t*(width d j)^(1/10 : ℝ))) :
    max 0 (-inner ℝ e ((∫ y in Metric.ball x r, a.density y)+(∑ v, ∫ y in Metric.ball x r, (b v).density y))) ≤
      (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
      directionGapConstant Cs κ*t*d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  classical
  have ht : 0 ≤ t := (errorPrice_nonneg b (1/100)).trans hAt
  have hd1 : d ≤ 1 := by linarith
  have hwp (i : ℕ) := width_pos hd i
  have hwq (i : ℕ) := (width_le hd.le i).trans hdq
  have hw1 (i : ℕ) := (width_le hd.le i).trans hd1
  have hrw (i : ℕ) : r+width d i ≤ 3 := by linarith [hwq i,hr.2]
  have hgpos := directionGapConstant_pos hCs hκ
  have hgle := directionGapConstant_ge hCs hκ
  let p (i : ℕ) := ∑ v, ∫ y, (kernel (k i) x y : ℂ)*(b v).density y
  let P (i : ℕ) := (∫ y, (kernel (k i) x y : ℂ)*a.density y)+p i
  let N (i : ℕ) := max 0 (-inner ℝ e (P i))
  let active (i : ℕ) := t*(width d i)^(1/10 : ℝ) ≤ coarseMass b (width d i) (thinShell x r (width d i))
  let inc (i : ℕ) := directionGapConstant Cs κ*t*(width d i)^(1/10 : ℝ)
  let B := (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)
  have hi0 (i : ℕ) : 0 ≤ inc i := mul_nonneg (mul_nonneg hgpos.le ht) (Real.rpow_nonneg (hwp i).le _)
  have hN0 (i : ℕ) : 0 ≤ N i := le_max_left _ _
  have hNerr (i : ℕ) : N i ≤ ‖p i‖ := cone_negative_le_error a he hκ.le
    (kernel_lipschitz (k i) x).continuous.aestronglyMeasurable
    (kernel_nonneg (k i) x) (kernel_le_one (k i) x) (p i)
  have hfirst (n : ℕ) (hn : ∀ i < n, ¬active i) : N n ≤ B+∑ i ∈ Finset.range n, inc i := by
    have hincr (i : ℕ) (hin : i < n) : dist (p i) (p (i+1)) ≤ inc i := by
      have hs : coarseMass b (width d i) (thinShell x r (width d i)) ≤ t*(width d i)^(1/10 : ℝ) :=
        le_of_lt (lt_of_not_ge (hn i hin))
      exact (inactive_kernel_distance b hCs hd hd1 hAt k x i hs).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgle ht) (Real.rpow_nonneg (hwp i).le _))
    have hh := dist_le_range_sum_of_dist_le n (fun {i} hin => hincr i hin)
    have hp0 : ‖p 0‖ ≤ B := by
      have h := kernel_error_bound b hCs (hwp 0) (hw1 0) (k 0) x
      simpa only [p,B,width,pow_zero,mul_one] using h
    have hp : ‖p n‖ ≤ ‖p 0‖+dist (p 0) (p n) := by
      calc
        ‖p n‖ = ‖p 0+(p n-p 0)‖ := by congr 1; abel
        _ ≤ ‖p 0‖+‖p n-p 0‖ := norm_add_le _ _
        _ = _ := by rw [dist_eq_norm,norm_sub_rev]
    linarith [hNerr n]
  have hgap (j n : ℕ) (hjn : j < n) (ha : active j)
      (hn : ∀ i, j < i → i < n → ¬active i) : N n ≤ N j+inc j := by
    by_cases hnn : N n ≤ N j
    · exact hnn.trans (le_add_of_nonneg_right (hi0 j))
    have hsmall (i : ℕ) (hji : j < i) (hin : i < n) :
        coarseMass b (width d i) (thinShell x r (width d i)) ≤ t*(width d i)^(1/10 : ℝ) :=
      le_of_lt (lt_of_not_ge (hn i hji hin))
    obtain ⟨hpj,hpn⟩ := kernel_gap_errors b hCs hd hd1 hAt k x hjn hsmall
    change ‖p j‖ ≤ errorGapConstant Cs*t*(width d j)^(-(1/50 : ℝ)) at hpj
    change ‖p n‖ ≤ errorGapConstant Cs*t*(width d j)^(-(1/50 : ℝ)) at hpn
    have hneg : inner ℝ e (P n) < 0 := by
      by_contra hh
      have hh' : N n = 0 := max_eq_left (by linarith [le_of_not_gt hh])
      exact hnn (by rw [hh']; exact hN0 j)
    have hmass := cone_mass_of_nonpositive a he hκ
      (kernel_lipschitz (k n) x).continuous.aestronglyMeasurable
      (kernel_nonneg (k n) x) (kernel_le_one (k n) x) hneg.le
    have hinterior : (∫ y in Metric.ball x (r-width d j), ‖a.density y‖) ≤
        (errorGapConstant Cs/κ)*t*(width d j)^(-(1/50 : ℝ)) := by
      calc
        _ ≤ ∫ y, kernel (k n) x y*‖a.density y‖ :=
          interior_mass_le_kernel a.integrable (k n) x (width_antitone hd.le hjn.le)
        _ ≤ ‖p n‖/κ := hmass
        _ ≤ (errorGapConstant Cs*t*(width d j)^(-(1/50 : ℝ)))/κ := div_le_div_of_nonneg_right hpn hκ.le
        _ = _ := by ring
    obtain ⟨z,hz,hzc⟩ := hcap j ha hinterior
    have hzlo : (1 : ℝ)/2 ≤ ‖z-x‖ := by
      have hh := (abs_le.mp (show |‖z-x‖-r| ≤ width d j from hz)).1
      linarith [hr.1,hwq j]
    have hD3 : ∀ y ∈ thinShell x r (width d j), ‖y-x‖ ≤ 3 := by
      intro y hy
      have hh := (abs_le.mp (show |‖y-x‖-r| ≤ width d j from hy)).2
      linarith [hrw j]
    have hcapb : coarseMass b (width d j) (thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ))) ≤
        2*(t*(width d j)^(1/10 : ℝ)) := by
      have hn : 0 ≤ ∫ y in thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ)), ‖a.density y‖ :=
        integral_nonneg (fun y => norm_nonneg _)
      linarith
    have hcapa : (∫ y in thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ)), ‖a.density y‖) ≤
        2*(t*(width d j)^(1/10 : ℝ)) := by
      linarith [coarseMass_nonneg b (width d j) (thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ)))]
    let R := ∑ v, ∫ y, correction x z y*((kernel (k n) x y : ℂ)-kernel (k j) x y)*(b v).density y
    have hR : ‖R‖ ≤ (16+4538*Cs)*t*(width d j)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) :=
      corrected_kernel_gap b hCs hd hdq hr hAt k x z hjn hzlo hcapb hsmall
    have hsupp : ∀ y, kernel (k n) x y-kernel (k j) x y ≠ 0 → y ∈ thinShell x r (width d j) := by
      intro y hy
      apply difference_support (k j) (k n) (width_antitone hd.le hjn.le) x y
      simpa only [← Complex.ofReal_sub,ne_eq,Complex.ofReal_eq_zero] using hy
    have hcor : P n-P j =
        (∫ y, correction x z y*((kernel (k n) x y : ℂ)-kernel (k j) x y)*a.density y)+R :=
      balanced_kernel_gap_identity b a.integrable (k j) (k n) x z (hrw j) (hrw n)
        (width_antitone hd.le hjn.le) (hM j) (hM n)
    have hh := negative_gap_cap a he hκ (Real.rpow_nonneg (hwp j).le (1/5))
      (kernel_lipschitz (k j) x).continuous.aestronglyMeasurable
      (kernel_lipschitz (k n) x).continuous.aestronglyMeasurable
      (kernel_nonneg (k j) x) (kernel_le_one (k j) x)
      (kernel_nonneg (k n) x) (kernel_le_one (k n) x)
      (measurableSet_thinShell x r (width d j)) hsupp x z hzlo hD3 hcapa hpj hpn hneg hcor
    change N n ≤ N j+4*(width d j)^(1/5 : ℝ)*((errorGapConstant Cs*t*(width d j)^(-(1/50 : ℝ)))/κ)+
      7*(2*(t*(width d j)^(1/10 : ℝ)))+‖R‖ at hh
    have hscale := direction_cap_scale hCs hκ (hwp j) (hw1 j) ht
    dsimp only [inc]
    linarith
  let Z := (∫ y in Metric.ball x r, a.density y)+(∑ v, ∫ y in Metric.ball x r, (b v).density y)
  have hlimP : Tendsto P atTop (𝓝 Z) :=
    (tendsto_kernel_pairing k (tendsto_width d) x a.integrable).add
      (tendsto_finsetSum Finset.univ (fun v _ => tendsto_kernel_pairing k (tendsto_width d) x (b v).integrable))
  have hlimN : Tendsto N atTop (𝓝 (max 0 (-inner ℝ e Z))) :=
    tendsto_const_nhds.max ((tendsto_const_nhds.inner hlimP).neg)
  have hsm : Summable inc := (summable_width_rpow hd.le (by norm_num : (0 : ℝ) < 1/10)).mul_left _
  have hh := last_active_limit active N inc B _ hi0 hsm hlimN hfirst hgap
  dsimp only [inc] at hh
  rw [tsum_mul_left,tsum_width_rpow hd.le (by norm_num : (0 : ℝ) < 1/10)] at hh
  convert hh using 1; dsimp only [B,Z]; ring
end LocalCancellation
namespace LocalCancellation
open DiskKernels DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
public def directionShellBound {Cs : ℝ} (b : ι → ErrorPiece Cs) (κ t δ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ ^ 2 *
    (ENNReal.ofReal (156*δ/δ^(1/5 : ℝ))*
      ENNReal.ofReal (coarseMass b δ univ)*ENNReal.ofReal (coarseMass b δ univ)) +
  (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ *
    ((ENNReal.ofReal (6*Real.pi)*
      ENNReal.ofReal (2*(200*δ/(δ^(1/5 : ℝ))^2)*
        (1+((errorGapConstant Cs/κ)*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ)))))*
      ENNReal.ofReal (coarseMass b δ univ))
theorem direction_sequence {e : ℂ} {κ Cs d t : ℝ} (a : ConeDensity e κ)
    (b : ι → ErrorPiece Cs) (he : ‖e‖ = 1) (hκ : 0 < κ)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4)
    (hgeom : ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ (δ^(1/5 : ℝ))^2/1600)
    (ht : 0 < t) (hAt : errorPrice b (1/100) ≤ t) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤ ∑' n : ℕ, directionShellBound b κ t (width d n) ∧
      ∀ x ∉ E, ∀ r ∈ Icc (1 : ℝ) 2,
        ∀ k : ∀ n : ℕ, RadiusDensity (r-width d n) (r+width d n)
          ⟨216/width d n, div_nonneg (by norm_num) (width_pos hd n).le⟩,
        (∀ n, (∫ y, star (y-x)*(kernel (k n) x y : ℂ)*a.density y)+
          (∑ v, ∫ y, star (y-x)*(kernel (k n) x y : ℂ)*(b v).density y) = 0) →
        max 0 (-inner ℝ e ((∫ y in Metric.ball x r, a.density y)+
          (∑ v, ∫ y in Metric.ball x r, (b v).density y))) ≤
          (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
          directionGapConstant Cs κ*t*d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  have : IsFiniteMeasure (densityMeasure a.density) := densityMeasure_finite a.integrable
  have hd1 : d ≤ 1 := by linarith
  have hwp (n : ℕ) := width_pos hd n
  have hw1 (n : ℕ) := (width_le hd.le n).trans hd1
  have hρ (n : ℕ) : 0 < (width d n)^(1/5 : ℝ) := Real.rpow_pos_of_pos (hwp n) _
  have hρ1 (n : ℕ) : (width d n)^(1/5 : ℝ) ≤ 1 :=
    Real.rpow_le_one (hwp n).le (hw1 n) (by norm_num)
  have hs (n : ℕ) := shell_concentration (coarseMeasure b (width d n)) (densityMeasure a.density)
    (hρ n) (hρ1 n) (hwp n) (hgeom _ (hwp n) (width_le hd.le n))
    (mul_nonneg (mul_nonneg (div_nonneg (errorGapConstant_pos hCs).le hκ.le) ht.le)
      (Real.rpow_nonneg (hwp n).le (-(1/50 : ℝ))))
    (mul_pos ht (Real.rpow_pos_of_pos (hwp n) (1/10 : ℝ)))
  choose E hE hEv hEst using hs
  refine ⟨⋃ n, E n, MeasurableSet.iUnion hE,
    (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_), ?_⟩
  · intro n
    simpa only [directionShellBound,coarseMeasure_apply b (width d n) MeasurableSet.univ] using hEv n
  · intro x hx r hr k hM
    apply direction_sequence_point a b he hκ hCs hd hdq hr hAt k x hM
    intro j ha hi
    have hxE : x ∉ E j := fun hh => hx (mem_iUnion.mpr ⟨j,hh⟩)
    obtain ⟨z,hz,hcap⟩ := hEst j x hxE r hr
      (by rw [coarseMeasure_apply b (width d j) (measurableSet_thinShell x r (width d j))]; exact ENNReal.ofReal_le_ofReal ha)
      (by rw [densityMeasure_apply a.integrable measurableSet_ball]; exact ENNReal.ofReal_le_ofReal hi)
    refine ⟨z,hz,?_⟩
    have hD : MeasurableSet (thinShell x r (width d j) \ Metric.ball z ((width d j)^(1/5 : ℝ))) :=
      (measurableSet_thinShell x r (width d j)).diff measurableSet_ball
    rw [Measure.add_apply, densityMeasure_apply a.integrable hD,
      coarseMeasure_apply b (width d j) hD, ← ENNReal.ofReal_add
        (integral_nonneg (fun _ => norm_nonneg _)) (coarseMass_nonneg b (width d j) _)] at hcap
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (mul_nonneg ht.le (Real.rpow_nonneg (hwp j).le _)))).mp hcap
end LocalCancellation
namespace DiskMoments
open DiskKernels
public def NeighborhoodRadius (g : ℂ → ℝ) (x : ℂ) (r : ℝ) : Prop :=
  r ∈ Icc (1 : ℝ) 2 ∧ ∀ t : ℝ, 0 < t → |t-r| ≤ 1/4 →
    signedAverage g x t ≤ signedAverage g x r
lemma neighborhood_kernel {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {x : ℂ} {r δ : ℝ}
    (hr : NeighborhoodRadius g x r) (hδ : 0 < δ) (hδq : δ ≤ 1/4) :
    ∃ k : RadiusDensity (r-δ) (r+δ) ⟨216/δ, by positivity⟩,
      (∫ y, kernel k x y • (star (y-x)*gradient g y)) = 0 := by
  apply balanced_kernel hg x hr.1 hδ hδq
  · apply hr.2 _ (by linarith [hr.1.1])
    rw [abs_le]
    constructor <;> linarith
  · apply hr.2 _ (by linarith [hr.1.1])
    rw [abs_le]
    constructor <;> linarith
end DiskMoments
namespace LocalCancellation
open DiskKernels DiskMoments DiskGeometry DiskScales
variable {ι : Type*} [Fintype ι]
lemma mixed_moment_pairing_decomposition {Cs r δ : ℝ} (b : ι → ErrorPiece Cs)
    {a : ℂ → ℂ} (ha : Integrable a) {M : ℝ≥0} (k : RadiusDensity (r-δ) (r+δ) M)
    (x : ℂ) {h : ℂ → ℂ} (hr : r+δ ≤ 3)
    (hh : ∀ᵐ y, y ∈ Metric.ball x 3 → a y+∑ j, (b j).density y = h y) :
    (∫ y, star (y-x)*(kernel k x y : ℂ)*a y)+
      (∑ j, ∫ y, star (y-x)*(kernel k x y : ℂ)*(b j).density y) =
      ∫ y, kernel k x y • (star (y-x)*h y) := by
  rw [← integral_finsetSum _ (fun j _ => moment_pairing_integrable (b j) k x hr),
    ← integral_add (general_moment_integrable ha k x hr)
      (integrable_finsetSum _ (fun j _ => moment_pairing_integrable (b j) k x hr))]
  apply integral_congr_ae
  filter_upwards [hh] with y hy
  simp only [← Finset.mul_sum, ← mul_add]
  by_cases hmem : y ∈ Metric.ball x 3
  · rw [hy hmem, Complex.real_smul]
    ring
  · have hk : kernel k x y = 0 := kernel_zero k x (fun hb => hmem (lt_of_lt_of_le hb hr))
    rw [hk, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul]
lemma mixed_ball_pairing_decomposition {Cs r : ℝ} (b : ι → ErrorPiece Cs)
    {a : ℂ → ℂ} (ha : Integrable a) (x : ℂ) {h : ℂ → ℂ} (hr : r ≤ 3)
    (hh : ∀ᵐ y, y ∈ Metric.ball x 3 → a y+∑ j, (b j).density y = h y) :
    (∫ y in Metric.ball x r, a y)+(∑ j, ∫ y in Metric.ball x r, (b j).density y) =
      ∫ y in Metric.ball x r, h y := by
  rw [← integral_finsetSum _ (fun j _ => (b j).integrable.integrableOn),
    ← integral_add ha.integrableOn (integrable_finsetSum _ (fun j _ => (b j).integrable.integrableOn))]
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [hh] with y hy hyb
  exact hy (lt_of_lt_of_le hyb hr)
theorem direction_raw {e : ℂ} {κ Cs d t : ℝ} (a : ConeDensity e κ)
    (b : ι → ErrorPiece Cs) (he : ‖e‖ = 1) (hκ : 0 < κ)
    (hCs : 0 ≤ Cs) (hd : 0 < d) (hdq : d ≤ 1/4)
    (hgeom : ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ (δ^(1/5 : ℝ))^2/1600)
    (ht : 0 < t) (hAt : errorPrice b (1/100) ≤ t)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤ ∑' n : ℕ, directionShellBound b κ t (width d n) ∧
      ∀ x ∉ E,
        (∀ᵐ y, y ∈ Metric.ball x 3 → a.density y+∑ j, (b j).density y = gradient g y) →
        ∀ r, NeighborhoodRadius g x r →
        max 0 (-inner ℝ e (∫ y in Metric.ball x r, gradient g y)) ≤
          (1+216*Cs)/d^(1/100 : ℝ)*errorPrice b (1/100)+
          directionGapConstant Cs κ*t*d^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) := by
  obtain ⟨E,hE,hEv,hEst⟩ := direction_sequence a b he hκ hCs hd hdq hgeom ht hAt
  refine ⟨E,hE,hEv,?_⟩
  intro x hx hh r hr
  choose k hk using fun n => neighborhood_kernel hg hr (width_pos hd n) ((width_le hd.le n).trans hdq)
  rw [← mixed_ball_pairing_decomposition b a.integrable x (by linarith [hr.1.2]) hh]
  apply hEst x hx r hr.1 k
  intro n
  rw [mixed_moment_pairing_decomposition b a.integrable (k n) x
    (by linarith [hr.1.2,(width_le hd.le n).trans hdq]) hh]
  exact hk n
end LocalCancellation
namespace DiskScales
lemma third_power_identity {δ : ℝ} (hδ : 0 < δ) :
    ((δ^(1/10 : ℝ))⁻¹ * (δ / (δ^(1/5 : ℝ))^2 * δ^(-(1/50 : ℝ)))) *
      (δ^(-(1/50 : ℝ))/δ^(1/10 : ℝ)) = δ^(9/25 : ℝ) := by
  rw [second_power_identity hδ, ← Real.rpow_sub hδ, ← Real.rpow_add hδ]
  norm_num
lemma direction_shell_tail_scaled {A t δ M H : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM0 : 0 ≤ M) (hH : 0 ≤ H)
    (hM : M ≤ A*δ^(-(1/50 : ℝ))) :
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ ^ 2 *
      (ENNReal.ofReal (156*δ/δ^(1/5 : ℝ))*ENNReal.ofReal M*ENNReal.ofReal M) +
    (ENNReal.ofReal (t*δ^(1/10 : ℝ)))⁻¹ *
      ((ENNReal.ofReal (6*Real.pi)*ENNReal.ofReal
        (2*(200*δ/(δ^(1/5 : ℝ))^2)*(1+(H*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ)))))*ENNReal.ofReal M) ≤
    ENNReal.ofReal ((1+H)*(156*(A/t)^2*δ^(14/25 : ℝ)+2424*Real.pi*(A/t)*δ^(9/25 : ℝ))) := by
  have hU : 0 < t*δ^(1/10 : ℝ) := mul_pos ht (Real.rpow_pos_of_pos hδ _)
  rw [← ENNReal.ofReal_inv_of_pos hU, ← ENNReal.ofReal_pow (inv_nonneg.mpr hU.le)]
  have hp : 0 ≤ 156*δ/δ^(1/5 : ℝ) := by positivity
  have hp' : 0 ≤ 2*(200*δ/(δ^(1/5 : ℝ))^2)*(1+(H*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ))) := by positivity
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (mul_nonneg hp hM0),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6*Real.pi by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hp'),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hU.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hfirst : (t*δ^(1/10 : ℝ))⁻¹^2 * (156*δ/δ^(1/5 : ℝ)*M*M) ≤
      156*(A/t)^2*δ^(14/25 : ℝ) := by
    calc
      _ ≤ (t*δ^(1/10 : ℝ))⁻¹^2 *
          (156*δ/δ^(1/5 : ℝ)*(A*δ^(-(1/50 : ℝ)))*(A*δ^(-(1/50 : ℝ)))) := by gcongr
      _ = _ := by rw [← first_power_identity hδ]; simp only [mul_inv_rev]; ring
  have hratio : (H*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ)) = H*(δ^(-(1/50 : ℝ))/δ^(1/10 : ℝ)) := by
    field_simp
  have hsecond : (t*δ^(1/10 : ℝ))⁻¹ *
      (6*Real.pi*(2*(200*δ/(δ^(1/5 : ℝ))^2)*(1+(H*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ))))*M) ≤
      (1+H)*(2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by
    calc
      _ ≤ (t*δ^(1/10 : ℝ))⁻¹ *
          (6*Real.pi*(2*(200*δ/(δ^(1/5 : ℝ))^2)*(1+(H*t*δ^(-(1/50 : ℝ)))/(t*δ^(1/10 : ℝ))))*(A*δ^(-(1/50 : ℝ)))) := by gcongr
      _ = 2400*Real.pi*(A/t)*δ^(12/25 : ℝ)+H*(2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by
        rw [hratio, ← third_power_identity hδ, ← second_power_identity hδ]
        simp only [mul_inv_rev]
        ring
      _ ≤ 2400*Real.pi*(A/t)*δ^(9/25 : ℝ)+H*(2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num : (9/25 : ℝ) ≤ 12/25))
          (by positivity : 0 ≤ 2400*Real.pi*(A/t))) le_rfl
      _ = _ := by ring
  have hfirst' : 156*(A/t)^2*δ^(14/25 : ℝ) ≤ (1+H)*(156*(A/t)^2*δ^(14/25 : ℝ)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hextra : (1+H)*(2400*Real.pi*(A/t)*δ^(9/25 : ℝ)) ≤
      (1+H)*(2424*Real.pi*(A/t)*δ^(9/25 : ℝ)) := by gcongr; norm_num
  calc
    _ ≤ (1+H)*(156*(A/t)^2*δ^(14/25 : ℝ))+(1+H)*(2424*Real.pi*(A/t)*δ^(9/25 : ℝ)) :=
      add_le_add (hfirst.trans hfirst') (hsecond.trans hextra)
    _ = _ := by ring
lemma direction_start_identity {Cs κ A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    (1+216*Cs)/(A/t)^(1/100 : ℝ)*A+
      directionGapConstant Cs κ*t*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) =
    t*((1+216*Cs)*(A/t)^(99/100 : ℝ)+
      directionGapConstant Cs κ*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) := by
  have hq : 0 < A/t := div_pos hA ht
  have he : (A/t)/(A/t)^(1/100 : ℝ) = (A/t)^(99/100 : ℝ) := by
    have hh := Real.rpow_sub hq (1 : ℝ) (1/100 : ℝ)
    norm_num at hh
    exact hh.symm
  have hAt : t*(A/t) = A := by field_simp
  calc
    _ = t*((1+216*Cs)*((A/t)/(A/t)^(1/100 : ℝ))+
      directionGapConstant Cs κ*(A/t)^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) := by
        rw [mul_add]
        congr 1
        · calc
            _ = (1+216*Cs)/(A/t)^(1/100 : ℝ)*(t*(A/t)) := by rw [hAt]
            _ = _ := by ring
        · ring
    _ = _ := by rw [he]
lemma exists_direction_parameters (Cs κ : ℝ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1/4 ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ d₀ → δ ≤ (δ^(1/5 : ℝ))^2/1600) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ d₀ →
        (1+216*Cs)*δ^(99/100 : ℝ)+
          directionGapConstant Cs κ*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ)) ≤ 1) := by
  obtain ⟨d,hd,hdq,hgeom⟩ := exists_admissible_width
  have ht : Tendsto (fun δ : ℝ => (1+216*Cs)*δ^(99/100 : ℝ)+
      directionGapConstant Cs κ*δ^(1/10 : ℝ)/(1-(1/2 : ℝ)^(1/10 : ℝ))) (𝓝 0) (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 99/100)).tendsto 0
    have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/10)).tendsto 0
    simpa using (h1.const_mul (1+216*Cs)).add ((h2.const_mul (directionGapConstant Cs κ)).div_const _)
  obtain ⟨l,u,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let d₀ := min d (u/2)
  have hd0 : 0 < d₀ := lt_min hd (by linarith [hu.2])
  refine ⟨d₀,hd0,(min_le_left _ _).trans hdq,fun δ hδ hδd => hgeom δ hδ (hδd.trans (min_le_left _ _)), ?_⟩
  intro δ hδ hδd
  apply le_of_lt
  apply hs
  exact ⟨lt_trans hu.1 hδ, lt_of_le_of_lt hδd ((min_le_right _ _).trans_lt (by linarith [hu.2]))⟩
end DiskScales
namespace DiskScales
public def directionTailConstant (Cs κ : ℝ) : ℝ := (1+errorGapConstant Cs/κ)*sizeTailConstant
lemma directionTailConstant_pos {Cs κ : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ) :
    0 < directionTailConstant Cs κ := by
  unfold directionTailConstant
  have hh := errorGapConstant_pos hCs
  exact mul_pos (by positivity) sizeTailConstant_pos
end DiskScales
namespace LocalCancellation
open DiskKernels DiskMoments DiskGeometry DiskScales
theorem direction_tail {Cs κ : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type*} [Fintype ι] {e : ℂ} (a : ConeDensity e κ)
      (b : ι → ErrorPiece Cs), ‖e‖ = 1 →
      0 < errorPrice b (1/100) → ∀ t : ℝ, L*errorPrice b (1/100) ≤ t →
      ∀ g : ℂ → ℝ, ContDiff ℝ 1 g →
      ∃ E : Set ℂ, MeasurableSet E ∧
        volume E ≤ ENNReal.ofReal (directionTailConstant Cs κ*(errorPrice b (1/100)/t)^(34/25 : ℝ)) ∧
        ∀ x ∉ E,
          (∀ᵐ y, y ∈ Metric.ball x 3 → a.density y+∑ j, (b j).density y = gradient g y) →
          ∀ r, NeighborhoodRadius g x r →
            max 0 (-inner ℝ e (∫ y in Metric.ball x r, gradient g y)) ≤ t := by
  obtain ⟨d₀,hd0,hdq,hgeom,hsmall⟩ := exists_direction_parameters Cs κ
  have hL : 1 ≤ (1 : ℝ)/d₀ := (le_div_iff₀ hd0).mpr (by linarith)
  refine ⟨1/d₀,hL,?_⟩
  intro ι _ e a b he hA t ht g hg
  let A := errorPrice b (1/100)
  let H := errorGapConstant Cs/κ
  have hH : 0 ≤ H := div_nonneg (errorGapConstant_pos hCs).le hκ.le
  have hH1 : 0 ≤ 1+H := by linarith
  have hAt : A ≤ t := (le_mul_of_one_le_left hA.le hL).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le hA hAt
  have hqd : A/t ≤ d₀ := by
    apply (div_le_iff₀ ht0).mpr
    have hh : A/d₀ ≤ t := by simpa only [A,one_div, div_eq_mul_inv, mul_comm, mul_one] using ht
    have hh' := (div_le_iff₀ hd0).mp hh
    linarith
  have hq0 : 0 < A/t := div_pos hA ht0
  have hq1 : A/t ≤ 1 := by linarith
  have hqq : A/t ≤ 1/4 := hqd.trans hdq
  obtain ⟨E,hE,hEv,hEst⟩ := direction_raw a b he hκ hCs hq0 hqq
    (fun δ hδ hδq => hgeom δ hδ (hδq.trans hqd)) ht0 hAt hg
  refine ⟨E,hE,?_,?_⟩
  · apply hEv.trans
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (1+H)*ENNReal.ofReal
          (156*(A/t)^2*(width (A/t) n)^(14/25 : ℝ)+
            2424*Real.pi*(A/t)*(width (A/t) n)^(9/25 : ℝ)) := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [← ENNReal.ofReal_mul hH1]
        apply direction_shell_tail_scaled hA.le ht0 (width_pos hq0 n)
          ((width_le hq0.le n).trans hq1) (coarseMass_nonneg b _ _) hH
        have hw0 := width_pos hq0 n
        have hh := coarseMass_bound b (by norm_num : (0 : ℝ) ≤ 1/100) hw0
        norm_num at hh
        rw [Real.rpow_neg hw0.le]
        exact hh
      _ = ENNReal.ofReal (1+H)*ENNReal.ofReal
          ((156/(1-(1/2 : ℝ)^(14/25 : ℝ)))*(A/t)^(64/25 : ℝ)+
            (2424*Real.pi/(1-(1/2 : ℝ)^(9/25 : ℝ)))*(A/t)^(34/25 : ℝ)) := by
        rw [ENNReal.tsum_mul_left,geometric_tail_sum hA.le ht0 hq0.le, starting_width_tail hA ht0]
      _ ≤ ENNReal.ofReal (1+H)*ENNReal.ofReal (sizeTailConstant*(A/t)^(34/25 : ℝ)) := by
        gcongr
        exact collapse_size_tail hq0 hq1
      _ = _ := by rw [← ENNReal.ofReal_mul hH1]; congr 1; dsimp only [directionTailConstant,H,A]; ring
  · intro x hx hh r hr
    apply (hEst x hx hh r hr).trans
    rw [direction_start_identity hA ht0]
    exact (mul_le_mul_of_nonneg_left (hsmall _ hq0 hqd) ht0.le).trans_eq (mul_one t)
lemma cone_ball_nonneg {e : ℂ} {κ : ℝ} (a : ConeDensity e κ) (hκ : 0 ≤ κ) (x : ℂ) (r : ℝ) :
    0 ≤ inner ℝ e (∫ y in Metric.ball x r, a.density y) := by
  rw [← integral_inner a.integrable.integrableOn e]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae a.cone] with y hy
  exact (mul_nonneg hκ (norm_nonneg _)).trans hy
theorem direction_majorant {Cs κ : ℝ} (hCs : 0 ≤ Cs) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {e : ℂ} (a : ConeDensity e κ)
      (b : ι → ErrorPiece Cs), ‖e‖ = 1 →
      ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → ∀ Q : Set ℂ, volume Q ≤ ENNReal.ofReal 1 →
      ∃ F : ℂ → ℝ≥0∞, Measurable F ∧
        (∫⁻ x in Q, F x) ≤ ENNReal.ofReal (C*errorPrice b (1/100)) ∧
        ∀ x, (∀ᵐ y, y ∈ Metric.ball x 3 → a.density y+∑ j, (b j).density y = gradient g y) →
          ∀ r, NeighborhoodRadius g x r →
            ENNReal.ofReal (max 0 (-inner ℝ e (∫ y in Metric.ball x r, gradient g y))) ≤ F x := by
  obtain ⟨L,hL,hdir⟩ := direction_tail hCs hκ
  let c : ℝ := (1/2 : ℝ)^(34/25 : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc1 : 2*c < 1 := by
    have hh := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 34/25)
    norm_num at hh
    linarith
  let C := L*(1+2*directionTailConstant Cs κ/(1-2*c))
  have hD := directionTailConstant_pos hCs hκ
  have hC : 0 < C := mul_pos (by linarith) (by
    have := sub_pos.mpr hc1
    positivity)
  refine ⟨C,hC,?_⟩
  intro ι _ e a b he g hg Q hQ
  let A := errorPrice b (1/100)
  by_cases hAz : A = 0
  · refine ⟨0,measurable_const,?_,?_⟩
    · simp only [Pi.zero_apply, lintegral_zero, A, hAz, mul_zero, ENNReal.ofReal_zero, le_refl]
    · intro x hh r hr
      have hz := errorPrice_zero b hAz
      have hs : (∑ j, ∫ y in Metric.ball x r, (b j).density y) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact integral_eq_zero_of_ae (ae_restrict_of_ae (hz j))
      have hb := mixed_ball_pairing_decomposition b a.integrable x (by linarith [hr.1.2] : r ≤ 3) hh
      rw [← hb,hs,add_zero,max_eq_left (neg_nonpos.mpr (cone_ball_nonneg a hκ.le x r)),ENNReal.ofReal_zero]
      exact le_refl _
  · have hA : 0 < A := lt_of_le_of_ne (errorPrice_nonneg b _) (Ne.symm hAz)
    have ht : 0 < L*A := mul_pos (by linarith) hA
    have hts (n : ℕ) : L*A ≤ L*A*2^n := le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))
    choose E hE hEv hbound using fun n : ℕ => hdir a b he hA (L*A*2^n) (hts n) g hg
    refine ⟨DyadicMajorant.price (L*A) E, DyadicMajorant.measurable_price _ hE,?_,?_⟩
    · have htail (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (directionTailConstant Cs κ*c^n) := by
        apply (hEv n).trans
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hD.le
        calc
          _ ≤ ((1/2 : ℝ)^n)^(34/25 : ℝ) := Real.rpow_le_rpow (by positivity) (dyadic_ratio hA hL n) (by norm_num)
          _ = c^n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hi := DyadicMajorant.lintegral_price_geometric volume (by norm_num : (0 : ℝ) ≤ 1) hQ ht.le
        hD.le hc hc1 hE htail
      convert hi using 1
      congr 1
      dsimp [C,A]
      ring
    · intro x hh r hr
      apply DyadicMajorant.majorizes ht
      intro n hn
      exact hbound n x hn hh r hr
end LocalCancellation
open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
end
end
end


-- === MOD: OAI.Analysis.DiskMaximal.MaximalEstimates ===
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
open MeasureTheory Set Filter
open scoped Topology NNReal Real
open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace DiskMaximalTools
lemma volume_dilate_five (x : ℂ) (r : ℝ) :
    volume (ball x (5*r)) = 25 * volume (ball x r) := by
  rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  norm_num [mul_pow]
  ring
theorem weak_bound_bounded_family {ι : Type*} (t : Set ι) (x : ι → ℂ) (r : ι → ℝ)
    (ν : Measure ℂ) {R a : ℝ} (ha : 0 < a)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (hav : ∀ i ∈ t, ENNReal.ofReal a * volume (ball (x i) (r i)) ≤ ν (ball (x i) (r i))) :
    volume (⋃ i ∈ t, ball (x i) (r i)) ≤ (25 / ENNReal.ofReal a) * ν univ := by
  obtain ⟨u,hut,hdisj,hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    t x r R hR 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i hi => ⟨x i,mem_ball_self (hr i (hut hi))⟩)
  have : Countable u := huc.to_subtype
  have hsub : (⋃ i ∈ t, ball (x i) (r i)) ⊆ ⋃ i : u, ball (x i) (5*r i) := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨j,hj,hij⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hij hy⟩
  have hmass : (∑' i : u, ν (ball (x i) (r i))) ≤ ν univ := by
    rw [← measure_iUnion (fun (i j : u) hij => hdisj i.property j.property (fun h => hij (Subtype.ext h)))
      (fun _ => measurableSet_ball)]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ volume (⋃ i : u, ball (x i) (5*r i)) := measure_mono hsub
    _ ≤ ∑' i : u, volume (ball (x i) (5*r i)) := measure_iUnion_le _
    _ = ∑' i : u, 25 * volume (ball (x i) (r i)) := by simp_rw [volume_dilate_five]
    _ ≤ ∑' i : u, (25 / ENNReal.ofReal a) * ν (ball (x i) (r i)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hb := hav i (hut i.property)
      calc
        _ = (25 / ENNReal.ofReal a) * (ENNReal.ofReal a * volume (ball (x i) (r i))) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr ha)) ENNReal.ofReal_ne_top]
        _ ≤ _ := by gcongr
    _ = (25 / ENNReal.ofReal a) * ∑' i : u, ν (ball (x i) (r i)) := by rw [ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr
lemma volume_disk_real (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_ball,ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hr]
  rw [← (ENNReal.ofReal_coe_nnreal : ENNReal.ofReal (NNReal.pi : ℝ) = (NNReal.pi : ℝ≥0∞))]
  exact mul_comm _ _
theorem weak_bound {ν : Measure ℂ} [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a) :
    volume {x : ℂ | ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal a * volume (ball x r) ≤ ν (ball x r)} ≤
      (25 / ENNReal.ofReal a) * ν univ := by
  let t : Set (ℂ × ℝ) := {p | 0 < p.2 ∧
    ENNReal.ofReal a * volume (ball p.1 p.2) ≤ ν (ball p.1 p.2)}
  let B : ℝ := (ν univ).toReal/(a*Real.pi)
  have hB : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg (mul_pos ha Real.pi_pos).le
  have hR : ∀ p ∈ t, p.2 ≤ B+1 := by
    intro p hp
    have hh := hp.2.trans (measure_mono (subset_univ _))
    rw [volume_disk_real _ hp.1.le,← ENNReal.ofReal_mul ha.le] at hh
    have hh' : a*(Real.pi*p.2^2) ≤ (ν univ).toReal := by
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hh
    have hs : p.2^2 ≤ B := (le_div_iff₀ (mul_pos ha Real.pi_pos)).mpr (by nlinarith)
    nlinarith [sq_nonneg (p.2-1)]
  have hweak := weak_bound_bounded_family t Prod.fst Prod.snd ν ha
    (fun _ hp => hp.1) hR (fun _ hp => hp.2)
  apply le_trans (measure_mono ?_) hweak
  intro x hx
  obtain ⟨r,hr,havg⟩ := hx
  exact mem_iUnion₂.mpr ⟨(x,r),⟨hr,havg⟩,mem_ball_self hr⟩
public def rationalMaximal (ν : Measure ℂ) (x : ℂ) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : 0 < q), ν (ball x q) / volume (ball x q)
lemma measurable_ball_mass (ν : Measure ℂ) [SFinite ν] (r : ℝ) :
    Measurable (fun x : ℂ => ν (ball x r)) := by
  have hm : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < r} :=
    isOpen_lt (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet
  exact measurable_measure_prodMk_left hm
lemma measurable_rationalMaximal (ν : Measure ℂ) [SFinite ν] :
    Measurable (rationalMaximal ν) := by
  unfold rationalMaximal
  apply Measurable.iSup
  intro q
  apply Measurable.iSup
  intro _
  have hd : Measurable (fun x : ℂ => volume (ball x (q:ℝ))) := by
    simp only [Complex.volume_ball]
    exact measurable_const
  exact (measurable_ball_mass ν (q:ℝ)).div hd
lemma weak_rationalMaximal {ν : Measure ℂ} [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < rationalMaximal ν x} ≤
      (25 / ENNReal.ofReal a) * ν univ := by
  apply le_trans (measure_mono ?_) (weak_bound ha)
  intro x hx
  change ENNReal.ofReal a < ⨆ (q : ℚ) (_ : 0 < q), ν (ball x q) / volume (ball x q) at hx
  obtain ⟨q,hh⟩ := lt_iSup_iff.mp hx
  obtain ⟨hq,hh⟩ := lt_iSup_iff.mp hh
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨q,hq',?_⟩
  have hv0 : volume (ball x (q:ℝ)) ≠ 0 := by
    rw [volume_disk_real _ hq'.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hq')))
  exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hv0) (Or.inl measure_ball_lt_top.ne)).mp hh).le
lemma disk_average_le_rationalMaximal (ν : Measure ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ν (ball x r) / volume (ball x r) ≤ 4*rationalMaximal ν x := by
  obtain ⟨q,hqr,hrq⟩ := exists_rat_btwn (show r < 2*r by linarith)
  have hq : (0 : ℝ) < q := hr.trans hqr
  have hqRat : (0:ℚ) < q := by exact_mod_cast hq
  have hd : volume (ball x (q:ℝ)) ≤ 4*volume (ball x r) := by
    rw [volume_disk_real _ hq.le,volume_disk_real _ hr.le,
      ← show ENNReal.ofReal (4:ℝ) = 4 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    have hs : (q:ℝ)^2 ≤ 4*r^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_nonneg]
  have hv0 : volume (ball x r) ≠ 0 := by
    rw [volume_disk_real _ hr.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr)))
  have hvq0 : volume (ball x (q:ℝ)) ≠ 0 := by
    rw [volume_disk_real _ hq.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hq)))
  have hav : ν (ball x (q:ℝ)) / volume (ball x (q:ℝ)) ≤ rationalMaximal ν x :=
    le_iSup_of_le q (le_iSup_of_le hqRat le_rfl)
  have hnum : ν (ball x r) ≤ rationalMaximal ν x * (4*volume (ball x r)) := by
    calc
      _ ≤ ν (ball x (q:ℝ)) := measure_mono (ball_subset_ball hqr.le)
      _ ≤ rationalMaximal ν x * volume (ball x (q:ℝ)) :=
        (ENNReal.div_le_iff hvq0 measure_ball_lt_top.ne).mp hav
      _ ≤ _ := by gcongr
  apply (ENNReal.div_le_iff hv0 measure_ball_lt_top.ne).mpr
  convert hnum using 1
  ring
lemma weak_split {ν η : Measure ℂ} [IsFiniteMeasure η] {a : ℝ} (ha : 0 < a)
    (hsplit : ∀ x r, 0 < r → ν (ball x r) ≤ η (ball x r)+
      ENNReal.ofReal (a/2)*volume (ball x r)) :
    volume {x | ENNReal.ofReal a < rationalMaximal ν x} ≤
      (25 / ENNReal.ofReal (a/2)) * η univ := by
  apply le_trans (measure_mono ?_) (weak_bound (by linarith : 0 < a/2))
  intro x hx
  change ENNReal.ofReal a < ⨆ (q : ℚ) (_ : 0 < q), ν (ball x q) / volume (ball x q) at hx
  obtain ⟨q,hh⟩ := lt_iSup_iff.mp hx
  obtain ⟨hq,hh⟩ := lt_iSup_iff.mp hh
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hv0 : volume (ball x (q:ℝ)) ≠ 0 := by
    rw [volume_disk_real _ hq'.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hq')))
  have hh' := (ENNReal.lt_div_iff_mul_lt (Or.inl hv0) (Or.inl measure_ball_lt_top.ne)).mp hh
  refine ⟨q,hq',?_⟩
  by_contra h
  have hη : η (ball x (q:ℝ)) ≤ ENNReal.ofReal (a/2)*volume (ball x (q:ℝ)) := (lt_of_not_ge h).le
  have hfull := (hsplit x q hq').trans (add_le_add hη le_rfl)
  have hsum : ENNReal.ofReal (a/2)+ENNReal.ofReal (a/2) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (by linarith : 0 ≤ a/2) (by linarith : 0 ≤ a/2)]
    congr 1
    ring
  rw [← add_mul,hsum] at hfull
  exact (not_lt_of_ge hfull) hh'
lemma weak_truncated {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    [IsFiniteMeasure (volume.withDensity f)] {a : ℝ} (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < rationalMaximal (volume.withDensity f) x} ≤
      (25 / ENNReal.ofReal (a/2)) *
        ∫⁻ x, {x | ENNReal.ofReal (a/2) < f x}.indicator f x := by
  let H := {x | ENNReal.ofReal (a/2) < f x}
  let η := volume.withDensity (H.indicator f)
  have hle : η ≤ volume.withDensity f := withDensity_mono (ae_of_all _ (indicator_le_self _ _))
  have : IsFiniteMeasure η := isFiniteMeasure_of_le _ hle
  have hweak := weak_split (ν := volume.withDensity f) (η := η) ha ?_
  · simpa only [η,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] using hweak
  · intro x r _
    rw [withDensity_apply _ measurableSet_ball,show η = volume.withDensity (H.indicator f) from rfl,
      withDensity_apply _ measurableSet_ball]
    calc
      _ ≤ ∫⁻ y in ball x r, H.indicator f y+ENNReal.ofReal (a/2) := by
        apply lintegral_mono
        intro y
        dsimp only
        by_cases hy : y ∈ H
        · rw [indicator_of_mem hy]
          exact le_add_right le_rfl
        · rw [indicator_of_notMem hy,zero_add]
          exact le_of_not_gt hy
      _ = _ := by
        rw [lintegral_add_left (hf.indicator (measurableSet_lt measurable_const hf))]
        simp only [lintegral_const,Measure.restrict_apply_univ]
        rfl
end DiskMaximalTools
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace DiskMaximalTools
lemma lintegral_rpow_Ioo {b s : ℝ} (hb : 0 ≤ b) (hs : -1 < s) :
    (∫⁻ t in Ioo 0 b, ENNReal.ofReal (t^s)) = ENNReal.ofReal (b^(s+1)/(s+1)) := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · simp [Real.zero_rpow (by linarith : s+1 ≠ 0)]
  · have hi : IntegrableOn (fun t : ℝ => t^s) (Ioo 0 b) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr hs
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb.le,
        integral_rpow (Or.inl hs)]
      simp [Real.zero_rpow (by linarith : s+1 ≠ 0)]
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
lemma truncation_layer_single {b p : ℝ} (hb : 0 ≤ b) (hp : 1 < p) :
    (∫⁻ t in Ioi 0, (if t < 2*b then ENNReal.ofReal b else 0)*ENNReal.ofReal (t^(p-2))) =
      ENNReal.ofReal (2^(p-1)/(p-1))*ENNReal.ofReal (b^p) := by
  have heq : (fun t : ℝ => (if t < 2*b then ENNReal.ofReal b else 0)*ENNReal.ofReal (t^(p-2))) =
      (Iio (2*b)).indicator (fun t => ENNReal.ofReal b * ENNReal.ofReal (t^(p-2))) := by
    funext t
    by_cases ht : t < 2*b <;> simp [ht]
  rw [heq,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have hi : Iio (2*b) ∩ Ioi (0:ℝ) = Ioo 0 (2*b) := by ext t; simp [and_comm]
  rw [hi,lintegral_const_mul'' _ (by fun_prop)]
  rw [lintegral_rpow_Ioo (by positivity : 0 ≤ 2*b) (by linarith : -1 < p-2)]
  have hpp : p-2+1 = p-1 := by ring
  rw [hpp]
  have h2 : 0 ≤ (2:ℝ)^(p-1)/(p-1) := div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul h2]
  congr 1
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb]
  have hp0 : 0 < p-1 := by linarith
  have hpow : b*b^(p-1) = b^p := by
    rcases eq_or_lt_of_le hb with rfl | hb
    · simp [Real.zero_rpow hp0.ne',Real.zero_rpow (by linarith : p ≠ 0)]
    · calc
        b*b^(p-1) = b^(1:ℝ)*b^(p-1) := by rw [Real.rpow_one]
        _ = b^(1+(p-1)) := (Real.rpow_add hb _ _).symm
        _ = b^p := by congr 1; ring
  calc
    b * (2^(p-1)*b^(p-1)/(p-1)) = (2^(p-1)/(p-1))*(b*b^(p-1)) := by ring
    _ = _ := by rw [hpow]
theorem truncation_layer_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi 0,
      (∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0 ∂μ)*ENNReal.ofReal (t^(p-2))) =
      ENNReal.ofReal (2^(p-1)/(p-1))*(∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ) := by
  have hm : Measurable (fun z : ℝ × α =>
      (if z.1 < 2*f z.2 then ENNReal.ofReal (f z.2) else 0)*ENNReal.ofReal (z.1^(p-2))) := by
    apply Measurable.mul
    · exact ((hf.comp measurable_snd).ennreal_ofReal).ite
        (measurableSet_lt measurable_fst ((hf.comp measurable_snd).const_mul 2)) measurable_const
    · exact (measurable_fst.pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ t in Ioi 0, ∫⁻ x,
        (if t < 2*f x then ENNReal.ofReal (f x) else 0)*ENNReal.ofReal (t^(p-2)) ∂μ := by
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x, (∫⁻ t in Ioi 0,
        (if t < 2*f x then ENNReal.ofReal (f x) else 0)*ENNReal.ofReal (t^(p-2))) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (2^(p-1)/(p-1))*ENNReal.ofReal ((f x)^p) ∂μ := by
      apply lintegral_congr
      intro x
      exact truncation_layer_single (hf0 x) hp
    _ = _ := lintegral_const_mul'' _ ((hf.pow_const _).ennreal_ofReal.aemeasurable)
end DiskMaximalTools
namespace DiskMaximalTools
lemma maximal_layer_coefficient {t p : ℝ} (ht : 0 < t) :
    (25 / ENNReal.ofReal (t/2))*ENNReal.ofReal (t^(p-1)) =
      ENNReal.ofReal 50*ENNReal.ofReal (t^(p-2)) := by
  rw [← show ENNReal.ofReal (25:ℝ) = 25 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by linarith : 0 < t/2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (25:ℝ)/(t/2)),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 50)]
  congr 1
  have hpow : t^(p-1) = t*t^(p-2) := by
    calc
      _ = t^(1+(p-2)) := by congr 1; ring
      _ = t^(1:ℝ)*t^(p-2) := Real.rpow_add ht _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow]
  field_simp
  ring
theorem strong_rationalMaximal {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) [IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (f x)))]
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, ENNReal.ofReal ((rationalMaximal (volume.withDensity (fun x => ENNReal.ofReal (f x))) x).toReal^p)) ≤
      ENNReal.ofReal (50*p*2^(p-1)/(p-1)) * (∫⁻ x, ENNReal.ofReal ((f x)^p)) := by
  let M := rationalMaximal (volume.withDensity (fun x => ENNReal.ofReal (f x)))
  have hM : Measurable M := measurable_rationalMaximal _
  have htail (t : ℝ) (ht : 0 < t) : volume {x | t < (M x).toReal} ≤
      (25/ENNReal.ofReal (t/2)) * ∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0 := by
    have hsub : {x | t < (M x).toReal} ⊆ {x | ENNReal.ofReal t < M x} := by
      intro x hx
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hx |>.trans_le ENNReal.ofReal_toReal_le
    apply le_trans (measure_mono hsub)
    have hweak := weak_truncated hf.ennreal_ofReal ht
    apply hweak.trans_eq
    congr 1
    apply lintegral_congr
    intro x
    have heq : ENNReal.ofReal (t/2) < ENNReal.ofReal (f x) ↔ t < 2*f x := by
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ t/2)]
      constructor <;> intro h <;> linarith
    simp only [Set.indicator,Set.mem_ofPred_eq,heq]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
    hM.ennreal_toReal.aemeasurable (by linarith : 0 < p)]
  have hlayer : (∫⁻ t in Ioi 0, volume {x | t < (M x).toReal}*ENNReal.ofReal (t^(p-1))) ≤
      ENNReal.ofReal 50 * (∫⁻ t in Ioi 0,
        (∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0)*ENNReal.ofReal (t^(p-2))) := by
    calc
      _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal 50 *
          ((∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0)*ENNReal.ofReal (t^(p-2))) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        calc
          _ ≤ ((25/ENNReal.ofReal (t/2)) * ∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0)*
              ENNReal.ofReal (t^(p-1)) := by gcongr; exact htail t ht
          _ = _ := by
            rw [mul_right_comm, maximal_layer_coefficient ht]
            ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    _ ≤ ENNReal.ofReal p*(ENNReal.ofReal 50 * (∫⁻ t in Ioi 0,
        (∫⁻ x, if t < 2*f x then ENNReal.ofReal (f x) else 0)*ENNReal.ofReal (t^(p-2)))) := by
      gcongr
    _ = _ := by
      rw [truncation_layer_integral hf hf0 hp]
      have hc : ENNReal.ofReal p*(ENNReal.ofReal 50 * ENNReal.ofReal (2^(p-1)/(p-1))) =
          ENNReal.ofReal (50*p*2^(p-1)/(p-1)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 50),
          ← ENNReal.ofReal_mul (by linarith : 0 ≤ p)]
        congr 1
        ring
      simpa only [mul_assoc] using congrArg
        (fun c => c*(∫⁻ x, ENNReal.ofReal ((f x)^p))) hc
end DiskMaximalTools
namespace DiskMaximalTools
lemma disk_average_le_rationalMaximal_exact (ν : Measure ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ν (ball x r) / volume (ball x r) ≤ rationalMaximal ν x := by
  let I := {q : ℚ // 0 < q ∧ (q:ℝ) < r}
  have hdir : Directed (· ⊆ ·) (fun q : I => ball x (q:ℚ)) := by
    intro i j
    refine ⟨⟨max i.val j.val,?_,?_⟩,?_,?_⟩
    · exact lt_max_of_lt_left i.property.1
    · exact_mod_cast max_lt i.property.2 j.property.2
    · exact ball_subset_ball (by exact_mod_cast le_max_left i.val j.val)
    · exact ball_subset_ball (by exact_mod_cast le_max_right i.val j.val)
  have heq : (⋃ q : I, ball x (q:ℚ)) = ball x r := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq⟩ := mem_iUnion.mp hy
      exact (ball_subset_ball q.property.2.le) hq
    · intro hy
      have hd : dist y x < r := hy
      obtain ⟨q,hq0,hqr⟩ := exists_rat_btwn (show max 0 (dist y x) < r by exact max_lt hr hd)
      have hq : 0 < (q:ℝ) := lt_of_le_of_lt (le_max_left _ _) hq0
      have hqRat : (0:ℚ) < q := by exact_mod_cast hq
      refine mem_iUnion.mpr ⟨⟨q,hqRat,hqr⟩,?_⟩
      exact lt_of_le_of_lt (le_max_right _ _) hq0
  have hv0 : volume (ball x r) ≠ 0 := by
    rw [volume_disk_real _ hr.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr)))
  apply (ENNReal.div_le_iff hv0 measure_ball_lt_top.ne).mpr
  rw [← heq,hdir.measure_iUnion]
  apply iSup_le
  intro q
  have hq0 : 0 < (q.val:ℝ) := by exact_mod_cast q.property.1
  have hqv : volume (ball x (q.val:ℝ)) ≠ 0 := by
    rw [volume_disk_real _ hq0.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hq0)))
  have hav : ν (ball x (q.val:ℝ)) / volume (ball x (q.val:ℝ)) ≤ rationalMaximal ν x :=
    le_iSup_of_le q.val (le_iSup_of_le q.property.1 le_rfl)
  calc
    _ ≤ rationalMaximal ν x * volume (ball x (q.val:ℝ)) :=
      (ENNReal.div_le_iff hqv measure_ball_lt_top.ne).mp hav
    _ ≤ _ := by
      gcongr
      exact subset_iUnion (fun q : I => ball x (q:ℚ)) q
theorem all_radii_eq_rational (ν : Measure ℂ) (x : ℂ) :
    (⨆ (r : ℝ) (_ : 0 < r), ν (ball x r)/volume (ball x r)) = rationalMaximal ν x := by
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    exact disk_average_le_rationalMaximal_exact ν x hr
  · unfold rationalMaximal
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    exact le_iSup_of_le (q:ℝ) (le_iSup_of_le hq' le_rfl)
lemma rationalMaximal_le_of_density_le {f : ℂ → ℝ≥0∞} {B : ℝ≥0∞} (hf : ∀ x, f x ≤ B) (x : ℂ) :
    rationalMaximal (volume.withDensity f) x ≤ B := by
  unfold rationalMaximal
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hv0 : volume (ball x (q:ℝ)) ≠ 0 := by
    rw [volume_disk_real _ hq'.le]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hq')))
  apply (ENNReal.div_le_iff hv0 measure_ball_lt_top.ne).mpr
  rw [withDensity_apply _ measurableSet_ball]
  calc
    _ ≤ ∫⁻ y in ball x (q:ℝ), B := lintegral_mono hf
    _ = _ := by simp
end DiskMaximalTools
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
end
end
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedMaximalL2 ===
section
open Set Function Filter MeasureTheory Metric DiskMaximalTools
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem bounded_maximal_L2 {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hf2 : MemLp f 2 volume)
    {B : ℝ} (hB : ∀ x, f x ≤ B) :
    ∃ m : ℂ → ℝ, Measurable m ∧ (∀ x, 0 ≤ m x) ∧ MemLp m 2 volume ∧
      (∫ x, m x^2) ≤ 200*(∫ x, f x^2) ∧
      (∀ x r, 0 < r → (∫ y in ball x r, f y) ≤ volume.real (ball x r)*m x) ∧
      ∀ x, ENNReal.ofReal (m x) = rationalMaximal (volume.withDensity (fun y => ENNReal.ofReal (f y))) x := by
  let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hfin : (∫⁻ x, ENNReal.ofReal (f x)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mp hfi.hasFiniteIntegral
  have : IsFiniteMeasure ν := ⟨by
    change volume.withDensity (fun x => ENNReal.ofReal (f x)) univ < ∞
    simpa only [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using hfin⟩
  have hbound (x : ℂ) : rationalMaximal ν x ≤ ENNReal.ofReal B :=
    rationalMaximal_le_of_density_le (fun y => ENNReal.ofReal_le_ofReal (hB y)) x
  have hne (x : ℂ) : rationalMaximal ν x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x)
  let m := fun x => (rationalMaximal ν x).toReal
  have hm : Measurable m := (measurable_rationalMaximal ν).ennreal_toReal
  have hm0 (x : ℂ) : 0 ≤ m x := ENNReal.toReal_nonneg
  have hme (x : ℂ) : ENNReal.ofReal (m x) = rationalMaximal ν x :=
    ENNReal.ofReal_toReal (hne x)
  have hs := strong_rationalMaximal hf hf0 (p := 2) (by norm_num)
  norm_num only [Real.rpow_two, sub_self, sub_zero, Real.rpow_one, mul_one,
    div_one, Nat.cast_ofNat] at hs
  change (∫⁻ x, ENNReal.ofReal (m x^2)) ≤ ENNReal.ofReal (200:ℝ) *
    (∫⁻ x, ENNReal.ofReal (f x^2)) at hs
  have hfi2 := hf2.integrable_sq
  have he : (∫⁻ x, ENNReal.ofReal (f x^2)) = ENNReal.ofReal (∫ x, f x^2) :=
    (ofReal_integral_eq_lintegral_ofReal hfi2 (ae_of_all _ (fun x => sq_nonneg (f x)))).symm
  rw [he, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 200)] at hs
  have hmi : Integrable (fun x => m x^2) :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg (m x)))).mpr
        (hs.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨m, hm, hm0, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hmi, ?_, ?_, hme⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hmi (ae_of_all _ (fun x => sq_nonneg (m x)))] at hs
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg (fun x => sq_nonneg (f x))))).mp hs
  · intro x r hr
    have hav := disk_average_le_rationalMaximal_exact ν x hr
    have hv : volume (ball x r) ≠ 0 := measure_ball_pos volume x hr |>.ne'
    have hh := (ENNReal.div_le_iff hv measure_ball_lt_top.ne).mp hav
    have hint : IntegrableOn f (ball x r) volume := hfi.integrableOn
    have hi : ENNReal.ofReal (∫ y in ball x r, f y) = ν (ball x r) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0),
        withDensity_apply _ measurableSet_ball]
    rw [← hme x, ← hi] at hh
    have hvol : ENNReal.ofReal (volume.real (ball x r)) = volume (ball x r) :=
      ENNReal.ofReal_toReal measure_ball_lt_top.ne
    rw [← hvol, ← ENNReal.ofReal_mul (hm0 x)] at hh
    have := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (hm0 x) measureReal_nonneg)).mp hh
    simpa only [mul_comm] using this
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.MaximalTruncations ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def maximalInputTruncation (f : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  (closedBall 0 (n : ℝ)).indicator (fun x => min (f x) (n : ℝ))
lemma measurable_maximalInputTruncation {f : ℂ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (maximalInputTruncation f n) :=
  (hf.min measurable_const).indicator isClosed_closedBall.measurableSet
lemma maximalInputTruncation_nonneg {f : ℂ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℂ) :
    0 ≤ maximalInputTruncation f n x :=
  indicator_nonneg (fun x _ => le_min (hf0 x) (Nat.cast_nonneg n)) x
lemma maximalInputTruncation_le {f : ℂ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℂ) :
    maximalInputTruncation f n x ≤ f x := by
  by_cases hx : x ∈ closedBall 0 (n : ℝ)
  · simpa only [maximalInputTruncation, indicator_of_mem hx] using min_le_left (f x) (n : ℝ)
  · simpa only [maximalInputTruncation, indicator_of_notMem hx] using hf0 x
lemma maximalInputTruncation_le_bound {f : ℂ → ℝ} (n : ℕ) (x : ℂ) :
    maximalInputTruncation f n x ≤ (n : ℝ) := by
  by_cases hx : x ∈ closedBall 0 (n : ℝ)
  · simpa only [maximalInputTruncation, indicator_of_mem hx] using min_le_right (f x) (n : ℝ)
  · simpa only [maximalInputTruncation, indicator_of_notMem hx] using Nat.cast_nonneg n
lemma maximalInputTruncation_mono {f : ℂ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (x : ℂ) :
    Monotone (fun n => maximalInputTruncation f n x) := by
  intro i j hij
  by_cases hx : x ∈ closedBall 0 (i : ℝ)
  · have hxj : x ∈ closedBall 0 (j : ℝ) := closedBall_subset_closedBall (Nat.cast_le.mpr hij) hx
    simp only [maximalInputTruncation, indicator_of_mem hx, indicator_of_mem hxj]
    exact min_le_min_left _ (Nat.cast_le.mpr hij)
  · simpa only [maximalInputTruncation, indicator_of_notMem hx] using
      maximalInputTruncation_nonneg hf0 j x
lemma maximalInputTruncation_eventually_eq (f : ℂ → ℝ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, maximalInputTruncation f n x = f x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ (f x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hb : max ‖x‖ (f x) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hx : x ∈ closedBall 0 (n : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using (le_max_left ‖x‖ (f x)).trans hb.le
  rw [maximalInputTruncation, indicator_of_mem hx,
    min_eq_left ((le_max_right ‖x‖ (f x)).trans hb.le)]
lemma maximalInputTruncation_memLp {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 volume) (n : ℕ) :
    MemLp (maximalInputTruncation f n) 2 volume := by
  apply hf2.mono' (measurable_maximalInputTruncation hf n).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (maximalInputTruncation_nonneg hf0 n x)]
    exact maximalInputTruncation_le hf0 n x)
lemma maximalInputTruncation_integrable {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 volume) (n : ℕ) :
    Integrable (maximalInputTruncation f n) := by
  have hlocal := (hf2.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) (n : ℝ))
  have hmask : Integrable ((closedBall 0 (n : ℝ)).indicator f) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hlocal
  apply hmask.mono_nonneg (measurable_maximalInputTruncation hf n).aestronglyMeasurable
    (ae_of_all _ (maximalInputTruncation_nonneg hf0 n))
  apply ae_of_all
  intro x
  by_cases hx : x ∈ closedBall 0 (n : ℝ)
  · rw [indicator_of_mem hx]
    exact maximalInputTruncation_le hf0 n x
  · simp only [maximalInputTruncation, indicator_of_notMem hx]
    exact le_rfl
lemma maximalInputTruncation_energy_le {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 volume) (n : ℕ) :
    (∫ x, maximalInputTruncation f n x^2) ≤ ∫ x, f x^2 := by
  apply integral_mono (maximalInputTruncation_memLp hf hf0 hf2 n).integrable_sq hf2.integrable_sq
  intro x
  exact pow_le_pow_left₀ (maximalInputTruncation_nonneg hf0 n x)
    (maximalInputTruncation_le hf0 n x) 2
lemma tendsto_integral_maximalInputTruncation {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 volume) (x : ℂ) (r : ℝ) :
    Tendsto (fun n => ∫ y in ball x r, maximalInputTruncation f n y)
      atTop (𝓝 (∫ y in ball x r, f y)) := by
  have hlocal := (hf2.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall x r)
  apply tendsto_integral_of_dominated_convergence f
    (fun n => (measurable_maximalInputTruncation hf n).aestronglyMeasurable)
    (hlocal.mono_set ball_subset_closedBall)
  · intro n
    exact ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (maximalInputTruncation_nonneg hf0 n y)]
      exact maximalInputTruncation_le hf0 n y)
  · apply ae_of_all
    intro y
    have he : (fun n => maximalInputTruncation f n y) =ᶠ[atTop] (fun _ => f y) :=
      maximalInputTruncation_eventually_eq f y
    exact tendsto_const_nhds.congr' he.symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.NonnegativeMaximalL2 ===
section
open Set Function Filter MeasureTheory Metric DiskMaximalTools
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
theorem nonnegative_maximal_L2 {f : ℂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 volume) :
    ∃ m : ℂ → ℝ, Measurable m ∧ (∀ x, 0 ≤ m x) ∧ MemLp m 2 volume ∧
      (∫ x, m x^2) ≤ 200*(∫ x, f x^2) ∧
      ∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        (∫ y in ball x r, f y) ≤ volume.real (ball x r)*m x := by
  have hb (n : ℕ) := bounded_maximal_L2 (measurable_maximalInputTruncation hf n)
    (maximalInputTruncation_nonneg hf0 n) (maximalInputTruncation_integrable hf hf0 hf2 n)
    (maximalInputTruncation_memLp hf hf0 hf2 n) (maximalInputTruncation_le_bound (f := f) n)
  choose m hm hm0 hm2 hE hav hme using hb
  have hmono (x : ℂ) : Monotone (fun n => m n x) := by
    intro i j hij
    have hν : volume.withDensity (fun y => ENNReal.ofReal (maximalInputTruncation f i y)) ≤
        volume.withDensity (fun y => ENNReal.ofReal (maximalInputTruncation f j y)) :=
      withDensity_mono (ae_of_all _ (fun y =>
        ENNReal.ofReal_le_ofReal (maximalInputTruncation_mono hf0 y hij)))
    have hle : ENNReal.ofReal (m i x) ≤ ENNReal.ofReal (m j x) := by
      rw [hme i x, hme j x]
      unfold rationalMaximal
      apply iSup_mono
      intro q
      apply iSup_mono
      intro _
      exact ENNReal.div_le_div_right (hν (ball x (q : ℝ))) _
    exact (ENNReal.ofReal_le_ofReal_iff (hm0 j x)).mp hle
  have hB : 0 ≤ 200*(∫ x, f x^2) := mul_nonneg (by norm_num)
    (integral_nonneg (fun x => sq_nonneg (f x)))
  obtain ⟨P, hP, hP0, hP2, hPE, hlim⟩ := exists_monotone_L2_limit hm hm2 hm0 hmono hB
    (fun n => (hE n).trans (mul_le_mul_of_nonneg_left
      (maximalInputTruncation_energy_le hf hf0 hf2 n) (by norm_num)))
  refine ⟨P, hP, hP0, hP2, hPE, ?_⟩
  intro r hr
  filter_upwards [hlim] with x hx
  apply le_of_tendsto (tendsto_integral_maximalInputTruncation hf hf0 hf2 x r)
  exact Eventually.of_forall (fun n => (hav n x r hr).trans
    (mul_le_mul_of_nonneg_left (hx.2 n) measureReal_nonneg))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarMaximalProof ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem planarMaximalL2 : PlanarMaximalL2 := by
  refine ⟨20, by norm_num, ?_⟩
  intro g hg
  let f : ℂ → ℝ := hg.aestronglyMeasurable.mk g
  have hf : Measurable f := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : g =ᵐ[volume] f := hg.aestronglyMeasurable.ae_eq_mk
  have hf2 : MemLp f 2 volume := hg.ae_eq heq
  obtain ⟨m, hm, hm0, hm2, hE, hav⟩ := nonnegative_maximal_L2 hf.norm
    (fun x => norm_nonneg (f x)) hf2.norm
  have hsq : (∫ x, ‖f x‖^2) = ∫ x, g x^2 := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [← hx, Real.norm_eq_abs, sq_abs]
  refine ⟨m, hm, hm0, hm2, ?_, ?_⟩
  · rw [hsq] at hE
    exact hE.trans (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun x => sq_nonneg (g x)))
  · intro r hr
    have hev (x : ℂ) : (∫ y in ball x r, ‖g y‖) = ∫ y in ball x r, ‖f y‖ :=
      integral_congr_ae (heq.restrict (s := ball x r) |>.fun_comp norm)
    filter_upwards [hav r hr] with x hx
    rwa [hev x]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.NormalizedArgumentDifferential ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
lemma localArgumentBranch_fderiv {a : ℂ} (ha : a ≠ 0) (v : ℂ) :
    fderiv ℝ (localArgumentBranch a) a v = (v/a).im / (2*Real.pi) := by
  have hsl : a/a ∈ Complex.slitPlane := by simpa only [div_self ha] using Complex.one_mem_slitPlane
  have hd : HasDerivAt (fun w : ℂ => Complex.log (w/a)) a⁻¹ a := by
    simpa only [id_eq, div_self ha, div_one, one_div] using ((hasDerivAt_id a).div_const a).clog hsl
  have hi := Complex.imCLM.hasFDerivAt.comp a (hd.hasFDerivAt.restrictScalars ℝ)
  have hh := (hi.mul_const (2*Real.pi)⁻¹).add_const (Complex.arg a/(2*Real.pi))
  have he : localArgumentBranch a =
      (fun w => (Complex.imCLM (Complex.log (w/a))) * (2*Real.pi)⁻¹ +
        Complex.arg a/(2*Real.pi)) := by
    funext w
    simp only [localArgumentBranch, Complex.imCLM_apply, div_eq_mul_inv]
  dsimp only [Function.comp_def] at hh
  rw [he, hh.fderiv]
  change (2*Real.pi)⁻¹ * (v * a⁻¹).im = _
  simp only [div_eq_mul_inv]
  ring
lemma smoothCircleOn_normalizedArgument :
    SmoothCircleOn normalizedArgument {z : ℂ | z ≠ 0} := by
  apply smoothCircleOn_iff_local_lifts.mpr
  intro a ha
  refine ⟨localArgumentBranch a, localArgumentBranch_smooth ha, ?_⟩
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ha] with w hw
  exact localArgumentBranch_projects ha hw
lemma circleFDeriv_normalizedArgument {a : ℂ} (ha : a ≠ 0) (v : ℂ) :
    circleFDeriv normalizedArgument a v = (v/a).im/(2*Real.pi) := by
  have he : (fun w => (localArgumentBranch a w : UnitAddCircle)) =ᶠ[𝓝 a] normalizedArgument := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ha] with w hw
    exact localArgumentBranch_projects ha hw
  rw [circleFDeriv_eq_lift (continuousAt_normalizedArgument ha)
    (localArgumentBranch_smooth ha).continuousAt he]
  exact localArgumentBranch_fderiv ha v
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ArgumentCircleIntegral ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 public def centeredArgument (c z : ℂ) : UnitAddCircle := normalizedArgument (z-c)
lemma smoothCircleOn_centeredArgument (c : ℂ) :
    SmoothCircleOn (centeredArgument c) {z | z ≠ c} := by
  intro z hz a ha
  exact (smoothCircleOn_normalizedArgument (z-c) (sub_ne_zero.mpr hz) a ha).comp (f := fun w : ℂ => w-c) z
    (contDiffAt_id.sub contDiffAt_const)
lemma circleFDeriv_centeredArgument (c : ℂ) {z : ℂ} (hz : z ≠ c) (v : ℂ) :
    circleFDeriv (centeredArgument c) z v = (v/(z-c)).im/(2*Real.pi) := by
  have hh := circleFDeriv_comp (f := fun w : ℂ => w-c) (isOpen_ne_fun continuous_id continuous_const)
    smoothCircleOn_normalizedArgument
    (differentiableAt_id.sub (differentiableAt_const c)) (sub_ne_zero.mpr hz)
  change circleFDeriv (normalizedArgument ∘ (fun w : ℂ => w-c)) z v = _
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply, fderiv_sub_const, fderiv_fun_id,
    ContinuousLinearMap.id_apply]
  exact circleFDeriv_normalizedArgument (sub_ne_zero.mpr hz) v
lemma circleFormIntegral_eq_covector (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle) (γ : ℝ → ℂ) :
    circleFormIntegral φ u γ =
      ∫ t in (0 : ℝ)..1, φ (γ t) * circleFDeriv u (γ t) (deriv γ t) := by
  unfold circleFormIntegral planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Pi.mul_apply]
  conv_rhs => rw [complexCovector_apply]
  ring
lemma unitCircleParam_hasDerivAt_centered (c : ℂ) (r t : ℝ) :
    HasDerivAt (unitCircleParam c r)
      ((unitCircleParam c r t-c) * Complex.I * (2*Real.pi)) t := by
  have he : unitCircleParam c r = fun s => c + unitCircleParam 0 r s := by
    funext s
    simp [unitCircleParam, circleMap]
  rw [he]
  simpa only [unitCircleParam, circleMap, zero_add, add_sub_cancel_left] using
    (unitCircleParam_hasDerivAt r t).const_add c
lemma unitCircleParam_ne_center (c : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    unitCircleParam c r t ≠ c := circleMap_ne_center hr.ne'
lemma centeredArgument_round_integral (c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleFormIntegral (fun _ => 1) (centeredArgument c) (unitCircleParam c r) = 1 := by
  rw [circleFormIntegral_eq_covector]
  have he (t : ℝ) : (1 : ℝ) * circleFDeriv (centeredArgument c)
      (unitCircleParam c r t) (deriv (unitCircleParam c r) t) = 1 := by
    rw [one_mul, circleFDeriv_centeredArgument c (unitCircleParam_ne_center c hr t),
      (unitCircleParam_hasDerivAt_centered c r t).deriv]
    have hn : unitCircleParam c r t-c ≠ 0 := sub_ne_zero.mpr (unitCircleParam_ne_center c hr t)
    rw [mul_assoc, mul_div_cancel_left₀ _ hn]
    simp [Complex.mul_im]
  simp only [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanArgumentIncrement ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma regular_jordan_argument_increment
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ z ∈ jordanInterior H,
      ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
        (∀ t, (v t : UnitAddCircle) = normalizedArgument (γ t-z)) ∧ v 1-v 0 = e := by
  obtain ⟨e, he, hG⟩ := hgreen H γ hγ
  refine ⟨e, he, ?_⟩
  intro z hz
  let O : Set ℂ := {w | w ≠ z}
  have hO : IsOpen O := isOpen_ne_fun continuous_id continuous_const
  have hu : SmoothCircleOn (centeredArgument z) O := smoothCircleOn_centeredArgument z
  have hγO : ∀ t, γ t ∈ O := by
    intro t heq
    have ht := hγ.mem_frontier t
    rw [frontier, (jordanInterior_isOpen H).interior_eq] at ht
    exact ht.2 (heq ▸ hz)
  obtain ⟨v, hv, hp⟩ := exists_smooth_real_circuit_lift hO hu hγ.smooth hγO
  refine ⟨v, hv, hp, ?_⟩
  obtain ⟨r, hr, hrH⟩ := nhds_basis_closedBall.mem_iff.mp ((jordanInterior_isOpen H).mem_nhds hz)
  have hcover : closure (jordanInterior H) \ ⋃ _i : Fin 1, ball z r ⊆ O := by
    intro w hw heq
    subst w
    exact hw.2 (mem_iUnion.mpr ⟨0, mem_ball_self hr⟩)
  have hc := contDiffOn_circleFDeriv hO hu
  have hformula := hG 1 (fun _ => z) (fun _ => r) (fun _ => hr)
    (fun i j hij => (hij (Subsingleton.elim _ _)).elim) (fun _ => hrH) O hO hcover
    (fun w => circleFDeriv (centeredArgument z) w 1)
    (fun w => circleFDeriv (centeredArgument z) w Complex.I)
    (hc.clm_apply contDiffOn_const) (hc.clm_apply contDiffOn_const)
  have hzero : (∫ w in jordanInterior H \ ⋃ _i : Fin 1, closedBall z r,
      fderiv ℝ (fun w => circleFDeriv (centeredArgument z) w Complex.I) w 1 -
        fderiv ℝ (fun w => circleFDeriv (centeredArgument z) w 1) w Complex.I) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro w hw
    have hwO : w ∈ O := hcover ⟨subset_closure hw.1, fun h => hw.2 (by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩)⟩
    exact sub_eq_zero.mpr (circleFDeriv_closed_complex hO hu hwO)
  have hinner : planarFormIntegral (fun w => circleFDeriv (centeredArgument z) w 1)
      (fun w => circleFDeriv (centeredArgument z) w Complex.I) (unitCircleParam z r) = 1 := by
    simpa only [circleFormIntegral, show (fun _ : ℂ => (1 : ℝ)) = 1 from rfl, one_mul] using centeredArgument_round_integral z hr
  have houter : planarFormIntegral (fun w => circleFDeriv (centeredArgument z) w 1)
      (fun w => circleFDeriv (centeredArgument z) w Complex.I) γ = v 1-v 0 := by
    simpa only [circleFormIntegral, show (fun _ : ℂ => (1 : ℝ)) = 1 from rfl, one_mul] using
      circleFormIntegral_constant_weight hO hu (fun _ => 1) γ hγ.smooth hγO v
        hv.continuous hp 1 (fun _ _ => rfl)
  simp only [Fin.sum_univ_one, hinner, houter, hzero] at hformula
  rcases le_total 0 e with hp | hn
  · rw [abs_of_nonneg hp] at he
    rw [he] at hformula ⊢
    linarith
  · rw [abs_of_nonpos hn] at he
    have he' : e = -1 := by linarith
    rw [he'] at hformula ⊢
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PositiveJordanOrientation ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma RegularJordanParametrization.injective_Ioc
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) :
    InjOn γ (Ioc 0 1) := by
  intro s hs t ht he
  have h10 : γ 1 = γ 0 := by simpa using hγ.periodic 0
  by_cases hs1 : s = 1
  · by_cases ht1 : t = 1
    · exact hs1.trans ht1.symm
    · have hh : γ 0 = γ t := by simpa only [hs1, h10] using he
      have := hγ.injective (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
        ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩ hh
      linarith [ht.1]
  · by_cases ht1 : t = 1
    · have hh : γ s = γ 0 := by simpa only [ht1, h10] using he
      have := hγ.injective ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
        (show (0 : ℝ) ∈ Ico 0 1 by norm_num) hh
      linarith [hs.1]
    · exact hγ.injective ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
        ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩ he
lemma RegularJordanParametrization.reverse
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : RegularJordanParametrization H γ) :
    RegularJordanParametrization H (fun t => γ (1-t)) := by
  refine ⟨hγ.smooth.comp (contDiff_const.sub contDiff_id), ?_, ?_, ?_, ?_⟩
  · intro t
    change γ (1-(t+1)) = γ (1-t)
    rw [show 1-(t+1) = -t by ring, show 1-t = -t+1 by ring]
    exact (hγ.periodic (-t)).symm
  · intro s hs t ht he
    have hh := hγ.injective_Ioc (show 1-s ∈ Ioc (0 : ℝ) 1 by constructor <;> linarith [hs.1, hs.2])
      (show 1-t ∈ Ioc (0 : ℝ) 1 by constructor <;> linarith [ht.1, ht.2]) he
    linarith
  · intro t
    have hi : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
      simpa only [id_eq, neg_mul, one_mul] using (hasDerivAt_id t).const_sub 1
    have hh := (hγ.smooth.differentiable (by simp) (1-t)).hasDerivAt.scomp t hi
    change deriv (γ ∘ (fun s : ℝ => 1-s)) t ≠ 0
    rw [hh.deriv]
    simpa using hγ.regular (1-t)
  · rw [← hγ.boundary]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      exact congrArg γ (by ring)
lemma exists_positive_jordan_parametrization
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : RegularJordanParametrization H γ) :
    ∃ δ : ℝ → ℂ, PositiveJordanParametrization H δ := by
  obtain ⟨e, he, harg⟩ := regular_jordan_argument_increment hgreen H γ hγ
  rcases le_total 0 e with hpos | hneg
  · have he1 : e = 1 := by simpa only [abs_of_nonneg hpos] using he
    refine ⟨γ, hγ.smooth, hγ.periodic, hγ.injective, hγ.regular, hγ.boundary, ?_⟩
    intro z hz
    obtain ⟨v, hv, hp, hi⟩ := harg z hz
    refine ⟨⟨fun t => v t, hv.continuous.comp continuous_subtype_val⟩, (fun t => hp t), ?_⟩
    change v 1 = v 0+1
    linarith
  · have he1 : e = -1 := by rw [abs_of_nonpos hneg] at he; linarith
    have hr := hγ.reverse
    refine ⟨_, hr.smooth, hr.periodic, hr.injective, hr.regular, hr.boundary, ?_⟩
    intro z hz
    obtain ⟨v, hv, hp, hi⟩ := harg z hz
    refine ⟨⟨fun t => v (1-t), hv.continuous.comp
      (continuous_const.sub continuous_subtype_val)⟩, ?_, ?_⟩
    · intro t
      exact hp (1-t)
    · change v (1-1) = v (1-0)+1
      simp only [sub_self, sub_zero]
      linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PositiveJordanIsotopy ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma jordanInterior_trans (H T : ℂ ≃ₜ ℂ) :
    jordanInterior (H.trans T) = T '' jordanInterior H := by
  change (T ∘ H) '' Metric.ball 0 1 = T '' (H '' Metric.ball 0 1)
  rw [image_image]
  rfl
lemma positiveJordanParametrization_transport
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (T : A → ℂ ≃ₜ ℂ) (hT : Continuous (fun p : A × ℂ => T p.1 p.2))
    (a₀ : A) (h₀ : T a₀ = Homeomorph.refl ℂ)
    {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ} (hγ : PositiveJordanParametrization H γ)
    (a : A) (hreg : RegularJordanParametrization (H.trans (T a)) (T a ∘ γ)) :
    PositiveJordanParametrization (H.trans (T a)) (T a ∘ γ) := by
  refine ⟨hreg.smooth, hreg.periodic, hreg.injective, hreg.regular, hreg.boundary, ?_⟩
  intro y hy
  rw [jordanInterior_trans] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hne (b : A) (t : ℝ) : T b (γ t) - T b z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have ht := hγ.toRegular.mem_frontier t
    have he' := (T b).injective he
    rw [he', frontier, (jordanInterior_isOpen H).interior_eq] at ht
    exact ht.2 hz
  let p : A → C(unitInterval, UnitAddCircle) := fun b =>
    ⟨fun t => normalizedArgument (T b (γ t) - T b z), by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (continuousAt_normalizedArgument (hne b t)).comp
        (f := fun t : unitInterval => T b (γ t) - T b z)
        (((T b).continuous.comp (hγ.smooth.continuous.comp continuous_subtype_val)).sub
          continuous_const).continuousAt⟩
  have hp : Continuous p := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_iff_continuousAt.mpr
    intro q
    apply (continuousAt_normalizedArgument (hne q.1 q.2)).comp
      (f := fun q : A × unitInterval => T q.1 (γ q.2) - T q.1 z)
    exact ((hT.comp (continuous_fst.prodMk
      (hγ.smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)))).sub
        (hT.comp (continuous_fst.prodMk continuous_const))).continuousAt
  have hi : Continuous (fun b => circlePathIncrement (p b)) := continuous_circlePathIncrement.comp hp
  have hproj (b : A) : (circlePathIncrement (p b) : UnitAddCircle) = (0 : ℝ) := by
    unfold circlePathIncrement
    rw [AddCircle.coe_sub, realCirclePathLift_projects, realCirclePathLift_projects]
    change normalizedArgument (T b (γ 1) - T b z) -
      normalizedArgument (T b (γ 0) - T b z) = _
    rw [show γ 1 = γ 0 by simpa using hγ.periodic 0, sub_self]
    rfl
  have hc := isLocallyConstant_real_lift_difference hi (continuous_const (y := (0 : ℝ))) hproj
  have he := hc.apply_eq_of_preconnectedSpace a a₀
  obtain ⟨u, hu, hu1⟩ := hγ.positive z hz
  have hstart : circlePathIncrement (p a₀) = 1 := by
    rw [circlePathIncrement_eq_lift (p a₀) u (fun t => by simpa [p, h₀] using hu t), hu1]
    ring
  refine ⟨realCirclePathLift (p a), ?_, ?_⟩
  · exact realCirclePathLift_projects (p a)
  · change circlePathIncrement (p a) - 0 = circlePathIncrement (p a₀) - 0 at he
    rw [hstart] at he
    dsimp only [circlePathIncrement] at he
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallPerturbationHomeomorph ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma approximatesLinearOn_id_add {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) :
    ApproximatesLinearOn (fun z => z + V z) ((ContinuousLinearEquiv.refl ℝ ℂ) : ℂ →L[ℝ] ℂ)
      univ L := by
  apply LipschitzOnWith.approximatesLinearOn
  rw [lipschitzOnWith_univ]
  convert hV using 1
  ext z
  simp
 public def smallPerturbationHomeomorph (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) : ℂ ≃ₜ ℂ :=
  (approximatesLinearOn_id_add hV).toHomeomorph (fun z => z + V z)
    (Or.inr (by simpa using hL))
@[simp] lemma smallPerturbationHomeomorph_apply (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (z : ℂ) :
    smallPerturbationHomeomorph V hV hL z = z + V z := rfl
lemma smallPerturbationHomeomorph_inverse_dist (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (M : ℝ)
    (hM : ∀ z, ‖V z‖ ≤ M) (z : ℂ) :
    dist ((smallPerturbationHomeomorph V hV hL).symm z) z ≤ M := by
  let T := smallPerturbationHomeomorph V hV hL
  have hz : T.symm z + V (T.symm z) = z := T.apply_symm_apply z
  rw [dist_eq_norm]
  have he : T.symm z - z = - V (T.symm z) := by
    calc
      T.symm z - z = T.symm z - (T.symm z + V (T.symm z)) := congrArg (fun w => T.symm z - w) hz.symm
      _ = _ := by abel
  change ‖T.symm z - z‖ ≤ M
  rw [he, norm_neg]
  exact hM _
lemma smallPerturbationHomeomorph_smooth {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (hs : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (smallPerturbationHomeomorph V hV hL) :=
  contDiff_id.add hs
lemma id_add_fderiv_injective {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) {z : ℂ}
    (hd : DifferentiableAt ℝ V z) :
    Injective (fderiv ℝ (fun w => w + V w) z) := by
  have hb := norm_fderiv_le_of_lipschitz ℝ hV (x₀ := z)
  change Injective (fderiv ℝ (id + V) z)
  rw [fderiv_add differentiableAt_id hd, fderiv_id]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : (fderiv ℝ V z) v = -v := by
    change v + (fderiv ℝ V z) v = 0 at hv
    exact eq_neg_of_add_eq_zero_right hv
  have hh : ‖v‖ ≤ (L : ℝ) * ‖v‖ := by
    calc
      ‖v‖ = ‖(fderiv ℝ V z) v‖ := by rw [he, norm_neg]
      _ ≤ ‖fderiv ℝ V z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hL' : (L : ℝ) < 1 := hL
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
lemma smallPerturbationHomeomorph_inverse_smooth {V : ℂ → ℂ} {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L<1) (hs : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ ((smallPerturbationHomeomorph V hV hL).symm : ℂ → ℂ) := by
  let H := smallPerturbationHomeomorph V hV hL
  have hinj (z : ℂ) := id_add_fderiv_injective hV hL (hs.differentiable (by simp) z)
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun w => w+V w) z).toLinearMap
      ⟨hinj z,(LinearMap.injective_iff_surjective).mp (hinj z)⟩).toContinuousLinearEquiv
  have hd (z : ℂ) : HasFDerivAt (H : ℂ → ℂ) (A z : ℂ →L[ℝ] ℂ) z :=
    ((contDiff_id.add hs).differentiable (by simp) z).hasFDerivAt
  exact H.contDiff_symm hd (contDiff_id.add hs)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallPerturbationJordan ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma regularJordanParametrization_smallPerturbation
    {V : ℂ → ℂ} {L : ℝ≥0} (hV : LipschitzWith L V) (hL : L < 1)
    (hs : ContDiff ℝ ∞ V) {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : RegularJordanParametrization H γ) :
    RegularJordanParametrization (H.trans (smallPerturbationHomeomorph V hV hL))
      (smallPerturbationHomeomorph V hV hL ∘ γ) := by
  let T := smallPerturbationHomeomorph V hV hL
  have hT : ContDiff ℝ ∞ T := smallPerturbationHomeomorph_smooth hV hL hs
  refine ⟨hT.comp hγ.smooth, ?_, ?_, ?_, ?_⟩
  · intro t
    exact congrArg T (hγ.periodic t)
  · intro s hs t ht he
    exact hγ.injective hs ht (T.injective he)
  · intro t he
    have hd := (hT.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.smooth.differentiable (by simp) t).hasDerivAt
    have hi : Injective (fderiv ℝ T (γ t)) :=
      id_add_fderiv_injective hV hL (hs.differentiable (by simp) (γ t))
    have hh : fderiv ℝ T (γ t) (deriv γ t) = 0 := by
      rw [← hd.deriv]
      exact he
    exact hγ.regular t (hi (hh.trans (map_zero _).symm))
  · rw [jordanInterior_trans, ← T.image_frontier, ← hγ.boundary, image_image]
    rfl
 public def scaledPerturbationHomeomorph (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (ρ : Icc (0 : ℝ) 1) : ℂ ≃ₜ ℂ :=
  smallPerturbationHomeomorph (fun z => (ρ : ℝ) • V z) ((lipschitzWith_smul (ρ : ℝ)).comp hV) (by
    have hr : ‖(ρ : ℝ)‖₊ ≤ 1 := by
      change ‖(ρ : ℝ)‖ ≤ (1 : ℝ)
      simpa only [Real.norm_eq_abs, abs_of_nonneg ρ.property.1] using ρ.property.2
    exact (mul_le_of_le_one_left (by positivity) hr).trans_lt hL)
@[simp] lemma scaledPerturbationHomeomorph_apply (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) (ρ : Icc (0 : ℝ) 1) (z : ℂ) :
    scaledPerturbationHomeomorph V hV hL ρ z = z + (ρ : ℝ) • V z := rfl
lemma scaledPerturbationHomeomorph_zero (V : ℂ → ℂ) {L : ℝ≥0}
    (hV : LipschitzWith L V) (hL : L < 1) :
    scaledPerturbationHomeomorph V hV hL ⟨0, by norm_num⟩ = Homeomorph.refl ℂ := by
  ext z
  simp
lemma positiveJordanParametrization_smallPerturbation
    {V : ℂ → ℂ} {L : ℝ≥0} (hV : LipschitzWith L V) (hL : L < 1)
    (hs : ContDiff ℝ ∞ V) {H : ℂ ≃ₜ ℂ} {γ : ℝ → ℂ}
    (hγ : PositiveJordanParametrization H γ) (ρ : Icc (0 : ℝ) 1) :
    PositiveJordanParametrization (H.trans (scaledPerturbationHomeomorph V hV hL ρ))
      (scaledPerturbationHomeomorph V hV hL ρ ∘ γ) := by
  refine positiveJordanParametrization_transport (scaledPerturbationHomeomorph V hV hL)
    ?_ ⟨0, by norm_num⟩ (scaledPerturbationHomeomorph_zero V hV hL) hγ ρ ?_
  · exact continuous_snd.add
      ((continuous_subtype_val.comp continuous_fst).smul (hV.continuous.comp continuous_snd))
  · exact regularJordanParametrization_smallPerturbation
      (V := fun z => (ρ : ℝ) • V z) _ _ ((contDiff_const (c := (ρ : ℝ))).smul hs) hγ.toRegular
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PerturbedCurveTangent ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma perturbedCurve_deriv {V : ℂ → ℂ} {γ : ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hγ : ContDiff ℝ ∞ γ) (ρ t : ℝ) :
    deriv (fun s => γ s+ρ • V (γ s)) t =
      deriv γ t+ρ • deriv (V ∘ γ) t := by
  exact (((hγ.differentiable (by simp) t).hasDerivAt).add
    (((hV.comp hγ).differentiable (by simp) t).hasDerivAt.const_smul ρ)).deriv
lemma perturbedCurve_tangent_continuous {V : ℂ → ℂ} {γ : ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hγ : ContDiff ℝ ∞ γ) :
    Continuous (fun p : ℝ × ℝ => deriv (fun t => γ t+p.1 • V (γ t)) p.2) := by
  have he : (fun p : ℝ × ℝ => deriv (fun t => γ t+p.1 • V (γ t)) p.2) =
      (fun p => deriv γ p.2+p.1 • deriv (V ∘ γ) p.2) := by
    funext p
    exact perturbedCurve_deriv hV hγ _ _
  rw [he]
  exact ((hγ.continuous_deriv (by simp)).comp continuous_snd).add
    (continuous_fst.smul (((hV.comp hγ).continuous_deriv (by simp)).comp continuous_snd))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InwardFieldCollar ===
section
open Set Function Filter Metric
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_inward_collar_of_field
    (H : ℂ ≃ₜ ℂ) {γ : ℝ → ℂ} (hγ : PositiveJordanParametrization H γ)
    (V : ℂ → ℂ) (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    {L : ℝ≥0} (hV : LipschitzWith L V) (hL : L < 1)
    (hin : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ frontier (jordanInterior H),
      z+ρ • V z ∈ jordanInterior H) : Nonempty (RegularJordanInwardCollar H) := by
  let disk : ℝ → ℂ ≃ₜ ℂ := fun ρ => if hρ : ρ ∈ Icc (0 : ℝ) 1 then
    H.trans (scaledPerturbationHomeomorph V hV hL ⟨ρ,hρ⟩) else H
  let curve : ℝ → ℝ → ℂ := fun ρ t => γ t+ρ • V (γ t)
  have hdisk (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
      disk ρ = H.trans (scaledPerturbationHomeomorph V hV hL ⟨ρ,hρ⟩) := by
    simp only [disk, dif_pos hρ]
  have hcurve (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
      curve ρ = scaledPerturbationHomeomorph V hV hL ⟨ρ,hρ⟩ ∘ γ := rfl
  have hpar (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
      PositiveJordanParametrization (disk ρ) (curve ρ) := by
    rw [hdisk ρ hρ, hcurve ρ hρ]
    exact positiveJordanParametrization_smallPerturbation hV hL hs hγ _
  refine ⟨⟨1, zero_lt_one, curve, disk, ?_, ?_, ?_, hpar, ?_, ?_⟩⟩
  · rw [hdisk 0 (by norm_num), scaledPerturbationHomeomorph_zero]
    rfl
  · exact ((hγ.smooth.continuous.comp continuous_snd).add
      (continuous_fst.smul (hs.continuous.comp (hγ.smooth.continuous.comp continuous_snd)))).continuousOn
  · exact (perturbedCurve_tangent_continuous hs hγ.smooth).continuousOn
  · intro ρ hρ
    apply closed_jordanInterior_subset_of_frontier_subset
    rw [hdisk ρ ⟨hρ.1.le,hρ.2⟩, jordanInterior_trans,
      ← (scaledPerturbationHomeomorph V hV hL ⟨ρ, hρ.1.le,hρ.2⟩).image_frontier]
    rintro z ⟨w, hw, rfl⟩
    exact hin ρ hρ w hw
  · intro K hK hKH
    obtain ⟨d, hd, hthick⟩ := hK.exists_cthickening_subset_open (jordanInterior_isOpen H) hKH
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hs.continuous
    have hM0 : 0 ≤ M := (norm_nonneg (V 0)).trans (hM 0)
    let η := min 1 (d/(M+1))
    have hη : 0 < η := lt_min zero_lt_one (div_pos hd (by linarith))
    refine ⟨η, hη, min_le_left _ _, ?_⟩
    intro ρ hρ y hy
    have hρ1 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le,hρ.2.trans (min_le_left _ _)⟩
    let T := scaledPerturbationHomeomorph V hV hL ⟨ρ,hρ1⟩
    have hdist : dist (T.symm y) y ≤ ρ*M := by
      have he : T.symm y+ρ • V (T.symm y) = y := T.apply_symm_apply y
      have hv : T.symm y-y = -(ρ • V (T.symm y)) := by
        calc
          _ = T.symm y-(T.symm y+ρ • V (T.symm y)) := congrArg (fun w => T.symm y-w) he.symm
          _ = _ := by abel
      rw [dist_eq_norm, hv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ.1.le]
      exact mul_le_mul_of_nonneg_left (hM _) hρ.1.le
    have hpay : ρ*M ≤ d := by
      have hbound : ρ ≤ d/(M+1) := hρ.2.trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (show 0 < M+1 by linarith)).mp hbound
      nlinarith [hρ.1]
    have hback : T.symm y ∈ jordanInterior H :=
      hthick (mem_cthickening_of_dist_le (T.symm y) y d K hy (hdist.trans hpay))
    rw [hdisk ρ hρ1, jordanInterior_trans]
    exact ⟨T.symm y, hback, T.apply_symm_apply y⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularPieceFlow ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
public structure CompactRegularPieceFlow (f : ℂ → ℝ) (a : ℝ) (K : Set ℂ) where
  field : ℂ → ℂ
  lipschitzConstant : ℝ≥0
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  lipschitz : LipschitzWith lipschitzConstant field
  tangent : ∀ z, (fderiv ℝ f z) (field z) = 0
  in_level : K ⊆ {z | f z = a}
  trajectory : K → ℝ → ℂ
  initial : ∀ z, trajectory z 0 = z.val
  equation : ∀ z t, HasDerivAt (trajectory z) (field (trajectory z t)) t
  scalar : ∀ z t, f (trajectory z t) = a
  member : ∀ z t, trajectory z t ∈ K
  trajectory_smooth : ∀ z, ContDiff ℝ ∞ (trajectory z)
  regular : ∀ z t, deriv (trajectory z) t ≠ 0
lemma exists_compact_regular_piece_flow {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : IsPlanarRegularValue f a) {K : Set ℂ} (hc : IsCompact K)
    (hK : K ⊆ {z | f z = a}) (ho : IsOpen {z : {w // f w = a} | z.val ∈ K}) :
    Nonempty (CompactRegularPieceFlow f a K) := by
  obtain ⟨V,L,hV,hVc,hVL,ht,hne⟩ := exists_compact_level_tangent hf hc (fun z hz => ha z (hK hz))
  have he (z : K) : ∃ γ : ℝ → ℂ, γ 0 = z.val ∧ ∀ t, HasDerivAt γ (V (γ t)) t :=
    compact_vector_field_global_curve hV hVc z.val
  choose γ hγ0 hγ using he
  have hs (z : K) := smooth_integral_curve hV (hγ z)
  have hscalar (z : K) (t : ℝ) : f (γ z t) = a := by
    calc
      f (γ z t) = f (γ z 0) := integral_curve_preserves_scalar hf ht (hγ z) t 0
      _ = a := by rw [hγ0]; exact hK z.property
  have hm (z : K) (t : ℝ) : γ z t ∈ K := by
    let g : ℝ → {w // f w = a} := fun s => ⟨γ z s,hscalar z s⟩
    have hg : Continuous g := (hs z).continuous.subtype_mk _
    have hcl : IsClopen {w : {y // f y = a} | w.val ∈ K} :=
      ⟨hc.isClosed.preimage continuous_subtype_val,ho⟩
    have hz0 : g 0 ∈ {w : {y // f y = a} | w.val ∈ K} := by
      change γ z 0 ∈ K
      rw [hγ0]
      exact z.property
    exact (isPreconnected_range hg).subset_isClopen hcl ⟨g 0,mem_range_self 0,hz0⟩
      (mem_range_self t)
  refine ⟨⟨V,L,hV,hVc,hVL,ht,hK,γ,hγ0,hγ,hscalar,hm,hs,?_⟩⟩
  intro z t
  rw [(hγ z t).deriv]
  exact hne _ (hm z t)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularPieceFlowOrbit ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularPieceFlow.trajectory_shift {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) (s t : ℝ) :
    F.trajectory ⟨F.trajectory x s,F.member x s⟩ t = F.trajectory x (t+s) := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨F.equation ⟨F.trajectory x s,F.member x s⟩ u,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (by rw [F.initial,zero_add])
  exact congrFun h t
lemma CompactRegularPieceFlow.trajectory_shift_of_eq {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) {x y : {z // z ∈ K}} {s : ℝ}
    (hxy : F.trajectory x s = y.val) (t : ℝ) :
    F.trajectory y t = F.trajectory x (t+s) := by
  have hy : (⟨F.trajectory x s,F.member x s⟩ : {z // z ∈ K}) = y := Subtype.ext hxy
  simpa only [hy] using F.trajectory_shift x s t
lemma CompactRegularPieceFlow.range_eq_of_mem {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) {x y : {z // z ∈ K}}
    (hy : y.val ∈ range (F.trajectory x)) :
    range (F.trajectory y) = range (F.trajectory x) := by
  obtain ⟨s,hs⟩ := hy
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+s,(F.trajectory_shift_of_eq hs t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-s,?_⟩
    rw [F.trajectory_shift_of_eq hs,sub_add_cancel]
lemma CompactRegularPieceFlow.periodic_of_return {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) {p : ℝ}
    (hp : F.trajectory x p = x.val) : Periodic (F.trajectory x) p := by
  intro t
  exact (F.trajectory_shift_of_eq hp t).symm
lemma CompactRegularPieceFlow.orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x y : {z // z ∈ K}) :
    range (F.trajectory x) = range (F.trajectory y) ∨
      Disjoint (range (F.trajectory x)) (range (F.trajectory y)) := by
  by_cases h : Disjoint (range (F.trajectory x)) (range (F.trajectory y))
  · exact Or.inr h
  · obtain ⟨z,hzx,hzy⟩ := Set.not_disjoint_iff.mp h
    let w : {z // z ∈ K} := ⟨z,by obtain ⟨t,rfl⟩ := hzx; exact F.member x t⟩
    have h1 : range (F.trajectory w) = range (F.trajectory x) := F.range_eq_of_mem hzx
    have h2 : range (F.trajectory w) = range (F.trajectory y) := F.range_eq_of_mem hzy
    exact Or.inl (h1.symm.trans h2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PieceFlowCoordinate ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma piece_flow_coordinate_deriv_ne_zero {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    deriv (fun s => (e (F.trajectory x s)).2) t ≠ 0 := by
  let γ := F.trajectory x
  have hg : ContDiff ℝ ∞ (fun s => (e (γ s)).2) := (hs.comp (F.trajectory_smooth x)).snd
  have hfirst : (fun s => (e (γ s)).1) = (fun _ => a) := by
    funext s
    exact (he (γ s)).trans (F.scalar x s)
  have h1 : HasDerivAt (fun s => (e (γ s)).1) 0 t := by
    rw [hfirst]
    exact hasDerivAt_const t a
  intro hzero
  have h2 : HasDerivAt (fun s => (e (γ s)).2) 0 t := by
    rw [← hzero]
    exact (hg.differentiable (by simp) t).hasDerivAt
  have heγ : HasDerivAt (fun s => e (γ s)) (0 : ℝ × ℝ) t := h1.prodMk h2
  have hei := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source ht))).differentiableAt (by simp)
  have hd := hei.hasFDerivAt.comp_hasDerivAt t heγ
  have hfun : (e.symm ∘ fun s => e (γ s)) =ᶠ[𝓝 t] γ := by
    filter_upwards [((F.trajectory_smooth x).continuous.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds ht)] with s hs
    exact e.left_inv hs
  have hz : HasDerivAt γ 0 t := by
    simpa only [map_zero] using hd.congr_of_eventuallyEq hfun.symm
  exact F.regular x t hz.deriv
lemma piece_flow_coordinate_open_image {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (ht : F.trajectory x t ∈ e.source) (he : ∀ z, (e z).1 = f z)
    (hs : ContDiff ℝ ∞ e) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    (fun s => (e (F.trajectory x s)).2) '' U ∈ 𝓝 ((e (F.trajectory x t)).2) := by
  have hg : ContDiff ℝ ∞ (fun s => (e (F.trajectory x s)).2) :=
    (hs.comp (F.trajectory_smooth x)).snd
  have hd := (hg.contDiffAt (x := t)).hasStrictDerivAt (by simp)
  rw [← hd.map_nhds_eq (piece_flow_coordinate_deriv_ne_zero F x t e ht he hs hi)]
  exact Filter.mem_map_iff_exists_image.mpr ⟨U,hU,subset_refl _⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularPieceOpenOrbit ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def CompactRegularPieceFlow.levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) (t : ℝ) : {z // z ∈ K} :=
  ⟨F.trajectory x t,F.member x t⟩
lemma CompactRegularPieceFlow.continuous_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) : Continuous (F.levelTrajectory x) :=
  (F.trajectory_smooth x).continuous.subtype_mk _
lemma CompactRegularPieceFlow.isOpenMap_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // z ∈ K}) : IsOpenMap (F.levelTrajectory x) := by
  intro B hB
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t,htB,rfl⟩
  obtain ⟨e,ht,he,hs,hi⟩ := exists_smooth_planar_level_chart hf (ha _ (F.scalar x t))
  let U : Set ℝ := (F.trajectory x) ⁻¹' e.source ∩ B
  have hU : U ∈ 𝓝 t := inter_mem
    ((F.trajectory_smooth x).continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht))
    (hB.mem_nhds htB)
  let J := (fun s => (e (F.trajectory x s)).2) '' U
  have hJ : J ∈ 𝓝 ((e (F.trajectory x t)).2) :=
    piece_flow_coordinate_open_image F x t e ht he hs hi hU
  have hcont : Continuous (fun y : {z // z ∈ K} => (e y.val).2) :=
    (hs.continuous.comp continuous_subtype_val).snd
  have hsource : {y : {z // z ∈ K} | y.val ∈ e.source} ∈ 𝓝 (F.levelTrajectory x t) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht)
  filter_upwards [hsource,hcont.continuousAt.preimage_mem_nhds hJ] with y hyS hyJ
  obtain ⟨s,hsU,hsJ⟩ := hyJ
  have hsS : F.trajectory x s ∈ e.source := hsU.1
  have hp : e (F.trajectory x s) = e y.val := by
    apply Prod.ext
    · rw [he,he,F.scalar]
      exact F.in_level y.property |>.symm
    · exact hsJ
  have hy : F.levelTrajectory x s = y := Subtype.ext (e.injOn hsS hyS hp)
  exact ⟨s,hsU.2,hy⟩
lemma CompactRegularPieceFlow.isOpen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // z ∈ K}) : IsOpen (range (F.levelTrajectory x)) := by
  simpa only [image_univ] using F.isOpenMap_levelTrajectory hf ha x univ isOpen_univ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularPieceCompactOrbit ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularPieceFlow.mem_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x y : {z // z ∈ K}) :
    y ∈ range (F.levelTrajectory x) ↔ y.val ∈ range (F.trajectory x) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩
lemma CompactRegularPieceFlow.level_orbits_eq_or_disjoint {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x y : {z // z ∈ K}) :
    range (F.levelTrajectory x) = range (F.levelTrajectory y) ∨
      Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
  rcases F.orbits_eq_or_disjoint x y with he | hd
  · left
    ext z
    rw [F.mem_range_levelTrajectory,F.mem_range_levelTrajectory,he]
  · right
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact Set.disjoint_left.mp hd ((F.mem_range_levelTrajectory x z).mp hzx)
      ((F.mem_range_levelTrajectory y z).mp hzy)
lemma CompactRegularPieceFlow.isClopen_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // z ∈ K}) : IsClopen (range (F.levelTrajectory x)) := by
  refine ⟨isOpen_compl_iff.mp ?_,F.isOpen_range_levelTrajectory hf ha x⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyself : y ∈ range (F.levelTrajectory y) := ⟨0,Subtype.ext (F.initial y)⟩
  have hdis : Disjoint (range (F.levelTrajectory x)) (range (F.levelTrajectory y)) := by
    rcases F.level_orbits_eq_or_disjoint x y with he | hd
    · exact (hy (he ▸ hyself)).elim
    · exact hd
  exact Filter.mem_of_superset ((F.isOpen_range_levelTrajectory hf ha y).mem_nhds hyself)
    (fun z hz hx => Set.disjoint_left.mp hdis hx hz)
lemma CompactRegularPieceFlow.compact_range_levelTrajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact K) (x : {z // z ∈ K}) :
    IsCompact (range (F.levelTrajectory x)) := by
  let : CompactSpace {z // z ∈ K} := isCompact_iff_compactSpace.mp hc
  exact (F.isClopen_range_levelTrajectory hf ha x).isClosed.isCompact
lemma CompactRegularPieceFlow.not_injective_trajectory {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact K) (x : {z // z ∈ K}) :
    ¬ Injective (F.trajectory x) := by
  intro hi
  have hi' : Injective (F.levelTrajectory x) := fun s t h => hi (congrArg Subtype.val h)
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (F.continuous_levelTrajectory x) hi' (F.isOpenMap_levelTrajectory hf ha x)
  have hk : IsCompact (univ : Set ℝ) := he.isEmbedding.isCompact_iff.mpr (by
    simpa only [image_univ] using F.compact_range_levelTrajectory hf ha hc x)
  exact noncompact_univ ℝ hk
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularPieceReturn ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularPieceFlow.return_of_collision {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) {s t : ℝ}
    (hst : F.trajectory x s = F.trajectory x t) :
    F.trajectory x (t-s) = x.val := by
  have h := ODE_solution_unique_univ (v := fun _ : ℝ => F.field)
    (s := fun _ : ℝ => (univ : Set ℂ)) (t₀ := 0)
    (fun _ => F.lipschitz.lipschitzOnWith)
    (fun u => ⟨(F.equation x (u+s)).comp_add_const u s,mem_univ _⟩)
    (fun u => ⟨(F.equation x (u+t)).comp_add_const u t,mem_univ _⟩)
    (by simpa only [zero_add] using hst)
  have he := congrFun h (-s)
  simpa only [neg_add_cancel,neg_add_eq_sub,F.initial] using he.symm
lemma CompactRegularPieceFlow.exists_positive_period {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact K) (x : {z // z ∈ K}) :
    ∃ p > 0, Periodic (F.trajectory x) p := by
  obtain ⟨s,t,hst,hne⟩ := not_injective_iff.mp (F.not_injective_trajectory hf ha hc x)
  have hp := F.periodic_of_return x (F.return_of_collision x hst)
  have hne' : t-s ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · exact ⟨-(t-s),neg_pos.mpr hneg,hp.neg⟩
  · exact ⟨t-s,hpos,hp⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularPieceLeastPeriod ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def CompactRegularPieceFlow.returnSubgroup {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) : AddSubgroup ℝ where
  carrier := {t | F.trajectory x t = x.val}
  zero_mem' := F.initial x
  add_mem' := by
    intro s t hs ht
    exact ((F.periodic_of_return x ht) s).trans hs
  neg_mem' := by
    intro t ht
    change F.trajectory x (-t) = x.val
    simpa only [zero_add] using ((F.periodic_of_return x ht).neg 0).trans (F.initial x)
lemma CompactRegularPieceFlow.returnSubgroup_closed {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) :
    IsClosed (F.returnSubgroup x : Set ℝ) :=
  isClosed_eq (F.trajectory_smooth x).continuous continuous_const
lemma CompactRegularPieceFlow.returnSubgroup_not_dense {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) :
    ¬ Dense (F.returnSubgroup x : Set ℝ) := by
  intro hd
  have he : (F.returnSubgroup x : Set ℝ) = univ :=
    (F.returnSubgroup_closed x).closure_eq.symm.trans hd.closure_eq
  have hc : F.trajectory x = fun _ => x.val := by
    funext t
    have ht : t ∈ (F.returnSubgroup x : Set ℝ) := he.symm ▸ mem_univ t
    exact ht
  exact F.regular x 0 (by rw [hc]; simp)
lemma CompactRegularPieceFlow.exists_least_positive_period {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact K) (x : {z // z ∈ K}) :
    ∃ p : ℝ, IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p := by
  have hb : F.returnSubgroup x ≠ ⊥ := by
    obtain ⟨p,hp,hper⟩ := F.exists_positive_period hf ha hc x
    intro he
    have hm : p ∈ F.returnSubgroup x := by
      change F.trajectory x p = x.val
      simpa only [zero_add] using (hper 0).trans (F.initial x)
    have hz : p = 0 := by simpa only [he, AddSubgroup.mem_bot] using hm
    exact hp.ne' hz
  by_contra hn
  exact F.returnSubgroup_not_dense x
    ((F.returnSubgroup x).dense_of_no_min hb hn)
lemma CompactRegularPieceFlow.injOn_fundamental_interval {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (x : {z // z ∈ K}) {p : ℝ}
    (hp : IsLeast {t | F.trajectory x t = x.val ∧ 0 < t} p) :
    InjOn (F.trajectory x) (Ico 0 p) := by
  intro s hs t ht hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hret := F.return_of_collision x hst
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [hs.1, ht.2]
  · have hret := F.return_of_collision x hst.symm
    have hle := hp.2 ⟨hret,sub_pos.mpr hlt⟩
    linarith [ht.1, hs.2]
lemma CompactRegularPieceFlow.range_levelTrajectory_eq_component {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (x : {z // z ∈ K}) :
    range (F.levelTrajectory x) = connectedComponent x := by
  have hx : x ∈ range (F.levelTrajectory x) := ⟨0,Subtype.ext (F.initial x)⟩
  exact Subset.antisymm
    ((isPreconnected_range (F.continuous_levelTrajectory x)).subset_connectedComponent hx)
    ((F.isClopen_range_levelTrajectory hf ha x).connectedComponent_subset hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RegularPiecePeriodicParametrization ===
section
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma CompactRegularPieceFlow.exists_regular_period_one {f : ℂ → ℝ} {a : ℝ} {K : Set ℂ}
    (F : CompactRegularPieceFlow f a K) (hf : ContDiff ℝ ∞ f) (ha : IsPlanarRegularValue f a)
    (hc : IsCompact K) (x : {z // z ∈ K}) :
    ∃ σ : ℝ → ℂ, ContDiff ℝ ∞ σ ∧ Periodic σ 1 ∧ InjOn σ (Ico 0 1) ∧
      (∀ t, deriv σ t ≠ 0) ∧ range σ = Subtype.val '' connectedComponent x := by
  obtain ⟨p,hp⟩ := F.exists_least_positive_period hf ha hc x
  have hp0 : 0 < p := hp.1.2
  have hper := F.periodic_of_return x hp.1.1
  let σ : ℝ → ℂ := fun t => F.trajectory x (p*t)
  have hσ : ContDiff ℝ ∞ σ := (F.trajectory_smooth x).comp (contDiff_const.mul contDiff_id)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · intro t
    dsimp [σ]
    convert hper (p*t) using 1
    congr 1
    ring
  · intro s hs t ht hst
    have he := F.injOn_fundamental_interval x hp
      (show p*s ∈ Ico 0 p from ⟨mul_nonneg hp0.le hs.1, mul_lt_of_lt_one_right hp0 hs.2⟩)
      (show p*t ∈ Ico 0 p from ⟨mul_nonneg hp0.le ht.1, mul_lt_of_lt_one_right hp0 ht.2⟩) hst
    exact (mul_left_cancel₀ hp0.ne' he)
  · intro t
    have hm : HasDerivAt (fun u : ℝ => p*u) p t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul p
    have hd : HasDerivAt σ (p • F.field (F.trajectory x (p*t))) t :=
      (F.equation x (p*t)).scomp t hm
    rw [hd.deriv]
    apply smul_ne_zero hp0.ne'
    simpa only [(F.equation x (p*t)).deriv] using F.regular x (p*t)
  · have hr : range σ = range (F.trajectory x) := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨p*t,rfl⟩
      · rintro ⟨t,rfl⟩
        refine ⟨t/p,?_⟩
        dsimp [σ]
        rw [mul_div_cancel₀ _ hp0.ne']
    rw [hr, ← F.range_levelTrajectory_eq_component hf ha x]
    exact (range_comp Subtype.val (F.levelTrajectory x))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RealInjectiveOpenImage ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma real_injective_interval_image_mem_nhds {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b)) (hi : InjOn f (Ioo a b)) :
    f '' Ioo a b ∈ 𝓝 (f x) := by
  obtain ⟨u, hau, hux⟩ := exists_between hx.1
  obtain ⟨v, hxv, hvb⟩ := exists_between hx.2
  have hu : u ∈ Ioo a b := ⟨hau, hux.trans hx.2⟩
  have hv : v ∈ Ioo a b := ⟨hx.1.trans hxv, hvb⟩
  rcases hf.strictMonoOn_of_injOn_Ioo (hx.1.trans hx.2) hi with hm | hm
  · have hux' := hm hu hx hux
    have hxv' := hm hx hv hxv
    apply mem_of_superset (Ioo_mem_nhds hux' hxv')
    exact fun y hy => isPreconnected_Ioo.intermediate_value hu hv hf ⟨hy.1.le, hy.2.le⟩
  · have hvx' := hm hx hv hxv
    have hxu' := hm hu hx hux
    apply mem_of_superset (Ioo_mem_nhds hvx' hxu')
    exact fun y hy => isPreconnected_Ioo.intermediate_value hv hu hf ⟨hy.1.le, hy.2.le⟩
lemma real_open_image_of_continuousOn_injOn {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  exact mem_of_superset (real_injective_interval_image_mem_nhds ⟨hax, hxb⟩
    (hf.mono hab) (hi.mono hab)) (image_mono hab)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OneDimensionalOpenImage ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma continuous_injective_local_real_image
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} (hf : Continuous f) (hi : Injective f)
    (c : OpenPartialHomeomorph ℝ M) (d : OpenPartialHomeomorph N ℝ)
    {x : M} (hx : x ∈ c.target) (hfx : f x ∈ d.source)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) : f '' U ∈ 𝓝 (f x) := by
  let V : Set ℝ := c.source ∩ c ⁻¹' (U ∩ f ⁻¹' d.source)
  let g : ℝ → ℝ := fun r => d (f (c r))
  have hV : IsOpen V := c.isOpen_inter_preimage (hU.inter (d.open_source.preimage hf))
  have hcd (r : ℝ) (hr : r ∈ V) : f (c r) ∈ d.source := hr.2.2
  have hg : ContinuousOn g V := d.continuousOn.comp
    (hf.comp_continuousOn (c.continuousOn.mono inter_subset_left)) hcd
  have hgi : InjOn g V := by
    intro r hr s hs he
    exact c.injOn hr.1 hs.1 (hi (d.injOn (hcd r hr) (hcd s hs) he))
  have hG := real_open_image_of_continuousOn_injOn hV hg hgi
  have hGt : g '' V ⊆ d.target := by
    rintro y ⟨r, hr, rfl⟩
    exact d.map_source (hcd r hr)
  have hW : IsOpen (d.symm '' (g '' V)) :=
    d.symm.isOpen_image_of_subset_source hG hGt
  have hcx : c.symm x ∈ V := by
    refine ⟨c.map_target hx, ?_⟩
    change c (c.symm x) ∈ U ∧ f (c (c.symm x)) ∈ d.source
    simpa only [c.right_inv hx] using And.intro hxU hfx
  have hxg : g (c.symm x) = d (f x) := by
    dsimp only [g]
    rw [c.right_inv hx]
  have hxW : f x ∈ d.symm '' (g '' V) :=
    ⟨d (f x), ⟨c.symm x, hcx, hxg⟩, d.left_inv hfx⟩
  apply mem_of_superset (hW.mem_nhds hxW)
  rintro y ⟨s, ⟨r, hr, rfl⟩, rfl⟩
  exact ⟨c r, hr.2.1, (d.left_inv (hcd r hr)).symm⟩
lemma isOpenMap_of_injective_real_manifolds
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℝ M] [ChartedSpace ℝ N]
    {f : M → N} (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact continuous_injective_local_real_image hf hi (chartAt ℝ x).symm
    (chartAt ℝ (f x)) (mem_chart_source ℝ x) (mem_chart_source ℝ (f x)) hU hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleRealCharts ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_real_circle_chart (z : Circle) :
    ∃ c : OpenPartialHomeomorph ℝ Circle, z ∈ c.target := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hhalf : ((1/2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show (1/2 : ℝ) ∈ Ico 0 (0+1) by norm_num)
      (show (0 : ℝ) ∈ Ico 0 (0+1) by norm_num)).mp h
    norm_num at hh
  obtain ⟨a, ha⟩ : ∃ a : ℝ, e.symm z ≠ (a : AddCircle (1 : ℝ)) := by
    by_cases hz : e.symm z = 0
    · exact ⟨1/2, by simpa only [hz] using hhalf.symm⟩
    · exact ⟨0, hz⟩
  refine ⟨(AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).trans e.toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_target]
  exact ⟨mem_univ _, ha⟩
lemma isOpenMap_circle_to_real_manifold {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
    {f : Circle → M} (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := exists_real_circle_chart z
  exact continuous_injective_local_real_image hf hi c (chartAt ℝ (f z))
    hc (mem_chart_source ℝ (f z)) hU hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanLevelComponent ===
section
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_boundary_open_in_level (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t}) :
    IsOpen {z : {w : ℂ // f w = t} | z.val ∈ frontier (jordanInterior H)} := by
  let := regularLevelChartedSpace hf ht
  let g : Circle → {w : ℂ // f w = t} := fun z =>
    ⟨H z, hlevel (by rw [frontier_jordanInterior]; exact mem_image_of_mem H z.property)⟩
  have hg : Continuous g := (H.continuous.comp continuous_subtype_val).subtype_mk _
  have hgi : Injective g := by
    intro z w he
    exact Subtype.val_injective (H.injective (congrArg Subtype.val he))
  have ho := (isOpenMap_circle_to_real_manifold hg hgi).isOpen_range
  have he : range g = {z : {w : ℂ // f w = t} | z.val ∈ frontier (jordanInterior H)} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rw [mem_ofPred_eq, frontier_jordanInterior]
      exact mem_image_of_mem H w.property
    · intro hz
      rw [mem_ofPred_eq, frontier_jordanInterior] at hz
      obtain ⟨w, hw, he⟩ := hz
      exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  rwa [he] at ho
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanBoundaryFlow ===
section
open Set Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_boundary_parametrization (H : ℂ ≃ₜ ℂ)
    {f : ℂ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f) (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t}) :
    ∃ γ : ℝ → ℂ, RegularJordanParametrization H γ := by
  let K := frontier (jordanInterior H)
  have hK : IsCompact K := (isCompact_closure_jordanInterior H).of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hconn : IsConnected K := isConnected_frontier_jordanInterior H
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨x,hx⟩ := hconn.nonempty
  obtain ⟨F⟩ := exists_compact_regular_piece_flow hf ht hK hlevel
    (regular_jordan_boundary_open_in_level H hf ht hlevel)
  obtain ⟨γ,hs,hp,hi,hr,himage⟩ := F.exists_regular_period_one hf ht hK ⟨x,hx⟩
  have hfull : range γ = K := by
    rw [himage,PreconnectedSpace.connectedComponent_eq_univ,image_univ,Subtype.range_val]
  refine ⟨γ,hs,hp,hi,hr,?_⟩
  apply Subset.antisymm
  · exact (image_subset_range _ _).trans hfull.subset
  · intro z hz
    have hzr : z ∈ range γ := hfull.symm ▸ (show z ∈ K from hz)
    obtain ⟨s,hsz⟩ := hzr
    refine ⟨Int.fract s,⟨Int.fract_nonneg s,(Int.fract_lt_one s).le⟩,?_⟩
    have he : γ (Int.fract s) = γ s := by
      simpa only [Int.fract,mul_one] using hp.sub_int_mul_eq (x := s) ⌊s⌋
    exact he.trans hsz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PositiveRegularJordanBoundary ===
section
open Set
open scoped ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_positive_parametrization_of_regular_jordan_boundary
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t}) :
    ∃ γ : ℝ → ℂ, PositiveJordanParametrization H γ := by
  obtain ⟨γ, hγ⟩ := regular_jordan_boundary_parametrization H hf ht hlevel
  exact exists_positive_jordan_parametrization hgreen H γ hγ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanSideChoice ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma regular_jordan_side_incompatible
    (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t})
    {x : ℂ} (hx : x ∈ frontier (jordanInterior H))
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ V)
    (hp : ∀ y ∈ U, t < f y → y ∈ jordanInterior H)
    (hm : ∀ y ∈ V, f y < t → y ∈ jordanInterior H) : False := by
  obtain ⟨e, hxe, he, _, _⟩ := exists_smooth_planar_level_chart hf (ht x (hlevel hx))
  obtain ⟨r, hr, hb⟩ := exists_openPartialHomeomorph_box e hxe (hU.inter hV) ⟨hxU, hxV⟩
  have hx1 : (e x).1 = t := (he x).trans (hlevel hx)
  rw [hx1] at hb
  have hBt : Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) ⊆ e.target :=
    fun _ h => (hb h).1
  have hfq (q : ℝ × ℝ) (hq : q ∈ e.target) : f (e.symm q) = q.1 := by
    rw [← he, e.right_inv hq]
  rcases level_chart_jordan_sides H f t e he hlevel hx hxe hr hBt with h | h
  · let q : ℝ × ℝ := (t-r/2, (e x).2)
    have hq : q ∈ Ioo (t-r) t ×ˢ Ioo ((e x).2-r) ((e x).2+r) := by
      constructor <;> constructor <;> dsimp [q] <;> linarith
    have hqb : q ∈ Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) :=
      ⟨⟨hq.1.1, by dsimp [q]; linarith⟩, hq.2⟩
    have hj : e.symm q ∈ jordanInterior H := hm _ (hb hqb).2.2 (by
      rw [hfq q (hBt hqb)]; exact hq.1.2)
    exact h.2 ⟨q, hq, rfl⟩ (subset_closure hj)
  · let q : ℝ × ℝ := (t+r/2, (e x).2)
    have hq : q ∈ Ioo t (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) := by
      constructor <;> constructor <;> dsimp [q] <;> linarith
    have hqb : q ∈ Ioo (t-r) (t+r) ×ˢ Ioo ((e x).2-r) ((e x).2+r) :=
      ⟨⟨by dsimp [q]; linarith, hq.1.2⟩, hq.2⟩
    have hj : e.symm q ∈ jordanInterior H := hp _ (hb hqb).2.1 (by
      rw [hfq q (hBt hqb)]; exact hq.1.1)
    exact h.2 ⟨q, hq, rfl⟩ (subset_closure hj)
lemma regular_jordan_global_side
    (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t}) :
    ∃ U : Set ℂ, IsOpen U ∧ frontier (jordanInterior H) ⊆ U ∧
      ((∀ y ∈ U, t < f y → y ∈ jordanInterior H) ∨
        (∀ y ∈ U, f y < t → y ∈ jordanInterior H)) := by
  let P : Set ℂ := {x | ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, t < f y → y ∈ jordanInterior H}
  let M : Set ℂ := {x | ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, f y < t → y ∈ jordanInterior H}
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, hxU, hp⟩
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => ⟨U, hU, hy, hp⟩)
  have hM : IsOpen M := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, hxU, hp⟩
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => ⟨U, hU, hy, hp⟩)
  have hcover : frontier (jordanInterior H) ⊆ P ∪ M := by
    intro x hx
    obtain ⟨U, hU, hxU, hp | hm⟩ := regular_jordan_local_side H hf ht hlevel hx
    · exact Or.inl ⟨U, hU, hxU, hp⟩
    · exact Or.inr ⟨U, hU, hxU, hm⟩
  have hdisj (x : ℂ) (hx : x ∈ frontier (jordanInterior H)) (hp : x ∈ P) (hm : x ∈ M) : False := by
    obtain ⟨U, hU, hxU, hp⟩ := hp
    obtain ⟨V, hV, hxV, hm⟩ := hm
    exact regular_jordan_side_incompatible H hf ht hlevel hx hU hV hxU hxV hp hm
  have halts : frontier (jordanInterior H) ⊆ P ∨ frontier (jordanInterior H) ⊆ M := by
    by_contra! hh
    obtain ⟨x, hx, hxP⟩ := Set.not_subset.mp hh.1
    obtain ⟨y, hy, hyM⟩ := Set.not_subset.mp hh.2
    have hxM : x ∈ M := (hcover hx).resolve_left hxP
    have hyP : y ∈ P := (hcover hy).resolve_right hyM
    obtain ⟨z, hz, hzP, hzM⟩ := (isConnected_frontier_jordanInterior H).isPreconnected
      P M hP hM hcover ⟨y, hy, hyP⟩ ⟨x, hx, hxM⟩
    exact hdisj z hz hzP hzM
  rcases halts with hp | hm
  · refine ⟨P, hP, hp, Or.inl ?_⟩
    rintro y ⟨U, _, hy, h⟩ hf
    exact h y hy hf
  · refine ⟨M, hM, hm, Or.inr ?_⟩
    rintro y ⟨U, _, hy, h⟩ hf
    exact h y hy hf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.UniformTransverseDisplacement ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma uniform_transverse_displacement
    {f : ℂ → ℝ} {V : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V)
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ K, 0 < fderiv ℝ f x (V x)) :
    ∃ δ > 0, ∀ x ∈ K, ∀ r ∈ Ioc (0 : ℝ) δ,
      f (x-r • V x) < f x ∧ f x < f (x+r • V x) ∧
        x-r • V x ∈ U ∧ x+r • V x ∈ U := by
  let D : ℝ × ℂ → ℝ := fun p => fderiv ℝ f (p.2+p.1 • V p.2) (V p.2)
  let W : Set (ℝ × ℂ) := {p | 0 < D p ∧ p.2+p.1 • V p.2 ∈ U}
  have hshift : Continuous (fun p : ℝ × ℂ => p.2+p.1 • V p.2) :=
    continuous_snd.add (continuous_fst.smul (hV.continuous.comp continuous_snd))
  have hD : Continuous D :=
    ((hf.continuous_fderiv (by simp)).comp hshift).clm_apply (hV.continuous.comp continuous_snd)
  have hW : IsOpen W := (isOpen_lt continuous_const hD).inter (hU.preimage hshift)
  have hCW : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨r, x⟩ ⟨hr, hx⟩
    simp only [mem_singleton_iff] at hr
    subst r
    simpa only [W, D, zero_smul, add_zero, mem_ofPred_eq] using And.intro (hpos x hx) (hKU hx)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_singleton.prod hK).exists_cthickening_subset_open hW hCW
  have hbound (x : ℂ) (hx : x ∈ K) (r : ℝ) (hr : r ∈ Icc (-δ) δ) :
      0 < D (r,x) ∧ x+r • V x ∈ U := by
    apply hthick
    apply mem_cthickening_of_dist_le (r,x) (0,x) δ ({0} ×ˢ K) ⟨rfl, hx⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
    exact abs_le.mpr hr
  have hmono (x : ℂ) (hx : x ∈ K) : StrictMonoOn (fun r : ℝ => f (x+r • V x)) (Icc (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (f := fun r : ℝ => f (x+r • V x)) (convex_Icc _ _) (hf.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    intro r hr
    have hd : HasDerivAt (fun s : ℝ => f (x+s • V x)) (D (r,x)) r := by
      have hi := ((hasDerivAt_id r).smul_const (V x)).const_add x
      have hh := (hf.differentiable (by simp) (x+r • V x)).hasFDerivAt.comp_hasDerivAt r hi
      convert! hh using 1
      simp only [D, one_smul]
    rw [hd.deriv]
    exact (hbound x hx r (interior_subset hr)).1
  refine ⟨δ, hδ, ?_⟩
  intro x hx r hr
  have hneg : -r ∈ Icc (-δ) δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hposr : r ∈ Icc (-δ) δ := ⟨by linarith [hr.1], hr.2⟩
  have hlo := hmono x hx hneg hzero (by linarith [hr.1])
  have hhi := hmono x hx hzero hposr hr.1
  simpa only [zero_smul, add_zero, neg_smul, sub_eq_add_neg] using
    And.intro hlo (And.intro hhi (And.intro (hbound x hx (-r) hneg).2 (hbound x hx r hposr).2))
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Topology.RegularJordanCollarProof ===
section
open Set Function Filter
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
lemma exists_small_inward_field
    (H : ℂ ≃ₜ ℂ) {f : ℂ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : IsPlanarRegularValue f t)
    (hlevel : frontier (jordanInterior H) ⊆ {z | f z = t}) :
    ∃ (W : ℂ → ℂ) (L : ℝ≥0), ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      LipschitzWith L W ∧ L < 1 ∧
      ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ frontier (jordanInterior H),
        z+ρ • W z ∈ jordanInterior H := by
  let K := frontier (jordanInterior H)
  have hK : IsCompact K := (isCompact_closure_jordanInterior H).of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨V, L, hs, hc, hV, htrans⟩ := exists_compact_transverse_field hf hK
    (fun z hz => ht z (hlevel hz))
  obtain ⟨U, hU, hKU, hside⟩ := regular_jordan_global_side H hf ht hlevel
  obtain ⟨δ, hδ, hdisp⟩ := uniform_transverse_displacement hf hs hK hU hKU htrans
  let ε : ℝ := min δ (1/(2*((L : ℝ)+1)))
  have hL0 : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεL : ε*(L : ℝ) < 1 := by
    have hh := (le_div_iff₀ (show 0 < 2*((L : ℝ)+1) by positivity)).mp
      (show ε ≤ 1/(2*((L : ℝ)+1)) from min_le_right _ _)
    nlinarith
  have hsmall : ‖ε‖₊*L < 1 := by
    change ‖ε‖*(L : ℝ) < 1
    simpa only [Real.norm_eq_abs, abs_of_pos hε] using hεL
  have hsmallneg : ‖-ε‖₊*L < 1 := by simpa only [nnnorm_neg] using hsmall
  have hr (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 1) : ρ*ε ∈ Ioc (0 : ℝ) δ :=
    ⟨mul_pos hρ.1 hε, (mul_le_of_le_one_left hε.le hρ.2).trans hεδ⟩
  rcases hside with hp | hm
  · refine ⟨(fun z => ε • V z), ‖ε‖₊*L,
      (contDiff_const (c := ε)).smul hs, hc.smul_left (f := fun _ : ℂ => ε),
      (lipschitzWith_smul ε).comp hV, hsmall, ?_⟩
    intro ρ hρ z hz
    have hh := hdisp z hz (ρ*ε) (hr ρ hρ)
    rw [smul_smul]
    exact hp _ hh.2.2.2 (by rw [← show f z = t from hlevel hz]; exact hh.2.1)
  · refine ⟨(fun z => (-ε) • V z), ‖-ε‖₊*L,
      (contDiff_const (c := -ε)).smul hs, hc.smul_left (f := fun _ : ℂ => -ε),
      (lipschitzWith_smul (-ε)).comp hV, hsmallneg, ?_⟩
    intro ρ hρ z hz
    have hh := hdisp z hz (ρ*ε) (hr ρ hρ)
    have hin := hm _ hh.2.2.1 (by rw [← show f z = t from hlevel hz]; exact hh.1)
    simpa only [smul_smul, mul_neg, neg_smul, smul_neg, sub_eq_add_neg] using hin
 theorem smoothRegularJordanCollars
    (hgreen : UnorientedFiniteCircleGreenFormula) :
    SmoothRegularJordanCollars := by
  intro H f t hf ht hlevel
  obtain ⟨γ, hγ⟩ := exists_positive_parametrization_of_regular_jordan_boundary
    hgreen H hf ht hlevel
  obtain ⟨V, L, hs, hc, hV, hL, hin⟩ := exists_small_inward_field H hf ht hlevel
  exact exists_inward_collar_of_field H hγ V hs hc hV hL hin
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CayleyHolomorphic ===
section
open Set Function Complex
noncomputable section
namespace CircleDomainRigidity
lemma differentiableAt_halfPlaneDisk {z : ℂ} (hz : z+I≠0) :
    DifferentiableAt ℂ halfPlaneDisk z :=
  (differentiableAt_id.sub_const I).div (differentiableAt_id.add_const I) hz
lemma differentiableAt_diskHalfPlane {z : ℂ} (hz : z≠1) :
    DifferentiableAt ℂ diskHalfPlane z :=
  ((differentiableAt_const I).mul ((differentiableAt_const 1).add differentiableAt_id)).div
    ((differentiableAt_const 1).sub differentiableAt_id) (diskHalfPlane_den_ne_zero hz)
lemma diskHalfPlane_pos {w : ℂ} (hn : ‖w‖<1) : 0<(diskHalfPlane w).im := by
  have hw : w≠1 := by intro he; simp [he] at hn
  have hh : ‖halfPlaneDisk (diskHalfPlane w)‖<1 := by
    rw [halfPlaneDisk_diskHalfPlane hw]
    exact hn
  rw [halfPlaneDisk,norm_div] at hh
  have hb : ‖diskHalfPlane w-I‖<‖diskHalfPlane w+I‖ := by
    exact (div_lt_one (norm_pos_iff.mpr (diskHalfPlane_add_I_ne_zero hw))).mp hh
  have hs := halfPlaneDisk_normSq (diskHalfPlane w)
  simp only [←Complex.sq_norm] at hs
  nlinarith [norm_nonneg (diskHalfPlane w-I)]
lemma diskHalfPlane_real {w : ℂ} (hw : w≠1) (hn : ‖w‖=1) :
    (diskHalfPlane w).im=0 := by
  have hh : ‖halfPlaneDisk (diskHalfPlane w)‖=1 := by
    rw [halfPlaneDisk_diskHalfPlane hw,hn]
  rw [halfPlaneDisk,norm_div] at hh
  have hb : ‖diskHalfPlane w-I‖=‖diskHalfPlane w+I‖ := by
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (diskHalfPlane_add_I_ne_zero hw))).mp hh
  have hs := halfPlaneDisk_normSq (diskHalfPlane w)
  simp only [←Complex.sq_norm] at hs
  rw [hb] at hs
  linarith
lemma halfPlaneDisk_injOn_nonpole : InjOn halfPlaneDisk {z : ℂ | z+I≠0} := by
  intro z hz w hw he
  have hc := (div_eq_div_iff hz hw).mp he
  have h : (z-w)*(2*I)=0 := by
    calc
      _ = (z-I)*(w+I)-(w-I)*(z+I) := by ring
      _ = 0 := sub_eq_zero.mpr hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by simp))
lemma diskHalfPlane_injOn_nonpole : InjOn diskHalfPlane {z : ℂ | z≠1} := by
  intro z hz w hw he
  calc
    z = halfPlaneDisk (diskHalfPlane z) := (halfPlaneDisk_diskHalfPlane hz).symm
    _ = halfPlaneDisk (diskHalfPlane w) := congrArg halfPlaneDisk he
    _ = w := halfPlaneDisk_diskHalfPlane hw
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.HolomorphicAcrossRealAxis ===
section
open Set Complex MeasureTheory
open scoped Interval Topology
noncomputable section
namespace CircleDomainRigidity
private def rectangleFlux (f : ℂ → ℂ) (a b u v : ℝ) : ℂ :=
  (∫ x in a..b, f (x+u*I)) - (∫ x in a..b, f (x+v*I)) +
    I • (∫ y in u..v, f (b+y*I)) - I • (∫ y in u..v, f (a+y*I))
private lemma rectangleFlux_one_side {f : ℂ → ℂ} {a b u v : ℝ}
    (hc : ContinuousOn f (uIcc a b ×ℂ uIcc u v))
    (hd : ∀ z ∈ uIcc a b ×ℂ uIcc u v, z.im≠0 → DifferentiableAt ℂ f z)
    (hs : (0≤u ∧ 0≤v) ∨ (u≤0 ∧ v≤0)) : rectangleFlux f a b u v=0 := by
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (⟨a,u⟩ : ℂ) (⟨b,v⟩ : ℂ) hc
  intro z hz
  have hz' : z ∈ uIcc a b ×ℂ uIcc u v :=
    ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
  apply (hd z hz' ?_).differentiableWithinAt
  rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ne_of_gt (lt_of_le_of_lt (le_min hu hv) hz.2.1)
  · exact ne_of_lt (lt_of_lt_of_le hz.2.2 (max_le hu hv))
private lemma vertical_integrable {f : ℂ → ℂ} {a b u v x : ℝ}
    (hc : ContinuousOn f (uIcc a b ×ℂ uIcc u v)) (hx : x∈uIcc a b) :
    IntervalIntegrable (fun y : ℝ => f (x+y*I)) volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply hc.comp (by fun_prop)
  intro y hy
  simpa only [mem_reProdIm,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,
    I_im,zero_mul,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add] using And.intro hx hy
private lemma rectangleFlux_split {f : ℂ → ℂ} {a b u v t : ℝ}
    (hc : ContinuousOn f (uIcc a b ×ℂ uIcc u v)) (ht : t∈uIcc u v) :
    rectangleFlux f a b u v=rectangleFlux f a b u t+rectangleFlux f a b t v := by
  have hc₁ : ContinuousOn f (uIcc a b ×ℂ uIcc u t) :=
    hc.mono (fun _ hz => ⟨hz.1,uIcc_subset_uIcc_left ht hz.2⟩)
  have hc₂ : ContinuousOn f (uIcc a b ×ℂ uIcc t v) :=
    hc.mono (fun _ hz => ⟨hz.1,uIcc_subset_uIcc_right ht hz.2⟩)
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (vertical_integrable hc₁ (left_mem_uIcc : a∈uIcc a b))
    (vertical_integrable hc₂ (left_mem_uIcc : a∈uIcc a b))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (vertical_integrable hc₁ (right_mem_uIcc : b∈uIcc a b))
    (vertical_integrable hc₂ (right_mem_uIcc : b∈uIcc a b))
  dsimp only [rectangleFlux]
  rw [←ha,←hb,smul_add,smul_add]
  abel
private lemma rectangleFlux_off_real {f : ℂ → ℂ} {a b u v : ℝ}
    (hc : ContinuousOn f (uIcc a b ×ℂ uIcc u v))
    (hd : ∀z∈uIcc a b ×ℂ uIcc u v,z.im≠0 → DifferentiableAt ℂ f z) :
    rectangleFlux f a b u v=0 := by
  have hsplit (ht : 0∈uIcc u v)
      (hs₁ : (0≤u ∧ 0≤(0:ℝ)) ∨ (u≤0 ∧ (0:ℝ)≤0))
      (hs₂ : ((0:ℝ)≤0 ∧ 0≤v) ∨ ((0:ℝ)≤0 ∧ v≤0)) :
      rectangleFlux f a b u v=0 := by
    have hsub₁ : uIcc a b ×ℂ uIcc u 0 ⊆ uIcc a b ×ℂ uIcc u v :=
      fun _ hz => ⟨hz.1,uIcc_subset_uIcc_left ht hz.2⟩
    have hsub₂ : uIcc a b ×ℂ uIcc 0 v ⊆ uIcc a b ×ℂ uIcc u v :=
      fun _ hz => ⟨hz.1,uIcc_subset_uIcc_right ht hz.2⟩
    rw [rectangleFlux_split hc ht,
      rectangleFlux_one_side (hc.mono hsub₁) (fun z hz => hd z (hsub₁ hz)) hs₁,
      rectangleFlux_one_side (hc.mono hsub₂) (fun z hz => hd z (hsub₂ hz)) hs₂,add_zero]
  rcases le_total u 0 with hu|hu <;> rcases le_total 0 v with hv|hv
  · exact hsplit (mem_uIcc_of_le hu hv) (Or.inr ⟨hu,le_rfl⟩) (Or.inl ⟨le_rfl,hv⟩)
  · exact rectangleFlux_one_side hc hd (Or.inr ⟨hu,hv⟩)
  · exact rectangleFlux_one_side hc hd (Or.inl ⟨hu,hv⟩)
  · exact hsplit (mem_uIcc_of_ge hv hu) (Or.inl ⟨hu,le_rfl⟩) (Or.inr ⟨le_rfl,hv⟩)
lemma differentiableOn_of_continuousOn_off_real {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀z∈U,z.im≠0 → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_,hc⟩
  intro z w hrect
  rw [←add_eq_zero_iff_eq_neg,Complex.wedgeIntegral_add_wedgeIntegral_eq]
  exact rectangleFlux_off_real (hc.mono hrect) (fun p hp => hd p (hrect hp))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SchwarzReflection ===
section
open Set Function Complex Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
public def schwarzReflect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0≤z.im then f z else conj (f (conj z))
lemma schwarzReflect_eq {f : ℂ → ℂ} {z : ℂ} (hz : 0≤z.im) :
    schwarzReflect f z=f z := if_pos hz
lemma continuousOn_schwarzReflect {U : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0) : ContinuousOn (schwarzReflect f) U := by
  have hg : ContinuousOn (fun z => conj (f (conj z))) (U∩{z : ℂ | z.im≤0}) := by
    apply continuous_conj.comp_continuousOn
    apply hc.comp continuous_conj.continuousOn
    intro z hz
    exact ⟨hs z hz.1,by simpa only [mem_ofPred_eq,conj_im,neg_nonneg] using hz.2⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_if_le continuous_const (continuous_im.comp continuous_subtype_val)
  · exact hc.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  · exact hg.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  · intro z hz
    have hz0 : (z : ℂ).im=0 := hz.symm
    rw [(conj_eq_iff_im.mpr hz0),conj_eq_iff_im.mpr (hr z z.property hz0)]
lemma differentiableOn_schwarzReflect {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hr : ∀z∈U,z.im=0 → (f z).im=0) : DifferentiableOn ℂ (schwarzReflect f) U := by
  apply differentiableOn_of_continuousOn_off_real hU (continuousOn_schwarzReflect hs hc hr)
  intro z hz hn
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have heq : schwarzReflect f =ᶠ[𝓝 z] fun w => conj (f (conj w)) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
      exact if_neg (not_le_of_gt hw)
    apply heq.differentiableAt_iff.mpr
    apply differentiableAt_conj_conj_iff.mpr
    exact hd (conj z) (hs z hz) (by simpa only [conj_im,neg_pos] using hneg)
  · have heq : schwarzReflect f =ᶠ[𝓝 z] f := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hpos] with w hw
      exact if_pos hw.le
    exact heq.differentiableAt_iff.mpr (hd z hz hpos)
lemma schwarzReflect_conj {U : Set ℂ} {f : ℂ → ℂ}
    (hr : ∀z∈U,z.im=0 → (f z).im=0) {z : ℂ} (hz : z∈U) :
    schwarzReflect f (conj z)=conj (schwarzReflect f z) := by
  by_cases hp : 0<z.im
  · simp [schwarzReflect,conj_im,hp.le,not_le_of_gt (neg_neg_of_pos hp)]
  · by_cases hn : z.im<0
    · simp [schwarzReflect,conj_im,hn.le,not_le_of_gt hn]
    · have hz0 : z.im=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      rw [conj_eq_iff_im.mpr hz0,schwarzReflect_eq hz0.ge,
        conj_eq_iff_im.mpr (hr z hz hz0)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SchwarzReflectionInjective ===
section
open Set Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma schwarzReflect_upper_iff {U : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀z∈U,conj z∈U)
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) {z : ℂ} (hz : z∈U) :
    0≤(schwarzReflect f z).im ↔ 0≤z.im := by
  by_cases h : 0≤z.im
  · rw [schwarzReflect_eq h]
    refine iff_of_true ?_ h
    rcases eq_or_lt_of_le h with he|he
    · exact (hr z hz he.symm).ge
    · exact (hp z hz he).le
  · have hn : z.im<0 := lt_of_not_ge h
    have hc : 0<(f (conj z)).im := hp (conj z) (hs z hz) (by simpa using neg_pos.mpr hn)
    simp only [schwarzReflect,if_neg h,conj_im,neg_nonneg]
    exact iff_of_false (not_le_of_gt hc) h
lemma injOn_schwarzReflect {U : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀z∈U,conj z∈U)
    (hi : InjOn f (U∩{z : ℂ | 0≤z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) : InjOn (schwarzReflect f) U := by
  intro z hz w hw he
  have hside : (0≤z.im) ↔ (0≤w.im) := by
    rw [←schwarzReflect_upper_iff hs hr hp hz,←schwarzReflect_upper_iff hs hr hp hw,he]
  by_cases hzu : 0≤z.im
  · have hwu := hside.mp hzu
    rw [schwarzReflect_eq hzu,schwarzReflect_eq hwu] at he
    exact hi ⟨hz,hzu⟩ ⟨hw,hwu⟩ he
  · have hwu : ¬0≤w.im := fun h => hzu (hside.mpr h)
    have hzcu : 0≤(conj z).im := by simpa only [conj_im,neg_nonneg] using (lt_of_not_ge hzu).le
    have hwcu : 0≤(conj w).im := by simpa only [conj_im,neg_nonneg] using (lt_of_not_ge hwu).le
    simp only [schwarzReflect,if_neg hzu,if_neg hwu] at he
    have he' : f (conj z)=f (conj w) := (starRingEnd ℂ).injective he
    have hzw := hi ⟨hs z hz,hzcu⟩ ⟨hs w hw,hwcu⟩ he'
    simpa only [map_star,starRingEnd_apply,star_star] using congrArg conj hzw
lemma schwarzReflect_deriv_ne_zero {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hi : InjOn f (U∩{z : ℂ | 0≤z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) :
    ∀z∈U,deriv (schwarzReflect f) z≠0 :=
  fun _ hz => holomorphicInjOn_deriv_ne_zero hU
    (differentiableOn_schwarzReflect hU hs hc hd hr) (injOn_schwarzReflect hs hi hr hp) hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CircleSchwarzReflection ===
section
open Set Function Metric Filter Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma exists_local_circle_reflection {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hcircle : ∀z∈U,z.im=0 → ‖f z‖=1)
    (hpole : ∀z∈U,0≤z.im → f z≠1)
    {a : ℂ} (ha : a∈U) (ha0 : a.im=0) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ a∈V ∧ V⊆U ∧
      DifferentiableOn ℂ F V ∧ EqOn F f (V∩{z : ℂ | 0≤z.im}) := by
  let g : ℂ → ℂ := fun z => diskHalfPlane (f z)
  have hgc : ContinuousOn g (U∩{z : ℂ | 0≤z.im}) :=
    continuousOn_diskHalfPlane.comp hc (fun z hz => hpole z hz.1 hz.2)
  have hgd : ∀z∈U,0<z.im → DifferentiableAt ℂ g z := by
    intro z hz hz0
    exact (differentiableAt_diskHalfPlane (hpole z hz hz0.le)).comp z (hd z hz hz0)
  have hgr : ∀z∈U,z.im=0 → (g z).im=0 := by
    intro z hz hz0
    exact diskHalfPlane_real (hpole z hz hz0.ge) (hcircle z hz hz0)
  let H := schwarzReflect g
  have hHc : ContinuousOn H U := continuousOn_schwarzReflect hs hgc hgr
  have hHd : DifferentiableOn ℂ H U := differentiableOn_schwarzReflect hU hs hgc hgd hgr
  have hHa : H a+I≠0 := by
    change schwarzReflect g a+I≠0
    rw [schwarzReflect_eq ha0.ge]
    exact diskHalfPlane_add_I_ne_zero (hpole a ha ha0.ge)
  have hnbhd : U∩{z : ℂ | H z+I≠0} ∈ 𝓝 a := by
    apply inter_mem (hU.mem_nhds ha)
    exact ((hHc.continuousAt (hU.mem_nhds ha)).add_const I).eventually
      (isOpen_ne |>.mem_nhds hHa)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  refine ⟨ball a ε,fun z => halfPlaneDisk (H z),isOpen_ball,mem_ball_self hε,
    fun z hz => (hball hz).1,?_,?_⟩
  · intro z hz
    exact ((differentiableAt_halfPlaneDisk (hball hz).2).comp z
      ((hHd z (hball hz).1).differentiableAt (hU.mem_nhds (hball hz).1))).differentiableWithinAt
  · intro z hz
    change halfPlaneDisk (schwarzReflect g z)=f z
    rw [schwarzReflect_eq hz.2]
    exact halfPlaneDisk_diskHalfPlane (hpole z (hball hz.1).1 hz.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RealPartBoundaryMaximum ===
section
open Set Function Filter Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma real_part_le_of_boundary_upper_limits {U : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hcompact : IsCompact (closure U))
    (hboundary : (frontier U).Nonempty) (hd : DifferentiableOn ℂ f U)
    (hb : ∀p∈frontier U,∀ε:ℝ,0<ε →
      ∀ᶠ z in 𝓝[U] p,(f z).re<C+ε) : ∀z∈U,(f z).re≤C := by
  intro z hz
  by_contra hzC
  have hCz : C<(f z).re := lt_of_not_ge hzC
  let r : ℝ := (C+(f z).re)/2
  have hCr : C<r := by dsimp [r]; linarith
  have hrz : r<(f z).re := by dsimp [r]; linarith
  let S : Set ℂ := {w∈U | r≤(f w).re}
  have hzS : z∈S := ⟨hz,hrz.le⟩
  have hSU : S⊆U := fun _ hw => hw.1
  have hcl : closure S⊆U := by
    intro p hp
    by_contra hpU
    have hpbd : p∈frontier U := by
      rw [hU.frontier_eq]
      exact ⟨closure_mono hSU hp,hpU⟩
    have : NeBot (𝓝[S] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
    have he := (hb p hpbd ((r-C)/2) (by linarith)).filter_mono (nhdsWithin_mono p hSU)
    have hSmem : ∀ᶠ w in 𝓝[S] p,w∈S := self_mem_nhdsWithin
    obtain ⟨w,hw,hew⟩ := (hSmem.and he).exists
    have hwr : r≤(f w).re := hw.2
    linarith
  have hSc : IsCompact (closure S) := hcompact.of_isClosed_subset isClosed_closure (closure_mono hSU)
  have hcont : ContinuousOn (fun w => (f w).re) (closure S) :=
    continuous_re.comp_continuousOn (hd.continuousOn.mono hcl)
  obtain ⟨a,ha,hamax⟩ := hSc.exists_isMaxOn ⟨z,subset_closure hzS⟩ hcont
  have haU := hcl ha
  have hza : (f z).re≤(f a).re := hamax (subset_closure hzS)
  have hmax : IsMaxOn (fun w => (f w).re) U a := by
    intro w hw
    by_cases hwS : w∈S
    · exact hamax (subset_closure hwS)
    · have hwr : (f w).re<r := lt_of_not_ge (fun hrw => hwS ⟨hw,hrw⟩)
      exact hwr.le.trans (hrz.le.trans hza)
  have hexp : DifferentiableOn ℂ (fun w => exp (f w)) U :=
    differentiable_exp.comp_differentiableOn hd
  have hexpmax : IsMaxOn (norm ∘ fun w => exp (f w)) U a := by
    intro w hw
    change ‖exp (f w)‖≤‖exp (f a)‖
    simpa only [norm_exp] using Real.exp_le_exp.mpr (hmax hw)
  have hconst := norm_eqOn_of_isPreconnected_of_isMaxOn hconn hU hexp haU hexpmax
  have hre (w : ℂ) (hw : w∈U) : (f w).re=(f a).re := by
    apply Real.exp_injective
    simpa only [Function.comp_apply,Function.const_apply,norm_exp] using hconst hw
  obtain ⟨p,hp⟩ := hboundary
  have : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.mp hp.1
  have hgap : 0<((f a).re-C)/2 := by linarith
  have hUmem : ∀ᶠ w in 𝓝[U] p,w∈U := self_mem_nhdsWithin
  obtain ⟨w,hw,hwb⟩ := (hUmem.and (hb p hp _ hgap)).exists
  rw [hre w hw] at hwb
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskBarrier ===
section
open Set Function Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def semidiskBarrier (R : ℝ) (z : ℂ) : ℂ := (R : ℂ)/((R : ℂ)-z)-(R : ℂ)/((R : ℂ)+z)
lemma semidiskBarrier_den_ne_zero {R : ℝ} {z : ℂ} (hz : 0<z.im) :
    (R : ℂ)-z≠0 ∧ (R : ℂ)+z≠0 := by
  constructor <;> intro he
  · have hi := congrArg Complex.im he
    simp only [sub_im,ofReal_im,zero_im,zero_sub] at hi
    linarith
  · have hi := congrArg Complex.im he
    simp only [add_im,ofReal_im,zero_im,zero_add] at hi
    linarith
lemma differentiableAt_semidiskBarrier {R : ℝ} {z : ℂ}
    (hz₁ : (R : ℂ)-z≠0) (hz₂ : (R : ℂ)+z≠0) :
    DifferentiableAt ℂ (semidiskBarrier R) z :=
  ((differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) hz₁).sub
    ((differentiableAt_const _).div ((differentiableAt_const _).add differentiableAt_id) hz₂)
lemma semidiskBarrier_im (R : ℝ) (z : ℂ) :
    (semidiskBarrier R z).im=R*z.im/normSq ((R : ℂ)-z)+R*z.im/normSq ((R : ℂ)+z) := by
  simp only [semidiskBarrier,sub_im,div_im,ofReal_im,ofReal_re,zero_mul,
    sub_im,add_im,zero_sub,zero_add]
  ring
lemma semidiskBarrier_im_nonneg {R : ℝ} {z : ℂ} (hR : 0≤R) (hz : 0≤z.im) :
    0≤(semidiskBarrier R z).im := by
  rw [semidiskBarrier_im]
  exact add_nonneg (div_nonneg (mul_nonneg hR hz) (normSq_nonneg _))
    (div_nonneg (mul_nonneg hR hz) (normSq_nonneg _))
lemma semidiskBarrier_im_on_arc {R : ℝ} {z : ℂ} (hR : 0<R)
    (hz : 0<z.im) (hn : ‖z‖=R) : (semidiskBarrier R z).im=R/z.im := by
  have hcircle : z.re^2+z.im^2=R^2 := by
    calc
      _ = normSq z := by simp only [normSq_apply,pow_two]
      _ = ‖z‖^2 := normSq_eq_norm_sq z
      _ = R^2 := by rw [hn]
  have hm : normSq ((R : ℂ)-z)=2*R*(R-z.re) := by
    simp only [normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im]
    nlinarith
  have hp : normSq ((R : ℂ)+z)=2*R*(R+z.re) := by
    simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im]
    nlinarith
  have hsum : normSq ((R : ℂ)-z)+normSq ((R : ℂ)+z)=4*R^2 := by rw [hm,hp];ring
  have hprod : normSq ((R : ℂ)-z)*normSq ((R : ℂ)+z)=4*R^2*z.im^2 := by
    rw [hm,hp]
    nlinarith [sq_nonneg (R*z.re),sq_nonneg (R*z.im)]
  have hd₁ : normSq ((R : ℂ)-z)≠0 := (normSq_pos.mpr (semidiskBarrier_den_ne_zero hz).1).ne'
  have hd₂ : normSq ((R : ℂ)+z)≠0 := (normSq_pos.mpr (semidiskBarrier_den_ne_zero hz).2).ne'
  rw [semidiskBarrier_im]
  calc
    _ = R*z.im*(normSq ((R : ℂ)-z)+normSq ((R : ℂ)+z))/
        (normSq ((R : ℂ)-z)*normSq ((R : ℂ)+z)) := by field_simp;ring
    _ = R/z.im := by rw [hsum,hprod];field_simp
lemma semidiskBarrier_im_ge_one_on_arc {R : ℝ} {z : ℂ} (hR : 0<R)
    (hz : 0<z.im) (hn : ‖z‖=R) : 1≤(semidiskBarrier R z).im := by
  rw [semidiskBarrier_im_on_arc hR hz hn]
  apply (one_le_div hz).mpr
  exact (im_le_norm z).trans_eq hn
lemma semidiskBarrier_im_le {R : ℝ} {z : ℂ} (hR : 0<R) (hz : 0≤z.im)
    (hn : ‖z‖≤R/2) : (semidiskBarrier R z).im≤8*z.im/R := by
  have h₁ : R/2≤‖(R : ℂ)-z‖ := by
    have h := norm_le_norm_sub_add (R : ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at h
    linarith
  have h₂ : R/2≤‖(R : ℂ)+z‖ := by
    have h := norm_le_norm_sub_add (R : ℂ) (-z)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_neg,sub_neg_eq_add] at h
    linarith
  have hsq₁ : R^2≤4*normSq ((R : ℂ)-z) := by rw [normSq_eq_norm_sq];nlinarith
  have hsq₂ : R^2≤4*normSq ((R : ℂ)+z) := by rw [normSq_eq_norm_sq];nlinarith
  have hp₁ : 0<normSq ((R : ℂ)-z) := by nlinarith [sq_pos_of_pos hR]
  have hp₂ : 0<normSq ((R : ℂ)+z) := by nlinarith [sq_pos_of_pos hR]
  have hb₁ : R*z.im/normSq ((R : ℂ)-z)≤4*z.im/R := by
    apply (div_le_div_iff₀ hp₁ hR).mpr
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hsq₁)]
  have hb₂ : R*z.im/normSq ((R : ℂ)+z)≤4*z.im/R := by
    apply (div_le_div_iff₀ hp₂ hR).mpr
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hsq₂)]
  rw [semidiskBarrier_im]
  calc
    _ ≤ 4*z.im/R+4*z.im/R := add_le_add hb₁ hb₂
    _ = 8*z.im/R := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.UpperSemidisk ===
section
open Set Function Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def upperSemidisk (R : ℝ) : Set ℂ := ball 0 R∩{z : ℂ | 0<z.im}
lemma upperSemidisk_open (R : ℝ) : IsOpen (upperSemidisk R) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
lemma upperSemidisk_convex (R : ℝ) : Convex ℝ (upperSemidisk R) :=
  (convex_ball 0 R).inter (convex_halfSpace_im_gt 0)
lemma upperSemidisk_nonempty {R : ℝ} (hR : 0<R) : (upperSemidisk R).Nonempty := by
  refine ⟨((R/2 : ℝ) : ℂ)*I,?_,?_⟩
  · rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    linarith
  · simpa only [mem_ofPred_eq,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,
      add_zero] using half_pos hR
lemma upperSemidisk_closure_subset (R : ℝ) :
    closure (upperSemidisk R) ⊆ closedBall 0 R∩{z : ℂ | 0≤z.im} := by
  apply closure_minimal
  · intro z hz
    exact ⟨ball_subset_closedBall hz.1,(show 0<z.im from hz.2).le⟩
  · exact isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
lemma upperSemidisk_compact_closure (R : ℝ) : IsCompact (closure (upperSemidisk R)) :=
  (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
    (fun _ hz => (upperSemidisk_closure_subset R hz).1)
lemma upperSemidisk_frontier_nonempty {R : ℝ} (hR : 0<R) :
    (frontier (upperSemidisk R)).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨upperSemidisk_nonempty hR,?_⟩
  intro he
  have hz : (0 : ℂ)∈upperSemidisk R := he.symm ▸ mem_univ _
  exact (lt_irrefl (0 : ℝ)) (by simpa only [upperSemidisk,mem_inter_iff,mem_ofPred_eq,zero_im] using hz.2)
lemma upperSemidisk_frontier_cases {R : ℝ} {p : ℂ} (hp : p∈frontier (upperSemidisk R)) :
    ‖p‖≤R ∧ 0≤p.im ∧ (‖p‖=R ∨ p.im=0) := by
  have hb := upperSemidisk_closure_subset R hp.1
  have hn : ‖p‖≤R := mem_closedBall_zero_iff.mp hb.1
  refine ⟨hn,hb.2,?_⟩
  by_cases he : ‖p‖=R
  · exact Or.inl he
  · right
    by_contra hi
    have hpU : p∈upperSemidisk R :=
      ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne hn he),(lt_of_le_of_ne hb.2 (Ne.symm hi))⟩
    exact hp.2 ((upperSemidisk_open R).interior_eq.symm ▸ hpU)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskBoundaryEstimate ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma imaginary_part_le_semidisk_barrier {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hM : 0≤M) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hbound : ∀z∈upperSemidisk R,(f z).im≤M)
    (hzero : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (f z).im) (𝓝[upperSemidisk R] p) (𝓝 0)) :
    ∀z∈upperSemidisk R,(f z).im≤M*(semidiskBarrier R z).im := by
  let g : ℂ → ℂ := fun z => -I*(f z-(M : ℂ)*semidiskBarrier R z)
  have hgre (z : ℂ) : (g z).re=(f z).im-M*(semidiskBarrier R z).im := by
    simp [g]
  have hgd : DifferentiableOn ℂ g (upperSemidisk R) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := semidiskBarrier_den_ne_zero hz.2
    exact (((hd z hz).differentiableAt ((upperSemidisk_open R).mem_nhds hz)).sub
      ((differentiableAt_semidiskBarrier h₁ h₂).const_mul (M : ℂ))).const_mul (-I)
      |>.differentiableWithinAt
  have hmax := real_part_le_of_boundary_upper_limits (upperSemidisk_open R)
    (upperSemidisk_convex R).isPreconnected (upperSemidisk_compact_closure R)
    (upperSemidisk_frontier_nonempty hR) hgd (C := 0) ?_
  · intro z hz
    have h := hmax z hz
    rw [hgre] at h
    linarith
  · intro p hp ε hε
    obtain ⟨hn,hp0,hcase⟩ := upperSemidisk_frontier_cases hp
    by_cases him : p.im=0
    · have ht := (hzero p hn him).eventually (gt_mem_nhds hε)
      have hmem : ∀ᶠ z in 𝓝[upperSemidisk R] p,z∈upperSemidisk R := self_mem_nhdsWithin
      filter_upwards [ht,hmem] with z hz hzu
      rw [hgre]
      have hb := semidiskBarrier_im_nonneg hR.le hzu.2.le
      nlinarith
    · have hpos : 0<p.im := lt_of_le_of_ne hp0 (Ne.symm him)
      have hnorm : ‖p‖=R := hcase.resolve_right him
      obtain ⟨h₁,h₂⟩ := semidiskBarrier_den_ne_zero hpos
      have hc : ContinuousAt (fun z : ℂ => (semidiskBarrier R z).im) p :=
        continuous_im.continuousAt.comp (differentiableAt_semidiskBarrier h₁ h₂).continuousAt
      have ht : Tendsto (fun z : ℂ => M-M*(semidiskBarrier R z).im)
          (𝓝[upperSemidisk R] p) (𝓝 (M-M*(semidiskBarrier R p).im)) :=
        ((continuousAt_const.sub (continuousAt_const.mul hc)).tendsto).mono_left nhdsWithin_le_nhds
      have hle : M-M*(semidiskBarrier R p).im≤0 := by
        have h := semidiskBarrier_im_ge_one_on_arc hR hpos hnorm
        nlinarith
      have he := ht.eventually (gt_mem_nhds (lt_of_le_of_lt hle hε))
      have hmem : ∀ᶠ z in 𝓝[upperSemidisk R] p,z∈upperSemidisk R := self_mem_nhdsWithin
      filter_upwards [he,hmem] with z hz hzu
      rw [hgre]
      have hb := hbound z hzu
      linarith
lemma imaginary_part_linear_boundary_bound {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hM : 0≤M) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hbound : ∀z∈upperSemidisk R,(f z).im≤M)
    (hzero : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (f z).im) (𝓝[upperSemidisk R] p) (𝓝 0))
    {z : ℂ} (hz : z∈upperSemidisk R) (hn : ‖z‖≤R/2) :
    (f z).im≤8*M/R*z.im := by
  calc
    _ ≤ M*(semidiskBarrier R z).im := imaginary_part_le_semidisk_barrier hR hM hd hbound hzero z hz
    _ ≤ M*(8*z.im/R) := mul_le_mul_of_nonneg_left (semidiskBarrier_im_le hR hz.2.le hn) hM
    _ = _ := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HalfPlaneDerivativeBound ===
section
open Set Function Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
public def upperHalfPlaneFractional (a w : ℂ) : ℂ := (w-a)/(w-conj a)
lemma upperHalfPlaneFractional_den {a w : ℂ} (ha : 0<a.im) (hw : 0<w.im) :
    w-conj a≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [sub_im,conj_im,zero_im] at hi
  linarith
lemma upperHalfPlaneFractional_norm_lt {a w : ℂ} (ha : 0<a.im) (hw : 0<w.im) :
    ‖upperHalfPlaneFractional a w‖<1 := by
  have hsq : ‖w-conj a‖^2-‖w-a‖^2=4*w.im*a.im := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,conj_re,conj_im]
    ring
  have hlt : ‖w-a‖<‖w-conj a‖ := by
    nlinarith [mul_pos hw ha,norm_nonneg (w-a),norm_nonneg (w-conj a)]
  rw [upperHalfPlaneFractional,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (upperHalfPlaneFractional_den ha hw))).mpr hlt
lemma upperHalfPlaneFractional_hasDerivAt {a w : ℂ} (ha : 0<a.im) (hw : 0<w.im) :
    HasDerivAt (upperHalfPlaneFractional a)
      ((a-conj a)/(w-conj a)^2) w := by
  have h : HasDerivAt (fun u : ℂ => (u-a)/(u-conj a))
      ((1*(w-conj a)-(w-a)*1)/(w-conj a)^2) w :=
    ((hasDerivAt_id w).sub_const a).div
      ((hasDerivAt_id w).sub_const (conj a)) (upperHalfPlaneFractional_den ha hw)
  have he : 1*(w-conj a)-(w-a)*1=a-conj a := by ring
  rw [he] at h
  exact h
lemma norm_sub_conj {a : ℂ} (ha : 0≤a.im) : ‖a-conj a‖=2*a.im := by
  have he : a-conj a=((2*a.im : ℝ) : ℂ)*I := by
    apply Complex.ext
    · simp
    · simp;ring
  rw [he,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) ha)]
lemma norm_deriv_le_of_mapsTo_upper {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hr : 0<r) (hd : DifferentiableOn ℂ f (ball z r))
    (hmap : ∀w∈ball z r,0<(f w).im) : ‖deriv f z‖≤2*(f z).im/r := by
  let a := f z
  have ha : 0<a.im := hmap z (mem_ball_self hr)
  let T : ℂ → ℂ := upperHalfPlaneFractional a ∘ f
  have hTd : DifferentiableOn ℂ T (ball z r) := by
    intro w hw
    exact ((upperHalfPlaneFractional_hasDerivAt ha (hmap w hw)).differentiableAt.comp w
      ((hd w hw).differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt
  have hT0 : T z=0 := by simp [T,upperHalfPlaneFractional,a]
  have hTm : MapsTo T (ball z r) (closedBall (T z) 1) := by
    intro w hw
    rw [hT0,mem_closedBall_zero_iff]
    exact (upperHalfPlaneFractional_norm_lt ha (hmap w hw)).le
  have hTder : HasDerivAt T (deriv f z/(a-conj a)) z := by
    have hc := (upperHalfPlaneFractional_hasDerivAt ha ha).comp z
      ((hd z (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have heq : (a - conj a) / (a - conj a) ^ 2 * deriv f z = deriv f z / (a - conj a) := by
      have hne := upperHalfPlaneFractional_den ha ha
      field_simp [hne]
    rwa [heq] at hc
  have hb := norm_deriv_le_div_of_mapsTo_ball hTd hTm hr
  rw [hTder.deriv,norm_div,norm_sub_conj ha.le] at hb
  have hmul := (div_le_div_iff₀ (by positivity : 0<2*a.im) hr).mp hb
  apply (le_div_iff₀ hr).mpr
  simpa only [one_mul] using hmul
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskDerivative ===
section
open Set Function Metric Filter Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma semidisk_derivative_bound {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hM : 0≤M) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hpos : ∀z∈upperSemidisk R,0<(f z).im)
    (hbound : ∀z∈upperSemidisk R,(f z).im≤M)
    (hzero : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (f z).im) (𝓝[upperSemidisk R] p) (𝓝 0))
    {z : ℂ} (hz : z∈upperSemidisk (R/4)) : ‖deriv f z‖≤32*M/R := by
  have hzn : ‖z‖<R/4 := mem_ball_zero_iff.mp hz.1
  have hzi : 0<z.im := hz.2
  have hzR : z∈upperSemidisk R := ⟨mem_ball_zero_iff.mpr (by linarith),hzi⟩
  have hsub : ball z (z.im/2) ⊆ upperSemidisk R := by
    intro w hw
    have hdw : ‖w-z‖<z.im/2 := by simpa only [mem_ball,dist_eq_norm] using hw
    have hn := norm_add_le (w-z) z
    rw [sub_add_cancel] at hn
    have hi := abs_im_le_norm (w-z)
    rw [sub_im] at hi
    have hil := im_le_norm z
    refine ⟨mem_ball_zero_iff.mpr (by linarith),?_⟩
    have hlow := neg_abs_le (w.im-z.im)
    change 0<w.im
    linarith
  have hs := norm_deriv_le_of_mapsTo_upper (half_pos hzi) (hd.mono hsub)
    (fun w hw => hpos w (hsub hw))
  have hb := imaginary_part_linear_boundary_bound hR hM hd hbound hzero hzR (by linarith)
  have hn : 2*(f z).im≤(32*M/R)*(z.im/2) := by
    calc
      _ ≤ 2*(8*M/R*z.im) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring
  exact hs.trans ((div_le_iff₀ (half_pos hzi)).mpr hn)
lemma semidisk_lipschitz {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hM : 0≤M) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hpos : ∀z∈upperSemidisk R,0<(f z).im)
    (hbound : ∀z∈upperSemidisk R,(f z).im≤M)
    (hzero : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (f z).im) (𝓝[upperSemidisk R] p) (𝓝 0)) :
    ∃K:NNReal,LipschitzOnWith K f (upperSemidisk (R/4)) := by
  let K : NNReal := ⟨32*M/R,div_nonneg (mul_nonneg (by norm_num) hM) hR.le⟩
  refine ⟨K,Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℂ) ?_ ?_
    (upperSemidisk_convex (R/4))⟩
  · intro z hz
    have hzn : ‖z‖<R/4 := mem_ball_zero_iff.mp hz.1
    exact (hd z ⟨mem_ball_zero_iff.mpr (by linarith),hz.2⟩).differentiableAt
      ((upperSemidisk_open R).mem_nhds ⟨mem_ball_zero_iff.mpr (by linarith),hz.2⟩)
  · intro z hz
    change ‖fderiv ℂ f z‖≤32*M/R
    rw [←norm_deriv_eq_norm_fderiv]
    exact semidisk_derivative_bound hR hM hd hpos hbound hzero hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskContinuousExtension ===
section
open Set Function Filter Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_continuous_extension_of_lipschitz {S : Set ℂ} {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzOnWith K f S) : ∃F:ℂ→ℂ,Continuous F ∧ EqOn F f S := by
  obtain ⟨u,hu,he_u⟩ := (reCLM.lipschitz.comp_lipschitzOnWith hf).extend_real
  obtain ⟨v,hv,he_v⟩ := (imCLM.lipschitz.comp_lipschitzOnWith hf).extend_real
  refine ⟨fun z => (u z : ℂ)+(v z : ℂ)*I,?_,?_⟩
  · exact (continuous_ofReal.comp hu.continuous).add
      ((continuous_ofReal.comp hv.continuous).mul_const I)
  · intro z hz
    have hu' : (f z).re=u z := he_u hz
    have hv' : (f z).im=v z := he_v hz
    change (u z : ℂ)+(v z : ℂ)*I=f z
    rw [←hu',←hv']
    exact re_add_im (f z)
lemma semidisk_continuous_extension {R M : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hM : 0≤M) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hpos : ∀z∈upperSemidisk R,0<(f z).im)
    (hbound : ∀z∈upperSemidisk R,(f z).im≤M)
    (hzero : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (f z).im) (𝓝[upperSemidisk R] p) (𝓝 0)) :
    ∃F:ℂ→ℂ,Continuous F ∧ EqOn F f (upperSemidisk (R/4)) := by
  obtain ⟨K,hK⟩ := semidisk_lipschitz hR hM hd hpos hbound hzero
  exact exists_continuous_extension_of_lipschitz hK
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskLogarithm ===
section
open Set Function Filter Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_semidisk_logarithm {R : ℝ} {f : ℂ → ℂ} (hR : 0<R)
    (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hn : ∀z∈upperSemidisk R,f z≠0) :
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g (upperSemidisk R) ∧
      (∀z∈upperSemidisk R,exp (I*g z)=f z) ∧
      (∀z∈upperSemidisk R,(g z).im= -Real.log ‖f z‖) := by
  have hU := upperSemidisk_open R
  have hsim : IsSimplyConnected (upperSemidisk R) := by
    let : ContractibleSpace (upperSemidisk R) :=
      (upperSemidisk_convex R).contractibleSpace (upperSemidisk_nonempty hR)
    change SimplyConnectedSpace (upperSemidisk R)
    infer_instance
  obtain ⟨L,hL,hLeq⟩ := exists_continuousOn_eqOn_exp_comp hsim hU hd.continuousOn
    (by rintro ⟨z,hz,he⟩;exact hn z hz he)
  have hLd : DifferentiableOn ℂ L (upperSemidisk R) := by
    intro z hz
    have heq : exp ∘ L =ᶠ[𝓝 z] f := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hLeq hw
    exact (HasDerivAt.of_comp_left (hL.continuousAt (hU.mem_nhds hz))
      (hasDerivAt_exp (L z)) ((hd z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      (exp_ne_zero _) heq).differentiableAt.differentiableWithinAt
  refine ⟨fun z => -I*L z,?_,?_,?_⟩
  · exact hLd.const_mul (-I)
  · intro z hz
    have he : I*(-I*L z)=L z := by rw [←mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
    rw [he]
    exact hLeq hz
  · intro z hz
    have he : exp (L z)=f z := hLeq hz
    have hnorm := congrArg norm he
    rw [norm_exp] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_exp] at hlog
    simpa only [neg_mul,neg_im,I_mul_im] using congrArg Neg.neg hlog
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SemidiskModulusExtension ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma mem_closure_upperSemidisk {R : ℝ} {p : ℂ} (hn : ‖p‖<R) (hi : 0≤p.im) :
    p∈closure (upperSemidisk R) := by
  have hp : p∈closure {z : ℂ | 0<z.im} := by
    rw [closure_setOfPred_lt_im]
    exact hi
  apply _root_.mem_closure_iff.mpr
  intro O hO hpO
  obtain ⟨w,hw,hwu⟩ := _root_.mem_closure_iff.mp hp (O∩ball 0 R) (hO.inter isOpen_ball)
    ⟨hpO,mem_ball_zero_iff.mpr hn⟩
  exact ⟨w,hw.1,hw.2,hwu⟩
lemma upperSemidisk_mono {R S : ℝ} (hRS : R≤S) : upperSemidisk R⊆upperSemidisk S :=
  fun _ hz => ⟨ball_subset_ball hRS hz.1,hz.2⟩
lemma exists_continuous_extension_of_modulus_trace {R c : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hc : 0<c) (hc1 : c≤1)
    (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hlower : ∀z∈upperSemidisk R,c≤‖f z‖)
    (hupper : ∀z∈upperSemidisk R,‖f z‖<1)
    (htrace : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1)) :
    ∃F:ℂ→ℂ,Continuous F ∧ EqOn F f (upperSemidisk (R/4)) ∧
      ∀p:ℂ,‖p‖<R/4 → p.im=0 → ‖F p‖=1 := by
  obtain ⟨g,hgd,hgexp,hgim⟩ := exists_semidisk_logarithm hR hd (fun z hz => by
    exact norm_pos_iff.mp (hc.trans_le (hlower z hz)))
  have hM : 0≤ -Real.log c := neg_nonneg.mpr (Real.log_nonpos hc.le hc1)
  have hgp : ∀z∈upperSemidisk R,0<(g z).im := by
    intro z hz
    rw [hgim z hz]
    exact neg_pos.mpr (Real.log_neg (hc.trans_le (hlower z hz)) (hupper z hz))
  have hgb : ∀z∈upperSemidisk R,(g z).im≤ -Real.log c := by
    intro z hz
    rw [hgim z hz]
    exact neg_le_neg (Real.log_le_log hc (hlower z hz))
  have hgt : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => (g z).im) (𝓝[upperSemidisk R] p) (𝓝 0) := by
    intro p hp hp0
    have ht := ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp
      (htrace p hp hp0)).neg
    simp only [Real.log_one,neg_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hgim z hz).symm
  obtain ⟨G,hGc,hGeq⟩ := semidisk_continuous_extension hR hM hgd hgp hgb hgt
  let F : ℂ → ℂ := fun z => exp (I*G z)
  have hFc : Continuous F := continuous_exp.comp (continuous_const.mul hGc)
  have hFeq : EqOn F f (upperSemidisk (R/4)) := by
    intro z hz
    change exp (I*G z)=f z
    rw [hGeq hz]
    exact hgexp z (upperSemidisk_mono (by linarith : R/4≤R) hz)
  refine ⟨F,hFc,hFeq,?_⟩
  intro p hp hp0
  have hpcl : p∈closure (upperSemidisk (R/4)) := mem_closure_upperSemidisk hp hp0.ge
  have : NeBot (𝓝[upperSemidisk (R/4)] p) := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have ht := (htrace p (by linarith) hp0).mono_left
    (nhdsWithin_mono p (upperSemidisk_mono (by linarith : R/4≤R)))
  have hF : Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk (R/4)] p) (𝓝 ‖F p‖) := by
    apply (hFc.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg norm (hFeq hz)
  exact tendsto_nhds_unique hF ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ModulusBoundaryContinuation ===
section
open Set Function Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma exists_holomorphic_continuation_of_modulus_trace {R c : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hc : 0<c) (hc1 : c≤1)
    (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hlower : ∀z∈upperSemidisk R,c≤‖f z‖)
    (hupper : ∀z∈upperSemidisk R,‖f z‖<1)
    (htrace : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 (R/4) ∧
      DifferentiableOn ℂ F V ∧ EqOn F f (V∩{z : ℂ | 0<z.im}) := by
  obtain ⟨F,hFc,hFeq,hFn⟩ := exists_continuous_extension_of_modulus_trace
    hR hc hc1 hd hlower hupper htrace
  have hFn0 : ‖F 0‖=1 := hFn 0 (by simpa using (show 0<R/4 by positivity)) (by simp)
  let a : ℂ := -conj (F 0)
  have ha : ‖a‖=1 := by simpa only [a,norm_neg,norm_conj] using hFn0
  have ha0 : a≠0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have hval : a*F 0 = -1 := by
    dsimp only [a]
    rw [neg_mul,←normSq_eq_conj_mul_self,normSq_eq_norm_sq,hFn0]
    norm_num
  let q : ℂ → ℂ := fun z => a*F z
  have hqc : Continuous q := continuous_const.mul hFc
  have hq0 : q 0≠1 := by change a*F 0≠1;rw [hval];norm_num
  have hnb : ball (0:ℂ) (R/4)∩{z : ℂ | q z≠1} ∈ 𝓝 (0:ℂ) :=
    inter_mem (ball_mem_nhds _ (by positivity))
      (hqc.continuousAt.eventually (isOpen_ne.mem_nhds hq0))
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hnb
  let U := ball (0:ℂ) r
  have hU : IsOpen U := isOpen_ball
  have hs : ∀z∈U,conj z∈U := by
    intro z hz
    simpa only [U,mem_ball_zero_iff,norm_conj] using hz
  have hqd : ∀z∈U,0<z.im → DifferentiableAt ℂ q z := by
    intro z hz hz0
    have hzS : z∈upperSemidisk (R/4) := ⟨(hrsub hz).1,hz0⟩
    have heq : F =ᶠ[𝓝 z] f := by
      filter_upwards [(upperSemidisk_open (R/4)).mem_nhds hzS] with w hw
      exact hFeq hw
    have hzR := upperSemidisk_mono (by linarith : R/4≤R) hzS
    exact (heq.differentiableAt_iff.mpr
      ((hd z hzR).differentiableAt ((upperSemidisk_open R).mem_nhds hzR))).const_mul a
  have hqr : ∀z∈U,z.im=0 → ‖q z‖=1 := by
    intro z hz hz0
    change ‖a*F z‖=1
    rw [norm_mul,ha,hFn z (mem_ball_zero_iff.mp (hrsub hz).1) hz0,one_mul]
  have hqp : ∀z∈U,0≤z.im → q z≠1 := fun z hz _ => (hrsub hz).2
  obtain ⟨V,H,hV,h0,hVU,hHd,hHeq⟩ := exists_local_circle_reflection hU hs hqc.continuousOn
    hqd hqr hqp (mem_ball_self hr) (by simp)
  refine ⟨V,fun z => a⁻¹*H z,hV,h0,fun z hz => (hrsub (hVU hz)).1,
    hHd.const_mul _,?_⟩
  intro z hz
  change a⁻¹*H z=f z
  rw [hHeq ⟨hz.1,(show 0<z.im from hz.2).le⟩]
  change a⁻¹*(a*F z)=f z
  rw [←mul_assoc,inv_mul_cancel₀ ha0,one_mul]
  exact hFeq ⟨(hrsub (hVU hz.1)).1,hz.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.LocalModulusContinuation ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_local_holomorphic_continuation_of_modulus_trace {R : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hupper : ∀z∈upperSemidisk R,‖f z‖<1)
    (htrace : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ EqOn F f (V∩{z : ℂ | 0<z.im}) := by
  have ht := htrace 0 (by simpa using hR.le) (by simp)
  have he : ∀ᶠ z in 𝓝[upperSemidisk R] (0:ℂ),(1/2:ℝ)<‖f z‖ :=
    ht.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let r := min R δ/2
  have hr : 0<r := by dsimp [r];positivity
  have hrR : r≤R := by dsimp [r];nlinarith [min_le_left R δ]
  have hrδ : r<δ := by dsimp [r];nlinarith [min_le_right R δ]
  have hlower : ∀z∈upperSemidisk r,(1/2:ℝ)≤‖f z‖ := by
    intro z hz
    apply le_of_lt
    apply hδbound
    · simpa only [dist_zero_right] using (mem_ball_zero_iff.mp hz.1).trans hrδ
    · exact upperSemidisk_mono hrR hz
  have htr : ∀p:ℂ,‖p‖≤r → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk r] p) (𝓝 1) := by
    intro p hp hp0
    exact (htrace p (hp.trans hrR) hp0).mono_left
      (nhdsWithin_mono p (upperSemidisk_mono hrR))
  obtain ⟨V,F,hV,h0,hVr,hFd,hFe⟩ := exists_holomorphic_continuation_of_modulus_trace
    hr (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1)
    (hd.mono (upperSemidisk_mono hrR)) hlower
    (fun z hz => hupper z (upperSemidisk_mono hrR hz)) htr
  exact ⟨V,F,hV,h0,hVr.trans (ball_subset_ball (by linarith)),hFd,hFe⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ProperBoundaryApproach ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma tendsto_frontier_of_inverse {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {U : Set X} {V : Set Y} {f : X → Y} {fi : Y → X} {p : X}
    (hV : IsOpen V) (hm : MapsTo f U V) (him : MapsTo fi V U)
    (hic : ContinuousOn fi V) (hl : ∀x∈U,fi (f x)=x) (hp : p∉U) :
    Tendsto f (𝓝[U] p) (𝓝ˢ (frontier V)) := by
  apply Filter.tendsto_def.mpr
  intro A hA
  obtain ⟨O,hO,hFO,hOA⟩ := mem_nhdsSet_iff_exists.mp hA
  let K := closure V ∩ Oᶜ
  have hKc : IsCompact K := (isClosed_closure.inter hO.isClosed_compl).isCompact
  have hKV : K⊆V := by
    intro y hy
    by_contra hyV
    have hyF : y∈frontier V := by
      rw [frontier, hV.interior_eq]
      exact ⟨hy.1,hyV⟩
    exact hy.2 (hFO hyF)
  have hIc : IsCompact (fi '' K) := hKc.image_of_continuousOn (hic.mono hKV)
  have hpI : p∉fi '' K := by
    rintro ⟨y,hy,rfl⟩
    exact hp (him (hKV hy))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hIc.isClosed.isOpen_compl.mem_nhds hpI)] with x hx hxI
  apply hOA
  by_contra hfx
  apply hxI
  refine ⟨f x,⟨subset_closure (hm hx),hfx⟩,hl x hx⟩
lemma tendsto_of_constant_on_set {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : Set X} {g : X → Y} {b : Y}
    (hc : ∀x∈S,ContinuousAt g x) (he : ∀x∈S,g x=b) :
    Tendsto g (𝓝ˢ S) (𝓝 b) := by
  apply Filter.tendsto_def.mpr
  intro A hA
  apply mem_nhdsSet_iff_forall.mpr
  intro x hx
  have ht := (hc x hx).tendsto
  rw [he x hx] at ht
  exact ht hA
lemma tendsto_boundary_value_of_inverse {X Y Z : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [TopologicalSpace Z]
    {U : Set X} {V : Set Y} {f : X → Y} {fi : Y → X} {p : X}
    {g : Y → Z} {b : Z}
    (hV : IsOpen V) (hm : MapsTo f U V) (him : MapsTo fi V U)
    (hic : ContinuousOn fi V) (hl : ∀x∈U,fi (f x)=x) (hp : p∉U)
    (hgc : ∀y∈frontier V,ContinuousAt g y) (hgb : ∀y∈frontier V,g y=b) :
    Tendsto (g ∘ f) (𝓝[U] p) (𝓝 b) :=
  (tendsto_of_constant_on_set hgc hgb).comp
    (tendsto_frontier_of_inverse hV hm him hic hl hp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteLiftConformal ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma conformalEquivalence_finiteLift {U V : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V) :
    IsConformalEquivalence (extendAtInfinity f)
      (((↑) : ℂ → Sphere) '' U) (((↑) : ℂ → Sphere) '' V) := by
  have hconf : IsConformalOn (extendAtInfinity f) (((↑) : ℂ → Sphere) '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact isConformalAt_extendAtInfinity_coe
      ((hf z hz).differentiableAt (hU.mem_nhds hz))
      (holomorphicInjOn_deriv_ne_zero hU hf hbij.injOn hz)
  have hi : InjOn (extendAtInfinity f) (((↑) : ℂ → Sphere) '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have hxy : f x=f y := OnePoint.coe_injective he
    exact congrArg ((↑) : ℂ → Sphere) (hbij.injOn hx hy hxy)
  have himage : extendAtInfinity f '' (((↑) : ℂ → Sphere) '' U) =
      ((↑) : ℂ → Sphere) '' V := by
    calc
      _ = ((↑) : ℂ → Sphere) '' (f '' U) := by
        rw [image_image,image_image]
        rfl
      _ = _ := by rw [hbij.image_eq]
  simpa only [himage] using isConformalEquivalence_of_injOn hconf
    (OnePoint.isOpen_image_coe.mpr hU) hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanExteriorDiskChart ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma isSimplyConnected_sphere_jordan_exterior (H : ℂ ≃ₜ ℂ) :
    IsSimplyConnected (closedTerminalCap H)ᶜ := by
  let e : Sphere ≃ₜ Sphere := H.onePointCongr.symm.trans CannonMobius.inversion
  have hpre : e ⁻¹' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (closedTerminalCap H)ᶜ := by
    change H.onePointCongr.symm ⁻¹' (CannonMobius.inversion ⁻¹'
      (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1)) = _
    rw [inversion_preimage_unitDisk,preimage_compl,← H.onePointCongr.image_eq_preimage_symm]
    congr 1
    simp only [closedTerminalCap,closure_jordanInterior,image_image,
      Homeomorph.onePointCongr_apply,OnePoint.map_some]
  have hball : IsSimplyConnected (ball (0 : ℂ) 1) := by
    let : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr zero_lt_one)
    change SimplyConnectedSpace (ball (0 : ℂ) 1)
    infer_instance
  rw [← hpre]
  exact e.isSimplyConnected_preimage.mpr
    (OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mpr hball)
lemma finite_chart_simplyConnected {S : Set Sphere} (hS : IsSimplyConnected S)
    (hi : ∞ ∉ S) : IsSimplyConnected (((↑) : ℂ → Sphere) ⁻¹' S) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mp
  rw [image_preimage_eq_of_subset]
  · exact hS
  · intro x hx
    cases x using OnePoint.rec with
    | infty => exact (hi hx).elim
    | coe z => exact ⟨z,rfl⟩
lemma finite_chart_proper_of_complement_nontrivial {S : Set Sphere}
    (hS : Sᶜ.Nontrivial) : ((↑) : ℂ → Sphere) ⁻¹' S ≠ univ := by
  intro he
  have hsub : Sᶜ ⊆ {∞} := by
    intro x hx
    cases x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : z ∈ ((↑) : ℂ → Sphere) ⁻¹' S := he.symm ▸ mem_univ z
      exact (hx hz).elim
  exact hS.not_subsingleton (fun _ hx _ hy => (mem_singleton_iff.mp (hsub hx)).trans (mem_singleton_iff.mp (hsub hy)).symm)
public def jordanExteriorPlane (H : ℂ ≃ₜ ℂ) : Set ℂ :=
  ((↑) : ℂ → Sphere) ⁻¹'
    (pointToInfinity ((H 0 : ℂ) : Sphere) '' (closedTerminalCap H)ᶜ)
lemma jordan_exterior_plane_data (H : ℂ ≃ₜ ℂ) :
    IsOpen (jordanExteriorPlane H) ∧ IsSimplyConnected (jordanExteriorPlane H) ∧
      jordanExteriorPlane H ≠ univ ∧ (0 : ℂ) ∈ jordanExteriorPlane H := by
  let N := pointToInfinity ((H 0 : ℂ) : Sphere)
  have hcenter : ((H 0 : ℂ) : Sphere) ∈ closedTerminalCap H := by
    refine ⟨H 0,?_,rfl⟩
    rw [closure_jordanInterior]
    exact ⟨0,by simp,rfl⟩
  have hno : ∞ ∉ N '' (closedTerminalCap H)ᶜ := by
    rintro ⟨p,hp,he⟩
    have heq : p=((H 0 : ℂ) : Sphere) := N.injective
      (he.trans (pointToInfinity_apply_self _).symm)
    exact hp (heq.symm ▸ hcenter)
  have hnon : (N '' (closedTerminalCap H)ᶜ)ᶜ.Nontrivial := by
    rw [← N.image_compl,compl_compl]
    exact (nontrivial_closedTerminalCap H).image N.injective
  refine ⟨(N.isOpenMap _ (isCompact_closedTerminalCap H).isClosed.isOpen_compl).preimage
    OnePoint.continuous_coe, finite_chart_simplyConnected
      (N.isSimplyConnected_image.mpr (isSimplyConnected_sphere_jordan_exterior H)) hno,
    finite_chart_proper_of_complement_nontrivial hnon,?_⟩
  change ((0 : ℂ) : Sphere) ∈ N '' (closedTerminalCap H)ᶜ
  refine ⟨∞,?_,?_⟩
  · rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  · change CannonMobius.inversion (affineSphere 1 (-(H 0)) one_ne_zero ∞) = ((0 : ℂ) : Sphere)
    exact CannonMobius.inv_infty
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.HurwitzZeroFreeProof ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem nonzero_limit_center_of_nonzero_circle
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (sphere c r))
    (hF : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball c r) ∧
      ∀ z ∈ closedBall c r, F n z ≠ 0)
    (hlim : TendstoUniformlyOn F f atTop (sphere c r))
    (hcenter : Tendsto (fun n => F n c) atTop (𝓝 (f c)))
    (hboundary : ∀ z ∈ sphere c r, f z ≠ 0) : f c ≠ 0 := by
  intro hz
  obtain ⟨a,ha,hbound⟩ := (isCompact_sphere c r).exists_forall_le' hcont.norm
    (fun z hz => norm_pos_iff.mpr (hboundary z hz))
  have hu := Metric.tendstoUniformlyOn_iff.mp hlim (a/2) (half_pos ha)
  have hs : ∀ᶠ n in atTop, ‖F n c‖ < a/2 := by
    have ht := hcenter.norm
    rw [hz,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos ha))
  obtain ⟨n,hn,hu,hs⟩ := (hF.and (hu.and hs)).exists
  have hnz := hn.2 c (mem_closedBall_self hr.le)
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball c r) :=
    hn.1.inv (fun z hz => hn.2 z (closure_ball_subset_closedBall hz))
  have hmax : ‖(F n c)⁻¹‖ ≤ (a/2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (by
      intro z hz
      rw [frontier_ball c hr.ne'] at hz
      have he := hu z hz
      have hb := hbound z hz
      have hlo : a/2 ≤ ‖F n z‖ := by
        have hd := norm_le_norm_add_norm_sub (F n z) (f z)
        rw [← dist_eq_norm,dist_comm (F n z)] at hd
        linarith
      rw [norm_inv]
      exact (inv_le_inv₀ (norm_pos_iff.mpr (hn.2 z (sphere_subset_closedBall hz)))
        (half_pos ha)).mpr hlo)
      (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hmax
  have hlo := (inv_le_inv₀ (norm_pos_iff.mpr hnz) (half_pos ha)).mp hmax
  exact (not_lt_of_ge hlo) hs
 theorem hurwitzZeroFreeLimit : HurwitzZeroFreeLimit := by
  intro D F f hD hconn hF hlim
  have hd : DifferentiableOn ℂ f D := hlim.differentiableOn (hF.mono (fun _ h => h.1)) hD
  have ha := hd.analyticOnNhd hD
  by_cases hzall : ∀ z ∈ D, f z = 0
  · exact Or.inl hzall
  right
  intro c hc hz
  have hn : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
    rcases (ha c hc).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · exact (hzall (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hc he)).elim
    · exact hn
  obtain ⟨ε,hε,hεn⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hD c hc
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  have hrε : r < ε := by dsimp [r]; have := min_le_left ε δ; linarith
  have hrδ : r < δ := by dsimp [r]; have := min_le_right ε δ; linarith
  have hbD : closedBall c r ⊆ D := fun z hz => hδD (closedBall_subset_ball hrδ hz)
  have hnz : ∀ z ∈ sphere c r, f z ≠ 0 := by
    intro z hz
    apply hεn
    refine ⟨closedBall_subset_ball hrε (sphere_subset_closedBall hz),?_⟩
    change z ≠ c
    intro he
    have hh := mem_sphere.mp hz
    rw [he,dist_self] at hh
    exact hr.ne' hh.symm
  have hfseq : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball c r) ∧
      ∀ z ∈ closedBall c r, F n z ≠ 0 := hF.mono (fun n hn =>
    ⟨DiffContOnCl.mk_ball (hn.1.mono (ball_subset_closedBall.trans hbD))
      (hn.1.continuousOn.mono hbD),fun z hz => hn.2 z (hbD hz)⟩)
  have hU : TendstoUniformlyOn F f atTop (sphere c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c r)).mp
      (hlim.mono (sphere_subset_closedBall.trans hbD))
  exact nonzero_limit_center_of_nonzero_circle hr
    (hd.continuousOn.mono (sphere_subset_closedBall.trans hbD)) hfseq hU (hlim.tendsto_at hc) hnz hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.HurwitzUnivalentProof ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem hurwitzUnivalentLimit : HurwitzUnivalentLimit := by
  intro D F f hD hconn hF hlim hnonconstant
  have hd : DifferentiableOn ℂ f D := hlim.differentiableOn (hF.mono (fun _ h => h.1)) hD
  have ha := hd.analyticOnNhd hD
  intro x hx y hy heq
  by_contra hxy
  have hop : IsOpen (D ∩ {y}ᶜ) := hD.inter isClosed_singleton.isOpen_compl
  have hx' : x ∈ D ∩ {y}ᶜ := ⟨hx,hxy⟩
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hop x hx'
  have hbD : ball x r ⊆ D := fun z hz => (hrD hz).1
  have hseq : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => F n z-F n y) (ball x r) ∧
        ∀ z ∈ ball x r, F n z-F n y ≠ 0 := by
    filter_upwards [hF] with n hn
    refine ⟨(hn.1.mono hbD).sub_const (F n y),?_⟩
    intro z hz he
    have hh : z = y := hn.2 (hbD hz) hy (sub_eq_zero.mp he)
    exact (hrD hz).2 hh
  have hconst : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => F n y)
      (fun _ => f y) atTop (ball x r) :=
    ((hlim.tendsto_at hy).tendstoUniformlyOn_const (ball x r)).tendstoLocallyUniformlyOn
  have hsub : TendstoLocallyUniformlyOn (fun n z => F n z-F n y)
      (fun z => f z-f y) atTop (ball x r) := (hlim.mono hbD).sub hconst
  rcases hurwitzZeroFreeLimit (ball x r) (fun n z => F n z-F n y)
    (fun z => f z-f y) isOpen_ball (Metric.isConnected_ball hr) hseq hsub with hz | hn
  · have hzero : (fun z => f z-f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [ball_mem_nhds x hr] with z hzr
      exact hz z hzr
    have hall := (ha.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn.isPreconnected hx hzero
    exact hnonconstant ⟨f y,fun z hz => sub_eq_zero.mp (hall hz)⟩
  · exact hn x (mem_ball_self hr) (sub_eq_zero.mpr heq)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MontelCutoffExhaustion ===
section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_montel_exhaustion_cutoffs (D : ℕ → Set ℂ)
    (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ φ : ℕ → C(ℂ, ℝ),
      (∀ n x, φ n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, tsupport (φ n) ⊆ D (s n)) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
        ∀ᶠ n in atTop, ∀ x ∈ K, φ n x = 1) := by
  let U := ⋃ n, D n
  have hU : IsOpen U := isOpen_iUnion hD
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hK (n : ℕ) : IsCompact (((↑) : U → ℂ) '' K n) :=
    (K.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : ((↑) : U → ℂ) '' K n ⊆ ⋃ n, D n := by
    rintro z ⟨x,_,rfl⟩
    exact x.property
  choose m hm using (fun n => (hK n).elim_directed_cover D hD (hKU n) hmono.directed_le)
  let s : ℕ → ℕ := Nat.rec (m 0) (fun n k => max (k+1) (m (n+1)))
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun n => by
    change s n < max (s n+1) (m (n+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hms (n : ℕ) : m n ≤ s n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hKn (n : ℕ) : ((↑) : U → ℂ) '' K n ⊆ D (s n) :=
    (hm n).trans (hmono (hms n))
  choose φ hone _ hsupp hrange using (fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) (hD (s n)) (hKn n))
  refine ⟨s,hs,φ,hrange,hsupp,?_⟩
  intro L hL hLU
  have hLc : IsCompact (((↑) : U → ℂ) ⁻¹' L) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hL
      (by simpa only [Subtype.range_coe] using hLU)
  obtain ⟨N,hN⟩ := K.exists_superset_of_isCompact hLc
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  apply hone n
  exact ⟨⟨x,hLU hx⟩,K.subset hn (hN hx),rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MontelEquicontinuity ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem equicontinuous_cutoffs_of_local_holomorphic_bounds
    {U : Set ℂ} (F : ℕ → ℂ → ℂ) (G : ℕ → C(ℂ, ℂ))
    (hlocal : ∀ x ∈ U, ∃ r > 0, ∃ M > 0, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (F n) (ball x r) ∧
      (∀ z ∈ ball x r, ‖F n z‖ ≤ M) ∧ EqOn (G n) (F n) (ball x r)) :
    Equicontinuous (fun n (x : U) => G n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨r,hr,M,hM,hlocal⟩ := hlocal x x.property
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlocal
  have hL : 0 < 2*M/r := div_pos (mul_pos (by norm_num) hM) hr
  have hinit : ∀ᶠ y : U in 𝓝 x, ∀ i : Fin N, dist (G i x) (G i y) < ε := by
    apply eventually_all.mpr
    intro i
    have hg : Tendsto (fun y : U => G i y) (𝓝 x) (𝓝 (G i x)) :=
      ((G i).continuous.comp continuous_subtype_val).tendsto x
    have hc : Tendsto (fun _ : U => G i x) (𝓝 x) (𝓝 (G i x)) := tendsto_const_nhds
    have ht := hc.dist hg
    have ht' : Tendsto (fun y : U => dist (G i x) (G i y)) (𝓝 x) (𝓝 0) := by
      simpa only [dist_self] using ht
    exact ht'.eventually (gt_mem_nhds hε)
  have hδ : 0 < min r (ε/(2*M/r)) := lt_min hr (div_pos hε hL)
  filter_upwards [hinit,ball_mem_nhds x hδ] with y hyinit hy
  intro n
  by_cases hn : n < N
  · exact hyinit ⟨n,hn⟩
  obtain ⟨hd,hb,he⟩ := hN n (Nat.le_of_not_gt hn)
  have hyc : dist (y : ℂ) (x : ℂ) < min r (ε/(2*M/r)) := hy
  have hyr : (y : ℂ) ∈ ball (x : ℂ) r := lt_of_lt_of_le hyc (min_le_left _ _)
  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hm : MapsTo (F n) (ball (x : ℂ) r) (closedBall (F n x) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z hz,hb x hxr])
  rw [he hxr,he hyr,dist_comm]
  calc
    dist (F n y) (F n x) ≤ (2*M/r)*dist (y : ℂ) x :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hyr
    _ < (2*M/r)*(ε/(2*M/r)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hyc (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MontelCutoffFamily ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_montel_continuous_family (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ)
    (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
      ∃ M : ℝ, ∀ n z, z ∈ K → z ∈ D n → ‖F n z‖ ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ G : ℕ → C(ℂ, ℂ),
      (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
        ∀ᶠ n in atTop, EqOn (G n) (F (s n)) K) ∧
      Equicontinuous (fun n (x : ⋃ n, D n) => G n x) ∧
      (∀ x : ⋃ n, D n, ∃ B : ℝ, ∀ n, ‖G n x‖ ≤ B) := by
  obtain ⟨s,hs,φ,hφ,hφD,hφone⟩ := exists_montel_exhaustion_cutoffs D hD hmono
  have hcont (n : ℕ) : Continuous (fun z => φ n z • F (s n) z) := by
    apply ((φ n).continuous.continuousOn.smul (hF (s n)).continuousOn).continuous_of_tsupport_subset
      (hD (s n))
    exact (tsupport_smul_subset_left (f := (φ n : ℂ → ℝ)) (g := F (s n))).trans (hφD n)
  let G : ℕ → C(ℂ, ℂ) := fun n => ⟨fun z => φ n z • F (s n) z,hcont n⟩
  have heq (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ⋃ n, D n) :
      ∀ᶠ n in atTop, EqOn (G n) (F (s n)) K := by
    filter_upwards [hφone K hK hKU] with n hn
    intro z hz
    change φ n z • F (s n) z = F (s n) z
    rw [hn z hz,one_smul]
  refine ⟨s,hs,G,heq,?_,?_⟩
  · apply equicontinuous_cutoffs_of_local_holomorphic_bounds (fun n => F (s n)) G
    intro x hx
    obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp (isOpen_iUnion hD) x hx
    let r := δ/2
    have hr : 0 < r := half_pos hδ
    have hrδ : r < δ := by dsimp [r]; linarith
    have hbU : closedBall x r ⊆ ⋃ n, D n :=
      (closedBall_subset_ball hrδ).trans hδU
    obtain ⟨M,hM⟩ := hbound (closedBall x r) (isCompact_closedBall x r) hbU
    refine ⟨r,hr,|M|+1,by positivity,?_⟩
    filter_upwards [hφone (closedBall x r) (isCompact_closedBall x r) hbU] with n hn
    have hbD : closedBall x r ⊆ D (s n) := by
      intro z hz
      apply hφD n
      apply subset_closure
      change φ n z ≠ 0
      rw [hn z hz]
      exact one_ne_zero
    refine ⟨(hF (s n)).mono (ball_subset_closedBall.trans hbD),?_,?_⟩
    · intro z hz
      have hm := hM (s n) z (ball_subset_closedBall hz) (hbD (ball_subset_closedBall hz))
      linarith [le_abs_self M]
    · intro z hz
      change φ n z • F (s n) z = F (s n) z
      rw [hn z (ball_subset_closedBall hz),one_smul]
  · intro x
    obtain ⟨M,hM⟩ := hbound {x.val} isCompact_singleton (singleton_subset_iff.mpr x.property)
    refine ⟨max 0 M,?_⟩
    intro n
    by_cases hx : x.val ∈ D (s n)
    · change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ n x).2).trans
        ((hM (s n) x (mem_singleton _) hx).trans (le_max_right _ _))
    · have hz : φ n x.val = 0 := by
        by_contra hn
        exact hx (hφD n (subset_closure hn))
      change ‖φ n x.val • F (s n) x.val‖ ≤ max 0 M
      rw [hz,zero_smul,norm_zero]
      exact le_max_left _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MontelAscoli ===
section
open Set Function Filter Topology
open scoped Topology UniformConvergence
noncomputable section
namespace CircleDomainRigidity
 theorem locally_uniform_complex_subsequence {U : Set ℂ} (hU : IsOpen U)
    (f : ℕ → C(U, ℂ)) (he : Equicontinuous (fun n z => f n z))
    (hb : ∀ z : U, ∃ B : ℝ, ∀ n, ‖f n z‖ ≤ B) :
    ∃ (v : C(U, ℂ)) (s : ℕ → ℕ), StrictMono s ∧
      TendstoLocallyUniformly (fun n z => f (s n) z) v atTop := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let S : Set C(U, ℂ) := range f
  let chooseIndex : S → ℕ := fun g => Classical.choose g.property
  have hchoose (g : S) : f (chooseIndex g) = g := Classical.choose_spec g.property
  have hse : Equicontinuous (fun g : S => ((g : C(U, ℂ)) : U → ℂ)) := by
    have hh := he.comp chooseIndex
    convert hh using 1
    funext g z
    exact congrArg (fun a : C(U, ℂ) => a z) (hchoose g).symm
  have hcover : ⋃₀ {K : Set U | IsCompact K} = univ := by
    apply eq_univ_of_forall
    intro z
    exact mem_sUnion.mpr ⟨{z},isCompact_singleton,mem_singleton z⟩
  let : T2Space (U →ᵤ[{K : Set U | IsCompact K}] ℂ) :=
    UniformOnFun.t2Space_of_covering hcover
  have hclosed : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set U | IsCompact K} ∘
        (fun g : C(U, ℂ) => (g : U → ℂ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) hclosed
      (fun K _ => hse.equicontinuousOn K) (fun _ _ z _ => by
        obtain ⟨B,hB⟩ := hb z
        refine ⟨Metric.closedBall 0 B,isCompact_closedBall _ _,?_⟩
        rintro g ⟨n,rfl⟩
        simpa only [Metric.mem_closedBall,dist_zero_right] using hB n)
  obtain ⟨v,_,s,hs,hv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨v,s,hs,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hv⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MontelProof ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem montelExhaustion : MontelExhaustion := by
  classical
  intro D F hD hmono hF hbound
  obtain ⟨s,hs,G,heq,he,hb⟩ := exists_montel_continuous_family D F hD hmono hF hbound
  let U := ⋃ n, D n
  have hU : IsOpen U := isOpen_iUnion hD
  let H : ℕ → C(U, ℂ) := fun n => (G n).comp ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨v,t,ht,hv⟩ := locally_uniform_complex_subsequence hU H he hb
  let f : ℂ → ℂ := fun z => if hz : z ∈ U then v ⟨z,hz⟩ else 0
  have hf : (f ∘ ((↑) : U → ℂ)) = v := by
    funext z
    simp only [Function.comp_apply,f,dif_pos z.property]
  have hlim : TendstoLocallyUniformlyOn (fun n => G (t n)) f atTop U := by
    apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
    rw [hf]
    exact hv
  refine ⟨s ∘ t,f,hs.comp ht,?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  have hKlim := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim K hKU hK
  exact hKlim.congr (ht.tendsto_atTop.eventually (heq K hK hKU))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannDiskSeed ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
public structure NormalizedDiskEmbedding (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f U
  injective : InjOn f U
  mapsTo : MapsTo f U (ball 0 1)
  at_base : f a=0
private lemma exists_injective_not_dense_image_deriv_ne_zero' {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, Function.Injective f ∧ ¬Dense (f '' U) ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  wlog hU₀ : 0 ∉ U
  · rw [ne_univ_iff_exists_notMem] at hU
    rcases hU with ⟨a, ha⟩
    specialize this (hUo.vadd (-a)) (by simpa) (by simp [hU])
      (by simpa [mem_vadd_set_iff_neg_vadd_mem])
    rcases this with ⟨f, hf_inj, hf_dense, hdf⟩
    refine ⟨f ∘ (-a + ·), hf_inj.comp (add_right_injective (-a)), ?_, fun z hz ↦ ?_⟩
    · simpa only [← image_vadd, Set.image_image] using! hf_dense
    · simpa [Function.comp_def, deriv_comp_const_add] using hdf (-a + z) (mapsTo_image _ _ hz)
  rcases Complex.exists_continuousOn_pow_eq hUc hUo continuousOn_id (by rwa [image_id]) two_ne_zero
    with ⟨f, hfc, hf_inv⟩
  replace hf_inv : LeftInverse (· ^ 2) f := hf_inv
  have hf₀ : ∀ z ∈ U, f z ≠ 0 := by
    intro z hz hfz
    have hne : z ≠ 0 := fun h => hU₀ (h ▸ hz)
    exact hne (by simpa [hfz] using (hf_inv z).symm)
  have hdf : ∀ z ∈ U, HasStrictDerivAt f (2 * f z)⁻¹ z := by
    intro z hz
    apply HasStrictDerivAt.of_local_left_inverse
    · exact hfc.continuousAt <| hUo.mem_nhds hz
    · simpa using hasStrictDerivAt_pow 2 (f z)
    · simpa using hf₀ z hz
    · exact .of_forall hf_inv
  refine ⟨f, hf_inv.injective, ?_, fun z hz ↦ ?_⟩
  · simp only [Dense, not_forall, mem_closure_iff_frequently, Filter.not_frequently]
    rcases hUc.nonempty with ⟨x, hx⟩
    use -f x
    have : f '' U ∈ nhds (f x) := by
      rw [← (hdf x hx).map_nhds_eq (by simpa using hf₀ x hx)]
      exact Filter.image_mem_map <| hUo.mem_nhds hx
    rw [nhds_neg, Filter.eventually_neg]
    filter_upwards [this]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl : a = b := by
      rw [← hf_inv b, hab]
      simp [hf_inv a]
    refine hf₀ a ha ?_
    linear_combination hab / 2
  · simpa [(hdf z hz).hasDerivAt.deriv] using hf₀ z hz
private lemma exists_mapsTo_unitBall_injOn_deriv_ne_zero' {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  rcases exists_injective_not_dense_image_deriv_ne_zero' hUo hUc hU with ⟨f, hf_inj, hfd, hdf⟩
  obtain ⟨x, ε, hε₀, hε⟩ : ∃ (x : ℂ) (ε : ℝ), 0 < ε ∧ ∀ a ∈ U, ε < dist (f a) x := by
    simpa [Dense, mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall] using hfd
  have hfx : ∀ z ∈ U, f z ≠ x := fun z hz ↦ by simpa using hε₀.trans (hε z hz)
  use fun z ↦ ε / (f z - x)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε₀.le, div_lt_one₀]
    · simpa [dist_eq_norm] using hε z hz
    · simpa [sub_eq_zero] using hfx z hz
  · intro z hz w hw heq
    simpa [div_eq_mul_inv, hε₀.ne', hf_inj.eq_iff] using heq
  · intro z hz
    have hdz : DifferentiableAt ℂ f z := differentiableAt_of_deriv_ne_zero (hdf z hz)
    rw [(hasDerivAt_const _ _).fun_div (hdz.hasDerivAt.sub_const _) _ |>.deriv] <;>
      simp [*, ne_of_gt, sub_eq_zero]
lemma exists_normalized_disk_embedding {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) (hproper : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0 := by
  obtain ⟨f,hmap,hinj,hd⟩ := exists_mapsTo_unitBall_injOn_deriv_ne_zero' hU hc hproper
  let g : ℂ → ℂ := fun z => (f z-f a)/2
  have hdiff : DifferentiableOn ℂ f U := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hd z hz)).differentiableWithinAt
  have hg : NormalizedDiskEmbedding U a g := by
    refine ⟨hdiff.sub_const (f a) |>.div_const 2,?_,?_,?_⟩
    · intro x hx y hy he
      apply hinj hx hy
      change (f x-f a)/2=(f y-f a)/2 at he
      have hh := (div_left_inj' (by norm_num : (2:ℂ)≠0)).mp he
      linear_combination hh
    · intro z hz
      apply mem_ball_zero_iff.mpr
      change ‖(f z-f a)/2‖<1
      rw [norm_div]
      have hza : ‖f z‖<1 := mem_ball_zero_iff.mp (hmap hz)
      have haa : ‖f a‖<1 := mem_ball_zero_iff.mp (hmap ha)
      have hb := norm_sub_le (f z) (f a)
      norm_num
      linarith
    · dsimp [g]
      simp
  refine ⟨g,hg,?_⟩
  have hdg : HasDerivAt g (deriv f a/2) a :=
    ((differentiableAt_of_deriv_ne_zero (hd a ha)).hasDerivAt.sub_const (f a)).div_const 2
  rw [hdg.deriv]
  exact div_ne_zero (hd a ha) (by norm_num)
lemma normalized_disk_derivative_bound {U : Set ℂ} {a : ℂ} {f : ℂ → ℂ}
    (hf : NormalizedDiskEmbedding U a f) {r : ℝ} (hr : 0<r) (hball : ball a r ⊆ U) :
    ‖deriv f a‖≤1/r := by
  apply Complex.norm_deriv_le_div_of_mapsTo_ball (hf.holomorphic.mono hball) _ hr
  intro z hz
  rw [hf.at_base]
  exact ball_subset_closedBall (hf.mapsTo (hball hz))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannDiskExtremal ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_extremal_normalized_disk_embedding {U : Set ℂ}
    (hU : IsOpen U) (hc : IsConnected U) {a : ℂ} (ha : a ∈ U)
    (hseed : ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ deriv f a ≠ 0 ∧
      ∀ g : ℂ → ℂ, NormalizedDiskEmbedding U a g → ‖deriv g a‖≤‖deriv f a‖ := by
  let S : Set ℝ := {t | ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧ ‖deriv f a‖=t}
  obtain ⟨f₀,h₀,hd₀⟩ := hseed
  have hS : S.Nonempty := ⟨‖deriv f₀ a‖,f₀,h₀,rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hbound : BddAbove S := by
    refine ⟨1/r,?_⟩
    rintro t ⟨f,hf,rfl⟩
    exact normalized_disk_derivative_bound hf hr hball
  have hpos : 0<sSup S := lt_of_lt_of_le (norm_pos_iff.mpr hd₀)
    (le_csSup hbound ⟨f₀,h₀,rfl⟩)
  obtain ⟨u,_hu,hu,huS⟩ := exists_seq_tendsto_sSup hS hbound
  choose F hF hderiv using huS
  obtain ⟨s,f,hs,hlim⟩ := montelExhaustion (fun _ => U) F (fun _ => hU)
    monotone_const (fun n => (hF n).holomorphic) (by
      intro K _hK hKU
      refine ⟨1,?_⟩
      intro n z _hz hzU
      exact (mem_ball_zero_iff.mp ((hF n).mapsTo hzU)).le)
  simp only [iUnion_const] at hlim
  have hhol : DifferentiableOn ℂ f U := hlim.differentiableOn
    (Eventually.of_forall (fun n => (hF (s n)).holomorphic)) hU
  have hderivlim := (hlim.deriv
    (Eventually.of_forall (fun n => (hF (s n)).holomorphic)) hU).tendsto_at ha
  have hext : ‖deriv f a‖=sSup S := by
    apply tendsto_nhds_unique hderivlim.norm
    have hseq : (fun n => ‖deriv (F (s n)) a‖) = u ∘ s := by
      funext n
      exact hderiv (s n)
    change Tendsto (fun n => ‖deriv (F (s n)) a‖) atTop (𝓝 (sSup S))
    rw [hseq]
    exact hu.comp hs.tendsto_atTop
  have hdn : deriv f a ≠ 0 := norm_pos_iff.mp (by rw [hext]; exact hpos)
  have hnotconst : ¬∃ c : ℂ, ∀ z ∈ U, f z=c := by
    rintro ⟨c,hc⟩
    have he : f =ᶠ[𝓝 a] (fun _ => c) := by
      filter_upwards [hU.mem_nhds ha] with z hz
      exact hc z hz
    exact hdn (by rw [he.deriv_eq,deriv_const])
  have hfa : f a=0 := by
    have h := hlim.tendsto_at ha
    have he : (fun n => F (s n) a) = (fun _ => (0:ℂ)) := by
      funext n
      exact (hF (s n)).at_base
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hnorm (z : ℂ) (hz : z ∈ U) : ‖f z‖≤1 := by
    apply le_of_tendsto (hlim.tendsto_at hz).norm
    exact Eventually.of_forall (fun n => (mem_ball_zero_iff.mp ((hF (s n)).mapsTo hz)).le)
  have hmap : MapsTo f U (ball 0 1) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    by_contra hh
    have he : ‖f z‖=1 := le_antisymm (hnorm z hz) (le_of_not_gt hh)
    have hm : IsMaxOn (norm ∘ f) U z := fun w hw => (hnorm w hw).trans he.ge
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      hc.isPreconnected hU hhol hz hm
    have heq := hconst ha
    rw [hfa] at heq
    change (0 : ℂ)=f z at heq
    have hhzero : ‖f z‖=0 := by rw [← heq]; simp
    linarith
  refine ⟨f,⟨hhol,?_,hmap,hfa⟩,hdn,?_⟩
  · exact hurwitzUnivalentLimit U (fun n => F (s n)) f hU hc
      (Eventually.of_forall (fun n => ⟨(hF (s n)).holomorphic,(hF (s n)).injective⟩))
      hlim hnotconst
  · intro g hg
    rw [hext]
    exact le_csSup hbound ⟨g,hg,rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DiskFractionalMap ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
public def diskFractionalMap (b z : ℂ) : ℂ := (z-b)/(1-star b*z)
lemma diskFractionalMap_denom_ne_zero {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    1-star b*z ≠ 0 := by
  intro h
  have he : star b*z=1 := (sub_eq_zero.mp h).symm
  have hn : ‖star b*z‖<1 := by
    rw [norm_mul,norm_star]
    nlinarith [norm_nonneg b,norm_nonneg z]
  rw [he,norm_one] at hn
  exact (lt_irrefl _ hn)
lemma diskFractionalMap_norm_identity (b z : ℂ) :
    ‖1-star b*z‖^2-‖z-b‖^2=(1-‖b‖^2)*(1-‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring
lemma diskFractionalMap_mem_ball {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    ‖diskFractionalMap b z‖<1 := by
  have hd := diskFractionalMap_denom_ne_zero hb hz
  have hb' : 0<1-‖b‖^2 := by nlinarith [norm_nonneg b]
  have hz' : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have he := diskFractionalMap_norm_identity b z
  have hn : ‖z-b‖<‖1-star b*z‖ := by
    nlinarith [mul_pos hb' hz', norm_nonneg (z-b),norm_nonneg (1-star b*z)]
  simpa only [diskFractionalMap,norm_div,div_lt_one (norm_pos_iff.mpr hd)] using hn
lemma diskFractionalMap_hasDerivAt {b z : ℂ} (hb : ‖b‖<1) (hz : ‖z‖<1) :
    HasDerivAt (diskFractionalMap b)
      ((1-star b*b)/(1-star b*z)^2) z := by
  have hd := diskFractionalMap_denom_ne_zero hb hz
  have h := ((hasDerivAt_id z).sub_const b).fun_div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul (star b))) hd
  have heq : (1 * (1 - star b * z) - (z - b) * (0 - star b * 1)) / (1 - star b * z) ^ 2 =
      (1 - star b * b) / (1 - star b * z) ^ 2 := by ring
  simpa only [id_eq] using heq ▸ h
lemma diskFractionalMap_injective {b : ℂ} (hb : ‖b‖<1) :
    InjOn (diskFractionalMap b) (ball 0 1) := by
  intro x hx y hy he
  have hx' := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp hx)
  have hy' := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp hy)
  have hb' := diskFractionalMap_denom_ne_zero hb hb
  have he' := (div_eq_div_iff hx' hy').mp he
  have hf : (x-y)*(1-star b*b)=0 := by
    calc
      (x-y)*(1-star b*b) = (x-b)*(1-star b*y)-(y-b)*(1-star b*x) := by ring
      _ = 0 := sub_eq_zero.mpr he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hb')
@[simp] lemma diskFractionalMap_self {b : ℂ} : diskFractionalMap b b=0 := by
  simp [diskFractionalMap]
@[simp] lemma diskFractionalMap_zero {b : ℂ} : diskFractionalMap b 0 = -b := by
  simp [diskFractionalMap]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannRootCompetitor ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_root_disk_competitor {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) {a : ℂ} {f : ℂ → ℂ}
    (hf : NormalizedDiskEmbedding U a f) {b : ℂ} (hb : ‖b‖<1)
    (hmiss : b ∉ f '' U) :
    ∃ r : ℂ → ℂ, ContinuousOn r U ∧ InjOn r U ∧ MapsTo r U (ball 0 1) ∧
      (∀ z, r z^2=diskFractionalMap b (f z)) ∧
      (∀ z ∈ U, r z ≠ 0) ∧
      (∀ z ∈ U, HasDerivAt r
        (((1-star b*b)/(1-star b*f z)^2*deriv f z)/(2*r z)) z) ∧
      r a^2 = -b := by
  let g := diskFractionalMap b ∘ f
  have hg (z : ℂ) (hz : z ∈ U) : HasDerivAt g
      ((1-star b*b)/(1-star b*f z)^2*deriv f z) z :=
    (diskFractionalMap_hasDerivAt hb (mem_ball_zero_iff.mp (hf.mapsTo hz))).comp z
      ((hf.holomorphic z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hgcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hgnz (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    intro he
    have hden := diskFractionalMap_denom_ne_zero hb (mem_ball_zero_iff.mp (hf.mapsTo hz))
    have he' : f z-b=0 := (div_eq_zero_iff.mp he).resolve_right hden
    exact hmiss ⟨z,hz,sub_eq_zero.mp he'⟩
  obtain ⟨r,hr,hpow⟩ := Complex.exists_continuousOn_pow_eq hc hU hgcont (by
    rintro ⟨z,hz,he⟩
    exact hgnz z hz he) (by norm_num : (2:ℕ)≠0)
  have hrnz (z : ℂ) (hz : z ∈ U) : r z ≠ 0 := by
    intro he
    have hh := hpow z
    rw [he,zero_pow (by norm_num)] at hh
    exact hgnz z hz hh.symm
  refine ⟨r,hr,?_,?_,hpow,hrnz,?_,?_⟩
  · intro x hx y hy he
    apply hf.injective hx hy
    apply diskFractionalMap_injective hb (hf.mapsTo hx) (hf.mapsTo hy)
    change g x=g y
    rw [← hpow x,← hpow y,he]
  · intro z hz
    apply mem_ball_zero_iff.mpr
    have hh : ‖r z‖^2=‖g z‖ := by rw [← norm_pow,hpow]
    have hlt := diskFractionalMap_mem_ball hb (mem_ball_zero_iff.mp (hf.mapsTo hz))
    change ‖g z‖<1 at hlt
    nlinarith [norm_nonneg (r z)]
  · intro z hz
    have hp : HasDerivAt (fun w : ℂ => w^2) (2*r z) (r z) := by
      simpa using hasDerivAt_pow 2 (r z)
    exact hp.of_comp_left (hr.continuousAt (hU.mem_nhds hz)) (hg z hz)
      (mul_ne_zero (by norm_num) (hrnz z hz)) (Filter.Eventually.of_forall hpow)
  · simpa only [g,Function.comp_apply,hf.at_base,diskFractionalMap_zero] using hpow a
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannDiskImprovement ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
lemma disk_root_gain {t : ℝ} (ht0 : 0<t) (ht1 : t<1) :
    1 < (1-t^4)/((1-t^2)*(2*t)) := by
  have hd : 0<1-t^2 := by nlinarith
  have he : (1-t^4)/((1-t^2)*(2*t)) = (1+t^2)/(2*t) := by
    field_simp [ne_of_gt hd,ne_of_gt ht0]
    ring
  rw [he,lt_div_iff₀ (by positivity : 0<2*t)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]
lemma norm_one_sub_star_mul {z : ℂ} (hz : ‖z‖<1) :
    ‖1-star z*z‖=1-‖z‖^2 := by
  have hp : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [Complex.star_def,Complex.conj_mul']
  simp only [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
lemma improve_disk_embedding_of_omitted_value {U : Set ℂ}
    (hU : IsOpen U) (hc : IsSimplyConnected U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : NormalizedDiskEmbedding U a f) (hdf : deriv f a ≠ 0)
    {b : ℂ} (hb : ‖b‖<1) (hmiss : b ∉ f '' U) :
    ∃ g : ℂ → ℂ, NormalizedDiskEmbedding U a g ∧ ‖deriv f a‖<‖deriv g a‖ := by
  obtain ⟨r,_hrcont,hrinj,hrmap,_hpow,hrnz,hrderiv,hbase⟩ :=
    exists_root_disk_competitor hU hc hf hb hmiss
  let v := r a
  have hv : ‖v‖<1 := mem_ball_zero_iff.mp (hrmap ha)
  have hv0 : 0<‖v‖ := norm_pos_iff.mpr (hrnz a ha)
  have hbnorm : ‖b‖=‖v‖^2 := by
    have hh := congrArg norm hbase
    simpa only [norm_pow,norm_neg,v] using hh.symm
  let g : ℂ → ℂ := diskFractionalMap v ∘ r
  have hdg (z : ℂ) (hz : z ∈ U) : HasDerivAt g
      (((1-star v*v)/(1-star v*r z)^2)*
        (((1-star b*b)/(1-star b*f z)^2*deriv f z)/(2*r z))) z :=
    (diskFractionalMap_hasDerivAt hv (mem_ball_zero_iff.mp (hrmap hz))).comp z (hrderiv z hz)
  have hg : NormalizedDiskEmbedding U a g := by
    refine ⟨fun z hz => (hdg z hz).differentiableAt.differentiableWithinAt,?_,?_,?_⟩
    · exact (diskFractionalMap_injective hv).comp hrinj hrmap
    · intro z hz
      exact mem_ball_zero_iff.mpr
        (diskFractionalMap_mem_ball hv (mem_ball_zero_iff.mp (hrmap hz)))
    · exact diskFractionalMap_self
  refine ⟨g,hg,?_⟩
  have hnormv := norm_one_sub_star_mul hv
  have hnormb := norm_one_sub_star_mul hb
  have hformula : ‖deriv g a‖ =
      ((1-‖v‖^4)/((1-‖v‖^2)*(2*‖v‖)))*‖deriv f a‖ := by
    rw [(hdg a ha).deriv,hf.at_base]
    change ‖((1-star v*v)/(1-star v*v)^2)*
      (((1-star b*b)/(1-star b*0)^2*deriv f a)/(2*v))‖ = _
    simp only [mul_zero,sub_zero,one_pow,div_one,norm_mul,norm_div,norm_pow,
      hnormv,hnormb,Complex.norm_ofNat,hbnorm]
    have hvp : 0<1-‖v‖^2 := by nlinarith [norm_nonneg v]
    field_simp
  rw [hformula]
  have hgain := disk_root_gain hv0 hv
  nlinarith [norm_pos_iff.mpr hdf]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannDiskMap ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
lemma exists_normalized_riemann_disk_map {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) (hproper : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧
      BijOn f U (ball 0 1) ∧ deriv f a ≠ 0 := by
  obtain ⟨f,hf,hdf,hmax⟩ := exists_extremal_normalized_disk_embedding hU
    hc.isPathConnected.isConnected ha (exists_normalized_disk_embedding hU hc hproper ha)
  refine ⟨f,hf,⟨hf.mapsTo,hf.injective,?_⟩,hdf⟩
  intro b hb
  by_contra hmiss
  obtain ⟨g,hg,hgain⟩ := improve_disk_embedding_of_omitted_value hU hc ha hf hdf
    (mem_ball_zero_iff.mp hb) hmiss
  exact (not_lt_of_ge (hmax g hg)) hgain
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RiemannDiskInverse ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
lemma exists_riemann_disk_inverse {U : Set ℂ} (hU : IsOpen U)
    (hc : IsSimplyConnected U) (hproper : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f g : ℂ → ℂ, NormalizedDiskEmbedding U a f ∧
      BijOn f U (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo g (ball 0 1) U ∧ (∀ z ∈ U, g (f z)=z) ∧
      (∀ w ∈ ball 0 1, f (g w)=w) ∧ (∀ z ∈ U, deriv f z ≠ 0) := by
  obtain ⟨f,hf,hbij,_⟩ := exists_normalized_riemann_disk_map hU hc hproper ha
  let g := invFunOn f U
  have hleft : ∀ z ∈ U, g (f z)=z := hf.injective.leftInvOn_invFunOn
  have hright : ∀ w ∈ ball 0 1, f (g w)=w := fun w hw => invFunOn_eq (hbij.surjOn hw)
  refine ⟨f,g,hf,hbij,?_,?_,hleft,hright,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := hbij.surjOn hw
    exact (holomorphicInjOn_inverse_differentiableAt hU hf.holomorphic hf.injective hz).differentiableWithinAt
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := hbij.surjOn hw
    rwa [hleft z hz]
  · intro z hz
    exact holomorphicInjOn_deriv_ne_zero hU hf.holomorphic hf.injective hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanExteriorDiskMap ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_jordan_exterior_circle_map (H : ℂ ≃ₜ ℂ) :
    ∃ F : Sphere → Sphere, F ∞=∞ ∧ IsConformalEquivalence F
      (closedTerminalCap H)ᶜ ((((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ) := by
  obtain ⟨hD,hsc,hproper,hzero⟩ := jordan_exterior_plane_data H
  obtain ⟨f,hf,hbij,_⟩ := exists_normalized_riemann_disk_map hD hsc hproper hzero
  let N := pointToInfinity ((H 0 : ℂ) : Sphere)
  let S := (closedTerminalCap H)ᶜ
  have hno : ∞ ∉ N '' S := by
    rintro ⟨p,hp,he⟩
    have hp' : p=((H 0 : ℂ) : Sphere) := N.injective
      (he.trans (pointToInfinity_apply_self _).symm)
    apply hp
    rw [hp']
    refine ⟨H 0,?_,rfl⟩
    rw [closure_jordanInterior]
    exact ⟨0,by simp,rfl⟩
  have hset : N '' S = ((↑) : ℂ → Sphere) '' jordanExteriorPlane H := by
    symm
    apply image_preimage_eq_of_subset
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact (hno hx).elim
    | coe z => exact ⟨z,rfl⟩
  have hN := isConformalEquivalence_pointToInfinity ((H 0 : ℂ) : Sphere) S
  change IsConformalEquivalence N S (N '' S) at hN
  rw [hset] at hN
  have hF := conformalEquivalence_finiteLift hD hf.holomorphic hbij
  have hI := isConformalEquivalence_of_homeomorph CannonMobius.inversion
    (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1)
    (fun p _ => isConformalAt_inversion p) (fun p _ => isConformalAt_inversion p)
  have himage : CannonMobius.inversion '' (((↑) : ℂ → Sphere) '' ball (0 : ℂ) 1) =
      (((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1)ᶜ := by
    rw [CannonMobius.inversion.image_eq_preimage_symm]
    exact inversion_preimage_unitDisk
  rw [himage] at hI
  refine ⟨CannonMobius.inversion ∘ extendAtInfinity f ∘ N,?_,hN.trans (hF.trans hI)⟩
  change CannonMobius.inversion (extendAtInfinity f (N ∞))=∞
  have hN0 : N ∞=((0 : ℂ) : Sphere) := CannonMobius.inv_infty
  rw [hN0,extendAtInfinity_coe,hf.at_base]
  exact CannonMobius.inv_zero
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalJordanCircleMap ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_principal_jordan_circle_map (H : ℂ ≃ₜ ℂ) :
    ∃ (F : Sphere → Sphere) (c : ℂ) (r : ℝ), 0<r ∧ IsPrincipalNormalized F ∧
      IsConformalEquivalence F (closedTerminalCap H)ᶜ
        ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ) := by
  obtain ⟨f,hfix,hf⟩ := exists_jordan_exterior_circle_map H
  have hU : IsOpen (closedTerminalCap H)ᶜ :=
    (isCompact_closedTerminalCap H).isClosed.isOpen_compl
  have hi : ∞ ∈ (closedTerminalCap H)ᶜ := by
    rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a,b,ha,hnorm⟩ := principal_normalize_at_infty hU hf.1 hf.bijOn.injOn hi hfix
  let A := affineSphere a b ha
  let D := ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) 1
  have hD : IsRoundClosedDisk D := isRoundClosedDisk_coe_closedBall 0 zero_lt_one
  have hAD : IsRoundClosedDisk (A '' D) := by
    have he : (A : Sphere → Sphere) = fun p => affineMobius a b ha • p :=
      funext (affineSphere_eq_smul a b ha)
    rw [he]
    exact isRoundClosedDisk_image_mobius hD _
  have hno : ∞ ∉ A '' D := by
    rintro ⟨p,hp,he⟩
    have hpinf : p=∞ := A.injective he
    subst p
    obtain ⟨z,_hz,hz⟩ := hp
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨c,r,hr,he⟩ := isRoundClosedDisk_eq_euclidean hAD hno
  have hA := isConformalEquivalence_of_homeomorph A Dᶜ
    (fun p _ => isConformalAt_affineSphere a b ha p)
    (fun p _ => isConformalAt_affineSphere_symm a b ha p)
  have htarget : A '' Dᶜ = (((↑) : ℂ → Sphere) '' closedBall c r)ᶜ := by
    rw [A.image_compl,he]
  rw [htarget] at hA
  exact ⟨A ∘ f,c,r,hr,hnorm,hf.trans hA⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConformalBoundaryApproach ===
section
open Set Function Filter Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma IsConformalEquivalence.tendsto_frontier {f : Sphere → Sphere}
    {U V : Set Sphere} (hf : IsConformalEquivalence f U V) (hV : IsOpen V)
    {p : Sphere} (hp : p∉U) : Tendsto f (𝓝[U] p) (𝓝ˢ (frontier V)) := by
  obtain ⟨_,hm,fi,hic,him,hl,_⟩ := hf
  exact tendsto_frontier_of_inverse hV hm him (fun y hy => (hic y hy).1.continuousWithinAt) hl hp
lemma continuousAt_finiteCoord_of_ne_infty {p : Sphere} (hp : p≠∞) :
    ContinuousAt finiteCoord p :=
  (continuousOn_finiteCoord_of_avoids_infty (S := {∞}ᶜ) (by simp)).continuousAt
    (isOpen_compl_singleton.mem_nhds hp)
lemma frontier_sphere_ball (c : ℂ) {r : ℝ} (hr : 0<r) :
    frontier (((↑) : ℂ → Sphere) '' ball c r) =
      ((↑) : ℂ → Sphere) '' sphere c r := by
  have h := frontier_sphere_image_jordanInterior (roundJordanAt c r hr)
  rw [roundJordanAt_interior,frontier_ball c hr.ne'] at h
  exact h
lemma IsConformalEquivalence.tendsto_disk_boundary_modulus {f : Sphere → Sphere}
    {U : Set Sphere} {c : ℂ} {r : ℝ}
    (hf : IsConformalEquivalence f U (((↑) : ℂ → Sphere) '' ball c r))
    (hr : 0<r) {p : Sphere} (hp : p∉U) :
    Tendsto (fun x => ‖finiteCoord (f x)-c‖) (𝓝[U] p) (𝓝 r) := by
  have hV : IsOpen (((↑) : ℂ → Sphere) '' ball c r) :=
    OnePoint.isOpen_image_coe.mpr isOpen_ball
  have ht := hf.tendsto_frontier hV hp
  have hc : ∀y∈frontier (((↑) : ℂ → Sphere) '' ball c r),
      ContinuousAt (fun x : Sphere => ‖finiteCoord x-c‖) y := by
    intro y hy
    rw [frontier_sphere_ball c hr] at hy
    obtain ⟨z,_,rfl⟩ := hy
    exact ((continuousAt_finiteCoord_of_ne_infty (OnePoint.coe_ne_infty z)).sub
      continuousAt_const).norm
  have he : ∀y∈frontier (((↑) : ℂ → Sphere) '' ball c r),‖finiteCoord y-c‖=r := by
    intro y hy
    rw [frontier_sphere_ball c hr] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    simpa only [finiteCoord_coe,mem_sphere_iff_norm] using hz
  exact (tendsto_of_constant_on_set hc he).comp ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ConformalBoundaryChart ===
section
open Set Function Filter Metric Complex
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma conformal_disk_boundary_chart_data {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R : ℝ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U (((↑) : ℂ → Sphere) '' ball (0:ℂ) 1))
    (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    DifferentiableOn ℂ (fun z => finiteCoord (f (κ z : Sphere))) (upperSemidisk R) ∧
      (∀z∈upperSemidisk R,‖finiteCoord (f (κ z : Sphere))‖<1) ∧
      ∀p:ℂ,‖p‖≤R → p.im=0 →
        Tendsto (fun z => ‖finiteCoord (f (κ z : Sphere))‖)
          (𝓝[upperSemidisk R] p) (𝓝 1) := by
  let g : ℂ → ℂ := fun z => finiteCoord (f (κ z : Sphere))
  have hu : ∀z∈upperSemidisk R,‖g z‖<1 := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hf.2.1 (hm z hz)
    change ‖finiteCoord (f (κ z : Sphere))‖<1
    rw [←he,finiteCoord_coe]
    exact mem_ball_zero_iff.mp hw
  have hd : DifferentiableOn ℂ g (upperSemidisk R) := by
    intro z hz
    have hn : f (κ z : Sphere)≠∞ := by
      obtain ⟨w,_,he⟩ := hf.2.1 (hm z hz)
      rw [←he]
      exact OnePoint.coe_ne_infty w
    have ha := analyticAt_finite_map_of_conformal hU hf.1 (hm z hz) hn
    exact (ha.differentiableAt.comp z
      ((hκ z hz).differentiableAt ((upperSemidisk_open R).mem_nhds hz))).differentiableWithinAt
  have ht : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖g z‖) (𝓝[upperSemidisk R] p) (𝓝 1) := by
    intro p hp hp0
    have hcp : Tendsto (fun z : ℂ => (κ z : Sphere))
        (𝓝[upperSemidisk R] p) (𝓝[U] (κ p : Sphere)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(OnePoint.continuous_coe.continuousAt.comp (hc p hp hp0)).tendsto.mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hm z hz
    have hft := hf.tendsto_disk_boundary_modulus zero_lt_one (hb p hp hp0)
    simpa only [Function.comp_def,sub_zero] using hft.comp hcp
  exact ⟨hd,hu,ht⟩
lemma conformal_disk_boundary_chart_continuation {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R : ℝ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U (((↑) : ℂ → Sphere) '' ball (0:ℂ) 1))
    (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧
      EqOn F (fun z => finiteCoord (f (κ z : Sphere))) (V∩{z : ℂ | 0<z.im}) := by
  obtain ⟨hd,hu,ht⟩ := conformal_disk_boundary_chart_data hU hf hκ hm hc hb
  exact exists_local_holomorphic_continuation_of_modulus_trace hR hd hu ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CayleySides ===
section
open Complex
noncomputable section
namespace CircleDomainRigidity
lemma halfPlaneDisk_norm_lt_iff {z : ℂ} (hz : z+I≠0) :
    ‖halfPlaneDisk z‖<1 ↔ 0<z.im := by
  rw [halfPlaneDisk,norm_div,div_lt_one (norm_pos_iff.mpr hz)]
  have h := halfPlaneDisk_normSq z
  simp only [←Complex.sq_norm] at h
  constructor <;> intro ht <;>
    nlinarith [norm_nonneg (z-I),norm_nonneg (z+I)]
lemma halfPlaneDisk_norm_gt_iff {z : ℂ} (hz : z+I≠0) :
    1<‖halfPlaneDisk z‖ ↔ z.im<0 := by
  rw [halfPlaneDisk,norm_div,lt_div_iff₀ (norm_pos_iff.mpr hz),one_mul]
  have h := halfPlaneDisk_normSq z
  simp only [←Complex.sq_norm] at h
  constructor <;> intro ht <;>
    nlinarith [norm_nonneg (z-I),norm_nonneg (z+I)]
lemma halfPlaneDisk_norm_eq_iff {z : ℂ} (hz : z+I≠0) :
    ‖halfPlaneDisk z‖=1 ↔ z.im=0 := by
  rw [halfPlaneDisk,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hz)]
  have h := halfPlaneDisk_normSq z
  simp only [←Complex.sq_norm] at h
  constructor <;> intro ht <;>
    nlinarith [norm_nonneg (z-I),norm_nonneg (z+I)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.HolomorphicBoundaryInjectivity ===
section
open Set Function Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma not_eventually_constant_at_real_boundary {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hp : ∀z∈U,0<z.im → 0<(F z).im)
    {x : ℂ} (hx : x∈U) (hx0 : x.im=0) (hFx0 : (F x).im=0) :
    ¬ ∀ᶠz in 𝓝 x,F z=F x := by
  intro he
  have hxcl : x∈closure {z:ℂ | 0<z.im} := by
    rw [closure_setOfPred_lt_im]
    exact hx0.ge
  have : NeBot (𝓝[{z:ℂ | 0<z.im}] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hf : ∀ᶠz in 𝓝[{z:ℂ | 0<z.im}] x,False := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx),self_mem_nhdsWithin] with z hz hzU hzpos
    have hh := hp z hzU hzpos
    rw [hz,hFx0] at hh
    exact lt_irrefl _ hh
  obtain ⟨z,hz⟩ := hf.exists
  exact hz
lemma holomorphic_map_nhds_at_real_boundary {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hp : ∀z∈U,0<z.im → 0<(F z).im)
    {x : ℂ} (hx : x∈U) (hx0 : x.im=0) (hFx0 : (F x).im=0) :
    map F (𝓝 x)=𝓝 (F x) := by
  apply le_antisymm
  · exact ((hd x hx).differentiableAt (hU.mem_nhds hx)).continuousAt
  · exact (hd.analyticAt (hU.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds.resolve_left
      (not_eventually_constant_at_real_boundary hU hp hx hx0 hFx0)
lemma holomorphic_injOn_upperClosed {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hp : ∀z∈U,0<(F z).im ↔ 0<z.im)
    (hr : ∀z∈U,z.im=0 → (F z).im=0)
    (hi : InjOn F (U∩{z:ℂ | 0<z.im})) :
    InjOn F (U∩{z:ℂ | 0≤z.im}) := by
  have hb : ∀x∈U,∀y∈U,x.im=0 → y.im=0 → F x=F y → x=y := by
    intro x hx y hy hx0 hy0 he
    by_contra hxy
    obtain ⟨A,B,hA,hB,hxA,hyB,hAB⟩ := t2_separation hxy
    have hxn := holomorphic_map_nhds_at_real_boundary hU hd (fun z hz => (hp z hz).mpr)
      hx hx0 (hr x hx hx0)
    have hyn := holomorphic_map_nhds_at_real_boundary hU hd (fun z hz => (hp z hz).mpr)
      hy hy0 (hr y hy hy0)
    have hAx : F '' (A∩U) ∈ 𝓝 (F x) := by
      rw [←hxn]
      exact image_mem_map ((hA.inter hU).mem_nhds ⟨hxA,hx⟩)
    have hBy : F '' (B∩U) ∈ 𝓝 (F x) := by
      rw [he,←hyn]
      exact image_mem_map ((hB.inter hU).mem_nhds ⟨hyB,hy⟩)
    have hxcl : F x∈closure {z:ℂ | 0<z.im} := by
      rw [closure_setOfPred_lt_im]
      exact (hr x hx hx0).ge
    have : NeBot (𝓝[{z:ℂ | 0<z.im}] (F x)) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    have hmeet : ∀ᶠz in 𝓝[{z:ℂ | 0<z.im}] (F x),
        z∈F '' (A∩U) ∧ z∈F '' (B∩U) ∧ 0<z.im := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hAx,
        mem_nhdsWithin_of_mem_nhds hBy,self_mem_nhdsWithin] with z hzA hzB hzpos
      exact ⟨hzA,hzB,hzpos⟩
    obtain ⟨w,⟨a,ha,rfl⟩,⟨b,hb,hbe⟩,hwpos⟩ := hmeet.exists
    have hap : 0<a.im := (hp a ha.2).mp hwpos
    have hbp : 0<b.im := (hp b hb.2).mp (by rwa [hbe])
    have hab : a=b := hi ⟨ha.2,hap⟩ ⟨hb.2,hbp⟩ hbe.symm
    exact Set.disjoint_left.mp hAB ha.1 (hab.symm ▸ hb.1)
  intro x hx y hy he
  by_cases hxpos : 0<x.im
  · have hypos : 0<y.im := (hp y hy.1).mp (by rw [←he];exact (hp x hx.1).mpr hxpos)
    exact hi ⟨hx.1,hxpos⟩ ⟨hy.1,hypos⟩ he
  · have hx0 : x.im=0 := le_antisymm (le_of_not_gt hxpos) hx.2
    have hy0 : y.im=0 := by
      have hynp : ¬0<y.im := by
        intro h
        have hh := (hp y hy.1).mpr h
        rw [←he,hr x hx.1 hx0] at hh
        exact lt_irrefl _ hh
      exact le_antisymm (le_of_not_gt hynp) hy.2
    exact hb x hx.1 y hy.1 hx0 hy0 he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.SchwarzReflectionInteriorInjectivity ===
section
open Set Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma schwarzReflect_strict_upper_iff {U : Set ℂ} {f : ℂ → ℂ}
    (hs : ∀z∈U,conj z∈U)
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) {z : ℂ} (hz : z∈U) :
    0<(schwarzReflect f z).im ↔ 0<z.im := by
  by_cases hzpos : 0<z.im
  · rw [schwarzReflect_eq hzpos.le]
    exact iff_of_true (hp z hz hzpos) hzpos
  · have hzn : z.im≤0 := le_of_not_gt hzpos
    by_cases hz0 : z.im=0
    · rw [schwarzReflect_eq hz0.ge,hr z hz hz0]
      exact iff_of_false (lt_irrefl _) hzpos
    · have hzneg : z.im<0 := lt_of_le_of_ne hzn hz0
      have hcp := hp (conj z) (hs z hz) (by simpa only [conj_im,neg_pos] using hzneg)
      simp only [schwarzReflect,if_neg (not_le_of_gt hzneg),conj_im]
      exact iff_of_false (by linarith) hzpos
lemma injOn_schwarzReflect_of_injOn_upper {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hi : InjOn f (U∩{z : ℂ | 0<z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) : InjOn (schwarzReflect f) U := by
  have hFd := differentiableOn_schwarzReflect hU hs hc hd hr
  have hFp : ∀z∈U,0<(schwarzReflect f z).im ↔ 0<z.im :=
    fun _ hz => schwarzReflect_strict_upper_iff hs hr hp hz
  have hFr : ∀z∈U,z.im=0 → (schwarzReflect f z).im=0 := by
    intro z hz hz0
    rw [schwarzReflect_eq hz0.ge,hr z hz hz0]
  have hFi : InjOn (schwarzReflect f) (U∩{z : ℂ | 0<z.im}) := by
    intro z hz w hw he
    rw [schwarzReflect_eq (show 0<z.im from hz.2).le,
      schwarzReflect_eq (show 0<w.im from hw.2).le] at he
    exact hi hz hw he
  have hclosed := holomorphic_injOn_upperClosed hU hFd hFp hFr hFi
  have hic : InjOn f (U∩{z : ℂ | 0≤z.im}) := by
    intro z hz w hw he
    apply hclosed hz hw
    rwa [schwarzReflect_eq hz.2,schwarzReflect_eq hw.2]
  exact injOn_schwarzReflect hs hic hr hp
lemma schwarzReflect_deriv_ne_zero_of_injOn_upper {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hi : InjOn f (U∩{z : ℂ | 0<z.im}))
    (hr : ∀z∈U,z.im=0 → (f z).im=0)
    (hp : ∀z∈U,0<z.im → 0<(f z).im) :
    ∀z∈U,deriv (schwarzReflect f) z≠0 :=
  fun _ hz => holomorphicInjOn_deriv_ne_zero hU
    (differentiableOn_schwarzReflect hU hs hc hd hr)
    (injOn_schwarzReflect_of_injOn_upper hU hs hc hd hi hr hp) hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.InjectiveCircleReflectionSides ===
section
open Set Function Metric Filter Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma exists_local_injective_circle_reflection_sides {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hs : ∀z∈U,conj z∈U)
    (hc : ContinuousOn f (U∩{z : ℂ | 0≤z.im}))
    (hd : ∀z∈U,0<z.im → DifferentiableAt ℂ f z)
    (hi : InjOn f (U∩{z : ℂ | 0<z.im}))
    (hinside : ∀z∈U,0<z.im → ‖f z‖<1)
    (hcircle : ∀z∈U,z.im=0 → ‖f z‖=1)
    (hpole : ∀z∈U,0≤z.im → f z≠1)
    {a : ℂ} (ha : a∈U) (ha0 : a.im=0) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ a∈V ∧ V⊆U ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧ EqOn F f (V∩{z : ℂ | 0≤z.im}) ∧
      ∀z∈V, ‖F z‖<1 ↔ 0<z.im := by
  let g : ℂ → ℂ := fun z => diskHalfPlane (f z)
  have hgc : ContinuousOn g (U∩{z : ℂ | 0≤z.im}) :=
    continuousOn_diskHalfPlane.comp hc (fun z hz => hpole z hz.1 hz.2)
  have hgd : ∀z∈U,0<z.im → DifferentiableAt ℂ g z := by
    intro z hz hz0
    exact (differentiableAt_diskHalfPlane (hpole z hz hz0.le)).comp z (hd z hz hz0)
  have hgr : ∀z∈U,z.im=0 → (g z).im=0 := by
    intro z hz hz0
    exact diskHalfPlane_real (hpole z hz hz0.ge) (hcircle z hz hz0)
  have hgi : InjOn g (U∩{z : ℂ | 0<z.im}) := by
    intro z hz w hw he
    apply hi hz hw
    exact diskHalfPlane_injOn_nonpole (hpole z hz.1 (show 0<z.im from hz.2).le)
      (hpole w hw.1 (show 0<w.im from hw.2).le) he
  have hgp : ∀z∈U,0<z.im → 0<(g z).im :=
    fun z hz hz0 => diskHalfPlane_pos (hinside z hz hz0)
  let H := schwarzReflect g
  have hHi : InjOn H U := injOn_schwarzReflect_of_injOn_upper hU hs hgc hgd hgi hgr hgp
  have hHc : ContinuousOn H U := continuousOn_schwarzReflect hs hgc hgr
  have hHd : DifferentiableOn ℂ H U := differentiableOn_schwarzReflect hU hs hgc hgd hgr
  have hHa : H a+I≠0 := by
    change schwarzReflect g a+I≠0
    rw [schwarzReflect_eq ha0.ge]
    exact diskHalfPlane_add_I_ne_zero (hpole a ha ha0.ge)
  have hnbhd : U∩{z : ℂ | H z+I≠0} ∈ 𝓝 a := by
    apply inter_mem (hU.mem_nhds ha)
    exact ((hHc.continuousAt (hU.mem_nhds ha)).add_const I).eventually
      (isOpen_ne |>.mem_nhds hHa)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  refine ⟨ball a ε,fun z => halfPlaneDisk (H z),isOpen_ball,mem_ball_self hε,
    fun z hz => (hball hz).1,?_,?_,?_,?_⟩
  · intro z hz
    exact ((differentiableAt_halfPlaneDisk (hball hz).2).comp z
      ((hHd z (hball hz).1).differentiableAt (hU.mem_nhds (hball hz).1))).differentiableWithinAt
  · intro z hz w hw he
    apply hHi (hball hz).1 (hball hw).1
    exact halfPlaneDisk_injOn_nonpole (hball hz).2 (hball hw).2 he
  · intro z hz
    change halfPlaneDisk (schwarzReflect g z)=f z
    rw [schwarzReflect_eq hz.2]
    exact halfPlaneDisk_diskHalfPlane (hpole z (hball hz.1).1 hz.2)
  · intro z hz
    rw [halfPlaneDisk_norm_lt_iff (hball hz).2]
    exact schwarzReflect_strict_upper_iff hs hgr hgp (hball hz).1
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ContinuationBoundaryValues ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma norm_eq_one_on_real_continuation {R : ℝ} {V : Set ℂ} {f F : ℂ → ℂ}
    (hV : IsOpen V) (hVR : V⊆ball 0 R) (hF : ContinuousOn F V)
    (he : EqOn F f (V∩{z:ℂ | 0<z.im}))
    (ht : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1))
    {p : ℂ} (hp : p∈V) (hp0 : p.im=0) : ‖F p‖=1 := by
  have hpn : ‖p‖<R := mem_ball_zero_iff.mp (hVR hp)
  have hpc : p∈closure (upperSemidisk R) := mem_closure_upperSemidisk hpn hp0.ge
  have : NeBot (𝓝[upperSemidisk R] p) := mem_closure_iff_nhdsWithin_neBot.mp hpc
  have heq : F =ᶠ[𝓝[upperSemidisk R] p] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hp),self_mem_nhdsWithin] with z hzV hzU
    exact he ⟨hzV,hzU.2⟩
  have hf : Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 ‖F p‖) := by
    apply ((hF.continuousAt (hV.mem_nhds hp)).norm.tendsto.mono_left nhdsWithin_le_nhds).congr'
    exact heq.mono (fun z hz => congrArg norm hz)
  exact tendsto_nhds_unique hf (ht p hpn.le hp0)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.InjectiveModulusContinuation ===
section
open Set Function Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
lemma exists_injective_continuation_of_modulus_trace_sides {R : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hi : InjOn f (upperSemidisk R)) (hu : ∀z∈upperSemidisk R,‖f z‖<1)
    (ht : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F f (V∩{z:ℂ | 0<z.im}) ∧ (∀z∈V,deriv F z≠0) ∧
      ∀z∈V,‖F z‖<1 ↔ 0<z.im := by
  obtain ⟨V₀,F₀,hV₀,h00,hV₀R,hF₀d,hF₀e⟩ :=
    exists_local_holomorphic_continuation_of_modulus_trace hR hd hu ht
  have hF₀r : ∀z∈V₀,z.im=0 → ‖F₀ z‖=1 :=
    fun z hz hz0 => norm_eq_one_on_real_continuation hV₀ hV₀R hF₀d.continuousOn hF₀e ht hz hz0
  have hn0 : ‖F₀ 0‖=1 := hF₀r 0 h00 (by simp)
  let a : ℂ := -conj (F₀ 0)
  have ha : ‖a‖=1 := by simpa only [a,norm_neg,norm_conj] using hn0
  have ha0 : a≠0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have hval : a*F₀ 0 = -1 := by
    dsimp only [a]
    rw [neg_mul,←normSq_eq_conj_mul_self,normSq_eq_norm_sq,hn0]
    norm_num
  let q : ℂ → ℂ := fun z => a*F₀ z
  have hqc : ContinuousAt q 0 := ((hF₀d 0 h00).differentiableAt (hV₀.mem_nhds h00)).continuousAt.const_mul a
  have hq0 : q 0≠1 := by change a*F₀ 0≠1;rw [hval];norm_num
  have hnb : V₀∩{z:ℂ | q z≠1} ∈ 𝓝 (0:ℂ) :=
    inter_mem (hV₀.mem_nhds h00) (hqc.eventually (isOpen_ne.mem_nhds hq0))
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hnb
  let U := ball (0:ℂ) r
  have hU : IsOpen U := isOpen_ball
  have hs : ∀z∈U,conj z∈U := by
    intro z hz
    simpa only [U,mem_ball_zero_iff,norm_conj] using hz
  have hqcont : ContinuousOn q (U∩{z:ℂ | 0≤z.im}) :=
    (hF₀d.continuousOn.mono (fun _ hz => (hrsub hz.1).1)).const_mul a
  have hqd : ∀z∈U,0<z.im → DifferentiableAt ℂ q z := by
    intro z hz _
    exact ((hF₀d z (hrsub hz).1).differentiableAt (hV₀.mem_nhds (hrsub hz).1)).const_mul a
  have hqr : ∀z∈U,z.im=0 → ‖q z‖=1 := by
    intro z hz hz0
    change ‖a*F₀ z‖=1
    rw [norm_mul,ha,hF₀r z (hrsub hz).1 hz0,one_mul]
  have hqp : ∀z∈U,0≤z.im → q z≠1 := fun z hz _ => (hrsub hz).2
  have hzi : ∀z∈U,0<z.im → z∈upperSemidisk R :=
    fun z hz hz0 => ⟨hV₀R (hrsub hz).1,hz0⟩
  have hqu : ∀z∈U,0<z.im → ‖q z‖<1 := by
    intro z hz hz0
    change ‖a*F₀ z‖<1
    rw [norm_mul,ha,one_mul,hF₀e ⟨(hrsub hz).1,hz0⟩]
    exact hu z (hzi z hz hz0)
  have hqi : InjOn q (U∩{z:ℂ | 0<z.im}) := by
    intro z hz w hw he
    have hzw : F₀ z=F₀ w := mul_left_cancel₀ ha0 he
    rw [hF₀e ⟨(hrsub hz.1).1,hz.2⟩,hF₀e ⟨(hrsub hw.1).1,hw.2⟩] at hzw
    exact hi (hzi z hz.1 hz.2) (hzi w hw.1 hw.2) hzw
  obtain ⟨V,H,hV,h0,hVU,hHd,hHi,hHe,hHsides⟩ := exists_local_injective_circle_reflection_sides
    hU hs hqcont hqd hqi hqu hqr hqp (mem_ball_self hr) (by simp)
  let F : ℂ → ℂ := fun z => a⁻¹*H z
  have hFd : DifferentiableOn ℂ F V := hHd.const_mul _
  have hFi : InjOn F V := by
    intro z hz w hw he
    exact hHi hz hw (mul_left_cancel₀ (inv_ne_zero ha0) he)
  refine ⟨V,F,hV,h0,fun z hz => hV₀R (hrsub (hVU hz)).1,hFd,hFi,?_,
    fun z hz => holomorphicInjOn_deriv_ne_zero hV hFd hFi hz,?_⟩
  · intro z hz
    change a⁻¹*H z=f z
    rw [hHe ⟨hz.1,(show 0<z.im from hz.2).le⟩]
    change a⁻¹*(a*F₀ z)=f z
    rw [←mul_assoc,inv_mul_cancel₀ ha0,one_mul]
    exact hF₀e ⟨(hrsub (hVU hz.1)).1,hz.2⟩
  · intro z hz
    change ‖a⁻¹*H z‖<1 ↔ 0<z.im
    rw [norm_mul,norm_inv,ha,inv_one,one_mul]
    exact hHsides z hz
lemma exists_injective_continuation_of_modulus_trace {R : ℝ} {f : ℂ → ℂ}
    (hR : 0<R) (hd : DifferentiableOn ℂ f (upperSemidisk R))
    (hi : InjOn f (upperSemidisk R)) (hu : ∀z∈upperSemidisk R,‖f z‖<1)
    (ht : ∀p:ℂ,‖p‖≤R → p.im=0 →
      Tendsto (fun z => ‖f z‖) (𝓝[upperSemidisk R] p) (𝓝 1)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F f (V∩{z:ℂ | 0<z.im}) ∧ ∀z∈V,deriv F z≠0 := by
  obtain ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn,_⟩ :=
    exists_injective_continuation_of_modulus_trace_sides hR hd hi hu ht
  exact ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ExteriorDiskNormalization ===
section
open Set Function Filter Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
public def exteriorDiskNormalization (c : ℂ) (r : ℝ) (hr : 0<r) : Sphere ≃ₜ Sphere :=
  (affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')).symm.trans CannonMobius.inversion
lemma affineSphere_image_unit_closedBall (c : ℂ) {r : ℝ} (hr : 0<r) :
    affineSphere (r:ℂ) c (by exact_mod_cast hr.ne') ''
      (((↑) : ℂ → Sphere) '' closedBall 0 1) =
      ((↑) : ℂ → Sphere) '' closedBall c r := by
  rw [closedBall_eq_affine_image hr.le c,image_image,image_image]
  congr 1
  funext z
  rw [affineSphere_coe]
  congr 1
  simp only [Complex.real_smul,mul_comm,add_comm]
lemma exteriorDiskNormalization_image (c : ℂ) {r : ℝ} (hr : 0<r) :
    exteriorDiskNormalization c r hr ''
      ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ) =
      ((↑) : ℂ → Sphere) '' ball 0 1 := by
  let A := affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
  have hA : A '' (((↑) : ℂ → Sphere) '' closedBall 0 1)=
      ((↑) : ℂ → Sphere) '' closedBall c r := affineSphere_image_unit_closedBall c hr
  have hAi : A.symm '' ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ)=
      ((((↑) : ℂ → Sphere) '' closedBall 0 1)ᶜ) := by
    rw [←hA,←A.image_compl,image_image]
    simp only [A.symm_apply_apply, image_id']
  change (CannonMobius.inversion ∘ A.symm) '' _ = _
  rw [image_comp,hAi,←inversion_preimage_unitDisk,
    image_preimage_eq _ CannonMobius.inversion.surjective]
lemma isConformalEquivalence_exteriorDiskNormalization (c : ℂ) {r : ℝ} (hr : 0<r) :
    IsConformalEquivalence (exteriorDiskNormalization c r hr)
      ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ)
      (((↑) : ℂ → Sphere) '' ball 0 1) := by
  have he := isConformalEquivalence_of_homeomorph (exteriorDiskNormalization c r hr)
    ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ)
    (fun p _ => (isConformalAt_inversion _).comp
      (isConformalAt_affineSphere_symm (r:ℂ) c (by exact_mod_cast hr.ne') p))
    (fun p _ => (isConformalAt_affineSphere (r:ℂ) c (by exact_mod_cast hr.ne') _).comp
      (isConformalAt_inversion p))
  rwa [exteriorDiskNormalization_image c hr] at he
lemma circular_exterior_boundary_chart_continuation {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R r : ℝ} {c : ℂ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ))
    (hr : 0<r) (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization c r hr (f (κ z : Sphere))))
        (V∩{z : ℂ | 0<z.im}) :=
  conformal_disk_boundary_chart_continuation hU
    (hf.trans (isConformalEquivalence_exteriorDiskNormalization c hr)) hR hκ hm hc hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.InjectiveConformalBoundaryChart ===
section
open Set Function Filter Metric Complex
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma injective_conformal_disk_boundary_chart_sides {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R : ℝ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U (((↑) : ℂ → Sphere) '' ball (0:ℂ) 1))
    (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hi : InjOn κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (f (κ z : Sphere))) (V∩{z : ℂ | 0<z.im}) ∧
      (∀z∈V,deriv F z≠0) ∧ ∀z∈V,‖F z‖<1 ↔ 0<z.im := by
  obtain ⟨hd,hu,ht⟩ := conformal_disk_boundary_chart_data hU hf hκ hm hc hb
  have hgi : InjOn (fun z => finiteCoord (f (κ z : Sphere))) (upperSemidisk R) := by
    intro z hz w hw he
    apply hi hz hw
    apply OnePoint.coe_injective
    apply hf.bijOn.injOn (hm z hz) (hm w hw)
    obtain ⟨a,_,ha⟩ := hf.2.1 (hm z hz)
    obtain ⟨b,_,hb⟩ := hf.2.1 (hm w hw)
    change finiteCoord (f (κ z : Sphere))=finiteCoord (f (κ w : Sphere)) at he
    rw [←ha,←hb,finiteCoord_coe,finiteCoord_coe] at he
    rw [←ha,←hb,he]
  exact exists_injective_continuation_of_modulus_trace_sides hR hd hgi hu ht
lemma injective_conformal_disk_boundary_chart {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R : ℝ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U (((↑) : ℂ → Sphere) '' ball (0:ℂ) 1))
    (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hi : InjOn κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (f (κ z : Sphere))) (V∩{z : ℂ | 0<z.im}) ∧
      ∀z∈V,deriv F z≠0 := by
  obtain ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn,_⟩ :=
    injective_conformal_disk_boundary_chart_sides hU hf hR hκ hi hm hc hb
  exact ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn⟩
lemma injective_circular_exterior_boundary_chart_sides {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R r : ℝ} {c : ℂ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ))
    (hr : 0<r) (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hi : InjOn κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization c r hr (f (κ z : Sphere))))
        (V∩{z : ℂ | 0<z.im}) ∧ (∀z∈V,deriv F z≠0) ∧ ∀z∈V,‖F z‖<1 ↔ 0<z.im :=
  injective_conformal_disk_boundary_chart_sides hU
    (hf.trans (isConformalEquivalence_exteriorDiskNormalization c hr)) hR hκ hi hm hc hb
lemma injective_circular_exterior_boundary_chart {U : Set Sphere}
    {f : Sphere → Sphere} {κ : ℂ → ℂ} {R r : ℝ} {c : ℂ}
    (hU : IsOpen U)
    (hf : IsConformalEquivalence f U ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ))
    (hr : 0<r) (hR : 0<R) (hκ : DifferentiableOn ℂ κ (upperSemidisk R))
    (hi : InjOn κ (upperSemidisk R))
    (hm : ∀z∈upperSemidisk R,(κ z : Sphere)∈U)
    (hc : ∀p:ℂ,‖p‖≤R → p.im=0 → ContinuousAt κ p)
    (hb : ∀p:ℂ,‖p‖≤R → p.im=0 → (κ p : Sphere)∉U) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧ V⊆ball 0 R ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization c r hr (f (κ z : Sphere))))
        (V∩{z : ℂ | 0<z.im}) ∧ ∀z∈V,deriv F z≠0 := by
  obtain ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn,_⟩ :=
    injective_circular_exterior_boundary_chart_sides hU hf hr hR hκ hi hm hc hb
  exact ⟨V,F,hV,h0,hVR,hFd,hFi,hFe,hFn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundExteriorBoundaryChart ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def unitExteriorBoundaryChart (p z : ℂ) : ℂ := -p/halfPlaneDisk z
public def roundExteriorBoundaryChart (c : ℂ) (r : ℝ) (p z : ℂ) : ℂ :=
  c+(r:ℂ)*unitExteriorBoundaryChart p z
lemma unitExteriorBoundaryChart_zero (p : ℂ) : unitExteriorBoundaryChart p 0=p := by
  simp [unitExteriorBoundaryChart,halfPlaneDisk]
lemma cayley_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖<1) : halfPlaneDisk z≠0 := by
  apply div_ne_zero
  · intro he
    have := congrArg norm (sub_eq_zero.mp he)
    simp only [norm_I] at this
    linarith
  · intro he
    have : z = -I := eq_neg_of_add_eq_zero_left he
    rw [this,norm_neg,norm_I] at hz
    exact (lt_irrefl (1:ℝ)) hz
lemma cayley_den_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖<1) : z+I≠0 := by
  intro he
  have : z = -I := eq_neg_of_add_eq_zero_left he
  rw [this,norm_neg,norm_I] at hz
  exact (lt_irrefl (1:ℝ)) hz
lemma differentiableAt_unitExteriorBoundaryChart (p : ℂ) {z : ℂ} (hz : ‖z‖<1) :
    DifferentiableAt ℂ (unitExteriorBoundaryChart p) z :=
  (differentiableAt_const (-p)).div
    (differentiableAt_halfPlaneDisk (cayley_den_ne_zero_of_norm_lt_one hz))
    (cayley_ne_zero_of_norm_lt_one hz)
lemma unitExteriorBoundaryChart_norm_gt_one {p z : ℂ} (hp : ‖p‖=1)
    (hz : ‖z‖<1) (hi : 0<z.im) : 1<‖unitExteriorBoundaryChart p z‖ := by
  rw [unitExteriorBoundaryChart,norm_div,norm_neg,hp]
  exact (lt_div_iff₀ (norm_pos_iff.mpr (cayley_ne_zero_of_norm_lt_one hz))).mpr
    (by simpa only [one_mul] using halfPlaneDisk_norm_lt hi)
lemma unitExteriorBoundaryChart_norm_eq_one {p z : ℂ} (hp : ‖p‖=1)
    (hi : z.im=0) : ‖unitExteriorBoundaryChart p z‖=1 := by
  rw [unitExteriorBoundaryChart,norm_div,norm_neg,hp,halfPlaneDisk_norm_eq hi,div_one]
lemma roundExteriorBoundaryChart_norm {c p z : ℂ} {r : ℝ} (hr : 0<r) :
    ‖roundExteriorBoundaryChart c r p z-c‖=r*‖unitExteriorBoundaryChart p z‖ := by
  simp only [roundExteriorBoundaryChart,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
lemma roundExteriorBoundaryChart_differentiable (c p : ℂ) (r : ℝ) {z : ℂ}
    (hz : ‖z‖<1) : DifferentiableAt ℂ (roundExteriorBoundaryChart c r p) z :=
  (differentiableAt_const c).add ((differentiableAt_unitExteriorBoundaryChart p hz).const_mul _)
lemma roundExteriorBoundaryChart_exterior {c p z : ℂ} {r : ℝ} (hr : 0<r)
    (hp : ‖p‖=1) (hz : ‖z‖<1) (hi : 0<z.im) :
    roundExteriorBoundaryChart c r p z∉closedBall c r := by
  rw [mem_closedBall_iff_norm,roundExteriorBoundaryChart_norm hr]
  exact not_le.mpr (by nlinarith [unitExteriorBoundaryChart_norm_gt_one hp hz hi])
lemma roundExteriorBoundaryChart_boundary {c p z : ℂ} {r : ℝ} (hr : 0<r)
    (hp : ‖p‖=1) (hi : z.im=0) : roundExteriorBoundaryChart c r p z∈sphere c r := by
  rw [mem_sphere_iff_norm,roundExteriorBoundaryChart_norm hr,
    unitExteriorBoundaryChart_norm_eq_one hp hi,mul_one]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundExteriorBoundaryInjectivity ===
section
open Set Function Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma unitExteriorBoundaryChart_injOn {p : ℂ} (hp : p≠0) :
    InjOn (unitExteriorBoundaryChart p) (ball 0 1) := by
  intro z hz w hw he
  have hz1 : ‖z‖<1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖<1 := mem_ball_zero_iff.mp hw
  change -p/halfPlaneDisk z = -p/halfPlaneDisk w at he
  have hcross := (div_eq_div_iff (cayley_ne_zero_of_norm_lt_one hz1)
    (cayley_ne_zero_of_norm_lt_one hw1)).mp he
  have heq := mul_left_cancel₀ (neg_ne_zero.mpr hp) hcross
  exact halfPlaneDisk_injOn_nonpole (cayley_den_ne_zero_of_norm_lt_one hz1)
    (cayley_den_ne_zero_of_norm_lt_one hw1) heq.symm
lemma roundExteriorBoundaryChart_injOn (c : ℂ) {r : ℝ} {p : ℂ}
    (hr : 0<r) (hp : p≠0) : InjOn (roundExteriorBoundaryChart c r p) (ball 0 1) := by
  intro z hz w hw he
  change c+(r:ℂ)*unitExteriorBoundaryChart p z=c+(r:ℂ)*unitExteriorBoundaryChart p w at he
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  exact unitExteriorBoundaryChart_injOn hp hz hw (mul_left_cancel₀ hrc (add_left_cancel he))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticJordanBoundaryContinuation ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma analytic_jordan_boundary_injective_continuation_sides {S : Set ℂ} {α : ℂ → ℂ}
    {c d p : ℂ} {r s : ℝ} {f : Sphere → Sphere}
    (hS : IsOpen S) (hα : DifferentiableOn ℂ α S) (hi : InjOn α S)
    (hr : 0<r) (hs : 0<s) (hp : ‖p‖=1) (hDS : closedBall c r⊆S)
    (hf : IsConformalEquivalence f
      ((((↑) : ℂ → Sphere) '' (α '' closedBall c r))ᶜ)
      ((((↑) : ℂ → Sphere) '' closedBall d s)ᶜ)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization d s hs
        (f (α (roundExteriorBoundaryChart c r p z) : Sphere))))
        (V∩{z : ℂ | 0<z.im}) ∧ (∀z∈V,deriv F z≠0) ∧ ∀z∈V,‖F z‖<1 ↔ 0<z.im := by
  let κ := roundExteriorBoundaryChart c r p
  have hκ0 : κ 0=c+(r:ℂ)*p := by
    simp only [κ,roundExteriorBoundaryChart,unitExteriorBoundaryChart_zero]
  have h0D : κ 0∈closedBall c r := by
    rw [hκ0,mem_closedBall_iff_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hp,mul_one]
  have hκc : ContinuousAt κ 0 :=
    (roundExteriorBoundaryChart_differentiable c p r (by simp)).continuousAt
  obtain ⟨δ,hδ,hδS⟩ := Metric.mem_nhds_iff.mp (hκc.eventually (hS.mem_nhds (hDS h0D)))
  let R := min (1/2:ℝ) (δ/2)
  have hR : 0<R := by dsimp [R];positivity
  have hR1 : R<1 := by dsimp [R];nlinarith [min_le_left (1/2:ℝ) (δ/2)]
  have hRδ : R<δ := by dsimp [R];nlinarith [min_le_right (1/2:ℝ) (δ/2)]
  have hκS : ∀z:ℂ,‖z‖≤R → κ z∈S := by
    intro z hz
    exact hδS (by simpa only [mem_ball_zero_iff] using hz.trans_lt hRδ)
  let E := α '' closedBall c r
  let U := (((↑) : ℂ → Sphere) '' E)ᶜ
  have hEc : IsCompact E := (isCompact_closedBall c r).image_of_continuousOn
    (hα.continuousOn.mono hDS)
  have hU : IsOpen U := (hEc.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hkdiff (z : ℂ) (hz : ‖z‖≤R) : DifferentiableAt ℂ κ z :=
    roundExteriorBoundaryChart_differentiable c p r (hz.trans_lt hR1)
  have hdiff : DifferentiableOn ℂ (α ∘ κ) (upperSemidisk R) := by
    intro z hz
    have hzR := (mem_ball_zero_iff.mp hz.1).le
    exact (((hα _ (hκS z hzR)).differentiableAt (hS.mem_nhds (hκS z hzR))).comp z
      (hkdiff z hzR)).differentiableWithinAt
  have hm : ∀z∈upperSemidisk R,((α ∘ κ) z : Sphere)∈U := by
    intro z hz
    rintro ⟨w,⟨v,hv,he⟩,hwe⟩
    have hae : α v=α (κ z) := he.trans (OnePoint.coe_injective hwe)
    have hvz : v=κ z := hi (hDS hv) (hκS z (mem_ball_zero_iff.mp hz.1).le) hae
    apply roundExteriorBoundaryChart_exterior hr hp
      ((mem_ball_zero_iff.mp hz.1).trans hR1) hz.2
    exact hvz ▸ hv
  have hc : ∀z:ℂ,‖z‖≤R → z.im=0 → ContinuousAt (α ∘ κ) z := by
    intro z hz _
    exact ((hα _ (hκS z hz)).differentiableAt (hS.mem_nhds (hκS z hz))).continuousAt.comp
      (hkdiff z hz).continuousAt
  have hb : ∀z:ℂ,‖z‖≤R → z.im=0 → ((α ∘ κ) z : Sphere)∉U := by
    intro z _ hz hnot
    apply hnot
    refine ⟨α (κ z),⟨κ z,?_,rfl⟩,rfl⟩
    exact sphere_subset_closedBall (roundExteriorBoundaryChart_boundary hr hp hz)
  have hp0 : p≠0 := norm_ne_zero_iff.mp (by rw [hp];norm_num)
  have hkI : InjOn (α ∘ κ) (upperSemidisk R) := by
    apply hi.comp
    · exact (roundExteriorBoundaryChart_injOn c hr hp0).mono
        (fun z hz => mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz.1).trans hR1))
    · exact fun z hz => hκS z (mem_ball_zero_iff.mp hz.1).le
  obtain ⟨V,F,hV,h0,_,hFd,hFi,hFe,hFn,hFs⟩ := injective_circular_exterior_boundary_chart_sides hU hf hs hR
    hdiff hkI hm hc hb
  exact ⟨V,F,hV,h0,hFd,hFi,hFe,hFn,hFs⟩
lemma analytic_jordan_boundary_injective_continuation {S : Set ℂ} {α : ℂ → ℂ}
    {c d p : ℂ} {r s : ℝ} {f : Sphere → Sphere}
    (hS : IsOpen S) (hα : DifferentiableOn ℂ α S) (hi : InjOn α S)
    (hr : 0<r) (hs : 0<s) (hp : ‖p‖=1) (hDS : closedBall c r⊆S)
    (hf : IsConformalEquivalence f
      ((((↑) : ℂ → Sphere) '' (α '' closedBall c r))ᶜ)
      ((((↑) : ℂ → Sphere) '' closedBall d s)ᶜ)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧
      DifferentiableOn ℂ F V ∧ InjOn F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization d s hs
        (f (α (roundExteriorBoundaryChart c r p z) : Sphere))))
        (V∩{z : ℂ | 0<z.im}) ∧ ∀z∈V,deriv F z≠0 := by
  obtain ⟨V,F,hV,h0,hFd,hFi,hFe,hFn,_⟩ :=
    analytic_jordan_boundary_injective_continuation_sides hS hα hi hr hs hp hDS hf
  exact ⟨V,F,hV,h0,hFd,hFi,hFe,hFn⟩
lemma analytic_jordan_boundary_continuation {S : Set ℂ} {α : ℂ → ℂ}
    {c d p : ℂ} {r s : ℝ} {f : Sphere → Sphere}
    (hS : IsOpen S) (hα : DifferentiableOn ℂ α S) (hi : InjOn α S)
    (hr : 0<r) (hs : 0<s) (hp : ‖p‖=1) (hDS : closedBall c r⊆S)
    (hf : IsConformalEquivalence f
      ((((↑) : ℂ → Sphere) '' (α '' closedBall c r))ᶜ)
      ((((↑) : ℂ → Sphere) '' closedBall d s)ᶜ)) :
    ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧
      DifferentiableOn ℂ F V ∧
      EqOn F (fun z => finiteCoord (exteriorDiskNormalization d s hs
        (f (α (roundExteriorBoundaryChart c r p z) : Sphere))))
        (V∩{z : ℂ | 0<z.im}) := by
  obtain ⟨V,F,hV,h0,hFd,_,hFe,_⟩ :=
    analytic_jordan_boundary_injective_continuation hS hα hi hr hs hp hDS hf
  exact ⟨V,F,hV,h0,hFd,hFe⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalFiniteEmbedding ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma IsConformalOn.finite_open_embedding
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hi : InjOn f U) (hinf : ∞ ∈ U) (hfix : f ∞=∞) :
    DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' U) ∧
    (∀ S : Set ℂ, IsOpen S → S ⊆ ((↑) : ℂ → Sphere) ⁻¹' U →
      IsOpen ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S)) ∧
    InjOn (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' U) := by
  have hfin (z : ℂ) (hz : (z : Sphere) ∈ U) : f (z : Sphere) ≠ ∞ :=
    finite_image_of_fixes_infty hi hinf hfix hz
  refine ⟨fun z hz => (analyticAt_finite_map_of_conformal hU hf hz
    (hfin z hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro S hS hSU
    rw [finite_part_image_eq (fun z hz => hfin z (hSU hz))]
    apply IsOpen.preimage OnePoint.continuous_coe
    exact hf.isOpen_image hU (OnePoint.isOpen_image_coe.mpr hS)
      (by rintro _ ⟨z,hz,rfl⟩; exact hSU hz)
  · intro x hx y hy he
    apply OnePoint.coe_injective
    apply hi hx hy
    exact (coe_finiteCoord (hfin x hx)).symm.trans
      ((congrArg ((↑) : ℂ → Sphere) he).trans (coe_finiteCoord (hfin y hy)))
lemma finite_part_sphere_image {f : Sphere → Sphere} {S : Set ℂ}
    (hfin : ∀ z ∈ S, f (z : Sphere) ≠ ∞) :
    ((↑) : ℂ → Sphere) '' ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' S) =
      f '' (((↑) : ℂ → Sphere) '' S) := by
  rw [image_image, image_image]
  exact image_congr (fun z hz => coe_finiteCoord (hfin z hz))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalJordanCapImage ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_conformal_jordan_cap_image
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hi : InjOn f U) (hinf : ∞ ∈ U) (hfix : f ∞=∞)
    (H : ℂ ≃ₜ ℂ) (hHU : closedTerminalCap H ⊆ U) :
    ∃ K : ℂ ≃ₜ ℂ, f '' closedTerminalCap H = closedTerminalCap K := by
  obtain ⟨hd,ho,hij⟩ := hf.finite_open_embedding hU hi hinf hfix
  have hsub : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' U :=
    fun z hz => hHU ⟨z,hz,rfl⟩
  obtain ⟨K,_hKi,hKc,_hKf⟩ := exists_jordan_image_disk planarSchoenflies
    (hU.preimage OnePoint.continuous_coe) hd.continuousOn ho hij H hsub
  refine ⟨K,?_⟩
  rw [closedTerminalCap, ← finite_part_sphere_image
    (fun z hz => finite_image_of_fixes_infty hi hinf hfix (hsub hz)), hKc]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanCircularizationStep ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_jordan_circularization_step_full {I : Type*} [Finite I]
    (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) (j : I) :
    ∃ (K : I → ℂ ≃ₜ ℂ) (F : Sphere → Sphere) (c : ℂ) (r : ℝ),
      0<r ∧ IsPrincipalNormalized F ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (K i))) ∧
      jordanInterior (K j)=ball c r ∧
      (∀ i, i≠j → F '' closedTerminalCap (H i)=closedTerminalCap (K i)) ∧
      IsConformalEquivalence F (closedTerminalCap (H j))ᶜ
        ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ) ∧
      IsConformalEquivalence F (openCompletedRegion H) (openCompletedRegion K) := by
  classical
  obtain ⟨F,c,r,hr,hnorm,hF⟩ := exists_principal_jordan_circle_map (H j)
  let D := ((↑) : ℂ → Sphere) '' closedBall c r
  have hS : IsOpen (closedTerminalCap (H j))ᶜ :=
    (isCompact_closedTerminalCap (H j)).isClosed.isOpen_compl
  have hinf : ∞ ∈ (closedTerminalCap (H j))ᶜ := by
    rintro ⟨z,_hz,he⟩
    exact OnePoint.coe_ne_infty z he
  have hold := disjoint_closedTerminalCaps H hdisj
  have hinside (i : I) (hi : i≠j) :
      closedTerminalCap (H i) ⊆ (closedTerminalCap (H j))ᶜ := by
    intro p hp hpj
    exact Set.disjoint_left.mp (hold hi) hp hpj
  have himages (i : I) (hi : i≠j) :
      ∃ K : ℂ ≃ₜ ℂ, F '' closedTerminalCap (H i)=closedTerminalCap K :=
    exists_conformal_jordan_cap_image hF.1 hS hF.bijOn.injOn hinf hnorm.1 (H i)
      (hinside i hi)
  let J := roundJordanAt c r hr
  let K : I → ℂ ≃ₜ ℂ := fun i => if hi : i=j then J else (himages i hi).choose
  have hKj : K j=J := by simp [K]
  have hselected : closedTerminalCap (K j)=D := by
    rw [hKj]
    exact congrArg (fun S : Set ℂ => ((↑) : ℂ → Sphere) '' S)
      (roundJordanAt_closure c r hr)
  have hother (i : I) (hi : i≠j) :
      F '' closedTerminalCap (H i)=closedTerminalCap (K i) := by
    simpa only [K,dif_neg hi] using (himages i hi).choose_spec
  have hout (i : I) (hi : i≠j) : closedTerminalCap (K i) ⊆ Dᶜ := by
    rw [← hother i hi]
    rintro _ ⟨p,hp,rfl⟩
    exact hF.bijOn.mapsTo (hinside i hi hp)
  have hnew : Pairwise (Disjoint on fun i => closedTerminalCap (K i)) := by
    intro i k hik
    change Disjoint (closedTerminalCap (K i)) (closedTerminalCap (K k))
    by_cases hij : i=j
    · subst i
      rw [hselected]
      exact Set.disjoint_left.mpr (fun p hp hk => hout k hik.symm hk hp)
    by_cases hkj : k=j
    · subst k
      rw [hselected]
      exact Set.disjoint_left.mpr (fun p hp hk => hout i hij hp hk)
    apply Set.disjoint_left.mpr
    intro p hp hk
    rw [← hother i hij] at hp
    rw [← hother k hkj] at hk
    obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,he⟩ := hk
    have hyx : y=x := hF.bijOn.injOn (hinside k hkj hy) (hinside i hij hx) he
    exact Set.disjoint_left.mp (hold hik) hx (hyx ▸ hy)
  have hnewplane : Pairwise (Disjoint on fun i => closure (jordanInterior (K i))) := by
    intro i k hik
    exact Set.disjoint_left.mpr (fun z hz hk =>
      Set.disjoint_left.mp (hnew hik) ⟨z,hz,rfl⟩ ⟨z,hk,rfl⟩)
  have hsource : openCompletedRegion H ⊆ (closedTerminalCap (H j))ᶜ := by
    intro p hp hpj
    exact hp (mem_iUnion.mpr ⟨j,hpj⟩)
  have himage : F '' openCompletedRegion H=openCompletedRegion K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩ hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      by_cases hij : i=j
      · subst i
        rw [hselected] at hi
        exact hF.bijOn.mapsTo (hsource hx) hi
      · rw [← hother i hij] at hi
        obtain ⟨z,hz,he⟩ := hi
        have hzx : z=x := hF.bijOn.injOn (hinside i hij hz) (hsource hx) he
        exact hx (mem_iUnion.mpr ⟨i,hzx ▸ hz⟩)
    · intro y hy
      have hyout : y ∈ Dᶜ := by
        intro hyd
        exact hy (mem_iUnion.mpr ⟨j,hselected.symm ▸ hyd⟩)
      obtain ⟨x,hxS,hxy⟩ := hF.bijOn.surjOn hyout
      refine ⟨x,?_,hxy⟩
      intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hij : i=j
      · exact hxS (hij ▸ hi)
      · apply hy
        apply mem_iUnion.mpr
        refine ⟨i,?_⟩
        rw [← hother i hij, ← hxy]
        exact mem_image_of_mem F hi
  refine ⟨K,F,c,r,hr,hnorm,hnewplane,?_,hother,hF,?_⟩
  · rw [hKj]
    exact roundJordanAt_interior c r hr
  · rw [← himage]
    exact isConformalEquivalence_of_injOn (fun p hp => hF.1 p (hsource hp))
      (isOpen_openCompletedRegion H) (hF.bijOn.injOn.mono hsource)
lemma exists_jordan_circularization_step {I : Type*} [Finite I]
    (H : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) (j : I) :
    ∃ (K : I → ℂ ≃ₜ ℂ) (F : Sphere → Sphere) (c : ℂ) (r : ℝ),
      0<r ∧ IsPrincipalNormalized F ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (K i))) ∧
      jordanInterior (K j)=ball c r ∧
      (∀ i, i≠j → F '' closedTerminalCap (H i)=closedTerminalCap (K i)) ∧
      IsConformalEquivalence F (openCompletedRegion H) (openCompletedRegion K) := by
  obtain ⟨K,F,c,r,hr,hn,hd,hs,ho,_,hf⟩ :=
    exists_jordan_circularization_step_full H hdisj j
  exact ⟨K,F,c,r,hr,hn,hd,hs,ho,hf⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalComposition ===
section
open Set Function Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma principal_remainder_comp {F G : ℂ → ℂ}
    (hF : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    (hG : (fun z => G z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    (fun z => G (F z)-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    exact isCompact_singleton.compl_mem_cocompact
  have ht := (principal_remainder_tendsto_zero hF).mul
    (tendsto_inv₀_cobounded (α := ℂ))
  have hratio : Tendsto (fun z => F z/z) (cobounded ℂ) (𝓝 1) := by
    have h := ht.add_const 1
    simp only [zero_mul, zero_add] at h
    apply h.congr'
    filter_upwards [hn] with z hz
    field_simp
    ring
  have hi : (fun z => (F z)⁻¹) =O[cobounded ℂ] (fun z => z⁻¹) := by
    apply isBigO_of_div_tendsto_nhds
      (hn.mono (fun z hz he => (hz (inv_eq_zero.mp he)).elim)) (1 : ℂ)
    change Tendsto (fun z => (F z)⁻¹ / z⁻¹) (cobounded ℂ) (𝓝 1)
    simpa only [inv_div, inv_one, Pi.div_apply, div_inv_eq_mul, div_eq_mul_inv,
      Pi.inv_apply, mul_inv_rev, inv_inv, mul_comm] using hratio.inv₀ one_ne_zero
  have h := ((hG.comp_tendsto (principal_tendsto_cobounded hF)).trans hi).add hF
  exact h.congr_left (fun z => by dsimp only [Function.comp_apply]; ring)
lemma IsPrincipalNormalized.comp {f g : Sphere → Sphere}
    (hg : IsPrincipalNormalized g) (hf : IsPrincipalNormalized f) :
    IsPrincipalNormalized (g ∘ f) := by
  refine ⟨by simp only [Function.comp_apply,hf.1,hg.1], ?_⟩
  have h := principal_remainder_comp hf.2 hg.2
  have hn : ∀ᶠ z : ℂ in cobounded ℂ, finiteCoord (f (z : Sphere)) ≠ 0 :=
    (principal_tendsto_cobounded hf.2).eventually (show ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 from by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact)
  apply h.congr'
  · filter_upwards [hn] with z hz
    have hfin : f (z : Sphere) ≠ ∞ := by
      intro he
      apply hz
      rw [he]
      rfl
    rw [coe_finiteCoord hfin]
    rfl
  · exact Filter.Eventually.of_forall (fun _ => rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanCircularizationSequence ===
section
open Set Function Metric Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure FiniteJordanConfiguration (I : Type*) where
  hole : I → ℂ ≃ₜ ℂ
  disjoint : Pairwise (Disjoint on fun i => closure (jordanInterior (hole i)))
namespace FiniteJordanConfiguration
variable {I : Type*} [Finite I]
public def region (C : FiniteJordanConfiguration I) : Set Sphere := openCompletedRegion C.hole
lemma region_open (C : FiniteJordanConfiguration I) : IsOpen C.region :=
  isOpen_openCompletedRegion C.hole
lemma region_connected (C : FiniteJordanConfiguration I) : IsConnected C.region :=
  isConnected_openCompletedRegion C.hole C.disjoint
omit [Finite I] in
lemma infty_mem_region (C : FiniteJordanConfiguration I) : ∞ ∈ C.region := by
  intro h
  obtain ⟨i,z,_hz,he⟩ := mem_iUnion.mp h
  exact OnePoint.coe_ne_infty z he
public structure Step (C : FiniteJordanConfiguration I) (j : I) where
  target : FiniteJordanConfiguration I
  map : Sphere → Sphere
  center : ℂ
  radius : ℝ
  radius_pos : 0<radius
  principal : IsPrincipalNormalized map
  selected : jordanInterior (target.hole j)=ball center radius
  others : ∀ i, i≠j → map '' closedTerminalCap (C.hole i)=closedTerminalCap (target.hole i)
  conformal : IsConformalEquivalence map C.region target.region
  exterior_conformal : IsConformalEquivalence map (closedTerminalCap (C.hole j))ᶜ
    ((((↑) : ℂ → Sphere) '' closedBall center radius)ᶜ)
lemma step_nonempty (C : FiniteJordanConfiguration I) (j : I) : Nonempty (Step C j) := by
  obtain ⟨K,F,c,r,hr,hp,hd,hsel,ho,hext,hconf⟩ :=
    exists_jordan_circularization_step_full C.hole C.disjoint j
  exact ⟨⟨⟨K,hd⟩,F,c,r,hr,hp,hsel,ho,hconf,hext⟩⟩
public def chosenStep (C : FiniteJordanConfiguration I) (j : I) : Step C j :=
  Classical.choice (step_nonempty C j)
public def iterate (C : FiniteJordanConfiguration I) (schedule : ℕ → I) : ℕ → FiniteJordanConfiguration I
  | 0 => C
  | n+1 => (chosenStep (iterate C schedule n) (schedule n)).target
public def stageMap (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) : Sphere → Sphere :=
  (chosenStep (iterate C schedule n) (schedule n)).map
public def cumulativeMap (C : FiniteJordanConfiguration I) (schedule : ℕ → I) : ℕ → Sphere → Sphere
  | 0 => id
  | n+1 => stageMap C schedule n ∘ cumulativeMap C schedule n
lemma stageMap_principal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsPrincipalNormalized (stageMap C schedule n) :=
  (chosenStep (iterate C schedule n) (schedule n)).principal
lemma stageMap_conformal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsConformalEquivalence (stageMap C schedule n) (iterate C schedule n).region
      (iterate C schedule (n+1)).region :=
  (chosenStep (iterate C schedule n) (schedule n)).conformal
lemma cumulativeMap_principal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsPrincipalNormalized (cumulativeMap C schedule n) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    simpa only [cumulativeMap,id_eq,finiteCoord_coe,sub_self] using
      (isBigO_zero (g := fun z : ℂ => z⁻¹) (l := cobounded ℂ))
  | succ n ih => exact (stageMap_principal C schedule n).comp ih
lemma cumulativeMap_conformal (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    IsConformalEquivalence (cumulativeMap C schedule n) C.region
      (iterate C schedule n).region := by
  induction n with
  | zero => exact isConformalEquivalence_id C.region
  | succ n ih => exact ih.trans (stageMap_conformal C schedule n)
lemma iterate_selected_round (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    ∃ c : ℂ, ∃ r : ℝ, 0<r ∧
      jordanInterior ((iterate C schedule (n+1)).hole (schedule n))=ball c r :=
  ⟨_,_,(chosenStep (iterate C schedule n) (schedule n)).radius_pos,
    (chosenStep (iterate C schedule n) (schedule n)).selected⟩
lemma stageMap_other_hole (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ)
    {i : I} (hi : i≠schedule n) :
    stageMap C schedule n '' closedTerminalCap ((iterate C schedule n).hole i)=
      closedTerminalCap ((iterate C schedule (n+1)).hole i) :=
  (chosenStep (iterate C schedule n) (schedule n)).others i hi
end FiniteJordanConfiguration
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticJordanCap ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def IsAnalyticJordanCap (H : ℂ ≃ₜ ℂ) : Prop :=
  ∃ (S : Set ℂ) (α : ℂ → ℂ) (c : ℂ) (r : ℝ), IsOpen S ∧ 0<r ∧
    closedBall c r⊆S ∧ DifferentiableOn ℂ α S ∧ InjOn α S ∧
    α '' closedBall c r=closure (jordanInterior H)
lemma isAnalyticJordanCap_of_round {H : ℂ ≃ₜ ℂ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (he : jordanInterior H=ball c r) : IsAnalyticJordanCap H := by
  refine ⟨univ,id,c,r,isOpen_univ,hr,subset_univ _,differentiableOn_id,injective_id.injOn,?_⟩
  rw [image_id,he,closure_ball _ hr.ne']
lemma IsAnalyticJordanCap.conformal_image {H K : ℂ ≃ₜ ℂ} (hH : IsAnalyticJordanCap H)
    {f : Sphere → Sphere} {U V : Set Sphere}
    (hf : IsConformalEquivalence f U V) (hU : IsOpen U)
    (hinf : ∞∈U) (hfix : f ∞=∞) (hHU : closedTerminalCap H⊆U)
    (himage : f '' closedTerminalCap H=closedTerminalCap K) : IsAnalyticJordanCap K := by
  obtain ⟨S,α,c,r,hS,hr,hDS,hα,hi,hαeq⟩ := hH
  let g : ℂ → ℂ := fun z => finiteCoord (f (z : Sphere))
  let P := ((↑) : ℂ → Sphere) ⁻¹' U
  have hP : IsOpen P := hU.preimage OnePoint.continuous_coe
  obtain ⟨hgd,_,hgi⟩ := hf.1.finite_open_embedding hU hf.bijOn.injOn hinf hfix
  let W := S ∩ α ⁻¹' P
  have hW : IsOpen W := hα.continuousOn.isOpen_inter_preimage hS hP
  have hDW : closedBall c r⊆W := by
    intro z hz
    refine ⟨hDS hz,?_⟩
    apply hHU
    refine ⟨α z,?_,rfl⟩
    rw [←hαeq]
    exact mem_image_of_mem α hz
  have hfin : ∀z∈closure (jordanInterior H),f (z : Sphere)≠∞ :=
    fun z hz => finite_image_of_fixes_infty hf.bijOn.injOn hinf hfix (hHU ⟨z,hz,rfl⟩)
  have hgimage : g '' closure (jordanInterior H)=closure (jordanInterior K) := by
    apply OnePoint.coe_injective.image_injective
    rw [finite_part_sphere_image hfin]
    exact himage
  refine ⟨W,g ∘ α,c,r,hW,hr,hDW,?_,?_,?_⟩
  · exact hgd.comp (hα.mono inter_subset_left) (fun _ hz => hz.2)
  · exact hgi.comp (hi.mono inter_subset_left) (fun _ hz => hz.2)
  · rw [image_comp,hαeq,hgimage]
namespace FiniteJordanConfiguration
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I} {j : I}
omit [Finite I] in
lemma Step.analytic_selected (q : Step C j) : IsAnalyticJordanCap (q.target.hole j) :=
  isAnalyticJordanCap_of_round q.radius_pos q.selected
omit [Finite I] in
lemma Step.analytic_other (q : Step C j) {i : I} (hij : i≠j)
    (ha : IsAnalyticJordanCap (C.hole i)) : IsAnalyticJordanCap (q.target.hole i) := by
  let U := (closedTerminalCap (C.hole j))ᶜ
  have hU : IsOpen U := (isCompact_closedTerminalCap (C.hole j)).isClosed.isOpen_compl
  have hinf : ∞∈U := by
    rintro ⟨z,_,he⟩
    exact OnePoint.coe_ne_infty z he
  have hHU : closedTerminalCap (C.hole i)⊆U := by
    intro x hx hxj
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps C.hole C.disjoint hij) hx hxj
  exact ha.conformal_image q.exterior_conformal hU hinf q.principal.1 hHU (q.others i hij)
lemma iterate_analytic_of_visited (C : FiniteJordanConfiguration I) (schedule : ℕ → I)
    (n : ℕ) (i : I) (hv : ∃k<n,schedule k=i) :
    IsAnalyticJordanCap ((iterate C schedule n).hole i) := by
  induction n with
  | zero => obtain ⟨k,hk,_⟩ := hv;omega
  | succ n ih =>
    by_cases hi : i=schedule n
    · subst i
      exact (chosenStep (iterate C schedule n) (schedule n)).analytic_selected
    · apply (chosenStep (iterate C schedule n) (schedule n)).analytic_other hi
      apply ih
      obtain ⟨k,hk,hki⟩ := hv
      have hkn : k≠n := by
        intro he
        subst k
        exact hi hki.symm
      exact ⟨k,by omega,hki⟩
end FiniteJordanConfiguration
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanConfigurationExterior ===
section
open Set Function Metric Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity.FiniteJordanConfiguration
variable {I : Type*} [Finite I]
public def planeRegion (C : FiniteJordanConfiguration I) : Set ℂ :=
  ((↑) : ℂ → Sphere) ⁻¹' C.region
omit [Finite I] in
lemma planeRegion_eq (C : FiniteJordanConfiguration I) :
    C.planeRegion=(⋃ i,closure (jordanInterior (C.hole i)))ᶜ := by
  ext z
  simp only [planeRegion,region,FiniteTransfer.openCompletedRegion,
    FiniteTransfer.closedTerminalCap,mem_preimage,mem_compl_iff,mem_iUnion,
    OnePoint.coe_injective.mem_set_image]
lemma planeRegion_open (C : FiniteJordanConfiguration I) : IsOpen C.planeRegion :=
  C.region_open.preimage OnePoint.continuous_coe
lemma exists_exterior_radius (C : FiniteJordanConfiguration I) :
    ∃ R : ℝ, 0<R ∧ ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ C.region := by
  obtain ⟨R,hR,hbound⟩ := (isCompact_iUnion (fun i =>
    isCompact_closure_jordanInterior (C.hole i))).isBounded.exists_pos_norm_lt
  refine ⟨R,hR,?_⟩
  intro p hp hpC
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hpC
  apply hp
  refine ⟨z,?_,rfl⟩
  simpa only [mem_ball,dist_zero_right] using hbound z (mem_iUnion.mpr ⟨i,hz⟩)
lemma planeRegion_connected (C : FiniteJordanConfiguration I) : IsConnected C.planeRegion := by
  obtain ⟨R,hR,hbound⟩ := C.exists_exterior_radius
  refine ⟨?_,?_⟩
  · refine ⟨(R : ℂ),hbound ?_⟩
    simp only [OnePoint.coe_injective.mem_set_image,mem_ball,dist_zero_right,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mem_compl_iff,lt_self_iff_false,not_false_eq_true]
  · rw [C.planeRegion_eq]
    exact isPreconnected_exterior_finite_jordanInteriors C.hole C.disjoint
end CircleDomainRigidity.FiniteJordanConfiguration
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.JordanCircularizationCompactness ===
section
open Set Function Metric Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity.FiniteJordanConfiguration
variable {I : Type*} [Finite I]
lemma circularization_uniform_bounds (C : FiniteJordanConfiguration I) (schedule : ℕ → I)
    {R : ℝ} (hR : 0<R)
    (hsource : ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ C.region) (n : ℕ) :
    (∀ p ∈ (iterate C schedule n).regionᶜ,
      p ∈ ((↑) : ℂ → Sphere) '' closedBall 0 (3*R)) ∧
    (∀ z : ℂ, z ∈ C.planeRegion → ‖z‖≤4*R →
      ‖finiteCoord (cumulativeMap C schedule n (z : Sphere))‖≤5*R) ∧
    (∀ z : ℂ, 2*R≤‖z‖ →
      ‖finiteCoord (cumulativeMap C schedule n (z : Sphere))-z‖≤2*R^2/‖z‖) := by
  let harea := exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula
  have hconf := cumulativeMap_conformal C schedule n
  obtain ⟨fi,heq⟩ := hconf.exists_smooth_inverse C.region_open (iterate C schedule n).region_open
  have hext : ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ) ⊆ C.region :=
    (compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans hsource
  have hc : IsConformalOn (cumulativeMap C schedule n)
      ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ) := fun p hp => hconf.1 p (hext hp)
  obtain ⟨homit,hsmall⟩ := normalized_model_uniform_bound harea heq
    (iterate C schedule n).region_open hR hsource hc (cumulativeMap_principal C schedule n)
  refine ⟨homit,?_,normalized_sphere_model_exterior_decay harea heq hR hsource hc
    (cumulativeMap_principal C schedule n)⟩
  intro z hz hzn
  obtain ⟨w,hw,he⟩ := hsmall z hz hzn
  have hew : w=finiteCoord (cumulativeMap C schedule n (z : Sphere)) := by
    simpa only [finiteCoord_coe] using congrArg finiteCoord he
  simpa only [hew,mem_closedBall,dist_zero_right] using hw
lemma exists_circularization_normal_limit_along (C : FiniteJordanConfiguration I)
    (schedule : ℕ → I) (t : ℕ → ℕ) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
        finiteCoord (cumulativeMap C schedule (t (s n)) (z : Sphere))) F atTop C.planeRegion ∧
      DifferentiableOn ℂ F C.planeRegion ∧ InjOn F C.planeRegion ∧
      (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  obtain ⟨R,hR,hsource⟩ := C.exists_exterior_radius
  have hfin (n : ℕ) := (cumulativeMap_conformal C schedule n).1.finite_open_embedding
    C.region_open (cumulativeMap_conformal C schedule n).bijOn.injOn C.infty_mem_region
    (cumulativeMap_principal C schedule n).1
  have hext : {z : ℂ | 2*R≤‖z‖} ⊆ C.planeRegion := by
    intro z hz
    apply hsource
    simpa only [OnePoint.coe_injective.mem_set_image,mem_ball,dist_zero_right,
      mem_compl_iff,not_lt] using (show R≤‖z‖ by change 2*R≤‖z‖ at hz; linarith)
  obtain ⟨s,F,hs,hlim,hd,hi,hn,_⟩ := exists_normalized_univalent_limit montelExhaustion
    hurwitzUnivalentLimit hR (fun _ => C.planeRegion_open)
    (fun _ => C.planeRegion_connected) (fun _ _ _ => Subset.rfl)
    (fun n => (hfin (t n)).1) (fun n => (hfin (t n)).2.2) hext
    (fun n z hz hzn => (circularization_uniform_bounds C schedule hR hsource (t n)).2.1 z hz hzn)
    (fun n => (circularization_uniform_bounds C schedule hR hsource (t n)).2.2)
  exact ⟨s,F,hs,by simpa only [iUnion_const] using hlim,
    by simpa only [iUnion_const] using hd,by simpa only [iUnion_const] using hi,hn⟩
lemma exists_circularization_normal_limit (C : FiniteJordanConfiguration I) (schedule : ℕ → I) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
        finiteCoord (cumulativeMap C schedule (s n) (z : Sphere))) F atTop C.planeRegion ∧
      DifferentiableOn ℂ F C.planeRegion ∧ InjOn F C.planeRegion ∧
      (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹) :=
  exists_circularization_normal_limit_along C schedule id
end CircleDomainRigidity.FiniteJordanConfiguration
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.CircularizationSelectedDisks ===
section
open Set Function Metric Filter Asymptotics Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma closedBall_parameters_bounded {c : ℂ} {r L : ℝ} (hr : 0≤r)
    (hsub : closedBall c r ⊆ closedBall 0 L) : ‖c‖≤L ∧ r≤L := by
  have hc : ‖c‖≤L := by
    simpa only [mem_closedBall,dist_zero_right] using hsub (mem_closedBall_self hr)
  have hpoint (s : ℝ) (hs : |s|≤r) : ‖c+(s : ℂ)‖≤L := by
    apply (mem_closedBall_zero_iff).mp
    apply hsub
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,
      Complex.norm_real,Real.norm_eq_abs] using hs
  have hp := hpoint r (by rw [abs_of_nonneg hr])
  have hm := hpoint (-r) (by rw [abs_neg,abs_of_nonneg hr])
  have he : (c+(r : ℂ))-(c+((-r : ℝ) : ℂ))=((2*r : ℝ) : ℂ) := by
    push_cast
    ring
  have hn := norm_sub_le (c+(r : ℂ)) (c+((-r : ℝ) : ℂ))
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
  exact ⟨hc,by linarith⟩
namespace FiniteJordanConfiguration
variable {I : Type*} [Finite I]
public def selectedCenter (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) : ℂ :=
  (chosenStep (iterate C schedule n) (schedule n)).center
public def selectedRadius (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) : ℝ :=
  (chosenStep (iterate C schedule n) (schedule n)).radius
lemma selectedRadius_pos (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    0<selectedRadius C schedule n :=
  (chosenStep (iterate C schedule n) (schedule n)).radius_pos
lemma selected_cap_eq (C : FiniteJordanConfiguration I) (schedule : ℕ → I) (n : ℕ) :
    FiniteTransfer.closedTerminalCap ((iterate C schedule (n+1)).hole (schedule n))=
      ((↑) : ℂ → Sphere) '' closedBall (selectedCenter C schedule n) (selectedRadius C schedule n) := by
  change ((↑) : ℂ → Sphere) '' closure (jordanInterior
    ((chosenStep (iterate C schedule n) (schedule n)).target.hole (schedule n))) = _
  rw [(chosenStep (iterate C schedule n) (schedule n)).selected]
  change ((↑) : ℂ → Sphere) '' closure (ball (selectedCenter C schedule n)
    (selectedRadius C schedule n)) = _
  rw [closure_ball _ (selectedRadius_pos C schedule n).ne']
lemma selected_disk_bounded (C : FiniteJordanConfiguration I) (schedule : ℕ → I)
    {R : ℝ} (hR : 0<R)
    (hsource : ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ C.region) (n : ℕ) :
    ‖selectedCenter C schedule n‖≤3*R ∧
      selectedRadius C schedule n ∈ Icc 0 (3*R) := by
  have homit := (circularization_uniform_bounds C schedule hR hsource (n+1)).1
  have hsub : closedBall (selectedCenter C schedule n) (selectedRadius C schedule n) ⊆
      closedBall 0 (3*R) := by
    intro z hz
    have hzcap : (z : Sphere) ∈ FiniteTransfer.closedTerminalCap
        ((iterate C schedule (n+1)).hole (schedule n)) := by
      rw [selected_cap_eq]
      exact ⟨z,hz,rfl⟩
    have hout : (z : Sphere) ∈ (iterate C schedule (n+1)).regionᶜ := by
      simpa only [region,FiniteTransfer.openCompletedRegion,compl_compl] using
        (mem_iUnion.mpr ⟨schedule n,hzcap⟩)
    obtain ⟨w,hw,he⟩ := homit z hout
    exact OnePoint.coe_injective he ▸ hw
  obtain ⟨hc,hr⟩ := closedBall_parameters_bounded
    (selectedRadius_pos C schedule n).le hsub
  exact ⟨hc,(selectedRadius_pos C schedule n).le,hr⟩
end FiniteJordanConfiguration
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.CyclicCircularization ===
section
open Set Function Metric Filter
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity.FiniteJordanConfiguration
public def cyclicSchedule (m : ℕ) (n : ℕ) : Fin (m+1) := ⟨n%(m+1),Nat.mod_lt _ (by omega)⟩
public def visitTime {m : ℕ} (n : ℕ) (i : Fin (m+1)) : ℕ := n*(m+1)+i.val
lemma cyclicSchedule_visit {m : ℕ} (n : ℕ) (i : Fin (m+1)) :
    cyclicSchedule m (visitTime n i)=i := by
  apply Fin.ext
  simp [cyclicSchedule,visitTime,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
lemma visitTime_strictMono {m : ℕ} (i : Fin (m+1)) : StrictMono (fun n => visitTime n i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [visitTime,Nat.succ_mul]
  omega
lemma exists_cyclic_selected_disk_limits {m : ℕ} (C : FiniteJordanConfiguration (Fin (m+1))) :
    ∃ (s : ℕ → ℕ) (c : Fin (m+1) → ℂ) (r : Fin (m+1) → ℝ),
      StrictMono s ∧ (∀ i, 0≤r i) ∧
      (∀ i, Tendsto (fun n => selectedCenter C (cyclicSchedule m) (visitTime (s n) i))
        atTop (𝓝 (c i))) ∧
      (∀ i, Tendsto (fun n => selectedRadius C (cyclicSchedule m) (visitTime (s n) i))
        atTop (𝓝 (r i))) ∧
      (∀ i, Tendsto (fun n => hausdorffDist
        (closedBall (selectedCenter C (cyclicSchedule m) (visitTime (s n) i))
          (selectedRadius C (cyclicSchedule m) (visitTime (s n) i)))
        (closedBall (c i) (r i))) atTop (𝓝 0)) := by
  obtain ⟨R,hR,hsource⟩ := C.exists_exterior_radius
  obtain ⟨s,c,r,hs,hb,hc,hr⟩ := exists_marked_disk_parameter_limits
    (fun n i => selectedCenter C (cyclicSchedule m) (visitTime n i))
    (fun n i => selectedRadius C (cyclicSchedule m) (visitTime n i))
    (fun n i => (selected_disk_bounded C (cyclicSchedule m) hR hsource (visitTime n i)).1)
    (fun n i => (selected_disk_bounded C (cyclicSchedule m) hR hsource (visitTime n i)).2)
  exact ⟨s,c,r,hs,fun i => (hb i).2.1,hc,hr,fun i => tendsto_hausdorffDist_closedBall
    (fun n => (selectedRadius_pos C (cyclicSchedule m) (visitTime (s n) i)).le)
    (hb i).2.1 (hc i) (hr i)⟩
end CircleDomainRigidity.FiniteJordanConfiguration
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticCircularization ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace FiniteJordanConfiguration
lemma cyclic_iterate_analytic {m : ℕ} (C : FiniteJordanConfiguration (Fin (m+1)))
    {n : ℕ} (hn : m+1≤n) (i : Fin (m+1)) :
    IsAnalyticJordanCap ((iterate C (cyclicSchedule m) n).hole i) := by
  apply iterate_analytic_of_visited
  refine ⟨i.val,lt_of_lt_of_le i.isLt hn,?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
variable {I : Type*} [Finite I] {C : FiniteJordanConfiguration I} {j : I}
omit [Finite I] in
lemma Step.analytic_boundary_continuation (q : Step C j)
    (ha : IsAnalyticJordanCap (C.hole j)) :
    ∃ (α : ℂ → ℂ) (c : ℂ) (r : ℝ), 0<r ∧
      α '' closedBall c r=closure (jordanInterior (C.hole j)) ∧
      ∀p:ℂ,‖p‖=1 → ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧
        DifferentiableOn ℂ F V ∧
        EqOn F (fun z => finiteCoord (exteriorDiskNormalization q.center q.radius q.radius_pos
          (q.map (α (roundExteriorBoundaryChart c r p z) : Sphere))))
          (V∩{z : ℂ | 0<z.im}) := by
  obtain ⟨S,α,c,r,hS,hr,hDS,hα,hi,he⟩ := ha
  refine ⟨α,c,r,hr,he,?_⟩
  intro p hp
  have hf : IsConformalEquivalence q.map
      ((((↑) : ℂ → Sphere) '' (α '' closedBall c r))ᶜ)
      ((((↑) : ℂ → Sphere) '' closedBall q.center q.radius)ᶜ) := by
    simpa only [he,closedTerminalCap] using q.exterior_conformal
  exact analytic_jordan_boundary_continuation hS hα hi hr q.radius_pos hp hDS hf
lemma cyclic_stage_boundary_continuation {m : ℕ}
    (C : FiniteJordanConfiguration (Fin (m+1))) {n : ℕ} (hn : m+1≤n) :
    ∃ (α : ℂ → ℂ) (c : ℂ) (r : ℝ), 0<r ∧
      α '' closedBall c r=closure (jordanInterior ((iterate C (cyclicSchedule m) n).hole
        (cyclicSchedule m n))) ∧
      ∀p:ℂ,‖p‖=1 → ∃ (V : Set ℂ) (F : ℂ → ℂ), IsOpen V ∧ (0:ℂ)∈V ∧
        DifferentiableOn ℂ F V ∧
        EqOn F (fun z => finiteCoord (exteriorDiskNormalization
          (selectedCenter C (cyclicSchedule m) n) (selectedRadius C (cyclicSchedule m) n)
          (selectedRadius_pos C (cyclicSchedule m) n)
          (stageMap C (cyclicSchedule m) n (α (roundExteriorBoundaryChart c r p z) : Sphere))))
          (V∩{z : ℂ | 0<z.im}) :=
  (chosenStep (iterate C (cyclicSchedule m) n) (cyclicSchedule m n)).analytic_boundary_continuation
    (cyclic_iterate_analytic C hn _)
end FiniteJordanConfiguration
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionTiles ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [TopologicalSpace X]
public def reflectionWord (R : I → X ≃ₜ X) : List I → X ≃ₜ X
  | [] => Homeomorph.refl X
  | i::w => (reflectionWord R w).trans (R i)
public def reflectionTile (R : I → X ≃ₜ X) (K : I → Set X) (w : List I) : Set X :=
  reflectionWord R w '' (⋃i,K i)ᶜ
@[simp] lemma reflectionTile_nil (R : I → X ≃ₜ X) (K : I → Set X) :
    reflectionTile R K []=(⋃i,K i)ᶜ := by
  simp [reflectionTile,reflectionWord]
lemma reflectionTile_cons (R : I → X ≃ₜ X) (K : I → Set X) (i : I) (w : List I) :
    reflectionTile R K (i::w)=R i '' reflectionTile R K w := by
  change ((R i) ∘ reflectionWord R w) '' (⋃j,K j)ᶜ=_
  rw [image_comp]
  rfl
lemma reflectionTile_cons_subset (R : I → X ≃ₜ X) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i) (i : I) (w : List I)
    (hw : (i::w).IsChain (·≠·)) : reflectionTile R K (i::w)⊆U i := by
  induction w generalizing i with
  | nil =>
    rw [reflectionTile_cons,reflectionTile_nil]
    exact (image_mono (compl_subset_compl.mpr (subset_iUnion K i))).trans (hr i)
  | cons j w ih =>
    obtain ⟨hij,ht⟩ := List.isChain_cons_cons.mp hw
    rw [reflectionTile_cons]
    apply Subset.trans (image_mono ?_) (hr i)
    intro x hx hxi
    exact Set.disjoint_left.mp (hd hij) hxi (hUK j (ih j ht hx))
lemma reflectionTiles_pairwise_disjoint (R : I → X ≃ₜ X) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i) :
    Pairwise (fun w v : {w : List I // w.IsChain (·≠·)} =>
      Disjoint (reflectionTile R K w.val) (reflectionTile R K v.val)) := by
  classical
  have hbase (i : I) : Disjoint ((⋃j,K j)ᶜ) (U i) := by
    apply Set.disjoint_left.mpr
    intro x hx hi
    exact hx (mem_iUnion.mpr ⟨i,hUK i hi⟩)
  have haux (w : List I) : ∀v : List I,w.IsChain (·≠·) → v.IsChain (·≠·) → w≠v →
      Disjoint (reflectionTile R K w) (reflectionTile R K v) := by
    induction w with
    | nil =>
      intro v _ hv hne
      cases v with
      | nil => exact (hne rfl).elim
      | cons j v =>
        rw [reflectionTile_nil]
        exact (hbase j).mono_right (reflectionTile_cons_subset R K U hUK hd hr j v hv)
    | cons i w ih =>
      intro v hw hv hne
      cases v with
      | nil =>
        rw [reflectionTile_nil]
        exact ((hbase i).mono_right (reflectionTile_cons_subset R K U hUK hd hr i w hw)).symm
      | cons j v =>
        by_cases hij : i=j
        · subst j
          have hn : w≠v := fun he => hne (congrArg (List.cons i) he)
          have hdis := ih v (List.isChain_cons.mp hw).2 (List.isChain_cons.mp hv).2 hn
          rw [reflectionTile_cons,reflectionTile_cons]
          apply Set.disjoint_left.mpr
          rintro y ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
          have hba := (R i).injective he
          exact Set.disjoint_left.mp hdis ha (hba ▸ hb)
        · exact (hd hij).mono
            ((reflectionTile_cons_subset R K U hUK hd hr i w hw).trans (hUK i))
            ((reflectionTile_cons_subset R K U hUK hd hr j v hv).trans (hUK j))
  intro w v hne
  exact haux w.val v.val w.property v.property (fun he => hne (Subtype.ext he))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionTileAction ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [TopologicalSpace X] [DecidableEq I]
public def reflectionReduceStep (i : I) : List I → List I
  | [] => [i]
  | j::w => if i=j then w else i::j::w
lemma reflectionReduceStep_isChain (i : I) (w : List I) (hw : w.IsChain (·≠·)) :
    (reflectionReduceStep i w).IsChain (·≠·) := by
  cases w with
  | nil => simp [reflectionReduceStep]
  | cons j w =>
    by_cases hij : i=j
    · simpa only [reflectionReduceStep,if_pos hij] using (List.isChain_cons.mp hw).2
    · simpa only [reflectionReduceStep,if_neg hij,List.isChain_cons_cons] using And.intro hij hw
lemma reflectionReduceStep_involutive (i : I) (w : List I) (hw : w.IsChain (·≠·)) :
    reflectionReduceStep i (reflectionReduceStep i w)=w := by
  cases w with
  | nil => simp [reflectionReduceStep]
  | cons j w =>
    by_cases hij : i=j
    · subst j
      cases w with
      | nil => simp [reflectionReduceStep]
      | cons k w =>
        have hik := (List.isChain_cons_cons.mp hw).1
        simp [reflectionReduceStep,hik]
    · simp [reflectionReduceStep,hij]
lemma reflectionWord_reduceStep (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (i : I) (w : List I) (x : X) :
    reflectionWord R (reflectionReduceStep i w) x=R i (reflectionWord R w x) := by
  cases w with
  | nil => rfl
  | cons j w =>
    by_cases hij : i=j
    · subst j
      simp only [reflectionReduceStep,ite_true,reflectionWord,Homeomorph.trans_apply]
      exact (hR i _).symm
    · simp only [reflectionReduceStep,if_neg hij,reflectionWord,Homeomorph.trans_apply]
lemma reflectionTile_reduceStep (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (K : I → Set X) (i : I) (w : List I) :
    reflectionTile R K (reflectionReduceStep i w)=R i '' reflectionTile R K w := by
  unfold reflectionTile
  rw [image_image]
  exact image_congr (fun x _ => reflectionWord_reduceStep R hR i w x)
lemma reflection_tiles_union_invariant (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i))
    (K : I → Set X) (i : I) :
    R i '' (⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val)=
      ⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩,?_⟩
    rw [reflectionTile_reduceStep R hR]
    exact mem_image_of_mem (R i) hw
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    refine ⟨R i x,?_,hR i x⟩
    refine mem_iUnion.mpr ⟨⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩,?_⟩
    rw [reflectionTile_reduceStep R hR]
    exact mem_image_of_mem (R i) hw
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionCoefficientWords ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [TopologicalSpace X]
public def reflectionCoefficientWord (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ) :
    List I → (X → ℂ) → X → ℂ
  | [],f => f
  | i::w,f => fun x => V i x (reflectionCoefficientWord R V w f (R i x))
lemma reflectionCoefficientWord_bound (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ)
    (hV : ∀i x a,‖V i x a‖=‖a‖) (f : X → ℂ) {k : ℝ}
    (hf : ∀x,‖f x‖≤k) (w : List I) :
    ∀x,‖reflectionCoefficientWord R V w f x‖≤k := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    intro x
    change ‖V i x (reflectionCoefficientWord R V w f (R i x))‖≤k
    rw [hV]
    exact ih _
lemma reflectionCoefficientWord_measurable [MeasurableSpace X] [BorelSpace X]
    (R : I → X ≃ₜ X) (V : I → X → ℂ → ℂ)
    (hV : ∀i,Measurable (fun p : X × ℂ => V i p.1 p.2))
    (f : X → ℂ) (hf : Measurable f) (w : List I) :
    Measurable (reflectionCoefficientWord R V w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (hV i).comp (measurable_id.prodMk (ih.comp (R i).continuous.measurable))
lemma reflectionCoefficientWord_reduceStep [DecidableEq I]
    (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i)) (V : I → X → ℂ → ℂ)
    (hV : ∀i x a,V i x (V i (R i x) a)=a) (f : X → ℂ) (i : I) (w : List I) (x : X) :
    reflectionCoefficientWord R V (reflectionReduceStep i w) f x=
      V i x (reflectionCoefficientWord R V w f (R i x)) := by
  cases w with
  | nil => rfl
  | cons j w =>
    by_cases hij : i=j
    · subst j
      simp only [reflectionReduceStep,ite_true,reflectionCoefficientWord]
      rw [hR i]
      exact (hV i x _).symm
    · simp only [reflectionReduceStep,if_neg hij,reflectionCoefficientWord]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionCoefficientExtension ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [Countable I] [DecidableEq I]
lemma exists_reflection_coefficient_extension
    (R : I → X ≃ₜ X) (hR : ∀i,Involutive (R i)) (K U : I → Set X)
    (hUK : ∀i,U i⊆K i) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hr : ∀i,R i '' (K i)ᶜ⊆U i)
    (htm : ∀w : List I,MeasurableSet (reflectionTile R K w))
    (V : I → X → ℂ → ℂ)
    (hVinv : ∀i x a,V i x (V i (R i x) a)=a)
    (hVzero : ∀i x,V i x 0=0) (hVnorm : ∀i x a,‖V i x a‖=‖a‖)
    (hVm : ∀i,Measurable (fun p : X × ℂ => V i p.1 p.2))
    (f : X → ℂ) (hf : Measurable f) {k : ℝ} (hk : 0≤k) (hb : ∀x,‖f x‖≤k) :
    ∃ E : X → ℂ,Measurable E ∧ (∀x,‖E x‖≤k) ∧
      EqOn E f (⋃i,K i)ᶜ ∧
      (∀x,x∉⋃w : {w : List I // w.IsChain (·≠·)},reflectionTile R K w.val → E x=0) ∧
      ∀i x,E x=V i x (E (R i x)) := by
  classical
  let W := {w : List I // w.IsChain (·≠·)}
  let B := ⋃w : W,reflectionTile R K w.val
  let T : Option W → Set X := fun a => match a with
    | none => Bᶜ
    | some w => reflectionTile R K w.val
  let g : Option W → X → ℂ := fun a => match a with
    | none => fun _ => 0
    | some w => reflectionCoefficientWord R V w.val f
  have hTm : ∀a,MeasurableSet (T a) := by
    intro a
    cases a with
    | none => exact (MeasurableSet.iUnion (fun w : W => htm w.val)).compl
    | some w => exact htm w.val
  have hgm : ∀a,Measurable (g a) := by
    intro a
    cases a with
    | none => exact measurable_const
    | some w => exact reflectionCoefficientWord_measurable R V hVm f hf w.val
  have hTd : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some w =>
        apply Set.disjoint_left.mpr
        intro x hx hxw
        exact hx (mem_iUnion.mpr ⟨w,hxw⟩)
    | some w =>
      cases b with
      | none =>
        apply Set.disjoint_left.mpr
        intro x hxw hx
        exact hx (mem_iUnion.mpr ⟨w,hxw⟩)
      | some v =>
        exact reflectionTiles_pairwise_disjoint R K U hUK hd hr
          (fun he => hab (congrArg some he))
  obtain ⟨E,hEm,hE⟩ := exists_measurable_piecewise T hTm g hgm (by
    intro a b hab x hx
    exact (Set.disjoint_left.mp (hTd hab) hx.1 hx.2).elim)
  have hEoff (x : X) (hx : x∉B) : E x=0 := hE none hx
  have hEtile (w : W) {x : X} (hx : x∈reflectionTile R K w.val) :
      E x=reflectionCoefficientWord R V w.val f x := hE (some w) hx
  refine ⟨E,hEm,?_,?_,hEoff,?_⟩
  · intro x
    by_cases hx : x∈B
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hx
      rw [hEtile w hw]
      exact reflectionCoefficientWord_bound R V hVnorm f hb w.val x
    · rw [hEoff x hx,norm_zero]
      exact hk
  · intro x hx
    let w : W := ⟨[],by simp⟩
    exact hEtile w (by simpa only [w,reflectionTile_nil] using hx)
  · intro i x
    by_cases hx : x∈B
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hx
      let v : W := ⟨reflectionReduceStep i w.val,reflectionReduceStep_isChain i w.val w.property⟩
      have hv : R i x∈reflectionTile R K v.val := by
        rw [show v.val=reflectionReduceStep i w.val from rfl,reflectionTile_reduceStep R hR]
        exact mem_image_of_mem (R i) hw
      rw [hEtile w hw,hEtile v hv]
      change reflectionCoefficientWord R V w.val f x=
        V i x (reflectionCoefficientWord R V (reflectionReduceStep i w.val) f (R i x))
      rw [reflectionCoefficientWord_reduceStep R hR V hVinv,hR i]
      exact (hVinv i x _).symm
    · have hy : R i x∉B := by
        intro hy
        have hm := mem_image_of_mem (R i) hy
        rw [reflection_tiles_union_invariant R hR K i] at hm
        rw [hR i] at hm
        exact hx hm
      rw [hEoff x hx,hEoff (R i x) hy,hVzero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundDiskReflection ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma affineSphere_image_unit_ball (c : ℂ) {r : ℝ} (hr : 0<r) :
    affineSphere (r:ℂ) c (by exact_mod_cast hr.ne') ''
      (((↑) : ℂ → Sphere) '' ball 0 1)=((↑) : ℂ → Sphere) '' ball c r := by
  have hb : ball c r=(fun z : ℂ => c+r • z) '' ball 0 1 := by
    rw [←affinity_unitBall hr c]
    change (fun z : ℂ => c+z) '' ((fun z : ℂ => r • z) '' ball 0 1)=_
    rw [image_image]
  rw [hb,image_image,image_image]
  congr 1
  funext z
  rw [affineSphere_coe]
  congr 1
  simp only [Complex.real_smul,mul_comm,add_comm]
public def roundDiskReflection (c : ℂ) (r : ℝ) (hr : 0<r) : Sphere ≃ₜ Sphere :=
  let A := affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
  A.symm.trans (CannonSphereReflection.reflection.trans A)
lemma roundDiskReflection_involutive (c : ℂ) {r : ℝ} (hr : 0<r) :
    Involutive (roundDiskReflection c r hr) := by
  intro z
  dsimp [roundDiskReflection]
  rw [Homeomorph.symm_apply_apply,CannonSphereReflection.reflection_involutive,
    Homeomorph.apply_symm_apply]
lemma roundDiskReflection_closed_image (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr '' (((↑) : ℂ → Sphere) '' closedBall c r)=
      (((↑) : ℂ → Sphere) '' ball c r)ᶜ := by
  let A := affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
  have hc : A '' (((↑) : ℂ → Sphere) '' closedBall 0 1)=
      ((↑) : ℂ → Sphere) '' closedBall c r := affineSphere_image_unit_closedBall c hr
  have ho : A '' (((↑) : ℂ → Sphere) '' ball 0 1)=
      ((↑) : ℂ → Sphere) '' ball c r := affineSphere_image_unit_ball c hr
  have hai : A.symm '' (((↑) : ℂ → Sphere) '' closedBall c r)=
      ((↑) : ℂ → Sphere) '' closedBall 0 1 := by
    rw [←hc,image_image]
    simp only [A.symm_apply_apply,image_id']
  calc
    _ = A '' (CannonSphereReflection.reflection ''
        (A.symm '' (((↑) : ℂ → Sphere) '' closedBall c r))) := by
      simp only [image_image]
      rfl
    _ = _ := by rw [hai,CannonSphereReflection.reflection_image_closedBall,A.image_compl,ho]
lemma roundDiskReflection_outer_image (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr '' ((((↑) : ℂ → Sphere) '' closedBall c r)ᶜ)=
      ((↑) : ℂ → Sphere) '' ball c r := by
  rw [(roundDiskReflection c r hr).image_compl,roundDiskReflection_closed_image c hr,compl_compl]
lemma roundDiskReflection_coe (c : ℂ) {r : ℝ} (hr : 0<r) {z : ℂ} (hz : z≠c) :
    roundDiskReflection c r hr (z : Sphere)=
      ((c+(r:ℂ)^2/(starRingEnd ℂ (z-c)) : ℂ) : Sphere) := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hn : (z-c)/(r:ℂ)≠0 := div_ne_zero (sub_ne_zero.mpr hz) hrC
  change affineSphere (r:ℂ) c hrC
    (CannonSphereReflection.reflection ((((z-c)/(r:ℂ) : ℂ) : Sphere)))=_
  rw [CannonSphereReflection.reflection_coe hn,affineSphere_coe]
  congr 1
  simp only [map_div₀,Complex.conj_ofReal]
  field_simp
  ring
lemma roundDiskReflection_fixed (c : ℂ) {r : ℝ} (hr : 0<r) {z : ℂ}
    (hz : z∈sphere c r) : roundDiskReflection c r hr (z : Sphere)=(z : Sphere) := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hn : (z-c)/(r:ℂ)∈sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
    rw [mem_sphere,dist_eq_norm] at hz
    rw [hz,div_self hr.ne']
  change affineSphere (r:ℂ) c hrC
    (CannonSphereReflection.reflection ((((z-c)/(r:ℂ) : ℂ) : Sphere)))=_
  rw [CannonSphereReflection.reflection_fix hn,affineSphere_coe]
  congr 1
  field_simp
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereCoefficient ===
section
open Set Function MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def sphereCoefficient (a : ℂ) (f : ℂ → ℂ) : Sphere → ℂ := fun p => p.elim a f
@[simp] lemma sphereCoefficient_coe (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    sphereCoefficient a f (z : Sphere)=f z := rfl
@[simp] lemma sphereCoefficient_infty (a : ℂ) (f : ℂ → ℂ) :
    sphereCoefficient a f ∞=a := rfl
lemma sphereCoefficient_measurable (a : ℂ) {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (sphereCoefficient a f) := by
  classical
  have he : sphereCoefficient a f=({∞} : Set Sphere).piecewise (fun _ => a) (f ∘ finiteCoord) := by
    funext p
    induction p using OnePoint.rec with
    | infty => simp [sphereCoefficient]
    | coe z => simp [sphereCoefficient,OnePoint.coe_ne_infty]
  rw [he]
  exact measurable_const.piecewise (measurableSet_singleton _) (hf.comp measurable_finiteCoord)
public def circleReflectionPhase (c z : ℂ) : ℂ :=
  if z=c then 1 else ((z-c)/(starRingEnd ℂ (z-c)))^2
public def sphereReflectionPhase (c : ℂ) : Sphere → ℂ :=
  sphereCoefficient 1 (circleReflectionPhase c)
lemma circleReflectionPhase_norm (c z : ℂ) : ‖circleReflectionPhase c z‖=1 := by
  classical
  by_cases hz : z=c
  · simp [circleReflectionPhase,hz]
  · simp only [circleReflectionPhase,if_neg hz,norm_pow,norm_div,Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),one_pow]
lemma sphereReflectionPhase_norm (c : ℂ) (p : Sphere) : ‖sphereReflectionPhase c p‖=1 := by
  induction p using OnePoint.rec with
  | infty => exact norm_one (α := ℂ)
  | coe z => exact circleReflectionPhase_norm c z
lemma circleReflectionPhase_measurable (c : ℂ) : Measurable (circleReflectionPhase c) := by
  classical
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  exact ((measurable_id.sub_const c).div (Complex.continuous_conj.measurable.comp (measurable_id.sub_const c))).pow_const 2
lemma sphereReflectionPhase_measurable (c : ℂ) : Measurable (sphereReflectionPhase c) :=
  sphereCoefficient_measurable 1 (circleReflectionPhase_measurable c)
lemma roundDiskReflection_infty (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr ∞=(c : Sphere) := by
  change affineSphere (r:ℂ) c (by exact_mod_cast hr.ne')
    (CannonSphereReflection.reflection ∞)=(c : Sphere)
  rw [CannonSphereReflection.reflection_infty,affineSphere_coe]
  simp only [mul_zero,zero_add]
lemma roundDiskReflection_center (c : ℂ) {r : ℝ} (hr : 0<r) :
    roundDiskReflection c r hr (c : Sphere)=∞ := by
  rw [←roundDiskReflection_infty c hr,roundDiskReflection_involutive c hr]
lemma sphereReflectionPhase_reflection (c : ℂ) {r : ℝ} (hr : 0<r) (p : Sphere) :
    sphereReflectionPhase c (roundDiskReflection c r hr p)=sphereReflectionPhase c p := by
  classical
  induction p using OnePoint.rec with
  | infty => simp [roundDiskReflection_infty,sphereReflectionPhase,circleReflectionPhase]
  | coe z =>
    by_cases hz : z=c
    · subst z
      simp [roundDiskReflection_center,sphereReflectionPhase,circleReflectionPhase]
    · rw [roundDiskReflection_coe c hr hz]
      have hn : c+(r:ℂ)^2/(starRingEnd ℂ (z-c))≠c := by
        have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
        intro hh
        have he : (r:ℂ)^2/(starRingEnd ℂ (z-c))=0 := by linear_combination hh
        exact (div_ne_zero (pow_ne_zero 2 hrC) (map_ne_zero (starRingEnd ℂ) |>.mpr (sub_ne_zero.mpr hz))) he
      simp only [sphereReflectionPhase,sphereCoefficient_coe,circleReflectionPhase,if_neg hz,
        if_neg hn,add_sub_cancel_left,map_div₀,map_pow,Complex.conj_ofReal,Complex.conj_conj]
      have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
      field_simp [hrC,sub_ne_zero.mpr hz]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.RoundReflectionCoefficient ===
section
open Set Function MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def roundReflectionCoefficient (c : ℂ) (p : Sphere) (a : ℂ) : ℂ :=
  sphereReflectionPhase c p * starRingEnd ℂ a
lemma roundReflectionCoefficient_zero (c : ℂ) (p : Sphere) :
    roundReflectionCoefficient c p 0=0 := by simp [roundReflectionCoefficient]
lemma roundReflectionCoefficient_norm (c : ℂ) (p : Sphere) (a : ℂ) :
    ‖roundReflectionCoefficient c p a‖=‖a‖ := by
  rw [roundReflectionCoefficient,norm_mul,sphereReflectionPhase_norm,one_mul,Complex.norm_conj]
lemma roundReflectionCoefficient_measurable (c : ℂ) :
    Measurable (fun p : Sphere × ℂ => roundReflectionCoefficient c p.1 p.2) :=
  ((sphereReflectionPhase_measurable c).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp measurable_snd)
lemma roundReflectionCoefficient_involutive (c : ℂ) {r : ℝ} (hr : 0<r)
    (p : Sphere) (a : ℂ) :
    roundReflectionCoefficient c p
      (roundReflectionCoefficient c (roundDiskReflection c r hr p) a)=a := by
  simp only [roundReflectionCoefficient,map_mul,sphereReflectionPhase_reflection,Complex.conj_conj]
  have hphase : sphereReflectionPhase c p * starRingEnd ℂ (sphereReflectionPhase c p)=1 := by
    rw [Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq,sphereReflectionPhase_norm,one_pow,Complex.ofReal_one]
  rw [←mul_assoc,hphase,one_mul]
lemma exists_round_reflection_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (f : Sphere → ℂ) (hf : Measurable f) {k : ℝ} (hk : 0≤k) (hb : ∀p,‖f p‖≤k) :
    ∃E : Sphere → ℂ,Measurable E ∧ (∀p,‖E p‖≤k) ∧
      EqOn E f (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      ∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p)) := by
  classical
  let R := fun i => roundDiskReflection (c i) (r i) (hr i)
  let K := fun i => ((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i)
  let U := fun i => ((↑) : ℂ → Sphere) '' Metric.ball (c i) (r i)
  have hK : ∀i,IsClosed (K i) := fun i =>
    ((isCompact_closedBall (c i) (r i)).image OnePoint.continuous_coe).isClosed
  have hbase : IsOpen (⋃i,K i)ᶜ := (isClosed_iUnion_of_finite hK).isOpen_compl
  have htm : ∀w : List I,MeasurableSet (reflectionTile R K w) := by
    intro w
    exact ((reflectionWord R w).isOpenMap _ hbase).measurableSet
  obtain ⟨E,hEm,hEb,hEf,_hEz,hEinv⟩ := exists_reflection_coefficient_extension R
    (fun i => roundDiskReflection_involutive (c i) (hr i)) K U
    (fun _ => image_mono Metric.ball_subset_closedBall) hd
    (fun i => (roundDiskReflection_outer_image (c i) (hr i)).subset) htm
    (fun i => roundReflectionCoefficient (c i))
    (fun i => roundReflectionCoefficient_involutive (c i) (hr i))
    (fun i => roundReflectionCoefficient_zero (c i))
    (fun i => roundReflectionCoefficient_norm (c i))
    (fun i => roundReflectionCoefficient_measurable (c i)) f hf hk hb
  exact ⟨E,hEm,hEb,hEf,hEinv⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CompactReflectionCoefficient ===
section
open Set Function MeasureTheory Metric Bornology
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
lemma exists_compact_reflection_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (S : ℝ),Measurable E ∧ 0<S ∧ (∀p,‖E p‖≤k) ∧
      (∀z : ℂ,S≤‖z‖ → E (z : Sphere)=0) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i))ᶜ ∧
      ∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p)) := by
  have hμb (p : Sphere) : ‖sphereCoefficient 0 μ p‖≤k := by
    induction p using OnePoint.rec with
    | infty => simpa only [sphereCoefficient_infty,norm_zero] using hk
    | coe z => exact hb z
  obtain ⟨E,hEm,hEb,hbase,hEinv⟩ := exists_round_reflection_coefficient c r hr hd
    (sphereCoefficient 0 μ) (sphereCoefficient_measurable 0 hm) hk hμb
  obtain ⟨B,hB,hbound⟩ := (isCompact_iUnion (fun i => isCompact_closedBall (c i) (r i))).isBounded.exists_pos_norm_lt
  let S := max B R
  have hS : 0<S := hB.trans_le (le_max_left B R)
  refine ⟨E,S,hEm,hS,hEb,?_,hbase,hEinv⟩
  intro z hsz
  have hout : (z : Sphere)∉⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i) := by
    intro hz'
    obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp hz'
    have hwz : w=z := OnePoint.coe_injective he
    subst w
    have hlt := hbound z (mem_iUnion.mpr ⟨i,hw⟩)
    exact (not_lt_of_ge ((le_max_left B R).trans hsz)) hlt
  rw [hbase hout,sphereCoefficient_coe,hz z ((le_max_right B R).trans hsz)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalComplexBeltrami ===
section
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma exists_compact_complex_beltrami_density (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃g : PlaneL2, ∀ᵐ z ∂volume,g z=μ z*(1+beurling g z) := by
  let hμ := compact_coefficient_memLp hm (isCompact_closedBall 0 R) hk hb
    (fun z hz => hs z (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hz)))
  obtain ⟨g,he,_,_⟩ := solve_beltrami_l2 μ hm hk hk1 (.of_forall hb) (hμ.toLp μ)
  refine ⟨g,?_⟩
  have hea := Lp.ext_iff.mp he
  filter_upwards [hea,Lp.coeFn_sub g (multiplier μ hm hk (.of_forall hb) (beurling g)),
    multiplier_ae μ hm hk (.of_forall hb) (beurling g),hμ.coeFn_toLp] with z hz hsub hmul hval
  simp only [Pi.sub_apply] at hsub
  rw [hsub,hmul,hval] at hz
  linear_combination hz
lemma exists_principal_complex_beltrami_limit (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃(g : PlaneL2) (H : ℂ ≃ₜ ℂ),
      (∀ᵐ z ∂volume,g z=μ z*(1+beurling g z)) ∧
      Tendsto (fun z => H z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀(v : ℂ) (φ : SchwartzMap ℂ ℂ),HasCompactSupport (φ : ℂ → ℂ) →
        (∫z,H z*fderiv ℝ (φ : ℂ → ℂ) z v)=
          -(∫z,(v+principalDirectionalCorrection g v z)*φ z) := by
  obtain ⟨g,he⟩ := exists_compact_complex_beltrami_density μ hm hk hk1 hb hs
  obtain ⟨S⟩ := exists_principal_smooth_approximation μ hm hk hk1 hb hs g he
  let T := max (R+2) 1
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨H,hp,hw⟩ := S.exists_principal_homeomorph_limit
    (exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula)
    hk hk1 hT (le_max_left _ _)
  exact ⟨g,H,he,hp,hw⟩
lemma exists_principal_complex_beltrami_data (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (g : PlaneL2) (S : PrincipalSmoothApproximation g k R) (_L : PrincipalMapLimit S),
      ∀ᵐz ∂volume,g z=μ z*(1+beurling g z) := by
  obtain ⟨g,he⟩ := exists_compact_complex_beltrami_density μ hm hk hk1 hb hs
  obtain ⟨S⟩ := exists_principal_smooth_approximation μ hm hk hk1 hb hs g he
  let T := max (R+2) 1
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L⟩ := S.exists_principal_limit_data
    (exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula)
    hk hk1 hT (le_max_left _ _)
  exact ⟨g,S,L,he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalComplexCoefficientData ===
section
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma exists_principal_complex_coefficient_data (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (g : PlaneL2) (S : PrincipalSmoothApproximation g k R) (_L : PrincipalMapLimit S),
      (∀ᵐz ∂volume,g z=μ z*(1+beurling g z)) ∧
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (μ z)) := by
  obtain ⟨g,he⟩ := exists_compact_complex_beltrami_density μ hm hk hk1 hb hs
  obtain ⟨S,hc⟩ := exists_principal_smooth_approximation_with_coefficient μ hm hk hk1 hb hs g he
  let T := max (R+2) 1
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L⟩ := S.exists_principal_limit_data
    (exteriorCoefficientAreaTheorem planarSchoenflies unorientedFiniteCircleGreenFormula)
    hk hk1 hT (le_max_left _ _)
  exact ⟨g,S,L,he,hc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.PrincipalComplexPhysical ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma principalPhysicalWitness_complex_equation (H : ℂ ≃ₜ ℂ) (g : PlaneL2)
    (hw : ∀ (v : ℂ) (φ : SchwartzMap ℂ ℂ), HasCompactSupport (φ : ℂ → ℂ) →
      (∫ z, H z*fderiv ℝ (φ : ℂ → ℂ) z v) =
        -(∫ z, (v+principalDirectionalCorrection g v z)*φ z))
    (μ : ℂ → ℂ)
    (hq : ∀ᵐ z ∂volume, g z=μ z*(1+beurling g z)) :
    let D := principalPhysicalWitness H g hw
    ∀ᵐ x ∂volume,
      planarDbar (D.realGradient x 0) (D.realGradient x 1)
        (D.imagGradient x 0) (D.imagGradient x 1) =
      μ (complexPlaneCoordinates x) * (planarDz (D.realGradient x 0) (D.realGradient x 1)
        (D.imagGradient x 0) (D.imagGradient x 1)) := by
  have hmp := complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving
  filter_upwards [hmp.ae hq, hmp.ae (principalDirectionalCorrection_ae g 1),
    hmp.ae (principalDirectionalCorrection_ae g Complex.I)] with x hqx h0 h1
  change planarDbar (principalWeakDirections g 0 (complexPlaneCoordinates x)).re
    (principalWeakDirections g 1 (complexPlaneCoordinates x)).re
    (principalWeakDirections g 0 (complexPlaneCoordinates x)).im
    (principalWeakDirections g 1 (complexPlaneCoordinates x)).im =
      μ (complexPlaneCoordinates x) * (planarDz (principalWeakDirections g 0 (complexPlaneCoordinates x)).re
        (principalWeakDirections g 1 (complexPlaneCoordinates x)).re
        (principalWeakDirections g 0 (complexPlaneCoordinates x)).im
        (principalWeakDirections g 1 (complexPlaneCoordinates x)).im)
  rw [planarDbar_of_complex_directions, planarDz_of_complex_directions]
  simp only [principalWeakDirections, complexPlaneCoordinates_zero,
    complexPlaneCoordinates_one, h0, h1, star_one, Complex.star_def, Complex.conj_I,
    one_mul, neg_mul] at hqx ⊢
  have hb : (1+(beurling g (complexPlaneCoordinates x)+g (complexPlaneCoordinates x))+
      Complex.I*(Complex.I+(Complex.I*beurling g (complexPlaneCoordinates x)-
        Complex.I*g (complexPlaneCoordinates x))))/2 = g (complexPlaneCoordinates x) := by
    ring_nf
    simp [Complex.I_sq]
    ring
  have hz : (1+(beurling g (complexPlaneCoordinates x)+g (complexPlaneCoordinates x))-
      Complex.I*(Complex.I+(Complex.I*beurling g (complexPlaneCoordinates x)-
        Complex.I*g (complexPlaneCoordinates x))))/2 = 1+beurling g (complexPlaneCoordinates x) := by
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [sub_eq_add_neg] at hb hz ⊢
  rw [hb, hz]
  exact hqx
lemma exists_principal_complex_physical (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k)
    (hs : ∀z,R≤‖z‖ → μ z=0) :
    ∃(H : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => H (complexPlaneCoordinates x))),
      Tendsto (fun z => H z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀ᵐ x ∂volume,
        planarDbar (D.realGradient x 0) (D.realGradient x 1)
          (D.imagGradient x 0) (D.imagGradient x 1) =
        μ (complexPlaneCoordinates x) *
          planarDz (D.realGradient x 0) (D.realGradient x 1)
            (D.imagGradient x 0) (D.imagGradient x 1) := by
  obtain ⟨g,H,he,hp,hw⟩ := exists_principal_complex_beltrami_limit μ hm hk hk1 hb hs
  exact ⟨H,principalPhysicalWitness H g hw,hp,
    principalPhysicalWitness_complex_equation H g hw μ he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ReflectionPrincipalSolution ===
section
open Set Function Filter MeasureTheory
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
lemma exists_round_invariant_principal_solution {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (g : PlaneL2) (F : ℂ ≃ₜ ℂ),
      Measurable E ∧ (∀p,‖E p‖≤k) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      (∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p))) ∧
      (∀ᵐz ∂volume,g z=E (z : Sphere)*(1+beurling g z)) ∧
      Tendsto (fun z => F z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀(v : ℂ) (φ : SchwartzMap ℂ ℂ),HasCompactSupport (φ : ℂ → ℂ) →
        (∫z,F z*fderiv ℝ (φ : ℂ → ℂ) z v)=
          -(∫z,(v+principalDirectionalCorrection g v z)*φ z) := by
  obtain ⟨E,S,hEm,hS,hEb,hEz,hEf,hEinv⟩ := exists_compact_reflection_coefficient c r hr hd μ hm hk hb hz
  have hμm : AEStronglyMeasurable (fun z : ℂ => E (z : Sphere)) volume :=
    (hEm.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable
  obtain ⟨g,F,he,hp,hw⟩ := exists_principal_complex_beltrami_limit (fun z : ℂ => E (z : Sphere))
    hμm hk hk1 (fun z => hEb (z : Sphere)) hEz
  exact ⟨E,g,F,hEm,hEb,hEf,hEinv,he,hp,hw⟩
lemma exists_round_invariant_principal_approximation {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (T : ℝ) (g : PlaneL2)
      (S : PrincipalSmoothApproximation g k T) (_L : PrincipalMapLimit S),
      Measurable E ∧ (∀z : ℂ,T≤‖z‖ → E (z : Sphere)=0) ∧ (∀p,‖E p‖≤k) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      (∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p))) ∧
      ∀ᵐz ∂volume,g z=E (z : Sphere)*(1+beurling g z) := by
  obtain ⟨E,T,hEm,hT,hEb,hEz,hEf,hEinv⟩ := exists_compact_reflection_coefficient c r hr hd μ hm hk hb hz
  have hμm : AEStronglyMeasurable (fun z : ℂ => E (z : Sphere)) volume :=
    (hEm.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable
  obtain ⟨g,S,L,he⟩ := exists_principal_complex_beltrami_data (fun z : ℂ => E (z : Sphere))
    hμm hk hk1 (fun z => hEb (z : Sphere)) hEz
  exact ⟨E,T,g,S,L,hEm,hEz,hEb,hEf,hEinv,he⟩
lemma exists_round_invariant_principal_approximation_with_coefficient {I : Type*} [Finite I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀i,0<r i)
    (hd : Pairwise (fun i j => Disjoint
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' Metric.closedBall (c j) (r j))))
    (μ : ℂ → ℂ) (hm : Measurable μ) {k R : ℝ}
    (hk : 0≤k) (hk1 : k<1) (hb : ∀z,‖μ z‖≤k) (hz : ∀z,R≤‖z‖ → μ z=0) :
    ∃ (E : Sphere → ℂ) (T : ℝ) (g : PlaneL2)
      (S : PrincipalSmoothApproximation g k T) (_L : PrincipalMapLimit S),
      Measurable E ∧ (∀z : ℂ,T≤‖z‖ → E (z : Sphere)=0) ∧ (∀p,‖E p‖≤k) ∧
      EqOn E (sphereCoefficient 0 μ)
        (⋃i,((↑) : ℂ → Sphere) '' Metric.closedBall (c i) (r i))ᶜ ∧
      (∀i p,E p=roundReflectionCoefficient (c i) p
        (E (roundDiskReflection (c i) (r i) (hr i) p))) ∧
      (∀ᵐz ∂volume,g z=E (z : Sphere)*(1+beurling g z)) ∧
      ∀ᵐz ∂volume,Tendsto (fun n => S.coefficient n z) atTop (𝓝 (E (z : Sphere))) := by
  obtain ⟨E,T,hEm,hT,hEb,hEz,hEf,hEinv⟩ := exists_compact_reflection_coefficient c r hr hd μ hm hk hb hz
  have hμm : AEStronglyMeasurable (fun z : ℂ => E (z : Sphere)) volume :=
    (hEm.comp OnePoint.continuous_coe.measurable).aestronglyMeasurable
  obtain ⟨g,S,L,he,hc⟩ := exists_principal_complex_coefficient_data (fun z : ℂ => E (z : Sphere))
    hμm hk hk1 (fun z => hEb (z : Sphere)) hEz
  exact ⟨E,T,g,S,L,hEm,hEz,hEb,hEf,hEinv,he,hc⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.CompactDiffeomorphismBeltrami ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open CannonBeltrami
lemma smooth_homeomorph_fderiv_injective (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (z : ℂ) : Injective (fderiv ℝ (P : ℂ → ℂ) z) := by
  have he := ((hi.differentiable (by simp) (P z)).hasFDerivAt.comp z
    (hs.differentiable (by simp) z).hasFDerivAt).fderiv
  have hid : (P.symm : ℂ → ℂ) ∘ P=id := funext P.symm_apply_apply
  rw [hid,fderiv_id] at he
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he
  simpa only [ContinuousLinearMap.comp_apply,hv,map_zero,ContinuousLinearMap.id_apply] using hh
lemma smooth_homeomorph_wirtinger_gap_ne_zero (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    (z : ℂ) : ‖partialZ P z‖^2-‖partialBar P z‖^2≠0 := by
  have hinj := smooth_homeomorph_fderiv_injective P hs hi z
  let E : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective (fderiv ℝ (P : ℂ → ℂ) z).toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  have hn : (fderiv ℝ (P : ℂ → ℂ) z).det≠0 := E.isUnit_det'.ne_zero
  rwa [realCLM_det_wirtinger _ _ _ (fderiv_wirtinger P z)] at hn
lemma homeomorph_partials_eq_id_off (P : ℂ ≃ₜ ℂ) {R : ℝ}
    (hfix : ∀z,R≤‖z‖ → P z=z) {z : ℂ} (hz : R<‖z‖) :
    partialZ P z=1 ∧ partialBar P z=0 := by
  have he : (P : ℂ → ℂ)=ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hfix w hw.le
  have hid : id=(fun w : ℂ => w) := rfl
  simpa only [partialZ,partialBar,he.fderiv_eq,hid] using partials_id z
lemma compact_diffeomorphism_wirtinger_gap_pos (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {R : ℝ} (hfix : ∀z,R≤‖z‖ → P z=z) (z : ℂ) :
    0<‖partialZ P z‖^2-‖partialBar P z‖^2 := by
  let q := fun w => ‖partialZ P w‖^2-‖partialBar P w‖^2
  have hq : Continuous q := (contDiff_partials hs).1.continuous.norm.pow 2 |>.sub
    ((contDiff_partials hs).2.continuous.norm.pow 2)
  let a : ℂ := ((max R 0+1 : ℝ) : ℂ)
  have ha : R<‖a‖ := by
    dsimp [a]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [le_max_left R 0]
  have hqa : q a=1 := by
    obtain ⟨hZ,hB⟩ := homeomorph_partials_eq_id_off P hfix ha
    simp only [q,hZ,hB,norm_one,norm_zero,one_pow,zero_pow (by decide : 2≠0),sub_zero]
  by_contra hn
  have hz : q z≤0 := le_of_not_gt hn
  obtain ⟨w,hw⟩ := intermediate_value_univ z a hq ⟨hz,by rw [hqa];norm_num⟩
  exact smooth_homeomorph_wirtinger_gap_ne_zero P hs hi w hw
lemma compact_diffeomorphism_beltrami (P : ℂ ≃ₜ ℂ)
    (hs : ContDiff ℝ ∞ (P : ℂ → ℂ)) (hi : ContDiff ℝ ∞ (P.symm : ℂ → ℂ))
    {R : ℝ} (hfix : ∀z,R≤‖z‖ → P z=z) :
    ∃ (μ : ℂ → ℂ) (k S : ℝ),ContDiff ℝ ∞ μ ∧ 0≤k ∧ k<1 ∧ 0<S ∧
      (∀z,‖μ z‖≤k) ∧ (∀z,S≤‖z‖ → μ z=0) ∧
      ∀z,partialBar P z=μ z*partialZ P z := by
  have hgap := compact_diffeomorphism_wirtinger_gap_pos P hs hi hfix
  have hZ (z : ℂ) : partialZ P z≠0 := by
    intro hz
    have hh := hgap z
    rw [hz,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hh
    nlinarith [sq_nonneg ‖partialBar P z‖]
  let μ := fun z => partialBar P z/partialZ P z
  have hμs : ContDiff ℝ ∞ μ := by
    have hinv : ContDiff ℝ ∞ (fun z : ℂ => (partialZ P z)⁻¹) := by
      have h := (contDiff_partials hs).1.inv hZ
      exact (by
        have : ∀ (a b : NormedAddCommGroup ℂ)
            (na : @NormedSpace ℝ ℂ _ a.toSeminormedAddCommGroup)
            (nb : @NormedSpace ℝ ℂ _ b.toSeminormedAddCommGroup),
            a = b → (∀ (r : ℝ) (x : ℂ), na.smul r x = nb.smul r x) →
            @ContDiff ℝ _ ℂ _ _ ℂ a na ∞ (fun z => (partialZ P z)⁻¹) →
            @ContDiff ℝ _ ℂ _ _ ℂ b nb ∞ (fun z => (partialZ P z)⁻¹) := by
          intro a b na nb hab hsm hcd; subst hab
          have hm : na.toModule = nb.toModule := Module.ext (funext fun r => funext fun x => hsm r x)
          have : na = nb := by cases na; cases nb; congr
          subst this; exact hcd
        exact this _ _ _ _ rfl (fun _ _ => rfl) h)
    have hmul : ContDiff ℝ ∞ (fun z : ℂ => partialBar P z * (partialZ P z)⁻¹) :=
      (contDiff_partials hs).2.mul hinv
    simpa only [μ, div_eq_mul_inv] using hmul
  have hμlt (z : ℂ) : ‖μ z‖<1 := by
    change ‖partialBar P z/partialZ P z‖<1
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hZ z))]
    nlinarith [hgap z,norm_nonneg (partialZ P z),norm_nonneg (partialBar P z)]
  let S := max R 0+1
  have hS : 0<S := by dsimp [S];linarith [le_max_right R 0]
  have hzero (z : ℂ) (hz : S≤‖z‖) : μ z=0 := by
    have hz' : R<‖z‖ := by dsimp [S] at hz;linarith [le_max_left R 0]
    change partialBar P z/partialZ P z=0
    rw [(homeomorph_partials_eq_id_off P hfix hz').2,zero_div]
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall (0:ℂ) S).exists_isMaxOn
    ⟨0,mem_closedBall_self hS.le⟩ hμs.continuous.norm.continuousOn
  let k := (‖μ a‖+1)/2
  have hk : 0≤k := by dsimp [k];positivity
  have hk1 : k<1 := by dsimp [k];linarith [hμlt a]
  refine ⟨μ,k,S,hμs,hk,hk1,hS,?_,hzero,?_⟩
  · intro z
    by_cases hz : z∈closedBall (0:ℂ) S
    · have hb : ‖μ z‖≤‖μ a‖ := hm hz
      dsimp [k]
      linarith [hμlt a]
    · rw [hzero z (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hz)),norm_zero]
      exact hk
  · intro z
    exact (div_mul_cancel₀ (partialBar P z) (hZ z)).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DisjointClosedNeighborhoods ===
section
open Set Topology
noncomputable section
namespace CircleDomainRigidity
lemma finite_disjoint_closed_neighborhoods
    {X I : Type*} [TopologicalSpace X] [NormalSpace X] [Finite I]
    (A O : I → Set X) (hA : ∀ i, IsClosed (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, A i ⊆ O i)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, A i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) := by
  classical
  let B (i : I) := ⋃ j : {j : I // j≠i}, A j.val
  have hB (i : I) : IsClosed (B i) := isClosed_iUnion_of_finite (fun j => hA j.val)
  have hAB (i : I) : A i ⊆ O i \ B i := by
    intro x hx
    refine ⟨hAO i hx,?_⟩
    intro hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact Set.disjoint_left.mp (hd j.property.symm) hx hj
  choose Z hZo hAZ hZsub using fun i =>
    normal_exists_closure_subset (hA i) ((hO i).sdiff (hB i)) (hAB i)
  let V (i : I) := Z i \ ⋃ j : {j : I // j≠i}, closure (Z j.val)
  have hVo (i : I) : IsOpen (V i) :=
    (hZo i).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hAV (i : I) : A i ⊆ V i := by
    intro x hx
    refine ⟨hAZ i hx,?_⟩
    intro hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (hZsub j.val hj).2 (mem_iUnion.mpr ⟨⟨i,j.property.symm⟩,hx⟩)
  have hVd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hxi.2 (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,subset_closure hxj.1⟩)
  choose U hUo hAU hUV using fun i =>
    normal_exists_closure_subset (hA i) (hVo i) (hAV i)
  refine ⟨U,hUo,hAU,?_,?_⟩
  · intro i x hx
    exact (hZsub i (subset_closure (hUV i hx).1)).1
  · intro i j hij
    exact (hVd hij).mono (hUV i) (hUV j)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.DisjointSupportedHomeomorphs ===
section
open Set Function
open scoped ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma homeomorph_maps_set_of_fixed_compl (T : ℂ ≃ₜ ℂ) {U : Set ℂ}
    (hfix : ∀z∉U,T z=z) {x : ℂ} (hx : x∈U) : T x∈U := by
  by_contra hn
  have he : T x=x := T.injective (hfix _ hn)
  rw [he] at hn
  exact hn hx
lemma exists_disjoint_supported_composition {I : Type*} [Fintype I]
    (A U : I → Set ℂ) (hA : ∀i,A i⊆U i)
    (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (T : I → ℂ ≃ₜ ℂ) (hs : ∀i,ContDiff ℝ ∞ (T i : ℂ → ℂ))
    (hsi : ∀i,ContDiff ℝ ∞ ((T i).symm : ℂ → ℂ))
    (hfix : ∀i z,z∉U i → T i z=z) :
    ∃P : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (P : ℂ → ℂ) ∧
      ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀z,(∀i,z∉U i) → P z=z) ∧ ∀i,P '' A i=T i '' A i := by
  classical
  have hfixed (i j : I) (hij : i≠j) {B : Set ℂ} (hB : B⊆U j) : T i '' B=B := by
    calc
      T i '' B = id '' B := image_congr (fun z hz => hfix i z
        (fun hi => Set.disjoint_left.mp (hU hij) hi (hB hz)))
      _ = B := image_id B
  have hfamily (s : Finset I) :
      ∃P : ℂ ≃ₜ ℂ,ContDiff ℝ ∞ (P : ℂ → ℂ) ∧
        ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
        (∀z,(∀i,z∉U i) → P z=z) ∧ ∀i,P '' A i=if i∈s then T i '' A i else A i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl ℂ,contDiff_id,contDiff_id,fun _ _ => rfl,?_⟩
      intro i
      simp
    | @insert i s hi ih =>
      obtain ⟨P,hPs,hPis,hPf,hP⟩ := ih
      refine ⟨P.trans (T i),(hs i).comp hPs,hPis.comp (hsi i),?_,?_⟩
      · intro z hz
        change T i (P z)=z
        rw [hPf z hz,hfix i z (hz i)]
      intro j
      change (T i ∘ P) '' A j=_
      rw [image_comp,hP]
      by_cases hji : j=i
      · subst j
        simp [hi]
      · by_cases hjs : j∈s
        · simp only [if_pos hjs,Finset.mem_insert,hji,false_or]
          exact hfixed i j (Ne.symm hji) (by
            rintro _ ⟨x,hx,rfl⟩
            exact homeomorph_maps_set_of_fixed_compl (T j) (hfix j) (hA j hx))
        · simp only [if_neg hjs,Finset.mem_insert,hji,false_or]
          exact hfixed i j (Ne.symm hji) (hA j)
  obtain ⟨P,hPs,hPis,hPf,hP⟩ := hfamily Finset.univ
  refine ⟨P,hPs,hPis,hPf,?_⟩
  intro i
  simpa only [Finset.mem_univ,if_pos] using hP i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RescaledPlaneBump ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def planeUnitBump : ContDiffBump (0 : ℂ) := ⟨1,2,zero_lt_one,one_lt_two⟩
public def planeScaledBump (r : ℝ) (z : ℂ) : ℝ := planeUnitBump (r⁻¹ • z)
lemma planeScaledBump_smooth (r : ℝ) : ContDiff ℝ ∞ (planeScaledBump r) := by
  change ContDiff ℝ ∞ (fun z : ℂ => planeUnitBump (r⁻¹ • z))
  exact planeUnitBump.contDiff.comp
    ((contDiff_const (c := r⁻¹)).smul (contDiff_id : ContDiff ℝ ∞ (fun z : ℂ => z)))
lemma planeScaledBump_unit (r : ℝ) (z : ℂ) : planeScaledBump r z∈Icc 0 1 :=
  ⟨planeUnitBump.nonneg,planeUnitBump.le_one⟩
lemma planeScaledBump_one {r : ℝ} (hr : 0<r) {z : ℂ} (hz : ‖z‖≤r) :
    planeScaledBump r z=1 := by
  apply planeUnitBump.one_of_mem_closedBall
  change r⁻¹ • z∈closedBall (0:ℂ) 1
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa using hz)
lemma planeScaledBump_zero {r : ℝ} (hr : 0<r) {z : ℂ} (hz : 2*r≤‖z‖) :
    planeScaledBump r z=0 := by
  apply planeUnitBump.zero_of_le_dist
  change 2≤dist (r⁻¹ • z) 0
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (le_inv_mul_iff₀ hr).mpr (by nlinarith)
lemma planeScaledBump_eventually_zero {r : ℝ} (hr : 0<r) {z : ℂ} (hz : 2*r<‖z‖) :
    planeScaledBump r =ᶠ[𝓝 z] 0 := by
  filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hz] with y hy
  exact planeScaledBump_zero hr hy.le
lemma exists_planeUnitBump_derivative_bound : ∃B:ℝ,0≤B ∧ ∀z,‖fderiv ℝ planeUnitBump z‖≤B := by
  obtain ⟨B,hB⟩ := ((planeUnitBump.contDiff : ContDiff ℝ 1 (planeUnitBump : ℂ → ℝ)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (planeUnitBump.hasCompactSupport.fderiv ℝ)
  exact ⟨max 0 B,le_max_left _ _,fun z => (hB z).trans (le_max_right _ _)⟩
lemma planeScaledBump_derivative_bound {B r : ℝ} (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    (hr : 0<r) (z : ℂ) : ‖fderiv ℝ (planeScaledBump r) z‖≤B/r := by
  have hd := ((planeUnitBump.contDiff : ContDiff ℝ 1 (planeUnitBump : ℂ → ℝ)).differentiable one_ne_zero (r⁻¹ • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul r⁻¹)
  change HasFDerivAt (planeScaledBump r) _ z at hd
  rw [hd.fderiv]
  calc
    ‖(fderiv ℝ planeUnitBump (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ ≤
        ‖fderiv ℝ planeUnitBump (r⁻¹ • z)‖*‖r⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B*r⁻¹ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),ContinuousLinearMap.norm_id,mul_one]
      exact mul_le_mul_of_nonneg_right (hB _) (inv_nonneg.mpr hr.le)
    _ = B/r := by rw [div_eq_mul_inv]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalizedSmallPerturbation ===
section
open Set Function Filter Metric
open scoped Topology ContDiff NNReal
noncomputable section
namespace CircleDomainRigidity
public def localizedPlaneError (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := planeScaledBump r z • f z
lemma localizedPlaneError_eventually_zero {r : ℝ} (hr : 0<r) (f : ℂ → ℂ)
    {z : ℂ} (hz : 2*r<‖z‖) : localizedPlaneError r f =ᶠ[𝓝 z] 0 := by
  filter_upwards [planeScaledBump_eventually_zero hr hz] with w hw
  simp only [localizedPlaneError,hw,zero_smul,Pi.zero_apply]
lemma localizedPlaneError_smooth {r : ℝ} (hr : 0<r) {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (localizedPlaneError r f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈U
  · exact (planeScaledBump_smooth r).contDiffAt.smul ((hf z hz).contDiffAt (hU.mem_nhds hz))
  · have hn : 2*r<‖z‖ := lt_of_not_ge (fun h => hz (hsub (mem_closedBall_zero_iff.mpr h)))
    exact contDiffAt_const.congr_of_eventuallyEq (localizedPlaneError_eventually_zero hr f hn)
lemma localizedPlaneError_derivative_bound {r B d : ℝ}
    (hr : 0<r) (hB0 : 0≤B) (hd0 : 0≤d)
    (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hf' : ∀z∈closedBall 0 (2*r),‖fderiv ℝ f z‖≤d)
    (hf0 : ∀z∈closedBall 0 (2*r),‖f z‖≤2*r*d) (z : ℂ) :
    ‖fderiv ℝ (localizedPlaneError r f) z‖≤d*(1+2*B) := by
  by_cases hz : z∈closedBall 0 (2*r)
  · have hfd := ((hf z (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hp := ((planeScaledBump_smooth r).differentiable (by simp) z).hasFDerivAt.smul hfd.hasFDerivAt
    change HasFDerivAt (localizedPlaneError r f) _ z at hp
    rw [hp.fderiv]
    calc
      ‖planeScaledBump r z • fderiv ℝ f z + (fderiv ℝ (planeScaledBump r) z).smulRight (f z)‖ ≤
          ‖planeScaledBump r z • fderiv ℝ f z‖+‖(fderiv ℝ (planeScaledBump r) z).smulRight (f z)‖ := norm_add_le _ _
      _ = |planeScaledBump r z| *‖fderiv ℝ f z‖ + ‖fderiv ℝ (planeScaledBump r) z‖*‖f z‖ := by
        rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ d+(B/r)*(2*r*d) := by
        have hu := planeScaledBump_unit r z
        apply add_le_add
        · rw [abs_of_nonneg hu.1]
          exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans (by simpa using hf' z hz)
        · exact mul_le_mul (planeScaledBump_derivative_bound hB hr z) (hf0 z hz)
            (norm_nonneg _) (div_nonneg hB0 hr.le)
      _ = d*(1+2*B) := by field_simp
  · have he := localizedPlaneError_eventually_zero hr f
      (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
    rw [he.fderiv_eq]
    rw [fderiv_zero]
    simp only [Pi.zero_apply,norm_zero]
    positivity
lemma exists_localized_smooth_perturbation {r B d : ℝ}
    (hr : 0<r) (hB0 : 0≤B) (hd0 : 0≤d) (hsmall : d*(1+2*B)<1)
    (hB : ∀z,‖fderiv ℝ planeUnitBump z‖≤B)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : closedBall 0 (2*r)⊆U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hf' : ∀z∈closedBall 0 (2*r),‖fderiv ℝ f z‖≤d)
    (hf0 : ∀z∈closedBall 0 (2*r),‖f z‖≤2*r*d) :
    ∃H : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ (H : ℂ → ℂ) ∧ ContDiff ℝ ∞ (H.symm : ℂ → ℂ) ∧
      (∀z∈closedBall 0 r,H z=z+f z) ∧ (∀z,2*r≤‖z‖ → H z=z) := by
  let L : ℝ≥0 := ⟨d*(1+2*B),by positivity⟩
  have hs := localizedPlaneError_smooth hr hU hsub hf
  have hl : LipschitzWith L (localizedPlaneError r f) :=
    lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp))
      (fun z => localizedPlaneError_derivative_bound hr hB0 hd0 hB hU hsub hf hf' hf0 z)
  have hL : L<1 := hsmall
  refine ⟨smallPerturbationHomeomorph _ hl hL,smallPerturbationHomeomorph_smooth hl hL hs,
    smallPerturbationHomeomorph_inverse_smooth hl hL hs,?_,?_⟩
  · intro z hz
    simp only [smallPerturbationHomeomorph_apply,localizedPlaneError,
      planeScaledBump_one hr (mem_closedBall_zero_iff.mp hz),one_smul]
  · intro z hz
    simp only [smallPerturbationHomeomorph_apply,localizedPlaneError,
      planeScaledBump_zero hr hz,zero_smul,add_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSmoothExtension ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
lemma exists_smooth_local_error_extension {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0:ℂ)∈U) (hf : ContDiffOn ℝ ∞ f U)
    (hf0 : f 0=0) (hdf0 : fderiv ℝ f 0=0) {ε : ℝ} (hε : 0<ε) :
    ∃r:ℝ,0<r ∧ 2*r<ε ∧ ∃H : ℂ ≃ₜ ℂ,
      ContDiff ℝ ∞ (H : ℂ → ℂ) ∧ ContDiff ℝ ∞ (H.symm : ℂ → ℂ) ∧
      (∀z∈closedBall 0 r,H z=z+f z) ∧ (∀z,2*r≤‖z‖ → H z=z) := by
  obtain ⟨B,hB0,hB⟩ := exists_planeUnitBump_derivative_bound
  let d := 1/(2*(1+2*B))
  have hd : 0<d := by dsimp [d];positivity
  have hsmall : d*(1+2*B)<1 := by
    have hpos : 0<1+2*B := by positivity
    dsimp [d]
    field_simp
    nlinarith
  have hc : ContinuousAt (fun z => ‖fderiv ℝ f z‖) 0 :=
    ((hf 0 h0).contDiffAt (hU.mem_nhds h0)).continuousAt_fderiv (by simp) |>.norm
  have hevent : ∀ᶠ z in 𝓝 (0:ℂ), z∈U ∧ ‖fderiv ℝ f z‖<d := by
    have hn : ‖fderiv ℝ f 0‖<d := by rw [hdf0,norm_zero];exact hd
    have hmem : ∀ᶠ z in 𝓝 (0:ℂ), z∈U := hU.mem_nhds h0
    exact hmem.and (hc.eventually (gt_mem_nhds hn))
  obtain ⟨R,hR,hsubR⟩ := Metric.eventually_nhds_iff.mp hevent
  let r := min R ε/4
  have hr : 0<r := by dsimp [r];positivity
  have hrR : 2*r<R := by dsimp [r];linarith [min_le_left R ε]
  have hrε : 2*r<ε := by dsimp [r];linarith [min_le_right R ε]
  have hball (z : ℂ) (hz : z∈closedBall 0 (2*r)) : z∈U ∧ ‖fderiv ℝ f z‖<d := by
    apply hsubR
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hrR
  have hsub : closedBall (0:ℂ) (2*r)⊆U := fun z hz => (hball z hz).1
  have hval : ∀z∈closedBall (0:ℂ) (2*r),‖f z‖≤2*r*d := by
    intro z hz
    have hn := (convex_closedBall (0:ℂ) (2*r)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((hf w (hsub hw)).contDiffAt (hU.mem_nhds (hsub hw))).differentiableAt (by simp))
      (fun w hw => (hball w hw).2.le)
      (mem_closedBall_self (by positivity)) hz
    rw [hf0,sub_zero,sub_zero] at hn
    exact hn.trans (by nlinarith [mem_closedBall_zero_iff.mp hz])
  obtain ⟨H,hHs,hHi,hHin,hHout⟩ := exists_localized_smooth_perturbation hr hB0 hd.le hsmall hB
    hU hsub hf (fun z hz => (hball z hz).2.le) hval
  exact ⟨r,hr,hrε,H,hHs,hHi,hHin,hHout⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.AnalyticJordanParametrization ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma holomorphic_injOn_isOpen_image {S : Set ℂ} {f : ℂ → ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (hi : InjOn f S)
    {T : Set ℂ} (hT : IsOpen T) (hTS : T⊆S) : IsOpen (f '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [←holomorphicInjOn_map_nhds hS hf hi (hTS hz)]
  exact image_mem_map (hT.mem_nhds hz)
lemma exists_analytic_jordan_parametrization {H : ℂ ≃ₜ ℂ} (hH : IsAnalyticJordanCap H) :
    ∃ (S : Set ℂ) (α : ℂ → ℂ) (c : ℂ) (r : ℝ), IsOpen S ∧ 0<r ∧
      closedBall c r⊆S ∧ DifferentiableOn ℂ α S ∧ InjOn α S ∧
      α '' closedBall c r=closure (jordanInterior H) ∧
      α '' sphere c r=frontier (jordanInterior H) := by
  obtain ⟨S,α,c,r,hS,hr,hDS,hα,hi,he⟩ := hH
  let J := roundJordanAt c r hr
  have hJcl : closure (jordanInterior J)=closedBall c r := roundJordanAt_closure c r hr
  have hJS : closure (jordanInterior J)⊆S := by rwa [hJcl]
  obtain ⟨K,_,hKcl,hKf⟩ := exists_jordan_image_disk planarSchoenflies hS hα.continuousOn
    (fun _ hT hTS => holomorphic_injOn_isOpen_image hS hα hi hT hTS) hi J hJS
  rw [hJcl,he] at hKcl
  have hKI : jordanInterior K=jordanInterior H := by
    calc
      jordanInterior K = interior (closure (jordanInterior K)) :=
        (interior_closure_jordanInterior K).symm
      _ = interior (closure (jordanInterior H)) := congrArg interior hKcl.symm
      _ = jordanInterior H := interior_closure_jordanInterior H
  have hJfront : frontier (jordanInterior J)=sphere c r := by
    rw [roundJordanAt_interior,frontier_ball _ hr.ne']
  refine ⟨S,α,c,r,hS,hr,hDS,hα,hi,he,?_⟩
  rw [←hJfront,←hKf,hKI]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.ConformalChartTransport ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma transport_injective_holomorphic_chart {N V : Set ℂ} {κ F : ℂ → ℂ}
    (hN : IsOpen N) (hV : IsOpen V) (h0N : (0:ℂ)∈N) (h0V : (0:ℂ)∈V)
    (hκ : DifferentiableOn ℂ κ N) (hi : InjOn κ N)
    (hF : DifferentiableOn ℂ F V) (hFi : InjOn F V) :
    ∃ (W : Set ℂ) (G : ℂ → ℂ), IsOpen W ∧ κ 0∈W ∧
      W=κ '' (N∩V) ∧ DifferentiableOn ℂ G W ∧ InjOn G W ∧
      ∀z∈N∩V,G (κ z)=F z := by
  let W := κ '' (N∩V)
  let G : ℂ → ℂ := F ∘ invFunOn κ N
  have hW : IsOpen W := holomorphic_injOn_isOpen_image hN hκ hi (hN.inter hV) inter_subset_left
  have hleft : ∀z∈N,G (κ z)=F z := by
    intro z hz
    change F (invFunOn κ N (κ z))=F z
    rw [hi.leftInvOn_invFunOn hz]
  refine ⟨W,G,hW,⟨0,⟨h0N,h0V⟩,rfl⟩,rfl,?_,?_,fun z hz => hleft z hz.1⟩
  · rintro x ⟨z,hz,rfl⟩
    have hFd : DifferentiableAt ℂ F (invFunOn κ N (κ z)) := by
      rw [hi.leftInvOn_invFunOn hz.1]
      exact (hF z hz.2).differentiableAt (hV.mem_nhds hz.2)
    have hd := hFd.comp (κ z)
      (holomorphicInjOn_inverse_differentiableAt hN hκ hi hz.1)
    exact hd.differentiableWithinAt
  · rintro x ⟨z,hz,rfl⟩ y ⟨w,hw,rfl⟩ he
    rw [hleft z hz.1,hleft w hw.1] at he
    exact congrArg κ (hFi hz.2 hw.2 he)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.HolomorphicCircleGluing ===
section
open Set Function Filter Metric Complex
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma differentiableAt_of_comp_holomorphic_chart {κ f:ℂ→ℂ} {N:Set ℂ}
    (hN:IsOpen N) (h0:(0:ℂ)∈N) (hκ:DifferentiableOn ℂ κ N)
    (hi:InjOn κ N) (hf:DifferentiableAt ℂ (f ∘ κ) 0) :
    DifferentiableAt ℂ f (κ 0) := by
  have hinv : invFunOn κ N (κ 0)=0 := hi.leftInvOn_invFunOn h0
  have hfd : DifferentiableAt ℂ (f ∘ κ) (invFunOn κ N (κ 0)) := by
    rw [hinv]
    exact hf
  have hd := hfd.comp (κ 0) (holomorphicInjOn_inverse_differentiableAt hN hκ hi h0)
  have hnb : κ '' N∈𝓝 (κ 0) := by
    rw [←holomorphicInjOn_map_nhds hN hκ hi h0]
    exact image_mem_map (hN.mem_nhds h0)
  have he : (f ∘ κ) ∘ invFunOn κ N =ᶠ[𝓝 (κ 0)] f := by
    filter_upwards [hnb] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    simp only [Function.comp_apply,hi.leftInvOn_invFunOn hz]
  exact he.differentiableAt_iff.mp hd
lemma differentiableOn_of_continuousOn_off_unit_circle {U:Set ℂ} {f:ℂ→ℂ}
    (hU:IsOpen U) (hc:ContinuousOn f U)
    (hd:∀z∈U,‖z‖≠1→DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  intro p hpU
  by_cases hp : ‖p‖=1
  · let κ := unitExteriorBoundaryChart p
    let N : Set ℂ := ball 0 1
    have hN : IsOpen N := isOpen_ball
    have h0N : (0:ℂ)∈N := mem_ball_self zero_lt_one
    have hκ : DifferentiableOn ℂ κ N :=
      fun z hz => (differentiableAt_unitExteriorBoundaryChart p (mem_ball_zero_iff.mp hz)).differentiableWithinAt
    have hi : InjOn κ N := unitExteriorBoundaryChart_injOn (norm_ne_zero_iff.mp (by rw [hp];norm_num))
    let V := N∩κ ⁻¹' U
    have hV : IsOpen V := hκ.continuousOn.isOpen_inter_preimage hN hU
    have h0V : (0:ℂ)∈V := ⟨h0N,by
      change κ 0∈U
      rwa [show κ 0=p from unitExteriorBoundaryChart_zero p]⟩
    have hfc : ContinuousOn (f ∘ κ) V :=
      hc.comp (hκ.continuousOn.mono inter_subset_left) (fun _ hz => hz.2)
    have hfd : DifferentiableOn ℂ (f ∘ κ) V := by
      apply differentiableOn_of_continuousOn_off_real hV hfc
      intro z hz hzi
      have hzn := mem_ball_zero_iff.mp hz.1
      have hneq : ‖κ z‖≠1 := by
        intro he
        change ‖unitExteriorBoundaryChart p z‖=1 at he
        rw [unitExteriorBoundaryChart,norm_div,norm_neg,hp] at he
        have hcay : ‖halfPlaneDisk z‖=1 :=
          ((div_eq_one_iff_eq (norm_ne_zero_iff.mpr (cayley_ne_zero_of_norm_lt_one hzn))).mp he).symm
        exact hzi ((halfPlaneDisk_norm_eq_iff (cayley_den_ne_zero_of_norm_lt_one hzn)).mp hcay)
      exact (hd (κ z) hz.2 hneq).comp z
        (differentiableAt_unitExteriorBoundaryChart p hzn)
    have hdp := differentiableAt_of_comp_holomorphic_chart hN h0N hκ hi
      ((hfd 0 h0V).differentiableAt (hV.mem_nhds h0V))
    rw [show κ 0=p from unitExteriorBoundaryChart_zero p] at hdp
    exact hdp.differentiableWithinAt
  · exact (hd p hpU hp).differentiableWithinAt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.UnitCircleReflection ===
section
open Set Function Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
public def unitCircleReflection (z:ℂ) : ℂ := (conj z)⁻¹
lemma unitCircleReflection_norm (z:ℂ) : ‖unitCircleReflection z‖=‖z‖⁻¹ := by
  simp only [unitCircleReflection,norm_inv,norm_conj]
lemma unitCircleReflection_involutive : Involutive unitCircleReflection := by
  intro z
  simp [unitCircleReflection]
lemma unitCircleReflection_ne_zero {z:ℂ} (hz:z≠0) : unitCircleReflection z≠0 := by
  simpa only [unitCircleReflection,ne_eq,inv_eq_zero,map_eq_zero] using hz
lemma unitCircleReflection_fixed {z:ℂ} (hz:‖z‖=1) : unitCircleReflection z=z := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm,Complex.mul_conj',hz]
  norm_num
lemma continuousOn_unitCircleReflection {U:Set ℂ} (hz:∀z∈U,z≠0) :
    ContinuousOn unitCircleReflection U :=
  continuous_conj.continuousOn.inv₀ (fun z h => by simpa using hz z h)
lemma unitCircleReflection_outer {z:ℂ} (hz:z≠0) (hn:‖z‖≤1) :
    1≤‖unitCircleReflection z‖ := by
  rw [unitCircleReflection_norm]
  exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hn
lemma unitCircleReflection_strict_outer {z:ℂ} (hz:z≠0) (hn:‖z‖<1) :
    1<‖unitCircleReflection z‖ := by
  rw [unitCircleReflection_norm]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SymmetricCircleAnnulus ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def symmetricCircleAnnulus (R:ℝ) : Set ℂ := {z | R⁻¹<‖z‖ ∧ ‖z‖<R}
lemma isOpen_symmetricCircleAnnulus (R:ℝ) : IsOpen (symmetricCircleAnnulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
lemma symmetricCircleAnnulus_ne_zero {R:ℝ} (hR:0<R) {z:ℂ}
    (hz:z∈symmetricCircleAnnulus R) : z≠0 :=
  norm_pos_iff.mp ((inv_pos.mpr hR).trans hz.1)
lemma symmetricCircleAnnulus_reflection {R:ℝ} (hR:0<R) {z:ℂ}
    (hz:z∈symmetricCircleAnnulus R) : unitCircleReflection z∈symmetricCircleAnnulus R := by
  have hzn : 0<‖z‖ := (inv_pos.mpr hR).trans hz.1
  change R⁻¹<‖unitCircleReflection z‖ ∧ ‖unitCircleReflection z‖<R
  rw [unitCircleReflection_norm]
  exact ⟨(inv_lt_inv₀ hR hzn).mpr hz.2,(inv_lt_comm₀ hzn hR).mpr hz.1⟩
lemma unit_circle_subset_symmetricCircleAnnulus {R:ℝ} (hR:1<R) :
    sphere (0:ℂ) 1⊆symmetricCircleAnnulus R := by
  intro z hz
  have he : ‖z‖=1 := mem_sphere_zero_iff_norm.mp hz
  change R⁻¹<‖z‖ ∧ ‖z‖<R
  rw [he]
  exact ⟨(inv_lt_one₀ (zero_lt_one.trans hR)).mpr hR,hR⟩
lemma exists_symmetricCircleAnnulus_subset {U:Set ℂ} (hU:IsOpen U)
    (hcircle:sphere (0:ℂ) 1⊆U) :
    ∃R:ℝ,1<R ∧ symmetricCircleAnnulus R⊆U := by
  obtain ⟨ε,hε,hεU⟩ := (isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open hU hcircle
  let R := 1+ε/2
  have hR : 1<R := by dsimp [R];linarith
  have hRp : 0<R := zero_lt_one.trans hR
  have hRi : 1-R⁻¹≤R-1 := by
    have he : 1-R⁻¹=(R-1)/R := by field_simp
    rw [he]
    exact div_le_self (by linarith) hR.le
  refine ⟨R,hR,?_⟩
  intro z hz
  have hz0 := symmetricCircleAnnulus_ne_zero hRp hz
  have hnorm : ‖NormedSpace.normalize z‖=1 := NormedSpace.norm_normalize hz0
  apply hεU
  apply mem_thickening_iff.mpr
  refine ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr hnorm,?_⟩
  have he : z-NormedSpace.normalize z=(‖z‖-1) • NormedSpace.normalize z := by
    rw [sub_smul,one_smul,NormedSpace.norm_smul_normalize]
  rw [dist_eq_norm,he,norm_smul,hnorm,mul_one,Real.norm_eq_abs]
  apply abs_lt.mpr
  constructor
  · have hzlo := hz.1
    have hsmall : R-1<ε := by dsimp [R];linarith
    linarith
  · have hzhi := hz.2
    dsimp [R] at hzhi
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.UnitAnalyticJordanParametrization ===
section
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_unit_analytic_jordan_parametrization {H:ℂ≃ₜℂ} (hH:IsAnalyticJordanCap H) :
    ∃S:Set ℂ, ∃β:ℂ→ℂ, IsOpen S ∧ closedBall 0 1⊆S ∧
      DifferentiableOn ℂ β S ∧ InjOn β S ∧
      β '' closedBall 0 1=closure (jordanInterior H) ∧
      β '' sphere 0 1=frontier (jordanInterior H) := by
  obtain ⟨W,α,c,r,hW,hr,hDW,hα,hi,hclosed,hboundary⟩ := exists_analytic_jordan_parametrization hH
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  let A : ℂ≃ₜℂ := (Homeomorph.mulLeft₀ (r:ℂ) hrc).trans (Homeomorph.addRight c)
  have hAnorm (z:ℂ) : ‖A z-c‖=r*‖z‖ := by
    change ‖(r:ℂ)*z+c-c‖=r*‖z‖
    rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hAc : A '' closedBall 0 1=closedBall c r := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [mem_closedBall_iff_norm,hAnorm]
      have hz' := mem_closedBall_zero_iff.mp hz
      nlinarith
    · intro z hz
      obtain ⟨w,rfl⟩ := A.surjective z
      refine ⟨w,mem_closedBall_zero_iff.mpr ?_,rfl⟩
      rw [mem_closedBall_iff_norm,hAnorm] at hz
      nlinarith
  have hAs : A '' sphere 0 1=sphere c r := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [mem_sphere_iff_norm,hAnorm,mem_sphere_zero_iff_norm.mp hz,mul_one]
    · intro z hz
      obtain ⟨w,rfl⟩ := A.surjective z
      refine ⟨w,mem_sphere_zero_iff_norm.mpr ?_,rfl⟩
      rw [mem_sphere_iff_norm,hAnorm] at hz
      nlinarith
  let S := A ⁻¹' W
  have hS : IsOpen S := hW.preimage A.continuous
  have hDS : closedBall (0:ℂ) 1⊆S := by
    intro z hz
    exact hDW (hAc ▸ mem_image_of_mem A hz)
  have hAd : DifferentiableOn ℂ A S := by
    intro z _
    exact (((differentiableAt_const (r:ℂ)).mul differentiableAt_id).add_const c).differentiableWithinAt
  refine ⟨S,α ∘ A,hS,hDS,hα.comp hAd (fun _ hz => hz),hi.comp A.injective.injOn (fun _ hz => hz),?_,?_⟩
  · rw [image_comp,hAc,hclosed]
  · rw [image_comp,hAs,hboundary]
lemma exists_analytic_jordan_annulus {H:ℂ≃ₜℂ} (hH:IsAnalyticJordanCap H) :
    ∃R:ℝ, ∃β:ℂ→ℂ, 1<R ∧
      DifferentiableOn ℂ β (symmetricCircleAnnulus R) ∧
      InjOn β (symmetricCircleAnnulus R) ∧
      β '' sphere 0 1=frontier (jordanInterior H) := by
  obtain ⟨S,β,hS,hDS,hβ,hi,_,hb⟩ := exists_unit_analytic_jordan_parametrization hH
  obtain ⟨R,hR,hRS⟩ := exists_symmetricCircleAnnulus_subset hS (sphere_subset_closedBall.trans hDS)
  exact ⟨R,β,hR,hβ.mono hRS,hi.mono hRS,hb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactChartConjugation ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def chartConjugate (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ) (x : ℂ) : ℂ :=
  by
    classical
    exact if x∈e.target then e (T (e.symm x)) else x
lemma homeomorph_symm_eq_of_fixed {T : ℂ ≃ₜ ℂ} {x : ℂ} (hx : T x=x) : T.symm x=x := by
  apply T.injective
  rw [T.apply_symm_apply,hx]
lemma compactChart_maps_source (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) {x : ℂ} (hx : x∈e.source) :
    T x∈e.source := by
  by_contra hn
  have hfixed : T (T x)=T x := hfix _ (fun h => hn (hK h))
  have he : T x=x := T.injective hfixed
  rw [he] at hn
  exact hn hx
lemma chartConjugate_eq_off (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hfix : ∀x∉K,T x=x) {x : ℂ} (hx : x∉e '' K) :
    chartConjugate e T x=x := by
  unfold chartConjugate
  split_ifs with h
  · have hk : e.symm x∉K := fun hk => hx ⟨e.symm x,hk,e.right_inv h⟩
    rw [hfix _ hk,e.right_inv h]
  · rfl
lemma chartConjugate_left_inv (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) :
    LeftInverse (chartConjugate e T.symm) (chartConjugate e T) := by
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have ht := e.map_source hs
    change chartConjugate e T.symm (chartConjugate e T x)=x
    have hv : chartConjugate e T x=e (T (e.symm x)) := by
      rw [chartConjugate,if_pos hx]
    rw [hv,chartConjugate,if_pos ht,e.left_inv hs,T.symm_apply_apply,e.right_inv hx]
  · have hv : chartConjugate e T x=x := by rw [chartConjugate,if_neg hx]
    rw [hv,chartConjugate,if_neg hx]
lemma chartConjugate_continuous (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) :
    Continuous (chartConjugate e T) := by
  have himage : IsCompact (e '' K) := hKc.image_of_continuousOn (e.continuousOn.mono hK)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have he := e.continuousOn.continuousAt (e.open_source.mem_nhds hs)
    have hi := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)
    have hT : ContinuousAt (T : ℂ → ℂ) (e.symm x) := T.continuous.continuousAt
    have hcomp : ContinuousAt (fun y => e (T (e.symm y))) x := ContinuousAt.comp (f := fun y => T (e.symm y)) (g := (e : ℂ → ℂ)) he
      (ContinuousAt.comp (f := (e.symm : ℂ → ℂ)) (g := (T : ℂ → ℂ)) hT hi)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    simp only [chartConjugate,if_pos hy]
  · have ho : x∈(e '' K)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_source (hK hz))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [himage.isClosed.isOpen_compl.mem_nhds ho] with y hy
    exact chartConjugate_eq_off e T hfix hy
public def compactChartHomeomorph (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x) : ℂ ≃ₜ ℂ :=
  { toFun := chartConjugate e T
    invFun := chartConjugate e T.symm
    left_inv := chartConjugate_left_inv e T hK hfix
    right_inv := chartConjugate_left_inv e T.symm hK
      (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx))
    continuous_toFun := chartConjugate_continuous e T hKc hK hfix
    continuous_invFun := chartConjugate_continuous e T.symm hKc hK
      (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx)) }
lemma chartConjugate_contDiff (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hT : ContDiff ℝ ∞ (T : ℂ → ℂ)) : ContDiff ℝ ∞ (chartConjugate e T) := by
  have himage : IsCompact (e '' K) := hKc.image_of_continuousOn (e.continuousOn.mono hK)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈e.target
  · have hs := compactChart_maps_source e T hK hfix (e.map_target hx)
    have he' := (he _ hs).contDiffAt (e.open_source.mem_nhds hs)
    have hi' := (hi _ hx).contDiffAt (e.open_target.mem_nhds hx)
    apply (he'.comp x (hT.contDiffAt.comp x hi')).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    simp only [chartConjugate,if_pos hy,comp_apply]
  · have ho : x∈(e '' K)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_source (hK hz))
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [himage.isClosed.isOpen_compl.mem_nhds ho] with y hy
    exact chartConjugate_eq_off e T hfix hy
lemma compactChartHomeomorph_image (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K A : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (hA : A⊆e.source) :
    compactChartHomeomorph e T hKc hK hfix '' (e '' A)=e '' (T '' A) := by
  rw [image_image,image_image]
  apply image_congr
  intro z hz
  change chartConjugate e T (e z)=e (T z)
  rw [chartConjugate,if_pos (e.map_source (hA hz)),e.left_inv (hA hz)]
lemma compactChartHomeomorph_inverse_smooth (e : OpenPartialHomeomorph ℂ ℂ) (T : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hK : K⊆e.source) (hfix : ∀x∉K,T x=x)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hT : ContDiff ℝ ∞ (T.symm : ℂ → ℂ)) :
    ContDiff ℝ ∞ ((compactChartHomeomorph e T hKc hK hfix).symm : ℂ → ℂ) :=
  chartConjugate_contDiff e T.symm hKc hK
    (fun x hx => homeomorph_symm_eq_of_fixed (hfix x hx)) he hi hT
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HolomorphicPlaneChart ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 public def holomorphicPlaneChart {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    OpenPartialHomeomorph ℂ ℂ where
  toPartialEquiv := hi.toPartialEquiv f U
  open_source := hU
  open_target := holomorphic_injOn_isOpen_image hU hf hi hU Subset.rfl
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := by
    rintro y ⟨x,hx,rfl⟩
    exact (continuousAt_holomorphic_invFunOn hU hf hi hx).continuousWithinAt
lemma holomorphicPlaneChart_smooth {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ContDiffOn ℝ ∞ (holomorphicPlaneChart hU hf hi) U := by
  intro x hx
  exact ((hf.analyticAt (hU.mem_nhds hx)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
lemma holomorphicPlaneChart_inverse_smooth {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    ContDiffOn ℝ ∞ (holomorphicPlaneChart hU hf hi).symm (f '' U) := by
  intro y hy
  let e := holomorphicPlaneChart hU hf hi
  have hx : e.symm y∈U := e.map_target hy
  have hd : HasDerivAt (e : ℂ → ℂ) (deriv f (e.symm y)) (e.symm y) :=
    ((hf _ hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hs : ContDiffAt ℂ ∞ (e : ℂ → ℂ) (e.symm y) :=
    (hf.analyticAt (hU.mem_nhds hx)).contDiffAt
  exact ((e.contDiffAt_symm_deriv (holomorphicInjOn_deriv_ne_zero hU hf hi hx)
    hy hd hs).restrict_scalars ℝ).contDiffWithinAt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothRadialShrink ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
public def radialShrinkFactor (t a b r : ℝ) : ℝ :=
  t+(1-t)*Real.smoothTransition ((r^2-a^2)/(b^2-a^2))
public def radialShrink (t a b : ℝ) (z : ℂ) : ℂ :=
  radialShrinkFactor t a b ‖z‖ • z
lemma radialShrinkFactor_pos {t a b r : ℝ} (ht : 0<t) (ht1 : t≤1) :
    0<radialShrinkFactor t a b r := by
  unfold radialShrinkFactor
  have := mul_nonneg (sub_nonneg.mpr ht1) (Real.smoothTransition.nonneg ((r^2-a^2)/(b^2-a^2)))
  linarith
lemma radialShrinkFactor_monotone {t a b : ℝ} (ht1 : t≤1) (ha : 0<a) (hab : a<b) :
    MonotoneOn (radialShrinkFactor t a b) (Ici 0) := by
  have hden : 0<b^2-a^2 := by nlinarith
  intro r hr s hs hrs
  unfold radialShrinkFactor
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht1)
  apply Real.smoothTransition.monotone
  apply div_le_div_of_nonneg_right _ hden.le
  have hr0 : 0≤r := hr
  have hs0 : 0 ≤ s := hs
  nlinarith
lemma radialShrinkRadius_strictMono {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) :
    StrictMonoOn (fun r => radialShrinkFactor t a b r*r) (Ici 0) := by
  intro r hr s hs hrs
  calc
    radialShrinkFactor t a b r*r < radialShrinkFactor t a b r*s :=
      mul_lt_mul_of_pos_left hrs (radialShrinkFactor_pos ht ht1)
    _ ≤ radialShrinkFactor t a b s*s := mul_le_mul_of_nonneg_right
      (radialShrinkFactor_monotone ht1 ha hab hr hs hrs.le) hs
lemma radialShrink_norm {t a b : ℝ} (ht : 0<t) (ht1 : t≤1) (z : ℂ) :
    ‖radialShrink t a b z‖=radialShrinkFactor t a b ‖z‖*‖z‖ := by
  rw [radialShrink,norm_smul,Real.norm_eq_abs,abs_of_pos (radialShrinkFactor_pos ht ht1)]
lemma radialShrink_inner {t a b : ℝ} (ha : 0<a) (hab : a<b) {z : ℂ} (hz : ‖z‖≤a) :
    radialShrink t a b z=t • z := by
  have hden : 0<b^2-a^2 := by nlinarith
  have harg : (‖z‖^2-a^2)/(b^2-a^2)≤0 := div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [norm_nonneg z]) hden.le
  simp only [radialShrink,radialShrinkFactor,Real.smoothTransition.zero_of_nonpos harg,
    mul_zero,add_zero]
lemma radialShrink_outer {t a b : ℝ} (ha : 0<a) (hab : a<b) {z : ℂ} (hz : b≤‖z‖) :
    radialShrink t a b z=z := by
  have hden : 0<b^2-a^2 := by nlinarith
  have harg : 1≤(‖z‖^2-a^2)/(b^2-a^2) := (le_div_iff₀ hden).mpr (by nlinarith)
  simp only [radialShrink,radialShrinkFactor,Real.smoothTransition.one_of_one_le harg,mul_one]
  have he : t+(1-t)=1 := by ring
  rw [he,one_smul]
lemma radialShrink_contDiff (t a b : ℝ) : ContDiff ℝ ∞ (radialShrink t a b) := by
  have hs : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((hs.sub contDiff_const).div_const _)))).smul contDiff_id
lemma radialShrink_injective {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : Injective (radialShrink t a b) := by
  intro z w he
  have hn : ‖z‖=‖w‖ := (radialShrinkRadius_strictMono ht ht1 ha hab).injOn
    (norm_nonneg z) (norm_nonneg w) (by simpa only [radialShrink_norm ht ht1] using congrArg norm he)
  change radialShrinkFactor t a b ‖z‖ • z=radialShrinkFactor t a b ‖w‖ • w at he
  rw [hn] at he
  exact (smul_right_injective _ (radialShrinkFactor_pos ht ht1).ne') he
lemma radialShrink_surjective {t a b : ℝ} (_ht : 0<t) (_ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : Surjective (radialShrink t a b) := by
  intro y
  by_cases hy : y=0
  · subst y
    exact ⟨0,by simp [radialShrink]⟩
  have hypos : 0<‖y‖ := norm_pos_iff.mpr hy
  by_cases hyb : b≤‖y‖
  · exact ⟨y,radialShrink_outer ha hab hyb⟩
  have hb : 0<b := ha.trans hab
  have hc : Continuous (fun r => radialShrinkFactor t a b r*r) := by
    unfold radialShrinkFactor
    fun_prop
  have hbval : radialShrinkFactor t a b b*b=b := by
    have hd : b^2-a^2≠0 := by nlinarith
    simp [radialShrinkFactor,hd]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show ‖y‖∈Icc (radialShrinkFactor t a b 0*0) (radialShrinkFactor t a b b*b) by
      rw [mul_zero,hbval];exact ⟨hypos.le,le_of_lt (lt_of_not_ge hyb)⟩)
  change radialShrinkFactor t a b r*r=‖y‖ at he
  have hrpos : 0<r := by
    by_contra hn
    have hz : r=0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [hz,mul_zero] at he
    exact hypos.ne' he.symm
  refine ⟨(r/‖y‖) • y,?_⟩
  have hn : ‖(r/‖y‖) • y‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hrpos hypos),div_mul_cancel₀ _ hypos.ne']
  unfold radialShrink
  rw [hn,smul_smul]
  have hfac : radialShrinkFactor t a b r*(r/‖y‖)=1 := by
    rw [←mul_div_assoc,he,div_self hypos.ne']
  rw [hfac,one_smul]
public def smoothRadialShrinkHomeomorph {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) : ℂ ≃ₜ ℂ := by
  let e := Equiv.ofBijective (radialShrink t a b)
    ⟨radialShrink_injective ht ht1 ha hab,radialShrink_surjective ht ht1 ha hab⟩
  have hc := (radialShrink_contDiff t a b).continuous
  have he : (fun z : ℂ => z)=ᶠ[cocompact ℂ] radialShrink t a b := by
    filter_upwards [(isCompact_closedBall (0:ℂ) b).compl_mem_cocompact] with z hz
    have hz' : b<‖z‖ := by
      simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hz
    exact (radialShrink_outer ha hab hz'.le).symm
  have hp : IsProperMap (radialShrink t a b) :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨hc,tendsto_id.congr' he⟩
  exact e.toHomeomorphOfContinuousClosed hc hp.isClosedMap
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothRadialShrinkInverse ===
section
open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace CircleDomainRigidity
lemma radialShrink_fderiv_injective {t a b : ℝ} (ht : 0<t) (ht1 : t≤1)
    (ha : 0<a) (hab : a<b) (z : ℂ) :
    Injective (fderiv ℝ (radialShrink t a b) z) := by
  let q : ℝ → ℝ := fun s => t+(1-t)*Real.smoothTransition ((s-a^2)/(b^2-a^2))
  have hden : 0<b^2-a^2 := by nlinarith
  have hq : ContDiff ℝ ∞ q := by dsimp [q];fun_prop
  have hmono : Monotone q := by
    intro r s hrs
    dsimp [q]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht1)
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hrs _) hden.le)
  have hqp : 0<q (‖z‖^2) := radialShrinkFactor_pos ht ht1
  have hdq : 0≤deriv q (‖z‖^2) := hmono.deriv_nonneg
  have hcomp := (hq.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hf := hcomp.smul (hasFDerivAt_id z)
  have heq : (fun x : ℂ => q (‖x‖^2) • x)=radialShrink t a b := rfl
  change HasFDerivAt (fun x : ℂ => q (‖x‖^2) • x) _ z at hf
  rw [heq] at hf
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [hf.fderiv] at hv
  have he : q (‖z‖^2) • v + (deriv q (‖z‖^2) * (2*(inner ℝ z v))) • z=0 := by
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,comp_apply,id_eq] at hv
    have hscalar : deriv q (‖z‖^2) • (2 • (inner ℝ z v)) =
        deriv q (‖z‖^2) * (2 * (inner ℝ z v)) := by
      simp only [two_smul,smul_eq_mul]
      ring
    rwa [hscalar] at hv
  have hi := congrArg (fun w : ℂ => (inner ℝ v w)) he
  have hvv : (inner ℝ v v)=‖v‖^2 := real_inner_self_eq_norm_sq v
  have hzv : (inner ℝ v z)=(inner ℝ z v) := (real_inner_comm v z).symm
  simp only [inner_add_right,inner_smul_right,inner_zero_right,hvv,hzv] at hi
  have hsum : q (‖z‖^2)*‖v‖^2 + 2*deriv q (‖z‖^2)*(inner ℝ z v)^2=0 := by
    linear_combination hi
  have hnon : 0≤2*deriv q (‖z‖^2)*(inner ℝ z v)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) hdq) (sq_nonneg _)
  have hz : q (‖z‖^2)*‖v‖^2=0 :=
    le_antisymm (by linarith) (mul_nonneg hqp.le (sq_nonneg _))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hqp.ne'))
lemma smoothRadialShrinkHomeomorph_inverse_contDiff {t a b : ℝ}
    (ht : 0<t) (ht1 : t≤1) (ha : 0<a) (hab : a<b) :
    ContDiff ℝ ∞ ((smoothRadialShrinkHomeomorph ht ht1 ha hab).symm : ℂ → ℂ) := by
  let H := smoothRadialShrinkHomeomorph ht ht1 ha hab
  let A (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ (radialShrink t a b) z).toLinearMap
      ⟨radialShrink_fderiv_injective ht ht1 ha hab z,
        (LinearMap.injective_iff_surjective).mp (radialShrink_fderiv_injective ht ht1 ha hab z)⟩).toContinuousLinearEquiv
  have hd (z : ℂ) : HasFDerivAt (H : ℂ → ℂ) (A z : ℂ →L[ℝ] ℂ) z :=
    ((radialShrink_contDiff t a b).differentiable (by simp) z).hasFDerivAt
  exact H.contDiff_symm hd (radialShrink_contDiff t a b)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RadialShrinkImages ===
section
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
@[simp] lemma smoothRadialShrinkHomeomorph_apply {t a b : ℝ}
    (ht : 0<t) (ht1 : t≤1) (ha : 0<a) (hab : a<b) (z : ℂ) :
    smoothRadialShrinkHomeomorph ht ht1 ha hab z=radialShrink t a b z := rfl
lemma radialShrink_image_inner {t a b : ℝ} (ht : 0<t) (ha : 0<a) (hab : a<b) :
    radialShrink t a b '' closedBall 0 a=closedBall 0 (t*a) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hn : ‖z‖≤a := mem_closedBall_zero_iff.mp hz
    rw [radialShrink_inner ha hab hn]
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hn ht.le
  · intro y hy
    have hn : ‖y‖≤t*a := mem_closedBall_zero_iff.mp hy
    have hz : ‖t⁻¹ • y‖≤a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
      calc
        t⁻¹*‖y‖ ≤ t⁻¹*(t*a) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr ht.le)
        _ = a := by field_simp
    refine ⟨t⁻¹ • y,mem_closedBall_zero_iff.mpr hz,?_⟩
    rw [radialShrink_inner ha hab hz,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.AnalyticCapShrink ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_analytic_cap_shrinker {H : ℂ ≃ₜ ℂ} (ha : IsAnalyticJordanCap H)
    {O : Set ℂ} (hO : IsOpen O) (hHO : closure (jordanInterior H)⊆O) :
    ∃ (β : ℂ → ℂ) (S K : Set ℂ), IsOpen S ∧ closedBall 0 1⊆S ∧
      DifferentiableOn ℂ β S ∧ InjOn β S ∧ IsCompact K ∧ K⊆O ∧
      β '' closedBall 0 1=closure (jordanInterior H) ∧
      (∀t:ℝ,0<t → t≤1 → ∃G : ℂ ≃ₜ ℂ,
        ContDiff ℝ ∞ (G : ℂ → ℂ) ∧ ContDiff ℝ ∞ (G.symm : ℂ → ℂ) ∧
        (∀z∉K,G z=z) ∧ G '' closure (jordanInterior H)=β '' closedBall 0 t) := by
  obtain ⟨S,β,hS,hDS,hβ,hi,hclosed,_⟩ := exists_unit_analytic_jordan_parametrization ha
  let U := S∩β ⁻¹' O
  have hU : IsOpen U := hβ.continuousOn.isOpen_inter_preimage hS hO
  have hDU : closedBall (0:ℂ) 1⊆U := by
    intro z hz
    exact ⟨hDS hz,hHO (hclosed ▸ mem_image_of_mem β hz)⟩
  obtain ⟨δ,hδ,hthick⟩ := (isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open hU hDU
  rw [cthickening_closedBall hδ.le zero_le_one] at hthick
  let b := δ+1
  have hb : 1<b := by dsimp [b];linarith
  have hBU : closedBall (0:ℂ) b⊆U := hthick
  let e := holomorphicPlaneChart hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  let K := β '' closedBall 0 b
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) b).image_of_continuousOn
    (hβ.continuousOn.mono (hBU.trans inter_subset_left))
  have hKO : K⊆O := by rintro _ ⟨z,hz,rfl⟩;exact (hBU hz).2
  refine ⟨β,S,K,hS,hDS,hβ,hi,hK,hKO,hclosed,?_⟩
  intro t ht ht1
  let T := smoothRadialShrinkHomeomorph ht ht1 zero_lt_one hb
  have hfix : ∀z∉closedBall (0:ℂ) b,T z=z := by
    intro z hz
    apply radialShrink_outer zero_lt_one hb
    exact (lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hz)).le
  let G := compactChartHomeomorph e T (isCompact_closedBall 0 b) hBU hfix
  have hes := holomorphicPlaneChart_smooth hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  have his := holomorphicPlaneChart_inverse_smooth hU (hβ.mono inter_subset_left) (hi.mono inter_subset_left)
  refine ⟨G,?_,?_,?_,?_⟩
  · exact chartConjugate_contDiff e T (isCompact_closedBall 0 b) hBU hfix hes his
      (radialShrink_contDiff t 1 b)
  · exact compactChartHomeomorph_inverse_smooth e T (isCompact_closedBall 0 b) hBU hfix hes his
      (smoothRadialShrinkHomeomorph_inverse_contDiff ht ht1 zero_lt_one hb)
  · intro z hz
    exact chartConjugate_eq_off e T hfix hz
  · rw [←hclosed]
    change G '' (e '' closedBall 0 1)=e '' closedBall 0 t
    rw [compactChartHomeomorph_image e T (isCompact_closedBall 0 b) hBU hfix hDU]
    change e '' (radialShrink t 1 b '' closedBall 0 1)=_
    rw [radialShrink_image_inner ht zero_lt_one hb,mul_one]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.AnalyticCapRounding ===
section
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_smooth_analytic_cap_rounding {H : ℂ ≃ₜ ℂ} (ha : IsAnalyticJordanCap H)
    {O : Set ℂ} (hO : IsOpen O) (hHO : closure (jordanInterior H)⊆O) :
    ∃ (G : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ),0<r ∧
      ContDiff ℝ ∞ (G : ℂ → ℂ) ∧ ContDiff ℝ ∞ (G.symm : ℂ → ℂ) ∧
      (∀z∉O,G z=z) ∧ G '' closure (jordanInterior H)=closedBall c r := by
  obtain ⟨β,S,K,hS,hDS,hβ,hi,hK,hKO,hclosed,hshrink⟩ := exists_analytic_cap_shrinker ha hO hHO
  have hzero : (0:ℂ)∈S := hDS (mem_closedBall_self zero_le_one)
  let d := deriv β 0
  have hd : d≠0 := holomorphicInjOn_deriv_ne_zero hS hβ hi hzero
  have hdn : 0<‖d‖ := norm_pos_iff.mpr hd
  let L : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ d hd).trans (Homeomorph.addRight (β 0))
  have hL (z : ℂ) : L z=d*z+β 0 := rfl
  have hLi (z : ℂ) : L.symm z=(z-β 0)/d := by
    apply L.injective
    rw [L.apply_symm_apply,hL,mul_div_cancel₀ _ hd,sub_add_cancel]
  have hLs : ContDiff ℝ ∞ (L : ℂ → ℂ) := contDiff_const.mul contDiff_id |>.add contDiff_const
  have hLis : ContDiff ℝ ∞ (L.symm : ℂ → ℂ) := by
    have he : (L.symm : ℂ → ℂ)=(fun z => (z-β 0)/d) := funext hLi
    rw [he]
    exact (contDiff_id.sub contDiff_const).div_const d
  let f : ℂ → ℂ := fun z => (β z-β 0)/d-z
  have hβs : ContDiffOn ℝ ∞ β S := holomorphicPlaneChart_smooth hS hβ hi
  have hfs : ContDiffOn ℝ ∞ f S :=
    ((hβs.sub contDiffOn_const).div_const d).sub contDiffOn_id
  have hf0 : f 0=0 := by simp [f]
  have hdf : HasDerivAt f 0 0 := by
    have hb := ((hβ 0 hzero).differentiableAt (hS.mem_nhds hzero)).hasDerivAt
    have hh := ((hb.sub_const (β 0)).div_const d).sub (hasDerivAt_id (0:ℂ))
    have heq : (d / d) - 1 = 0 := by rw [div_self hd, sub_self]
    rw [heq] at hh
    exact hh
  have hdf0 : fderiv ℝ f 0=0 := by
    rw [(hdf.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext z
    simp
  have hcO : β 0∈O := hHO (hclosed ▸ mem_image_of_mem β (mem_closedBall_self zero_le_one))
  obtain ⟨ρ,hρ,hρO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hcO)
  let ε := min 1 (ρ/‖d‖)
  have hε : 0<ε := lt_min zero_lt_one (div_pos hρ hdn)
  obtain ⟨t,ht,htε,Q,hQs,hQis,hQin,hQout⟩ :=
    exists_smooth_local_error_extension hS hzero hfs hf0 hdf0 hε
  have ht1 : t≤1 := by dsimp [ε] at htε;linarith [min_le_left (1:ℝ) (ρ/‖d‖)]
  obtain ⟨T,hTs,hTis,hTout,hTimage⟩ := hshrink t ht ht1
  let P := L.symm.trans (Q.trans L)
  have hPs : ContDiff ℝ ∞ (P : ℂ → ℂ) := hLs.comp (hQs.comp hLis)
  have hPis : ContDiff ℝ ∞ (P.symm : ℂ → ℂ) := hLs.comp (hQis.comp hLis)
  have hPout (z : ℂ) (hz : z∉O) : P z=z := by
    have hdist : ρ≤‖z-β 0‖ := le_of_not_gt (fun hh => hz (hρO (mem_ball_iff_norm.mpr hh)))
    have hnorm : ‖z-β 0‖=‖d‖*‖L.symm z‖ := by
      have he := hL (L.symm z)
      rw [L.apply_symm_apply] at he
      calc
        ‖z-β 0‖=‖d*L.symm z‖ := by congr 1;linear_combination he
        _=‖d‖*‖L.symm z‖ := norm_mul _ _
    have hsmall : 2*t<ρ/‖d‖ := htε.trans_le (min_le_right _ _)
    have hlarge : 2*t≤‖L.symm z‖ := by
      rw [lt_div_iff₀ hdn] at hsmall
      nlinarith
    change L (Q (L.symm z))=z
    rw [hQout _ hlarge,L.apply_symm_apply]
  have hPimage : P '' (L '' closedBall 0 t)=β '' closedBall 0 t := by
    rw [image_image]
    apply image_congr
    intro z hz
    change L (Q (L.symm (L z)))=β z
    rw [L.symm_apply_apply,hQin z hz,hL]
    dsimp [f]
    field_simp
    ring
  have hLimage : L '' closedBall 0 t=closedBall (β 0) (‖d‖*t) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      apply mem_closedBall_iff_norm.mpr
      rw [hL,add_sub_cancel_right,norm_mul]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hdn.le
    · intro z hz
      refine ⟨L.symm z,?_,L.apply_symm_apply z⟩
      apply mem_closedBall_zero_iff.mpr
      have hh : ‖z-β 0‖=‖d‖*‖L.symm z‖ := by
        conv_lhs => rw [←L.apply_symm_apply z,hL,add_sub_cancel_right,norm_mul]
      rw [mem_closedBall_iff_norm,hh] at hz
      nlinarith
  refine ⟨T.trans P.symm,β 0,‖d‖*t,mul_pos hdn ht,hPis.comp hTs,hTis.comp hPs,?_,?_⟩
  · intro z hz
    change P.symm (T z)=z
    rw [hTout z (fun h => hz (hKO h))]
    exact homeomorph_symm_eq_of_fixed (hPout z hz)
  · change (P.symm ∘ T) '' closure (jordanInterior H)=_
    rw [image_comp,hTimage,←hPimage,image_image]
    simpa only [P.symm_apply_apply,image_id'] using hLimage
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteAnalyticRounding ===
section
open Set Function Metric Bornology
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma exists_finite_analytic_rounding {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) (R : ℝ),0<R ∧
      ContDiff ℝ ∞ (P : ℂ → ℂ) ∧ ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀z,R≤‖z‖ → P z=z) ∧ (∀i,0<r i) ∧
      ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i) := by
  classical
  let := Fintype.ofFinite I
  let A := fun i => closure (jordanInterior (C.hole i))
  have hA (i : I) : IsCompact (A i) := isCompact_closure_jordanInterior (C.hole i)
  obtain ⟨R,hR,hbound⟩ := (isCompact_iUnion hA).isBounded.exists_pos_norm_lt
  obtain ⟨U,hU,hAU,hUR,hUd⟩ := finite_disjoint_closed_neighborhoods A
    (fun _ => ball (0:ℂ) R) (fun i => (hA i).isClosed) (fun _ => isOpen_ball)
    (fun i z hz => mem_ball_zero_iff.mpr (hbound _ (mem_iUnion.mpr ⟨i,hz⟩))) C.disjoint
  choose T c r hr hTs hTis hfix himage using fun i =>
    exists_smooth_analytic_cap_rounding (ha i) (hU i) (hAU i)
  have hUd' : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact (hUd hij).mono subset_closure subset_closure
  obtain ⟨P,hPs,hPis,hPf,hP⟩ := exists_disjoint_supported_composition A U hAU hUd'
    T hTs hTis hfix
  refine ⟨P,c,r,R,hR,hPs,hPis,?_,hr,?_⟩
  · intro z hz
    apply hPf
    intro i hi
    exact (not_lt_of_ge hz) (mem_ball_zero_iff.mp (hUR i (subset_closure hi)))
  · intro i
    exact (hP i).trans (himage i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Reflection.FiniteAnalyticBeltrami ===
section
open Set Function Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer CannonBeltrami
lemma exists_finite_analytic_rounding_coefficient {I : Type*} [Finite I]
    (C : FiniteJordanConfiguration I) (ha : ∀i,IsAnalyticJordanCap (C.hole i)) :
    ∃ (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ) (μ : ℂ → ℂ) (k S : ℝ),
      ContDiff ℝ ∞ (P : ℂ → ℂ) ∧ ContDiff ℝ ∞ (P.symm : ℂ → ℂ) ∧
      (∀i,0<r i) ∧
      (∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) ∧
      ContDiff ℝ ∞ μ ∧ 0≤k ∧ k<1 ∧ 0<S ∧
      (∀z,‖μ z‖≤k) ∧ (∀z,S≤‖z‖ → μ z=0) ∧
      ∀z,partialBar P.symm z=μ z*partialZ P.symm z := by
  obtain ⟨P,c,r,R,hR,hPs,hPis,hPf,hr,hP⟩ := exists_finite_analytic_rounding C ha
  have hPif : ∀z,R≤‖z‖ → P.symm z=z := by
    intro z hz
    apply P.injective
    rw [P.apply_symm_apply,hPf z hz]
  obtain ⟨μ,k,S,hμ,hk,hk1,hS,hb,hz,he⟩ := compact_diffeomorphism_beltrami P.symm hPis hPs hPif
  exact ⟨P,c,r,μ,k,S,hPs,hPis,hr,hP,hμ,hk,hk1,hS,hb,hz,he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteRoundComparison ===
section
open Set Function Metric
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
lemma rounding_round_disks_disjoint {I : Type*} (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) :
    Pairwise (fun i j => Disjoint (((↑) : ℂ → Sphere) '' closedBall (c i) (r i))
      (((↑) : ℂ → Sphere) '' closedBall (c j) (r j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hyx : y=x := OnePoint.coe_injective he
  subst y
  rw [←hp i] at hx
  rw [←hp j] at hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,he⟩ := hy
  have hba : b=a := P.injective he
  exact Set.disjoint_left.mp (C.disjoint hij) ha (hba ▸ hb)
lemma rounding_spherical_cap_image {I : Type*} (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) (i : I) :
    P.onePointCongr '' closedTerminalCap (C.hole i)=
      ((↑) : ℂ → Sphere) '' closedBall (c i) (r i) := by
  rw [closedTerminalCap,CannonSphereReflection.onePoint_image,hp]
lemma rounding_spherical_exterior_image {I : Type*} [Finite I] (C : FiniteJordanConfiguration I)
    (P : ℂ ≃ₜ ℂ) (c : I → ℂ) (r : I → ℝ)
    (hp : ∀i,P '' closure (jordanInterior (C.hole i))=closedBall (c i) (r i)) :
    P.onePointCongr '' C.region=(⋃i,((↑) : ℂ → Sphere) '' closedBall (c i) (r i))ᶜ := by
  change P.onePointCongr '' (⋃i,closedTerminalCap (C.hole i))ᶜ=_
  rw [P.onePointCongr.image_compl,image_iUnion]
  simp_rw [rounding_spherical_cap_image C P c r hp]
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m30 : Prop := OAI.CircleDomainRigidity.PlanarMaximalL2
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m30
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → OAI.CD_SM.m23 → OAI.CD_SM.m24 → OAI.CD_SM.m25 → OAI.CD_SM.m26 → OAI.CD_SM.m27 → OAI.CD_SM.m28 → OAI.CD_SM.m29 → OAI.CD_SM.m30 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
