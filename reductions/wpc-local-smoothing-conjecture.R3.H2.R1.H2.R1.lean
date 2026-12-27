import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.Fourier.Restriction.Geometry ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem sphereMeasure_packetCap {n : ℕ} (δ : ℝ) (v : Space n) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) =
      (n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have himage : (Subtype.val : sphere (0 : Space n) 1 → Space n) ''
      ((Subtype.val : sphere (0 : Space n) 1 → Space n) ⁻¹' OAI.MeasureTheory.Kakeya.packetCap δ v) =
      OAI.MeasureTheory.Kakeya.packetCap δ v := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      simpa only [mem_sphere, dist_zero_right] using hx.1
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, Measure.map_apply measurable_subtype_coe (OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v),
    Measure.toSphere_apply' _ ((OAI.MeasureTheory.Kakeya.measurableSet_packetCap δ v).preimage measurable_subtype_coe),
    himage]
  simp [Space]
theorem norm_normalize_sub_unit_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} (hx : x ≠ 0) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    r * ‖‖x‖⁻¹ • x - v‖ ≤ 2 * ‖x - r • v‖ := by
  let u : E := ‖x‖⁻¹ • x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hxnorm]
  have hux : ‖x‖ • u = x := by simp [u, smul_smul, hxnorm]
  have hid : r • (u - v) = (r - ‖x‖) • u + (x - r • v) := by
    rw [sub_smul, hux, smul_sub]
    abel
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hrev : |r - ‖x‖| ≤ ‖x - r • v‖ := by
    simpa only [hnormrv, norm_sub_rev] using abs_norm_sub_norm_le (r • v) x
  calc
    r * ‖‖x‖⁻¹ • x - v‖ = ‖r • (u - v)‖ := by simp [norm_smul, abs_of_pos hr, u]
    _ = ‖(r - ‖x‖) • u + (x - r • v)‖ := by rw [hid]
    _ ≤ ‖(r - ‖x‖) • u‖ + ‖x - r • v‖ := norm_add_le _ _
    _ = |r - ‖x‖| + ‖x - r • v‖ := by simp [norm_smul, hu]
    _ ≤ 2 * ‖x - r • v‖ := by linarith
theorem ball_subset_packetCap_cone {n : ℕ} {δ r : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    (hrlo : 1 / 2 ≤ r) (hrhi : r ≤ 3 / 4) :
    ball (r • v) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  intro x hx
  have hdist : ‖x - r • v‖ < δ / 512 := hx
  have hr : 0 < r := by linarith
  have hnormrv : ‖r • v‖ = r := by simp [norm_smul, hv, abs_of_pos hr]
  have hx0 : x ≠ 0 := by
    intro hx0
    simp only [hx0, zero_sub, norm_neg, hnormrv] at hdist
    linarith
  have hx1 : ‖x‖ < 1 := by
    have ht := norm_add_le (x - r • v) (r • v)
    rw [sub_add_cancel, hnormrv] at ht
    linarith
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  have hcap : ‖‖x‖⁻¹ • x - v‖ ≤ δ / 32 := by
    have ht := norm_normalize_sub_unit_mul hx0 hv hr
    have hn := norm_nonneg (‖x‖⁻¹ • x - v)
    nlinarith
  refine ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x, ⟨hunit, hcap⟩, ?_⟩
  simp [smul_smul, norm_ne_zero_iff.mpr hx0]
public def capPackingCenter {n : ℕ} (δ : ℝ) (v : Space n) (j : ℕ) : Space n :=
  (1 / 2 + (j : ℝ) * δ / 4) • v
theorem capPacking_count_lower {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    1 / (2 * δ) ≤ (⌊1 / δ⌋₊ : ℝ) := by
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have hfloor : 1 ≤ ⌊1 / δ⌋₊ := Nat.le_floor (by simpa using hge)
  have hfloor' : (1 : ℝ) ≤ (⌊1 / δ⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (1 / δ)
  have heq : 1 / (2 * δ) = (1 / δ) / 2 := by ring
  rw [heq]
  linarith
theorem capPacking_ball_subset {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j < ⌊1 / δ⌋₊) :
    ball (capPackingCenter δ v j) (δ / 512) ⊆ Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v := by
  have hjle : (j : ℝ) ≤ 1 / δ :=
    (Nat.cast_le.mpr hj.le).trans (Nat.floor_le (by positivity))
  have hjmul : (j : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ).mp hjle
  apply ball_subset_packetCap_cone hδ hδone hv
  · have hnonneg : 0 ≤ (j : ℝ) * δ / 4 := by positivity
    linarith
  · linarith
theorem capPacking_balls_disjoint {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (capPackingCenter δ v i) (δ / 512))
      (ball (capPackingCenter δ v j) (δ / 512)) := by
  have hdiff : 1 ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (i : ℝ) < j := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
      have hlt : (j : ℝ) < i := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith
  have hsep : δ / 4 ≤ dist (capPackingCenter δ v i) (capPackingCenter δ v j) := by
    rw [capPackingCenter, capPackingCenter, dist_eq_norm, ← sub_smul, norm_smul, hv,
      mul_one, Real.norm_eq_abs]
    have heq : (1 / 2 + (i : ℝ) * δ / 4) - (1 / 2 + (j : ℝ) * δ / 4) =
        ((i : ℝ) - j) * (δ / 4) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
    nlinarith
  apply Metric.ball_disjoint_ball
  linarith
theorem capPacking_measure_le {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (∑ j ∈ Finset.range ⌊1 / δ⌋₊,
      volume (ball (capPackingCenter δ v j) (δ / 512))) ≤
      volume (Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ capPacking_balls_disjoint hδ hv hij)
    (fun _ _ ↦ measurableSet_ball)]
  apply measure_mono
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
  exact capPacking_ball_subset hδ hδone hv (Finset.mem_range.mp hj) hx
theorem packetCap_measure_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ≥0∞) * (⌊1 / δ⌋₊ : ℝ≥0∞) * ENNReal.ofReal ((δ / 512) ^ n) *
      volume (ball (0 : Space n) 1) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  rw [sphereMeasure_packetCap]
  have h := capPacking_measure_le hδ hδone hv
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < δ / 512 by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm
theorem packetCap_real_lower_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have h := ENNReal.toReal_mono (measure_ne_top (OAI.Analysis.Fourier.Restriction.sphereMeasure n) _)
    (packetCap_measure_lower_floor hδ hδone hv)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ (δ / 512) ^ n by positivity), Measure.real] using h
theorem packetCap_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) := by
  have hfloor := capPacking_count_lower hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ : ℝ) * ((δ / 512) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (1 / (2 * δ)) * ((δ / 512) ^ n) *
      volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by
    rw [div_pow, hp]
    field_simp
  rw [heq] at hmono
  exact hmono.trans (packetCap_real_lower_floor hδ hδone hv)
theorem packetCap_lower_coefficient_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
      measure_ball_lt_top.ne
  positivity
theorem packetCap_cone_subset_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    Ioo (0 : ℝ) 1 • OAI.MeasureTheory.Kakeya.packetCap δ v ⊆
      ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1), ball (((j : ℝ) * δ) • v) (2 * δ) := by
  rintro x ⟨r, hr, ω, hω, rfl⟩
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right hr.2.le hδ.le)
  have hjlo : (j : ℝ) * δ ≤ r := by
    exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr.1.le hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have ht := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  apply mem_iUnion₂.mpr
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hid : r • ω - ((j : ℝ) * δ) • v =
      r • (ω - v) + (r - (j : ℝ) * δ) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hid]
  have hnorm : ‖r • (ω - v)‖ ≤ δ / 32 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    calc r * ‖ω - v‖ ≤ 1 * (δ / 32) := mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
         _ = δ / 32 := one_mul _
  have hnorm' : ‖(r - (j : ℝ) * δ) • v‖ < δ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hjlo)]
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)
theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith
theorem packetCap_measure_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
        volume (ball (0 : Space n) 1) := by
  rw [sphereMeasure_packetCap]
  have h := (measure_mono (packetCap_cone_subset_cover hδ hv)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ≥0∞) by positivity)
  simpa [Space, nsmul_eq_mul, mul_assoc] using hm
theorem packetCap_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
        volume.real (ball (0 : Space n) 1) := by
  have h := packetCap_measure_upper_floor hδ hv
  have hfin : (n : ℝ≥0∞) * ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) ≠ ⊤ := by
    finiteness
  have ht := ENNReal.toReal_mono hfin h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using ht
theorem packetCap_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) :
    (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (n : ℝ) * (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) ≤
      (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by
    gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (n : ℝ) * (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      ((n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (packetCap_real_upper_floor hδ hv).trans (hmono.trans_eq heq)
theorem packetCap_real_comparable {n : ℕ} (hn : 1 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ∧
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.MeasureTheory.Kakeya.packetCap δ v) ≤ C * δ ^ (n - 1) := by
  refine ⟨(n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n),
    (n : ℝ) * 2 ^ (n + 1) * volume.real (ball (0 : Space n) 1),
    packetCap_lower_coefficient_pos hn, ?_, ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v hδ hδone hv
    exact ⟨packetCap_real_lower hn hδ hδone hv, packetCap_real_upper hn hδ hδone hv⟩
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Volume ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem preimage_add_tube_center {n : ℕ} (δ : ℝ) (v x : Space n) :
    (fun y ↦ x + y) ⁻¹' OAI.MeasureTheory.Kakeya.tube δ v x = OAI.MeasureTheory.Kakeya.tube δ v 0 := by
  ext y
  simp only [mem_preimage, mem_tube_iff, zero_add, dist_add_left]
theorem volume_tube_center_eq {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) = volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
  have h := measure_preimage_add (volume : Measure (Space n)) x (OAI.MeasureTheory.Kakeya.tube δ v x)
  rw [preimage_add_tube_center] at h
  exact h.symm
theorem volume_real_tube_center_eq {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) = volume.real (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
  exact congrArg ENNReal.toReal (volume_tube_center_eq δ v x)
theorem packetCap_cone_volume_le_tube {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Space n) :
    volume (Ioo (0 : ℝ) 1 • packetCap δ v) ≤ volume (OAI.MeasureTheory.Kakeya.tube δ v x) := by
  have hsub : Ioo (0 : ℝ) 1 • packetCap δ v ⊆
      (fun y ↦ (x - (1 / 2 : ℝ) • v) + y) ⁻¹' OAI.MeasureTheory.Kakeya.tube δ v x := by
    rintro y ⟨r, hr, ω, hω, rfl⟩
    apply mem_tube_iff.mpr
    refine ⟨r - 1 / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [dist_eq_norm]
    have hid : x - (1 / 2 : ℝ) • v + r • ω - (x + (r - 1 / 2) • v) =
        r • (ω - v) := by
      rw [smul_sub, sub_smul]
      abel
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have hle : r * ‖ω - v‖ ≤ δ / 32 := by
      calc r * ‖ω - v‖ ≤ 1 * (δ / 32) :=
             mul_le_mul hr.2.le hω.2 (norm_nonneg _) (by norm_num)
           _ = δ / 32 := one_mul _
    linarith
  have h := measure_mono (μ := (volume : Measure (Space n))) hsub
  rwa [measure_preimage_add] at h
theorem volume_tube_real_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : Space n) :
    (volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) ≤
      volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm := ENNReal.toReal_mono (volume_tube_lt_top δ v x).ne
    (packetCap_cone_volume_le_tube hδ v x)
  change volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) ≤ volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) at hm
  have heq : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) =
      (n : ℝ) * volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) := by
    simp only [Measure.real, OAI.Analysis.Fourier.Restriction.sphereMeasure_packetCap, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hl := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn hδ hδone hv
  rw [heq] at hl
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    (n : ℝ) * (volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n) * δ ^ (n - 1)) =
        ((n : ℝ) * volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n)) * δ ^ (n - 1) := by ring
    _ ≤ (n : ℝ) * volume.real (Ioo (0 : ℝ) 1 • packetCap δ v) := hl
    _ ≤ (n : ℝ) * volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) := mul_le_mul_of_nonneg_left hm hn'.le
theorem exists_volume_tube_real_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (δ : ℝ) (v x : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      c * δ ^ (n - 1) ≤ volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) := by
  refine ⟨volume.real (ball (0 : Space n) 1) / (2 * 512 ^ n), ?_, ?_⟩
  · have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one))
        measure_ball_lt_top.ne
    positivity
  · intro δ v x hδ hδone hv
    exact volume_tube_real_lower hn hδ hδone hv x
theorem tube_subset_ball_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    OAI.MeasureTheory.Kakeya.tube δ v x ⊆ ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      ball (x + ((j : ℝ) * δ - 1 / 2) • v) (2 * δ) := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  let r : ℝ := t + 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [ht.1]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [ht.2]
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr1 hδ.le))
  have hjlo : (j : ℝ) * δ ≤ r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr0 hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  have hdist : dist (x + t • v) (x + ((j : ℝ) * δ - 1 / 2) • v) < δ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hlo : 0 ≤ t - ((j : ℝ) * δ - 1 / 2) := by dsimp [r] at hjlo; linarith
    rw [abs_of_nonneg hlo]
    dsimp [r] at hjhi
    linarith
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
    (dist_triangle y (x + t • v) _).trans_lt (by linarith)⟩
theorem volume_tube_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) := by
  have h := (measure_mono (tube_subset_ball_cover hδ hv x)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  simpa [Space, nsmul_eq_mul, mul_assoc] using h
theorem volume_tube_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) := by
  have hfin : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
      volume (ball (0 : Space n) 1) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono hfin (volume_tube_upper_floor hδ hv x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using h
theorem volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := OAI.Analysis.Fourier.Restriction.capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) ≤
      (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (volume_tube_real_upper_floor hδ hv x).trans (hmono.trans_eq heq)
theorem exists_volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (v x : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ C * δ ^ (n - 1) := by
  refine ⟨2 ^ (n + 1) * volume.real (ball (0 : Space n) 1), ?_, ?_⟩
  · have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one)) measure_ball_lt_top.ne
    positivity
  · intro δ v x hδ hδone hv
    exact volume_tube_real_upper hn hδ hδone hv x
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Measurability ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem lowerSemicontinuous_lintegral_family
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm
theorem isOpen_tube_parameter_set {n : ℕ} (δ : ℝ) (y : Space n) :
    IsOpen {z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} := by
  have heq : {z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : Space n × Space n | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, OAI.MeasureTheory.Kakeya.tube, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const
public def tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (v x : Space n) : ℝ≥0∞ :=
  ∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ v x, ‖f y‖ₑ
theorem lowerSemicontinuous_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2) := by
  let F : (Space n × Space n) → Space n → ℝ≥0∞ :=
    fun z y ↦ (OAI.MeasureTheory.Kakeya.tube δ z.1 z.2).indicator (fun y ↦ ‖f y‖ₑ) y
  have hm (z : Space n × Space n) : AEMeasurable (F z) (volume : Measure (Space n)) :=
    hf.enorm.indicator (measurableSet_tube _ _ _)
  have hl (y : Space n) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2}.indicator (fun _ ↦ ‖f y‖ₑ))
    exact (isOpen_tube_parameter_set δ y).lowerSemicontinuous_indicator bot_le
  have h := lowerSemicontinuous_lintegral_family F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (measurableSet_tube _ _ _) _).symm
theorem lowerSemicontinuous_iSup_slices {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P × X → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun p ↦ ⨆ x : X, F (p, x)) := by
  have hs (x : X) : LowerSemicontinuous (fun p : P ↦ F (p, x)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  exact lowerSemicontinuous_iSup hs
theorem lowerSemicontinuous_sup_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun v ↦ ⨆ x : Space n, tubeMass δ f v x) := by
  exact lowerSemicontinuous_iSup_slices (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2)
    (lowerSemicontinuous_tubeMass δ f hf)
theorem lowerSemicontinuous_volume_tube {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : Space n ↦ volume (OAI.MeasureTheory.Kakeya.tube δ v 0)) := by
  have h := (lowerSemicontinuous_tubeMass δ (fun _ : Space n ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : Space n ↦ (v, (0 : Space n))) by fun_prop)
  simpa [Function.comp_def, tubeMass] using h
theorem measurable_kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    Measurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) := by
  have heq : OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f = fun v ↦
      (⨆ x : Space n, tubeMass δ f v x) / volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
    funext v
    change (⨆ x : Space n, tubeMass δ f v x / volume (OAI.MeasureTheory.Kakeya.tube δ v x)) = _
    simp_rw [volume_tube_center_eq]
    exact (ENNReal.iSup_div _ _).symm
  rw [heq]
  exact (lowerSemicontinuous_sup_tubeMass δ f hf).measurable.div
    (lowerSemicontinuous_volume_tube δ).measurable
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.LineOccupancy ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem line_ball_times_subset_interval {n : ℕ} {δ : ℝ} {ω x y : Space n}
    (hω : ‖ω‖ = 1) :
    {t : ℝ | y ∈ Metric.ball (x + t • ω) δ} ⊆
      Set.Ioo (inner ℝ (y - x) ω - δ) (inner ℝ (y - x) ω + δ) := by
  intro t ht
  change y ∈ Metric.ball (x + t • ω) δ at ht
  have he : inner ℝ (y - (x + t • ω)) ω = inner ℝ (y - x) ω - t := by
    rw [show y - (x + t • ω) = (y - x) - t • ω by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    ring
  have h := abs_real_inner_le_norm (y - (x + t • ω)) ω
  rw [he, hω, mul_one] at h
  have ha : |inner ℝ (y - x) ω - t| < δ := h.trans_lt (by
    simpa only [Metric.mem_ball, dist_eq_norm] using ht)
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha
  exact ⟨by linarith, by linarith⟩
theorem line_ball_occupancy {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    volume E * volume (Metric.ball (0 : Space n) δ) ≤
      ENNReal.ofReal (2 * δ) * volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
  let S : Set (ℝ × Space n) :=
    {z | z.1 ∈ E ∧ z.2 ∈ Metric.ball (x + z.1 • ω) δ}
  have hS : MeasurableSet S := by
    apply (hE.preimage measurable_fst).inter
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let F : ℝ → Space n → ℝ≥0∞ := fun t y ↦ S.indicator (fun _ ↦ 1) (t, y)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hfirst (t : ℝ) : (∫⁻ y, F t y) =
      E.indicator (fun _ ↦ volume (Metric.ball (0 : Space n) δ)) t := by
    by_cases ht : t ∈ E
    · have heq : F t = (Metric.ball (x + t • ω) δ).indicator (fun _ ↦ 1) := by
        funext y
        simp [F, S, Set.indicator, ht]
      rw [heq, lintegral_indicator measurableSet_ball]
      simp [ht, Measure.addHaar_ball_center]
    · have heq : F t = 0 := by funext y; simp [F, S, Set.indicator, ht]
      simp [heq, ht]
  have hsecond (y : Space n) : (∫⁻ t, F t y) ≤
      (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
    by_cases hy : y ∈ A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x
    · rw [Set.indicator_of_mem hy]
      calc
        (∫⁻ t, F t y) ≤ ∫⁻ t, (Set.Ioo (inner ℝ (y - x) ω - δ)
            (inner ℝ (y - x) ω + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : (t, y) ∈ S
          · have hi := line_ball_times_subset_interval hω ht.2
            simp [F, ht, hi]
          · simp [F, ht]
        _ = ENNReal.ofReal (2 * δ) := by
          rw [lintegral_indicator measurableSet_Ioo]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          congr 1
          ring
    · have heq : (fun t ↦ F t y) = 0 := by
        funext t
        have ht : (t, y) ∉ S := by
          intro ht
          exact hy ⟨hthick t ht.1 ht.2, mem_tube_iff.mpr ⟨t, hEI ht.1, ht.2⟩⟩
        simp [F, ht]
      rw [heq, Set.indicator_of_notMem hy]
      change (∫⁻ t : ℝ, (0 : ℝ≥0∞)) ≤ 0
      simp
  calc
    volume E * volume (Metric.ball (0 : Space n) δ) = ∫⁻ t, ∫⁻ y, F t y := by
      simp_rw [hfirst]
      rw [lintegral_indicator hE]
      simp [mul_comm]
    _ = ∫⁻ y, ∫⁻ t, F t y := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ y, (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
      lintegral_mono hsecond
    _ = _ := by rw [lintegral_indicator (hA.inter (measurableSet_tube _ _ _))]; simp
public def lineOccupancyConstant (n : ℕ) : ℝ := 1 / 2 ^ (n + 2)
theorem lineOccupancyConstant_pos (n : ℕ) : 0 < lineOccupancyConstant n := by
  unfold lineOccupancyConstant
  positivity
theorem scaled_occupancy_average_le {e b t a d c : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hocc : e * b ≤ d * a) (hscale : d * c * t ≤ b) : c * e ≤ a / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  calc
    d * (c * e * t) = e * (d * c * t) := by ring
    _ ≤ e * b := mul_le_mul' le_rfl hscale
    _ ≤ d * a := hocc
theorem lineOccupancyConstant_volume_bound {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {ω : Space n} (hω : ‖ω‖ = 1)
    (x : Space n) :
    ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤
      volume (Metric.ball (0 : Space n) δ) := by
  have hvol : volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤ ENNReal.ofReal
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal (volume.real (OAI.MeasureTheory.Kakeya.tube δ ω x)) :=
        (ENNReal.ofReal_toReal (volume_tube_lt_top _ _ _).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (volume_tube_real_upper hn hδ hδone hω x)
  have hpow : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 * δ) * lineOccupancyConstant n *
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) =
      δ ^ n * volume.real (Metric.ball (0 : Space n) 1) := by
    unfold lineOccupancyConstant
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * ENNReal.ofReal
        ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by gcongr
    _ = ENNReal.ofReal (δ ^ n * volume.real (Metric.ball (0 : Space n) 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lineOccupancyConstant_pos n).le), heq]
    _ = volume (Metric.ball (0 : Space n) δ) := by
      rw [Measure.addHaar_ball_of_pos volume _ hδ]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_toReal measure_ball_lt_top.ne
theorem kakeya_indicator_ge_line_measure {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    ENNReal.ofReal (lineOccupancyConstant n) * volume E ≤
      OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have h := scaled_occupancy_average_le
    (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
    (by positivity : ENNReal.ofReal (2 * δ) ≠ 0) ENNReal.ofReal_ne_top
    (line_ball_occupancy hδ hω hE hEI hA hthick)
    (lineOccupancyConstant_volume_bound hn hδ hδone hω x)
  have hmass : (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
    have heq : (fun y ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, lintegral_indicator hA]
    simp [Measure.restrict_apply hA]
  calc
    _ ≤ volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := h
    _ = (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := by rw [hmass]
    _ ≤ _ := le_iSup (fun x : Space n ↦
      (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x)) x
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.DyadicCover ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def dyadicRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by unfold dyadicRadius; positivity
theorem dyadicRadius_le_one (k : ℕ) : dyadicRadius k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
public def dyadicIndices (r : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {j | dyadicRadius (k + 1) < r j ∧ r j ≤ dyadicRadius k}
public def dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) : Set (Space n) :=
  ⋃ j ∈ dyadicIndices r k, Metric.ball (x j) (r j)
public def dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) : Set (Space n) :=
  ⋃ j ∈ dyadicIndices r k, Metric.ball (x j) (3 * dyadicRadius k)
theorem isOpen_dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (dyadicCoverSet x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem isOpen_dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (dyadicExpandedSet x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
theorem ball_subset_dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (k : ℕ) {y : Space n} (hy : y ∈ dyadicCoverSet x r k) :
    Metric.ball y (dyadicRadius k) ⊆ dyadicExpandedSet x r k := by
  obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.mp hy
  intro z hz
  apply Set.mem_iUnion₂.mpr
  refine ⟨j, hj, ?_⟩
  have hzy : dist z y < dyadicRadius k := hz
  have hyj : dist y (x j) < r j := hy
  have htriangle := dist_triangle z y (x j)
  have hrad := hj.2
  have hpos := dyadicRadius_pos k
  change dist z (x j) < 3 * dyadicRadius k
  linarith
theorem ball_union_subset_dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) : (⋃ j, Metric.ball (x j) (r j)) ⊆ ⋃ k, dyadicCoverSet x r k := by
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  have hjpos : 0 < r j := lt_of_le_of_lt dist_nonneg (show dist y (x j) < r j from hj)
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one hjpos (hr j)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, ⟨hklo, hkhi⟩, hj⟩⟩
public def dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (ω a : Space n) (k : ℕ) : Set ℝ :=
  Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t : ℝ ↦ a + t • ω) ⁻¹' dyadicCoverSet x r k
theorem measurableSet_dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (ω a : Space n) (k : ℕ) : MeasurableSet (dyadicLineTimes x r ω a k) := by
  exact measurableSet_Icc.inter ((isOpen_dyadicCoverSet x r k).preimage
    (continuous_const.add (continuous_id.smul continuous_const))).measurableSet
theorem unit_line_injective {n : ℕ} {ω a : Space n} (hω : ‖ω‖ = 1) :
    Function.Injective (fun t : ℝ ↦ a + t • ω) := by
  intro t u h
  have heq : t • ω = u • ω := add_left_cancel h
  have hz : ‖(t - u) • ω‖ = 0 := by rw [sub_smul, heq, sub_self, norm_zero]
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_eq_zero] at hz
  exact sub_eq_zero.mp hz
theorem one_le_sum_dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable) {ω a : Space n}
    (hω : ‖ω‖ = 1) (hcover : OAI.MeasureTheory.Kakeya.unitSegment ω a ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    (1 : ℝ≥0∞) ≤ ∑' k, volume (dyadicLineTimes x r ω a k) := by
  let P : Set ℝ := (fun t : ℝ ↦ a + t • ω) ⁻¹' Z
  have hP : volume P = 0 := (hZ.preimage (unit_line_injective hω)).measure_zero volume
  have hinc : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ P ∪ ⋃ k, dyadicLineTimes x r ω a k := by
    intro t ht
    have hseg : a + t • ω ∈ OAI.MeasureTheory.Kakeya.unitSegment ω a := ⟨t, ht, rfl⟩
    rcases hcover hseg with hz | hb
    · exact Or.inl hz
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ball_union_subset_dyadicCoverSet x r hr hb)
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, ht, hk⟩)
  calc
    (1 : ℝ≥0∞) = volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by rw [Real.volume_Icc]; norm_num
    _ ≤ volume (P ∪ ⋃ k, dyadicLineTimes x r ω a k) := measure_mono hinc
    _ ≤ volume P + volume (⋃ k, dyadicLineTimes x r ω a k) := measure_union_le _ _
    _ ≤ volume P + ∑' k, volume (dyadicLineTimes x r ω a k) := add_le_add le_rfl (measure_iUnion_le _)
    _ = ∑' k, volume (dyadicLineTimes x r ω a k) := by rw [hP, zero_add]
theorem dyadic_occupancy_sum_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable) {F : Set (Space n)}
    (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F) (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j))
    {ω : Space n} (hω : ‖ω‖ = 1) :
    ENNReal.ofReal (lineOccupancyConstant n) ≤ ∑' k,
      OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k) ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
  obtain ⟨a, ha⟩ := hF ω hω
  have hsum := one_le_sum_dyadicLineTimes x r hr hZ hω (ha.trans hcover)
  calc
    ENNReal.ofReal (lineOccupancyConstant n) = ENNReal.ofReal (lineOccupancyConstant n) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (lineOccupancyConstant n) * ∑' k, volume (dyadicLineTimes x r ω a k) := mul_le_mul' le_rfl hsum
    _ = ∑' k, ENNReal.ofReal (lineOccupancyConstant n) * volume (dyadicLineTimes x r ω a k) := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' k, OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k) ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply kakeya_indicator_ge_line_measure hn (dyadicRadius_pos k) (dyadicRadius_le_one k) hω
        (measurableSet_dyadicLineTimes x r ω a k) (fun _ h ↦ h.1)
        (isOpen_dyadicExpandedSet x r k).measurableSet
      intro t ht
      exact ball_subset_dyadicExpandedSet x r k ht.2
theorem dyadic_occupancy_integral_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Space n)
    (r : ℕ → ℝ) (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable)
    {F : Set (Space n)} (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F)
    (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
      ∑' k, ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hm (k : ℕ) : Measurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
      ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ)))) :=
    measurable_kakeyaMaximal _ _ ((measurable_const.indicator
      (isOpen_dyadicExpandedSet x r k).measurableSet).aestronglyMeasurable)
  calc
    _ = ∫⁻ _ : Space n, ENNReal.ofReal (lineOccupancyConstant n) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      (lintegral_const _).symm
    _ ≤ ∫⁻ ω, ∑' k, OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono_ae
      filter_upwards [ae_sphereMeasure_norm n] with ω hω
      exact dyadic_occupancy_sum_lower hn x r hr hZ hF hcover hω
    _ = _ := lintegral_tsum (fun k ↦ (hm k).aemeasurable)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.CoverVolume ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def ballCoverCost (s : ℝ) (r : ℕ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (r j) ^ s
theorem dyadic_ball_volume_scale {n : ℕ} {s δ r : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hr : δ / 2 < r) :
    (3 * δ) ^ n ≤ (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
  have hrpos : 0 < r := lt_trans (by positivity) hr
  have hsplit : δ ^ n = δ ^ ((n : ℝ) - s) * δ ^ s := by
    rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_natCast]
  have hpow : δ ^ s ≤ (2 * r) ^ s :=
    Real.rpow_le_rpow hδ.le (by linarith) hs.le
  calc
    (3 * δ) ^ n = 3 ^ n * (δ ^ ((n : ℝ) - s) * δ ^ s) := by rw [mul_pow, hsplit]
    _ ≤ 3 ^ n * (δ ^ ((n : ℝ) - s) * (2 * r) ^ s) := by gcongr
    _ = (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
      rw [Real.mul_rpow (by norm_num) hrpos.le]
      ring
theorem volume_dyadicExpandedSet_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    volume (dyadicExpandedSet x r k) ≤
      (ENNReal.ofReal (3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : Space n) 1)) * ballCoverCost s r := by
  have hd := dyadicRadius_pos k
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : Space n) 1)
  have hterm (j : ℕ) : volume (⋃ _ : j ∈ dyadicIndices r k,
      Metric.ball (x j) (3 * dyadicRadius k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
    by_cases hj : j ∈ dyadicIndices r k
    · have hjlo : dyadicRadius k / 2 < r j := by
        simpa only [dyadicRadius, pow_succ, mul_one_div] using hj.1
      have hjpos : 0 < r j := lt_trans (by exact div_pos (dyadicRadius_pos k) (by norm_num)) hjlo
      have hb : volume (Metric.ball (x j) (3 * dyadicRadius k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
        rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 3 * dyadicRadius k)]
        simp only [Space, finrank_euclideanSpace_fin]
        rw [ENNReal.ofReal_rpow_of_nonneg hjpos.le hs.le]
        calc
          _ ≤ ENNReal.ofReal ((3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) * r j ^ s) *
              volume (Metric.ball (0 : Space n) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (dyadic_ball_volume_scale hs (dyadicRadius_pos k) hjlo)) le_rfl
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            dsimp only [B]
            ring
      simpa [hj] using hb
    · simp [hj]
  calc
    volume (dyadicExpandedSet x r k) ≤ ∑' j, volume (⋃ _ : j ∈ dyadicIndices r k,
        Metric.ball (x j) (3 * dyadicRadius k)) := measure_iUnion_le _
    _ ≤ ∑' j, B * ENNReal.ofReal (r j) ^ s := ENNReal.tsum_le_tsum hterm
    _ = B * ballCoverCost s r := ENNReal.tsum_mul_left
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.MaximalL1 ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem maximal_indicator_L1_bound (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ} (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (Space n),
      MeasurableSet A → volume A ≠ ∞ →
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hK n hn η hη
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone A hA hAfin
  have hf : MemLp (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (Space n)) :=
    memLp_indicator_const _ hA _ (Or.inr hAfin)
  obtain ⟨hKm, hKn⟩ := hbound δ hδ hδone _ hf
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) hKm.aestronglyMeasurable
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hninf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hfNorm : eLpNorm (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (Space n)) =
      volume A ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 hninf]
    simp only [ENNReal.toReal_natCast]
    have hl : ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ ^ (n : ℝ) ∂volume = volume A := by
      have he : (fun x ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) x‖ₑ ^ (n : ℝ)) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext x
        by_cases hx : x ∈ A <;> simp [hx, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < (n : ℝ))]
      rw [he, lintegral_indicator hA, setLIntegral_one]
    rw [hl]
  rw [hfNorm] at hKn
  have hnorm : eLpNorm (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ)))) 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [enorm_eq_self]
  rw [hnorm] at hcmp
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast, div_one] at hcmp
  exact hcmp.trans (mul_le_mul' hKn le_rfl)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.CoverEstimate ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem dyadic_rpow_sum_lt_top {η : ℝ} (hη : 0 < η) :
    (∑' k, ENNReal.ofReal (dyadicRadius k ^ η)) < ∞ := by
  have heq (k : ℕ) : ENNReal.ofReal (dyadicRadius k ^ η) =
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ η)) ^ k := by
    rw [dyadicRadius, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num), ENNReal.ofReal_pow (by positivity)]
  simp_rw [heq]
  apply tsum_geometric_lt_top.mpr
  apply ENNReal.ofReal_lt_one.mpr
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hη
theorem cover_loss_scale_identity {n : ℕ} (hn : 0 < n) {s δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (δ ^ (-( (n : ℝ) - s) / (2 * n))) *
        (ENNReal.ofReal (δ ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ)) =
      ENNReal.ofReal (δ ^ (((n : ℝ) - s) / (2 * n))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
  congr 2
  field_simp
  ring
theorem maximal_implies_cover_sum_bound (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ (x : ℕ → Space n) (r : ℕ → ℝ), ballCoverCost s r < ∞ →
      (∑' k, ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D * ballCoverCost s r ^ (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 ≤ 1 / (n : ℝ) := by positivity
  have hH : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_nonneg.mpr ((div_le_one hnpos).mpr this)
  let η : ℝ := ((n : ℝ) - s) / (2 * n)
  have hη : 0 < η := div_pos (sub_pos.mpr hsn) (by positivity)
  obtain ⟨C, hC, hbound⟩ := maximal_indicator_L1_bound hK hn hη
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s) * volume (Metric.ball (0 : Space n) 1)
  let H : ℝ≥0∞ := OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ))
  let D₀ : ℝ≥0∞ := ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H
  let G : ℝ≥0∞ := ∑' k, ENNReal.ofReal (dyadicRadius k ^ η)
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hHfin : H < ∞ := ENNReal.rpow_lt_top_of_nonneg hH (measure_ne_top _ _)
  have hD₀ : D₀ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq hB.ne)) hHfin
  have hG : G < ∞ := dyadic_rpow_sum_lt_top hη
  refine ⟨D₀ * G, ENNReal.mul_lt_top hD₀ hG, ?_⟩
  intro x r hcost
  have hvol (k : ℕ) : volume (dyadicExpandedSet x r k) ≤
      (B * ballCoverCost s r) * ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s)) := by
    have h := volume_dyadicExpandedSet_le hs x r k
    rw [ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1 ; dsimp only [B] ; ring
  have hterm (k : ℕ) :
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D₀ * ENNReal.ofReal (dyadicRadius k ^ η) * ballCoverCost s r ^ (1 / (n : ℝ)) := by
    have hδ := dyadicRadius_pos k
    have hAfin : volume (dyadicExpandedSet x r k) ≠ ∞ :=
      (lt_of_le_of_lt (hvol k) (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hcost) ENNReal.ofReal_lt_top)).ne
    have hbase := hbound (dyadicRadius k) hδ (dyadicRadius_le_one k)
      (dyadicExpandedSet x r k) (isOpen_dyadicExpandedSet x r k).measurableSet hAfin
    have hpow := ENNReal.rpow_le_rpow (hvol k) hq
    calc
      _ ≤ ENNReal.ofReal (C * dyadicRadius k ^ (-η)) *
          (((B * ballCoverCost s r) * ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s))) ^
            (1 / (n : ℝ))) * H :=
        hbase.trans (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl)
      _ = (ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H) *
          (ENNReal.ofReal (dyadicRadius k ^ (-η)) *
            (ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ))) *
          ballCoverCost s r ^ (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ENNReal.mul_rpow_of_nonneg _ _ hq]
        ring
      _ = _ := by
        have hid := cover_loss_scale_identity (show 0 < n by omega) (s := s) hδ
        have heta : -η = -((n : ℝ) - s) / (2 * n) := by dsimp [η]; ring
        rw [heta, hid]
  calc
    _ ≤ ∑' k, D₀ * ENNReal.ofReal (dyadicRadius k ^ η) * ballCoverCost s r ^ (1 / (n : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (D₀ * G) * ballCoverCost s r ^ (1 / (n : ℝ)) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.HausdorffCovers ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem nonempty_ediam_rpow {E : Type*} [EMetricSpace E] {s : ℝ} (hs : 0 < s) (T : Set E) :
    (⨆ _ : T.Nonempty, ediam T ^ s) = ediam T ^ s := by
  by_cases hT : T.Nonempty
  · simp [hT]
  · simp [Set.not_nonempty_iff_eq_empty.mp hT, hs]
theorem hausdorff_null_small_set_cover {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s) {F : Set E}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℕ → Set E, F ⊆ ⋃ j, T j ∧ (∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)) ∧
      (∑' j, ediam (T j) ^ s) < ε := by
  have hbound : (⨅ (T : ℕ → Set E) (_ : F ⊆ ⋃ j, T j)
      (_ : ∀ j, ediam (T j) ≤ (1 / 2 : ℝ≥0∞)), ∑' j, ⨆ _ : (T j).Nonempty, ediam (T j) ^ s) ≤
      Measure.hausdorffMeasure s F := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1 / 2 : ℝ≥0∞)
      (le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_rfl)
  have hlt := hbound.trans_lt (hF ▸ hε)
  obtain ⟨T, hcover, hdiam, hcost⟩ := (by simpa only [iInf_lt_iff] using hlt)
  refine ⟨T, hcover, hdiam, ?_⟩
  simpa only [nonempty_ediam_rpow hs] using hcost
theorem hausdorff_null_ball_cover {n : ℕ} {s : ℝ} (hs : 0 < s) {F : Set (Space n)}
    (hF : Measure.hausdorffMeasure s F = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (x : ℕ → Space n) (r : ℕ → ℝ) (Z : Set (Space n)),
      Z.Countable ∧ F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (r j) ^ s) ≤ (2 : ℝ≥0∞) ^ s * ε := by
  classical
  obtain ⟨T, hcover, hdiam, hcost⟩ := hausdorff_null_small_set_cover hs hF hε
  have hfin (j : ℕ) : ediam (T j) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) (hdiam j)
  let x : ℕ → Space n := fun j ↦ if h : (T j).Nonempty then h.choose else 0
  let r : ℕ → ℝ := fun j ↦ 2 * (ediam (T j)).toReal
  let Z : Set (Space n) := ⋃ j, if ediam (T j) = 0 then T j else ∅
  have hZ : Z.Countable := by
    apply Set.countable_iUnion
    intro j
    by_cases hj : ediam (T j) = 0
    · simpa only [if_pos hj] using (ediam_eq_zero_iff.mp hj).countable
    · simp [hj]
  refine ⟨x, r, Z, hZ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hzero : ediam (T j) = 0
    · left
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hzero] using hj⟩
    · right
      have hT : (T j).Nonempty := ⟨y, hj⟩
      have hx : x j ∈ T j := by simpa only [x, dif_pos hT] using hT.choose_spec
      have hdpos : 0 < (ediam (T j)).toReal := ENNReal.toReal_pos hzero (hfin j)
      have hd := ENNReal.toReal_mono (hfin j) (edist_le_ediam_of_mem hj hx)
      have hdist : dist y (x j) ≤ (ediam (T j)).toReal := by
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hd
      exact Set.mem_iUnion.mpr ⟨j, by change dist y (x j) < 2 * (ediam (T j)).toReal; linarith⟩
  · intro j
    have h := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) (hdiam j)
    norm_num at h
    exact ⟨by positivity, by dsimp [r]; linarith⟩
  · have heq (j : ℕ) : ENNReal.ofReal (r j) ^ s = (2 : ℝ≥0∞) ^ s * ediam (T j) ^ s := by
      dsimp only [r]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (hfin j), ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hcost.le
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.DirectionNets ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem compact_finite_separated_net {E : Type*} [MetricSpace E]
    {A : Set E} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → E), (∀ i, v i ∈ A) ∧
      (∀ i j, i ≠ j → δ < dist (v i) (v j)) ∧
      ∀ y ∈ A, ∃ i, dist y (v i) ≤ δ := by
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hε : ε ≠ 0 := fun h ↦ hδ.ne' (congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h)
  obtain ⟨N, _, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := ε / 2) (by positivity) hA
  have hpack : Metric.packingNumber ε A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hNfin)
    have h := (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
      hNcover.externalCoveringNumber_le_encard
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] using h
  let C := Metric.maximalSeparatedSet ε A
  have hCfin : C.Finite := Set.encard_ne_top_iff.mp (by
    change (Metric.maximalSeparatedSet ε A).encard ≠ ⊤
    rw [Metric.encard_maximalSeparatedSet hpack]
    exact hpack)
  let : Fintype C := hCfin.fintype
  let e := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C, fun i ↦ (e i).val, ?_, ?_, ?_⟩
  · intro i
    exact Metric.maximalSeparatedSet_subset (e i).property
  · intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h ↦ hij (e.injective (Subtype.ext h))
    have h := Metric.isSeparated_maximalSeparatedSet (e i).property (e j).property hne
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).mp h
  · intro y hy
    obtain ⟨z, hz, hdist⟩ := Metric.isCover_maximalSeparatedSet hpack hy
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    change edist y z ≤ (ε : ℝ≥0∞) at hdist
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at hdist
    simpa using (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hdist
theorem unit_sphere_finite_separated_net {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → Space n), (∀ i, ‖v i‖ = 1) ∧
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) ∧
      ∀ y : Space n, ‖y‖ = 1 → ∃ i, dist y (v i) ≤ δ := by
  obtain ⟨m, v, hv, hsep, hcover⟩ :=
    compact_finite_separated_net (isCompact_sphere (0 : Space n) 1) hδ
  refine ⟨m, v, ?_, fun i j hij ↦ (hsep i j hij).le, ?_⟩
  · intro i
    simpa using hv i
  · intro y hy
    exact hcover y (by simpa using hy)
theorem tube_four_mul_subset_smul {n : ℕ} {δ : ℝ} (v : Space n) :
    OAI.MeasureTheory.Kakeya.tube (4 * δ) v 0 ⊆ (4 : ℝ) • OAI.MeasureTheory.Kakeya.tube δ v 0 := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  refine Set.mem_smul_set.mpr ⟨(1 / 4 : ℝ) • y, ?_, by simp [smul_smul]⟩
  apply mem_tube_iff.mpr
  refine ⟨t / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have heq : (1 / 4 : ℝ) • y - ((0 : Space n) + (t / 4) • v) =
      (1 / 4 : ℝ) • (y - ((0 : Space n) + t • v)) := by
    simp [smul_sub, smul_smul, div_eq_mul_inv, mul_comm]
  rw [dist_eq_norm, heq, norm_smul]
  rw [dist_eq_norm] at hyt
  norm_num at *
  linarith
theorem volume_tube_four_mul_le {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube (4 * δ) v x) ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.MeasureTheory.Kakeya.tube δ v x) := by
  rw [volume_tube_center_eq, volume_tube_center_eq δ]
  calc
    _ ≤ volume ((4 : ℝ) • OAI.MeasureTheory.Kakeya.tube δ v 0) := measure_mono (tube_four_mul_subset_smul v)
    _ = _ := by simp [Measure.addHaar_smul, Space]
theorem volume_tube_near_direction {n : ℕ} {δ : ℝ} {ω v : Space n}
    (hωv : dist ω v ≤ δ) (x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube (2 * δ) v x) ≤
      ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := by
  have hi : OAI.MeasureTheory.Kakeya.tube (δ / 2) v x ⊆ OAI.MeasureTheory.Kakeya.tube δ ω x := by
    have h := tube_direction_inclusion (δ := δ / 2) (ω := v) (v := ω) (x := x)
      (by simpa only [dist_comm] using hωv)
    simpa only [add_halves] using h
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.MeasureTheory.Kakeya.tube (δ / 2) v x) := by
      have heq : 4 * (δ / 2) = 2 * δ := by ring
      simpa only [heq] using volume_tube_four_mul_le (δ / 2) v x
    _ ≤ _ := by gcongr
theorem ennreal_div_le_mul_div {a b A B c : ℝ≥0∞}
    (hA : A ≠ 0) (hA' : A ≠ ∞) (hB : B ≠ 0) (hB' : B ≠ ∞)
    (hab : a ≤ b) (hvol : B ≤ c * A) : a / A ≤ c * (b / B) := by
  apply (ENNReal.div_le_iff hA hA').mpr
  calc
    a ≤ b := hab
    _ = (b / B) * B := (ENNReal.div_mul_cancel hB hB').symm
    _ ≤ (b / B) * (c * A) := by gcongr
    _ = _ := by ring
theorem kakeyaMaximal_near_direction {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : Space n → ℂ) {ω v : Space n} (hωv : dist ω v ≤ δ) :
    OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f v := by
  apply iSup_le
  intro x
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) *
        ((∫⁻ y in OAI.MeasureTheory.Kakeya.tube (2 * δ) v x, ‖f y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube (2 * δ) v x)) := by
      apply ennreal_div_le_mul_div
        (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
        (volume_tube_pos (by linarith) v x).ne' (volume_tube_lt_top (2 * δ) v x).ne
      · exact lintegral_mono_set (tube_direction_inclusion_double hδ.le hωv)
      · exact volume_tube_near_direction hωv x
    _ ≤ _ := mul_le_mul' le_rfl (le_iSup
      (fun x : Space n ↦ (∫⁻ y in OAI.MeasureTheory.Kakeya.tube (2 * δ) v x, ‖f y‖ₑ) /
        volume (OAI.MeasureTheory.Kakeya.tube (2 * δ) v x)) x)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Randomization ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def splitSigns (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun ε := (ε 0, fun i ↦ ε i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ε := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv p := by ext <;> simp
theorem sum_signs_succ {β : Type*} [AddCommMonoid β] (n : ℕ)
    (F : (Fin (n + 1) → Bool) → β) :
    ∑ ε, F ε = ∑ b : Bool, ∑ ε : Fin n → Bool, F (Fin.cons b ε) := by
  have h := (splitSigns n).symm.sum_comp F
  simpa only [Fintype.sum_prod_type, splitSigns, Equiv.coe_fn_symm_mk] using h.symm
public def signedSum {m : ℕ} (z : Fin m → ℂ) (ε : Fin m → Bool) : ℂ :=
  ∑ i, if ε i then z i else -z i
theorem signedSum_cons {m : ℕ} (z : Fin (m + 1) → ℂ) (b : Bool) (ε : Fin m → Bool) :
    signedSum z (Fin.cons b ε) = (if b then z 0 else -z 0) + signedSum (fun i ↦ z i.succ) ε := by
  simp [signedSum, Fin.sum_univ_succ]
theorem norm_signedSum_rpow_disjoint {m : ℕ} (z : Fin m → ℂ) (ε : Fin m → Bool)
    {p : ℝ} (hp : 0 < p) (hdis : ∀ i j, i ≠ j → z i = 0 ∨ z j = 0) :
    ‖signedSum z ε‖ ^ p = ∑ i, ‖z i‖ ^ p := by
  classical
  by_cases hz : ∀ i, z i = 0
  · simp [signedSum, hz, Real.zero_rpow hp.ne']
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    have hzero (j : Fin m) (hji : j ≠ i) : z j = 0 :=
      (hdis j i hji).resolve_right hi
    have hs : signedSum z ε = if ε i then z i else -z i := by
      unfold signedSum
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [hzero j hji]
      · simp
    have hr : (∑ j, ‖z j‖ ^ p) = ‖z i‖ ^ p := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [hzero j hji, Real.zero_rpow hp.ne']
      · simp
    rw [hs, hr]
    cases ε i <;> simp
theorem norm_signedPackets_rpow {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) (ω : Space n) :
    ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ p =
      ∑ i, ‖c i * capPacket δ (v i) (x i) ω‖ ^ p := by
  apply norm_signedSum_rpow_disjoint _ _ hp
  intro i j hij
  by_cases hωi : ω ∈ packetCap δ (v i)
  · right
    have hωj : ω ∉ packetCap δ (v j) := fun hj ↦
      Set.disjoint_left.mp (packetCaps_disjoint hδ (hsep i j hij)) hωi hj
    simp [capPacket, hωj]
  · left
    simp [capPacket, hωi]
theorem integral_norm_signedPackets_rpow {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) :
    (∫ ω, ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ p
      ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∑ i, ‖c i‖ ^ p * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) := by
  simp_rw [norm_signedPackets_rpow hδ v x c ε hsep hp]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_norm_mul_capPacket_rpow δ (v i) (x i) (c i) hp)]
  simp_rw [integral_norm_mul_capPacket_rpow δ _ _ _ hp]
theorem integrable_signedPackets {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool) :
    Integrable (fun ω ↦ signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply integrable_finsetSum
  intro i _
  cases hε : ε i
  · simpa [hε] using ((integrable_capPacket δ (v i) (x i)).const_mul (c i)).neg
  · simpa [hε] using (integrable_capPacket δ (v i) (x i)).const_mul (c i)
theorem memLp_signedPackets {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (ε : Fin m → Bool)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (v i) (v j))
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun ω ↦ signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hm := (integrable_signedPackets δ v x c ε).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hp.le]
  simp_rw [norm_signedPackets_rpow hδ v x c ε hsep hp]
  exact integrable_finsetSum Finset.univ
    (fun i _ ↦ integrable_norm_mul_capPacket_rpow δ (v i) (x i) (c i) hp)
theorem sphericalExtension_signedSum {n m : ℕ} (g : Fin m → Space n → ℂ)
    (hg : ∀ i, Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ε : Fin m → Bool) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ signedSum (fun i ↦ g i ω) ε) x =
      signedSum (fun i ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) x) ε := by
  have hint (i : Fin m) : Integrable (fun ω ↦ if ε i then g i ω else -g i ω)
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    cases hε : ε i
    · simpa [hε] using (hg i).neg
    · simpa [hε] using hg i
  unfold signedSum
  rw [OAI.Analysis.Fourier.Restriction.sphericalExtension_sum Finset.univ _ (fun i _ ↦ hint i)]
  apply Finset.sum_congr rfl
  intro i _
  cases hε : ε i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [neg_one_mul] using OAI.Analysis.Fourier.Restriction.sphericalExtension_const_mul (-1) (g i) x
  · simp
theorem sign_square_sum (m : ℕ) (z : Fin m → ℂ) :
    ∑ ε : Fin m → Bool, ‖signedSum z ε‖ ^ 2 = (2 : ℝ) ^ m * ∑ i, ‖z i‖ ^ 2 := by
  induction m with
  | zero => simp [signedSum]
  | succ m ih =>
    rw [sum_signs_succ]
    simp only [signedSum_cons]
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    have hpar (ε : Fin m → Bool) :
        ‖z 0 + signedSum (fun i ↦ z i.succ) ε‖ ^ 2 +
          ‖-z 0 + signedSum (fun i ↦ z i.succ) ε‖ ^ 2 =
        2 * (‖z 0‖ ^ 2 + ‖signedSum (fun i ↦ z i.succ) ε‖ ^ 2) := by
      have h := parallelogram_law_with_norm ℂ (signedSum (fun i ↦ z i.succ) ε) (z 0)
      simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    simp_rw [hpar, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ, pow_succ]
    ring
theorem finite_average_rpow_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq : 1 ≤ q) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((∑ i, a i) / Fintype.card ι) ^ q ≤ (∑ i, a i ^ q) / Fintype.card ι := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have h := (convexOn_rpow hq).map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := a) (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw (fun i _ ↦ ha i)
  calc
    ((∑ i, a i) / Fintype.card ι) ^ q =
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i) ^ q := by congr 1; ring
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i ^ q := by
      simpa only [smul_eq_mul, ← Finset.mul_sum] using h
    _ = (∑ i, a i ^ q) / Fintype.card ι := by ring
theorem sign_randomization_lower {m : ℕ} (z : Fin m → ℂ) {p : ℝ} (hp : 2 ≤ p) :
    (∑ i, ‖z i‖ ^ 2) ^ (p / 2) ≤
      (∑ ε : Fin m → Bool, ‖signedSum z ε‖ ^ p) / (2 : ℝ) ^ m := by
  have h := finite_average_rpow_le (by linarith : 1 ≤ p / 2)
    (fun ε : Fin m → Bool ↦ ‖signedSum z ε‖ ^ 2) (fun _ ↦ sq_nonneg _)
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [hcard, sign_square_sum] at h
  have hcancel : ((2 : ℝ) ^ m * ∑ i, ‖z i‖ ^ 2) / 2 ^ m = ∑ i, ‖z i‖ ^ 2 := by
    field_simp
  rw [hcancel] at h
  have hrpow (ε : Fin m → Bool) :
      (‖signedSum z ε‖ ^ 2) ^ (p / 2) = ‖signedSum z ε‖ ^ p := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    congr 1
    push_cast
    ring
  simpa only [hrpow] using h
theorem integral_sign_randomization_lower {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : ℕ} (z : Fin m → α → ℂ) {p : ℝ} (hp : 2 ≤ p)
    (hz : ∀ i, AEStronglyMeasurable (z i) μ)
    (hints : ∀ ε : Fin m → Bool,
      Integrable (fun x ↦ ‖signedSum (fun i ↦ z i x) ε‖ ^ p) μ) :
    Integrable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ ∧
    (∫ x, (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ∂μ) ≤
      (∑ ε : Fin m → Bool, ∫ x, ‖signedSum (fun i ↦ z i x) ε‖ ^ p ∂μ) / (2 : ℝ) ^ m := by
  have hmean : Integrable
      (fun x ↦ (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m) μ :=
    (integrable_finsetSum Finset.univ (fun ε _ ↦ hints ε)).div_const _
  have hmeas : AEStronglyMeasurable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ := by
    have hsum : AEStronglyMeasurable (fun x ↦ ∑ i, ‖z i x‖ ^ 2) μ := by fun_prop
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).comp_aestronglyMeasurable hsum
  have hbound (x : α) : (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ≤
      (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m :=
    sign_randomization_lower (fun i ↦ z i x) hp
  have hi : Integrable (fun x ↦ (∑ i, ‖z i x‖ ^ 2) ^ (p / 2)) μ := by
    apply hmean.mono' hmeas
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact hbound x
  refine ⟨hi, ?_⟩
  calc
    (∫ x, (∑ i, ‖z i x‖ ^ 2) ^ (p / 2) ∂μ) ≤
      ∫ x, (∑ ε : Fin m → Bool, ‖signedSum (fun i ↦ z i x) ε‖ ^ p) / (2 : ℝ) ^ m ∂μ :=
        integral_mono hi hmean hbound
    _ = _ := by
      rw [integral_div, integral_finsetSum Finset.univ (fun ε _ ↦ hints ε)]
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Restriction ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem restriction_implies_packet_square_estimate
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {r q : ℝ} (hr : 1 < r) (hq : 2 ≤ q)
    (hcrit : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q)
    (hdiag : ((n : ℝ) + 1) / ((n : ℝ) - 1) *
      OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal r) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ),
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension
        (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)) volume ∧
      (∫ y, (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension
        (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)) ≤
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r) := by
  obtain ⟨C, hC, hbound⟩ := hR n hn (ENNReal.ofReal r) (ENNReal.one_lt_ofReal.mpr hr)
    q hcrit hdiag
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x c hsep
  let g : Fin m → Space n → ℂ := fun i ω ↦ c i * capPacket δ (v i) (x i) ω
  let z : Fin m → Space n → ℂ := fun i y ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension (g i) y
  let f : (Fin m → Bool) → Space n → ℂ := fun ε ω ↦ signedSum (fun i ↦ g i ω) ε
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hg (i : Fin m) : Integrable (g i) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (integrable_capPacket δ (v i) (x i)).const_mul (c i)
  have hf (ε : Fin m → Bool) : MemLp (f ε) (ENNReal.ofReal r) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    memLp_signedPackets hδ v x c ε hsep hr0
  have hE (ε : Fin m → Bool) : OAI.Analysis.Fourier.Restriction.sphericalExtension (f ε) =
      fun y ↦ signedSum (fun i ↦ z i y) ε := by
    funext y
    exact sphericalExtension_signedSum g hg ε y
  have hi (ε : Fin m → Bool) :
      Integrable (fun y ↦ ‖signedSum (fun i ↦ z i y) ε‖ ^ q) volume := by
    have h := (hbound (f ε) (hf ε)).1.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq0.le, hE ε] using h
  have hpow (ε : Fin m → Bool) :
      (∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) ≤
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r) := by
    have h := OAI.Analysis.Fourier.Restriction.integral_norm_rpow_le_of_eLpNorm_le hr0 hq0 hC.le (hf ε)
      (hbound (f ε) (hf ε)).1 (hbound (f ε) (hf ε)).2
    rw [hE ε] at h
    change (∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) ≤
      C ^ q * (∫ ω, ‖signedSum (fun i ↦ c i * capPacket δ (v i) (x i) ω) ε‖ ^ r
        ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ^ (q / r) at h
    rw [integral_norm_signedPackets_rpow hδ v x c ε hsep hr0] at h
    exact h
  have hJ := integral_sign_randomization_lower z hq
    (fun i ↦ (OAI.Analysis.Fourier.Restriction.continuous_sphericalExtension (hg i)).aestronglyMeasurable) hi
  refine ⟨hJ.1, hJ.2.trans ?_⟩
  calc
    (∑ ε : Fin m → Bool, ∫ y, ‖signedSum (fun i ↦ z i y) ε‖ ^ q) / (2 : ℝ) ^ m ≤
      (∑ _ε : Fin m → Bool,
        C ^ q * (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r)) /
          (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ ↦ hpow ε) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Overlap ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
  linarith
theorem diagonal_restriction_range {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q) :
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal q) < q := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 : 2 < q := (criticalExponent_gt_two hn).trans hq
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hmul : 2 * (n : ℝ) < q * ((n : ℝ) - 1) := (div_lt_iff₀ hn1).mp hq
  have hA : ((n : ℝ) + 1) / ((n : ℝ) - 1) < q - 1 :=
    (div_lt_iff₀ hn1).mpr (by nlinarith)
  simp only [OAI.Analysis.Fourier.Restriction.conjugateExponent, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hq0.le]
  rw [← mul_div_assoc, div_lt_iff₀ hqm1]
  simpa only [mul_comm] using mul_lt_mul_of_pos_right hA hq0
public def packetTubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n) (c : Fin m → ℂ)
    (y : Space n) : ℝ :=
  ∑ i, (OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)).indicator
    (fun _ ↦ (‖c i‖ * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2) ^ 2) y
theorem packetTubeOverlap_nonneg {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (c : Fin m → ℂ) (y : Space n) : 0 ≤ packetTubeOverlap δ v x c y := by
  apply Finset.sum_nonneg
  intro i _
  apply Set.indicator_nonneg
  intro _ _
  positivity
theorem measurable_packetTubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (c : Fin m → ℂ) : Measurable (packetTubeOverlap δ v x c) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (measurableSet_tube _ _ _)
theorem packetTubeOverlap_le {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (hv : ∀ i, ‖v i‖ = 1) (y : Space n) :
    packetTubeOverlap δ v x c y ≤
      ∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω)
        ((δ ^ 2)⁻¹ • y)‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hy : y ∈ OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)
  · rw [Set.indicator_of_mem hy]
    have hpacket := cap_packet_lower_bound hδ (hv i) hy
    have hw : ‖c i‖ * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2 ≤
        ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω)
          ((δ ^ 2)⁻¹ • y)‖ := by
      rw [OAI.Analysis.Fourier.Restriction.sphericalExtension_const_mul, norm_mul]
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpacket (norm_nonneg (c i))
    exact pow_le_pow_left₀ (by positivity) hw 2
  · rw [Set.indicator_of_notMem hy]
    positivity
theorem restriction_implies_weighted_tube_overlap
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {r q : ℝ} (hr : 1 < r) (hq : 2 ≤ q) (hcrit : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q)
    (hdiag : ((n : ℝ) + 1) / ((n : ℝ) - 1) *
      OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal r) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q *
          (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r)) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_packet_square_estimate hR n hn hr hq hcrit hdiag
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x c hv hsep
  obtain ⟨henergy, hestimate⟩ := hbound m δ hδ v x c hsep
  let energy : Space n → ℝ := fun y ↦
    (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)
  have hi : Integrable (fun y ↦ energy ((δ ^ 2)⁻¹ • y)) volume :=
    henergy.comp_smul (inv_ne_zero (pow_ne_zero 2 hδ.ne'))
  have hdom (y : Space n) : packetTubeOverlap δ v x c y ^ (q / 2) ≤
      energy ((δ ^ 2)⁻¹ • y) :=
    Real.rpow_le_rpow (packetTubeOverlap_nonneg δ v x c y)
      (packetTubeOverlap_le hδ v x c hv y) (by linarith)
  have hm : AEStronglyMeasurable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q / 2)).comp_aestronglyMeasurable
      (measurable_packetTubeOverlap δ v x c).aestronglyMeasurable
  have ho : Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume := by
    apply hi.mono' hm
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (Real.rpow_nonneg (packetTubeOverlap_nonneg δ v x c y) _)]
      exact hdom y
  refine ⟨ho, (integral_mono ho hi hdom).trans ?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume energy (sq_nonneg δ)]
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hdim, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hestimate (by positivity)
theorem restriction_implies_diagonal_packet_bound
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {q : ℝ} (hq : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) := by
  have hq2 := (criticalExponent_gt_two hn).trans hq
  have hq0 : q ≠ 0 := by linarith
  obtain ⟨C, hC, hbound⟩ := restriction_implies_weighted_tube_overlap hR n hn
    (by linarith : 1 < q) hq2.le hq (diagonal_restriction_range hn hq)
  refine ⟨C, hC, ?_⟩
  simpa only [div_self hq0, Real.rpow_one] using hbound
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Duality ===
section
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem finsetSum_iSup_independent {m : ℕ} {β : Type*} [Nonempty β]
    (F : Fin m → β → ℝ≥0∞) :
    (∑ i, ⨆ b, F i b) = ⨆ b : Fin m → β, ∑ i, F i (b i) := by
  classical
  have heval (i : Fin m) : (⨆ b : Fin m → β, F i (b i)) = ⨆ b, F i b := by
    apply le_antisymm
    · exact iSup_le fun b ↦ le_iSup (F i) (b i)
    · exact iSup_le fun b ↦ le_iSup (fun b' : Fin m → β ↦ F i (b' i)) (fun _ ↦ b)
  simp_rw [← heval]
  apply ENNReal.finsetSum_iSup
  intro u v
  refine ⟨fun i ↦ if F i (u i) ≤ F i (v i) then v i else u i, ?_⟩
  intro i
  dsimp only
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_ge h⟩
theorem finite_lp_duality_nonneg {m : ℕ} {p q B : ℝ} (hpq : p.HolderConjugate q)
    (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i) (hB : 0 ≤ B)
    (hdual : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
      (∑ i, a i * y i) ≤ B * (∑ i, a i ^ q) ^ (1 / q)) :
    (∑ i, y i ^ p) ^ (1 / p) ≤ B := by
  let S : ℝ := ∑ i, y i ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) p
  by_cases hzero : S = 0
  · change S ^ (1 / p) ≤ B
    rw [hzero, Real.zero_rpow hpq.one_div_ne_zero]
    exact hB
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  have hopt (i : Fin m) : y i ^ (p - 1) * y i = y i ^ p := by
    by_cases hi : y i = 0
    · simp [hi, Real.zero_rpow hpq.sub_one_ne_zero, Real.zero_rpow hpq.ne_zero]
    · calc
        y i ^ (p - 1) * y i = y i ^ (p - 1) * y i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y i ^ ((p - 1) + 1) := (Real.rpow_add (lt_of_le_of_ne (hy i) (Ne.symm hi)) _ _).symm
        _ = y i ^ p := by congr 1; ring
  have hnorm (i : Fin m) : (y i ^ (p - 1)) ^ q = y i ^ p := by
    rw [← Real.rpow_mul (hy i), hpq.sub_one_mul_conj]
  have h := hdual (fun i ↦ y i ^ (p - 1)) (fun i ↦ Real.rpow_nonneg (hy i) _)
  simp only [hopt, hnorm] at h
  change S ≤ B * S ^ (1 / q) at h
  have hd : S / S ^ (1 / q) ≤ B := (div_le_iff₀ (Real.rpow_pos_of_pos hSpos _)).mpr h
  have he : 1 - 1 / q = 1 / p := by simpa only [one_div] using hpq.symm.one_sub_inv
  have hquot : S / S ^ (1 / q) = S ^ (1 / p) := by
    conv_lhs => lhs; rw [← Real.rpow_one S]
    rw [← Real.rpow_sub hSpos, he]
  rw [hquot] at hd
  exact hd
theorem finite_set_integrals_of_overlap
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {p q B : ℝ} (hpq : p.HolderConjugate q) (hB : 0 ≤ B)
    (T : Fin m → Set α) (hT : ∀ i, MeasurableSet (T i))
    (hTfin : ∀ i, μ (T i) < ∞)
    (hoverlap : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
      MemLp (fun x ↦ ∑ i, (T i).indicator (fun _ ↦ a i) x) (ENNReal.ofReal q) μ ∧
      (∫ x, (∑ i, (T i).indicator (fun _ ↦ a i) x) ^ q ∂μ) ^ (1 / q) ≤
        B * (∑ i, a i ^ q) ^ (1 / q))
    {f : α → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∑ i, (∫ x in T i, ‖f x‖ ∂μ) ^ p) ^ (1 / p) ≤
      B * (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  have hi (i : Fin m) : IntegrableOn (fun x ↦ ‖f x‖) (T i) μ := by
    have : IsFiniteMeasure (μ.restrict (T i)) := ⟨by simpa using hTfin i⟩
    exact (hf.norm.mono_measure Measure.restrict_le_self).integrable
      (ENNReal.one_le_ofReal.mpr hpq.lt.le)
  apply finite_lp_duality_nonneg hpq
    (fun i ↦ ∫ x in T i, ‖f x‖ ∂μ)
    (fun i ↦ integral_nonneg fun x ↦ norm_nonneg (f x))
    (mul_nonneg hB (Real.rpow_nonneg (integral_nonneg fun x ↦
      Real.rpow_nonneg (norm_nonneg (f x)) _) _))
  intro a ha
  let φ : α → ℝ := fun x ↦ ∑ i, (T i).indicator (fun _ ↦ a i) x
  obtain ⟨hφ, hφbound⟩ := hoverlap a ha
  have hφnonneg (x : α) : 0 ≤ φ x := by
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha i) x
  have hind (i : Fin m) : Integrable ((T i).indicator (fun x ↦ a i * ‖f x‖)) μ :=
    (integrable_indicator_iff (hT i)).mpr ((hi i).const_mul (a i))
  have heq : (fun x ↦ ‖f x‖ * φ x) =
      fun x ↦ ∑ i, (T i).indicator (fun x ↦ a i * ‖f x‖) x := by
    funext x
    simp only [φ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ T i <;> simp [hx, mul_comm]
  have hpair : (∫ x, ‖f x‖ * φ x ∂μ) = ∑ i, a i * ∫ x in T i, ‖f x‖ ∂μ := by
    rw [heq, integral_finsetSum Finset.univ (fun i _ ↦ hind i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hT i), integral_const_mul]
  rw [← hpair]
  calc
    (∫ x, ‖f x‖ * φ x ∂μ) ≤
        (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, φ x ^ q ∂μ) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun x ↦ norm_nonneg (f x))
        (Filter.Eventually.of_forall hφnonneg) hf.norm hφ
    _ ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (B * (∑ i, a i ^ q) ^ (1 / q)) :=
      mul_le_mul_of_nonneg_left hφbound (Real.rpow_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _) _)
    _ = _ := by ring
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.CapReduction ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def tubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n) (a : Fin m → ℝ)
    (y : Space n) : ℝ := ∑ i, (OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)).indicator (fun _ ↦ a i) y
theorem tubeOverlap_nonneg {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (y : Space n) : 0 ≤ tubeOverlap δ v x a y :=
  Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha i) y
theorem memLp_tubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (a : Fin m → ℝ) (s : ℝ≥0∞) : MemLp (tubeOverlap δ v x a) s volume := by
  apply memLp_finsetSum
  intro i _
  exact memLp_indicator_const s (measurableSet_tube _ _ _) (a i)
    (Or.inr (volume_tube_lt_top _ _ _).ne)
theorem scaled_sqrt_norm {a L : ℝ} (_ha : 0 ≤ a) (hL : 0 < L) :
    ‖((2 / L * Real.sqrt a : ℝ) : ℂ)‖ = 2 / L * Real.sqrt a := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
theorem scaled_sqrt_rpow {a L q : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    ‖((2 / L * Real.sqrt a : ℝ) : ℂ)‖ ^ q = (2 / L) ^ q * a ^ (q / 2) := by
  rw [scaled_sqrt_norm ha hL, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
  congr 1
  calc
    Real.sqrt a ^ q = Real.sqrt a ^ ((2 : ℝ) * (q / 2)) := by congr 1; ring
    _ = (Real.sqrt a ^ (2 : ℕ)) ^ (q / 2) := by
      simpa using Real.rpow_natCast_mul (Real.sqrt_nonneg a) 2 (q / 2)
    _ = a ^ (q / 2) := by rw [Real.sq_sqrt ha]
theorem tubeOverlap_le_scaled_packetTubeOverlap {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    {L : ℝ} (hL : 0 < L) (hlower : ∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)))
    (y : Space n) :
    tubeOverlap δ v x a y ≤ packetTubeOverlap δ v x
      (fun i ↦ ((2 / L * Real.sqrt (a i) : ℝ) : ℂ)) y := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hy : y ∈ OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, scaled_sqrt_norm (ha i) hL]
    have hroot : Real.sqrt (a i) ≤
        2 / L * Real.sqrt (a i) * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2 := by
      calc
        Real.sqrt (a i) = (2 / L * Real.sqrt (a i)) * L / 2 := by field_simp [hL.ne']
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlower i) (by positivity)) (by norm_num)
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rwa [Real.sq_sqrt (ha i)] at hs
  · simp only [Set.indicator_of_notMem hy, le_refl]
theorem tubeOverlap_bound_of_packet_bound {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) {q C L U : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hL : 0 < L)
    (hU : 0 ≤ U)
    (hlower : ∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)))
    (hupper : ∀ i, (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤ U)
    (hpacket : ∀ c : Fin m → ℂ,
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ^ (1 / (q / 2)) ≤
      ((δ ^ 2) ^ n * C ^ q * U * (2 / L) ^ q) ^ (1 / (q / 2)) *
        (∑ i, a i ^ (q / 2)) ^ (1 / (q / 2)) := by
  let c : Fin m → ℂ := fun i ↦ ((2 / L * Real.sqrt (a i) : ℝ) : ℂ)
  have hs : 0 < q / 2 := by linarith
  have hψ := memLp_tubeOverlap δ v x a (ENNReal.ofReal (q / 2))
  have hint : Integrable (fun y ↦ tubeOverlap δ v x a y ^ (q / 2)) volume := by
    have hi := hψ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hs.le,
      Real.norm_of_nonneg (tubeOverlap_nonneg δ v x a ha _)] using hi
  obtain ⟨hpacketInt, hpacketBound⟩ := hpacket c
  have hinput : (∑ i, ‖c i‖ ^ q * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ≤
      ((2 / L) ^ q * U) * ∑ i, a i ^ (q / 2) := by
    simp only [c, scaled_sqrt_rpow (ha _) hL]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hai := ha i
    calc
      (2 / L) ^ q * a i ^ (q / 2) * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤
          (2 / L) ^ q * a i ^ (q / 2) * U :=
        mul_le_mul_of_nonneg_left (hupper i) (by positivity)
      _ = _ := by ring
  have hpow : (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ≤
      ((δ ^ 2) ^ n * C ^ q * U * (2 / L) ^ q) * ∑ i, a i ^ (q / 2) := by
    calc
      (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ≤
          ∫ y, packetTubeOverlap δ v x c y ^ (q / 2) :=
        integral_mono hint hpacketInt (fun y ↦ Real.rpow_le_rpow
          (tubeOverlap_nonneg δ v x a ha y)
          (tubeOverlap_le_scaled_packetTubeOverlap δ v x a ha hL hlower y) hs.le)
      _ ≤ (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) := hpacketBound
      _ ≤ (δ ^ 2) ^ n * (C ^ q * (((2 / L) ^ q * U) * ∑ i, a i ^ (q / 2))) := by
        gcongr
      _ = _ := by ring
  have hresult := Real.rpow_le_rpow
    (integral_nonneg fun y ↦ Real.rpow_nonneg (tubeOverlap_nonneg δ v x a ha y) _) hpow
    (le_of_lt (one_div_pos.mpr hs))
  rwa [Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)] at hresult
theorem double_dual_gt_critical {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hpn : p < n) : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < 2 * q := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  rw [div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
  have h := mul_lt_mul_of_pos_right hpn hpq.symm.sub_one_pos
  have heq := hpq.mul_eq_add
  nlinarith
theorem restriction_implies_finite_tube_integrals_with_cap_bounds
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ L U : ℝ, 0 < L → 0 ≤ U →
      (∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) →
      (∀ i, (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤ U) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∑ i, (∫ y in OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤
        ((δ ^ 2) ^ n * C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q) *
          (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_diagonal_packet_bound hR n hn
    (double_dual_gt_critical hn hpq hpn)
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x hv hsep L U hL hU hlower hupper f hf
  apply finite_set_integrals_of_overlap (μ := (volume : Measure (Space n))) hpq (by positivity)
    (fun i ↦ OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i))
    (fun i ↦ measurableSet_tube _ _ _) (fun i ↦ volume_tube_lt_top _ _ _) ?_ hf
  intro a ha
  refine ⟨memLp_tubeOverlap δ v x a (ENNReal.ofReal q), ?_⟩
  have hhalf : 2 * q / 2 = q := by ring
  have h := tubeOverlap_bound_of_packet_bound δ v x (mul_pos (by norm_num) hpq.symm.pos)
    hC.le hL hU hlower hupper (fun c ↦ hbound m δ hδ v x c hv hsep) a ha
  simpa only [hhalf, tubeOverlap] using h
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Scaling ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem cap_coefficient_scale {δ C L U q a b : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hL : 0 < L) (hU : 0 ≤ U) (hq : 0 < q) :
    (δ ^ a * C ^ (2 * q) * (U * δ ^ b) * (2 / (L * δ ^ b)) ^ (2 * q)) ^ (1 / q) =
      (C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q) *
        δ ^ ((a + b) / q - 2 * b) := by
  have hdiv : 2 / (L * δ ^ b) = (2 / L) / δ ^ b := by ring
  have hinner : δ ^ a * C ^ (2 * q) * (U * δ ^ b) * (2 / (L * δ ^ b)) ^ (2 * q) =
      (C ^ (2 * q) * U * (2 / L) ^ (2 * q)) * δ ^ (a + b - b * (2 * q)) := by
    rw [hdiv, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
    rw [Real.rpow_sub hδ, Real.rpow_add hδ]
    ring
  rw [hinner, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
  congr 2
  field_simp
theorem restriction_implies_finite_tube_integrals
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (v x : Fin m → Space n), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∑ i, (∫ y in OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤
        A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) *
          (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_finite_tube_integrals_with_cap_bounds hR n hn hpq hpn
  obtain ⟨L, U, hL, hU, hcap⟩ := OAI.Analysis.Fourier.Restriction.packetCap_real_comparable (n := n) (by omega)
  refine ⟨(C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q), by positivity, ?_⟩
  intro m δ hδ hδone v x hv hsep f hf
  have h := hbound m δ hδ v x hv hsep (L * δ ^ (n - 1)) (U * δ ^ (n - 1))
    (by positivity) (by positivity)
    (fun i ↦ (hcap δ (v i) hδ hδone (hv i)).1)
    (fun i ↦ (hcap δ (v i) hδ hδone (hv i)).2) f hf
  have hdim : (δ ^ 2) ^ n = δ ^ (2 * (n : ℝ)) := by
    rw [← pow_mul]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Real.rpow_natCast δ (2 * n)).symm
  have hd : δ ^ (n - 1) = δ ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast δ (n - 1)).symm
  rw [hdim, hd, cap_coefficient_scale hδ hC.le hL hU.le hpq.symm.pos] at h
  exact h
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.MaximalDiscrete ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem ennreal_rpow_iSup {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p :=
  (ENNReal.orderIsoRpow p hp).map_iSup f
theorem finite_power_sup_le {m : ℕ} {X : Type*} [Nonempty X]
    (F : Fin m → X → ℝ≥0∞) {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : ∀ x : Fin m → X, ∑ i, F i (x i) ^ p ≤ B) :
    ∑ i, (⨆ x, F i x) ^ p ≤ B := by
  simp_rw [ennreal_rpow_iSup _ hp]
  rw [finsetSum_iSup_independent]
  exact iSup_le h
theorem normalized_finite_moment_le {m : ℕ} (I : Fin m → ℝ)
    (J : Fin m → ℝ≥0∞) {p k B : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hB : 0 ≤ B) (hI : ∀ i, 0 ≤ I i)
    (hJ : ∀ i, J i ≤ ENNReal.ofReal (I i / k))
    (hbound : (∑ i, I i ^ p) ^ (1 / p) ≤ B) :
    ∑ i, J i ^ p ≤ ENNReal.ofReal ((B / k) ^ p) := by
  have hsum : 0 ≤ ∑ i, I i ^ p := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hI i) _
  have hs : ∑ i, I i ^ p ≤ B ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) hbound hp.le
    simpa only [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one] using h
  calc
    ∑ i, J i ^ p ≤ ∑ i, ENNReal.ofReal ((I i / k) ^ p) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hI i) hk.le) hp.le]
      exact ENNReal.rpow_le_rpow (hJ i) hp.le
    _ = ENNReal.ofReal ((∑ i, I i ^ p) / k ^ p) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        Real.rpow_nonneg (div_nonneg (hI i) hk.le) _)]
      congr 1
      simp_rw [Real.div_rpow (hI _) hk.le]
      rw [Finset.sum_div]
    _ ≤ ENNReal.ofReal (B ^ p / k ^ p) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs (Real.rpow_nonneg hk.le _))
    _ = ENNReal.ofReal ((B / k) ^ p) := by rw [Real.div_rpow hB hk.le]
theorem finite_kakeya_moment_of_integral_bound {n m : ℕ} {δ p k B : ℝ}
    (hp : 1 ≤ p) (hk : 0 < k) (hB : 0 ≤ B) (v : Fin m → Space n)
    (f : Space n → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hvol : ∀ i x, ENNReal.ofReal k ≤ volume (OAI.MeasureTheory.Kakeya.tube δ (v i) x))
    (hbound : ∀ x : Fin m → Space n,
      (∑ i, (∫ y in OAI.MeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤ B) :
    ∑ i, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f (v i) ^ p ≤ ENNReal.ofReal ((B / k) ^ p) := by
  apply finite_power_sup_le (fun i x ↦ tubeMass δ f (v i) x / volume (OAI.MeasureTheory.Kakeya.tube δ (v i) x))
    (by linarith : 0 < p)
  intro x
  apply normalized_finite_moment_le
    (fun i ↦ ∫ y in OAI.MeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖)
    (fun i ↦ tubeMass δ f (v i) (x i) / volume (OAI.MeasureTheory.Kakeya.tube δ (v i) (x i)))
    (by linarith) hk hB (fun i ↦ integral_nonneg fun y ↦ norm_nonneg (f y))
    _ (hbound x)
  intro i
  have hfin : IsFiniteMeasure (volume.restrict (OAI.MeasureTheory.Kakeya.tube δ (v i) (x i))) :=
    ⟨by simpa using volume_tube_lt_top δ (v i) (x i)⟩
  have hi : IntegrableOn f (OAI.MeasureTheory.Kakeya.tube δ (v i) (x i)) volume :=
    (hf.mono_measure Measure.restrict_le_self).integrable (ENNReal.one_le_ofReal.mpr hp)
  have heq : tubeMass δ f (v i) (x i) =
      ENNReal.ofReal (∫ y in OAI.MeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖) :=
    (ofReal_integral_norm_eq_lintegral_enorm hi).symm
  rw [heq, ENNReal.ofReal_div_of_pos hk]
  exact ENNReal.div_le_div_left (hvol i (x i)) _
theorem restriction_implies_discrete_kakeya
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ v : Fin m → Space n, (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      ∑ i, OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i) ^ p ≤
        ENNReal.ofReal ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p)) ^ p) := by
  obtain ⟨A, hA, hraw⟩ := restriction_implies_finite_tube_integrals hR n hn hpq hpn
  obtain ⟨c, hc, hvolume⟩ := exists_volume_tube_real_lower (n := n) (by omega)
  refine ⟨A / c, div_pos hA hc, ?_⟩
  intro m δ hδ hδone v hv hsep f hf
  have hvol (i : Fin m) (x : Space n) :
      ENNReal.ofReal (c * δ ^ (n - 1)) ≤ volume (OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) x) := by
    calc
      _ ≤ ENNReal.ofReal (volume.real (OAI.MeasureTheory.Kakeya.tube δ (v i) x)) :=
        ENNReal.ofReal_le_ofReal (hvolume δ (v i) x hδ hδone (hv i))
      _ = volume (OAI.MeasureTheory.Kakeya.tube δ (v i) x) :=
        ENNReal.ofReal_toReal (volume_tube_lt_top δ (v i) x).ne
      _ ≤ volume (OAI.MeasureTheory.Kakeya.tube (2 * δ) (v i) x) :=
        measure_mono (tube_mono (by linarith) (v i) x)
  have h := finite_kakeya_moment_of_integral_bound hpq.lt.le
    (by positivity : 0 < c * δ ^ (n - 1))
    (by positivity : 0 ≤ A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
      2 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p))
    v f hf hvol (fun x ↦ hraw m δ hδ hδone v x hv hsep f hf)
  have heq : (A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) *
      (∫ y, ‖f y‖ ^ p) ^ (1 / p)) / (c * δ ^ (n - 1)) =
      (A / c) * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
        (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
    have he : (2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ) =
        ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) - (n - 1 : ℕ) := by ring
    rw [he]
    conv_rhs => rw [Real.rpow_sub hδ, Real.rpow_natCast]
    ring
  simpa only [heq] using h
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.DirectionIntegral ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem packetCap_real_upper_all_scales {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : ℝ, 0 < U ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → ‖v‖ = 1 →
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) ≤ U * δ ^ (n - 1) := by
  obtain ⟨L, C, hL, hC, hcap⟩ := OAI.Analysis.Fourier.Restriction.packetCap_real_comparable hn
  refine ⟨C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ, by positivity, ?_⟩
  intro δ v hδ hv
  by_cases hδone : δ ≤ 1
  · exact (hcap δ v hδ hδone hv).2.trans (by
      gcongr
      exact le_add_of_nonneg_right (measureReal_nonneg))
  · have hpow : 1 ≤ δ ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ ≤ C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := le_add_of_nonneg_left hC.le
      _ ≤ (C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ) * δ ^ (n - 1) :=
        le_mul_of_one_le_right (by positivity) hpow
theorem lintegral_kakeya_le_net {n m : ℕ} {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p)
    (f : Space n → ℂ) (v : Fin m → Space n)
    (hcover : ∀ ω : Space n, ‖ω‖ = 1 → ∃ i, dist ω (v i) ≤ δ) :
    (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p := by
  let a : Fin m → ℝ≥0∞ := fun i ↦
    (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p
  let F : Fin m → Space n → ℝ≥0∞ := fun i ↦
    (packetCap (32 * δ) (v i)).indicator (fun _ ↦ a i)
  have hpt : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ≤ ∑ i, F i ω := by
    filter_upwards [ae_sphereMeasure_norm n] with ω hω
    obtain ⟨i, hi⟩ := hcover ω hω
    have hmem : ω ∈ packetCap (32 * δ) (v i) := by
      refine ⟨hω, ?_⟩
      simpa only [mul_div_cancel_left₀ δ (by norm_num : (32 : ℝ) ≠ 0), ← dist_eq_norm] using hi
    calc
      _ ≤ a i := ENNReal.rpow_le_rpow (kakeyaMaximal_near_direction hδ f hi) hp
      _ = F i ω := by simp only [F, Set.indicator_of_mem hmem]
      _ ≤ ∑ j, F j ω := Finset.single_le_sum (f := fun j ↦ F j ω)
        (fun j _ ↦ bot_le) (Finset.mem_univ i)
  calc
    _ ≤ ∫⁻ ω, ∑ i, F i ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := lintegral_mono_ae hpt
    _ = ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) * a i := by
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (measurableSet_packetCap _ _))]
      apply Finset.sum_congr rfl
      intro i _
      simp [lintegral_indicator (measurableSet_packetCap _ _), mul_comm]
    _ = _ := rfl
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Jensen ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem lintegral_average_enorm_rpow_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (hμ : μ Set.univ ≠ 0) (hμ' : μ Set.univ ≠ ∞)
    {r : ℝ} (hr : 1 ≤ r) :
    ((∫⁻ x, ‖f x‖ₑ ∂μ) / μ Set.univ) ^ r ≤
      (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) / μ Set.univ := by
  let ν : Measure α := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ hμ']⟩
  have hm : AEStronglyMeasurable f ν := hf.smul_measure _
  have hrpos : 0 < r := by linarith
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := ν)
    (ENNReal.one_le_ofReal.mpr hr)
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hrpos.le] at h
  have hp := ENNReal.rpow_le_rpow (h hm) hrpos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hrpos.ne', ENNReal.rpow_one] at hp
  simpa only [ν, lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm] using hp
public def kakeyaPowerInput {n : ℕ} (r : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  (‖f x‖ ^ r : ℝ)
theorem norm_kakeyaPowerInput {n : ℕ} (r : ℝ) (f : Space n → ℂ) (x : Space n) :
    ‖kakeyaPowerInput r f x‖ = ‖f x‖ ^ r := by
  simp [kakeyaPowerInput, Real.rpow_nonneg (norm_nonneg _)]
theorem enorm_kakeyaPowerInput {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : Space n → ℂ) (x : Space n) :
    ‖kakeyaPowerInput r f x‖ₑ = ‖f x‖ₑ ^ r := by
  rw [← ofReal_norm, norm_kakeyaPowerInput, ← ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]
theorem memLp_kakeyaPowerInput {n : ℕ} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {f : Space n → ℂ} (hf : MemLp f (ENNReal.ofReal (p * r)) volume) :
    MemLp (kakeyaPowerInput r f) (ENNReal.ofReal p) volume := by
  have h : MemLp (fun x : Space n ↦ ((‖f x‖ ^ (ENNReal.ofReal r).toReal : ℝ) : ℂ))
      (ENNReal.ofReal (p * r) / ENNReal.ofReal r) (volume : Measure (Space n)) :=
    (hf.norm_rpow_div (ENNReal.ofReal r)).ofReal (K := ℂ)
  change MemLp (fun x : Space n ↦ ((‖f x‖ ^ r : ℝ) : ℂ)) (ENNReal.ofReal p)
    (volume : Measure (Space n))
  simpa only [ENNReal.toReal_ofReal hr.le,
    ENNReal.ofReal_mul hp.le, ENNReal.mul_div_cancel_right (by positivity : ENNReal.ofReal r ≠ 0)
      ENNReal.ofReal_ne_top] using h
theorem kakeyaMaximal_rpow_le_powerInput {n : ℕ} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 1 ≤ r) {f : Space n → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) (ω : Space n) :
    OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ r ≤ OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (kakeyaPowerInput r f) ω := by
  have hrpos : 0 < r := by linarith
  rw [OAI.MeasureTheory.Kakeya.kakeyaMaximal, ennreal_rpow_iSup _ hrpos]
  apply iSup_le
  intro x
  have h := lintegral_average_enorm_rpow_le
    (hf.mono_measure Measure.restrict_le_self)
    (μ := volume.restrict (OAI.MeasureTheory.Kakeya.tube δ ω x))
    (by simpa using (volume_tube_pos hδ ω x).ne')
    (by simpa using (volume_tube_lt_top δ ω x).ne) hr
  have heq : (fun y ↦ ‖f y‖ₑ ^ r) = fun y ↦ ‖kakeyaPowerInput r f y‖ₑ := by
    funext y
    exact (enorm_kakeyaPowerInput hrpos.le f y).symm
  rw [heq, Measure.restrict_apply_univ] at h
  exact h.trans (le_iSup (fun z : Space n ↦
    (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω z, ‖kakeyaPowerInput r f y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω z)) x)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.RestrictionMaximal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem kakeya_subcritical_scale {n : ℕ} (hn : 1 ≤ n) {p q D U δ I : ℝ}
    (hpq : p.HolderConjugate q) (hD : 0 < D) (_hU : 0 < U) (hδ : 0 < δ) (hI : 0 ≤ I) :
    (U * (32 * δ) ^ (n - 1)) * ((4 : ℝ) ^ n) ^ p *
        ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
          I ^ (1 / p)) ^ p) =
      (U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p) * δ ^ (2 * p - 2 * n) * I := by
  have hpqdiv : p / q = p - 1 := by
    apply (div_eq_iff hpq.symm.pos.ne').mpr
    nlinarith [hpq.mul_eq_add]
  have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  have he : (n - 1 : ℕ) +
      ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p = 2 * p - 2 * n := by
    calc
      _ = (n - 1 : ℕ) + (2 * (n : ℝ) + (n - 1 : ℕ)) * (p / q) -
          3 * (n - 1 : ℕ) * p := by ring
      _ = _ := by rw [hpqdiv, hnat]; ring
  have hpower : ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
          I ^ (1 / p)) ^ p) = D ^ p *
      δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p) * I := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul hI, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  have hδpowers : δ ^ (n - 1) *
      δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p) =
      δ ^ (2 * p - 2 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδ, he]
  calc
    _ = (U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p) *
        (δ ^ (n - 1) * δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * p)) * I := by rw [hpower, mul_pow]; ring
    _ = _ := by rw [hδpowers]
theorem restriction_implies_subcritical_kakeya_moment
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ J : ℝ, 0 < J ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J * δ ^ (2 * p - 2 * n) * ∫ y, ‖f y‖ ^ p) := by
  obtain ⟨D, hD, hdiscrete⟩ := restriction_implies_discrete_kakeya hR n hn hpq hpn
  obtain ⟨U, hU, hcap⟩ := packetCap_real_upper_all_scales (n := n) (by omega)
  refine ⟨U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p, by positivity, ?_⟩
  intro δ hδ hδone f hf
  obtain ⟨m, v, hv, hsep, hcover⟩ := unit_sphere_finite_separated_net (n := n) hδ
  have hcapbound (i : Fin m) : OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) ≤
      ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap (32 * δ) (v i))) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hcap (32 * δ) (v i) (by positivity) (hv i))
  have hsum := hdiscrete m δ hδ hδone v hv hsep f hf
  have hI : 0 ≤ ∫ y, ‖f y‖ ^ p := integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ ≤ ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p :=
      lintegral_kakeya_le_net hδ hpq.pos.le f v hcover
    _ ≤ ∑ i, ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul' (hcapbound i) le_rfl
    _ = (ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) * ENNReal.ofReal ((4 : ℝ) ^ n) ^ p) *
        ∑ i, OAI.MeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i) ^ p := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, Finset.mul_sum, mul_assoc]
    _ ≤ (ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) * ENNReal.ofReal ((4 : ℝ) ^ n) ^ p) *
        ENNReal.ofReal ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p)) ^ p) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact kakeya_subcritical_scale (by omega) hpq hD hU hδ hI
theorem restriction_implies_critical_kakeya_moment
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℝ, 0 < J ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : Space n → ℂ, MemLp f n volume →
      (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ (n : ℝ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let p : ℝ := max (((n : ℝ) + 1) / 2) ((n : ℝ) - ε * n / 2)
  have hp1 : 1 < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hp : 0 < p := by linarith
  have hpn : p < n := max_lt (by linarith) (by nlinarith)
  have hpexp : -ε * n ≤ 2 * p - 2 * n := by
    have h := le_max_right (((n : ℝ) + 1) / 2) ((n : ℝ) - ε * n / 2)
    change (n : ℝ) - ε * n / 2 ≤ p at h
    linarith
  obtain ⟨J, hJ, hbound⟩ := restriction_implies_subcritical_kakeya_moment hR n hn
    (Real.HolderConjugate.conjExponent hp1) hpn
  refine ⟨J, hJ, ?_⟩
  intro δ hδ hδone f hf
  have hr : 1 ≤ (n : ℝ) / p := (le_div_iff₀ hp).mpr (by linarith)
  have hrpos : 0 < (n : ℝ) / p := by positivity
  have hpr : p * ((n : ℝ) / p) = n := by field_simp
  have hrp : ((n : ℝ) / p) * p = n := div_mul_cancel₀ _ hp.ne'
  have hfin : MemLp f (ENNReal.ofReal (p * ((n : ℝ) / p))) volume := by
    simpa only [hpr, ENNReal.ofReal_natCast] using hf
  have hg := memLp_kakeyaPowerInput hp hrpos hfin
  have hmoment := hbound δ hδ hδone (kakeyaPowerInput ((n : ℝ) / p) f) hg
  have heq : (fun y ↦ ‖kakeyaPowerInput ((n : ℝ) / p) f y‖ ^ p) =
      fun y ↦ ‖f y‖ ^ (n : ℝ) := by
    funext y
    rw [norm_kakeyaPowerInput, ← Real.rpow_mul (norm_nonneg _), hrp]
  rw [heq] at hmoment
  calc
    _ ≤ ∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (kakeyaPowerInput ((n : ℝ) / p) f) ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono
      intro ω
      calc
        _ = (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ ((n : ℝ) / p)) ^ p := by
          rw [← ENNReal.rpow_mul, hrp]
        _ ≤ _ := ENNReal.rpow_le_rpow
          (kakeyaMaximal_rpow_le_powerInput hδ hr hf.aestronglyMeasurable ω) hp.le
    _ ≤ ENNReal.ofReal (J * δ ^ (2 * p - 2 * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) := hmoment
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
      apply mul_le_mul_of_nonneg_left _ hJ.le
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδone hpexp
theorem kakeya_moment_implies_norm_bound {n : ℕ} (hn : 1 ≤ n)
    {δ ε J : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    {f : Space n → ℂ} (hf : MemLp f n volume)
    (hmoment : (∫⁻ ω, OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ (n : ℝ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ))) :
    MemLp (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ∧
      eLpNorm (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) * eLpNorm f n volume := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hnR.ne'
  have hI : 0 ≤ ∫ y, ‖f y‖ ^ (n : ℝ) :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hm : AEStronglyMeasurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (measurable_kakeyaMaximal δ f hf.aestronglyMeasurable).aestronglyMeasurable
  have hfnorm : ENNReal.ofReal ((∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ))) =
      eLpNorm f n volume := by
    have hi : Integrable (fun y ↦ ‖f y‖ ^ (n : ℝ)) volume := by
      simpa only [ENNReal.toReal_natCast] using hf.integrable_norm_rpow hn0 (ENNReal.natCast_ne_top n)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 (ENNReal.natCast_ne_top n), ENNReal.toReal_natCast]
    have hlint : ∫⁻ y, ‖f y‖ₑ ^ (n : ℝ) ∂volume = ENNReal.ofReal (∫ y, ‖f y‖ ^ (n : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y ↦ by positivity)]
      exact lintegral_congr fun y ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  have hroot : (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) =
      (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) *
        (∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    have he : (-ε * n) * (1 / (n : ℝ)) = -ε := by field_simp
    rw [Real.mul_rpow (by positivity) hI, Real.mul_rpow hJ.le (by positivity),
      ← Real.rpow_mul hδ.le, he]
  have hnorm : eLpNorm (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) * eLpNorm f n volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 (by simp)]
    simp only [ENNReal.toReal_natCast, enorm_eq_self]
    have h := ENNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hroot,
      ENNReal.ofReal_mul (by positivity), hfnorm] at h
    exact h
  refine ⟨⟨hm, ?_⟩, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
theorem restriction_implies_kakeyaMaximal
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture := by
  intro n hn ε hε
  obtain ⟨J, hJ, hmoment⟩ := restriction_implies_critical_kakeya_moment hR n hn hε
  refine ⟨J ^ (1 / (n : ℝ)), by positivity, ?_⟩
  intro δ hδ hδone f hf
  exact kakeya_moment_implies_norm_bound (by omega) hδ hJ hf (hmoment δ hδ hδone f hf)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Hausdorff ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ := by
  let v : Space n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap 1 v) :=
    (OAI.Analysis.Fourier.Restriction.packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap 1 v) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))
theorem maximal_implies_hausdorffMeasure_ne_zero (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n)
    {F : Set (Space n)} (hF : OAI.MeasureTheory.Kakeya.IsKakeyaSet F) :
    Measure.hausdorffMeasure s F ≠ 0 := by
  intro hnull
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨D, hD, hbound⟩ := maximal_implies_cover_sum_bound hK hn hs hsn
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s
  have hA : A < ∞ := ENNReal.rpow_lt_top_of_nonneg hs.le (by norm_num)
  have hsmall (m : ℕ) :
      ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
        D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)) := by
    have hε : 0 < (1 / 2 : ℝ≥0∞) ^ m := pos_iff_ne_zero.mpr (pow_ne_zero m (by norm_num))
    obtain ⟨x, r, Z, hZ, hcover, hr, hcost⟩ := hausdorff_null_ball_cover hs hnull hε
    have hcostfin : ballCoverCost s r < ∞ :=
      lt_of_le_of_lt hcost (ENNReal.mul_lt_top hA (by finiteness))
    have hlo := dyadic_occupancy_integral_lower (show 1 ≤ n by omega) x r
      (fun j ↦ (hr j).2) hZ hF hcover
    exact hlo.trans ((hbound x r hcostfin).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hcost hq.le)))
  have hgeo : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have harg : Tendsto (fun m : ℕ ↦ A * (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hgeo (Or.inr hA.ne)
  have hlim : Tendsto (fun m : ℕ ↦ D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hD.ne hq).comp harg
  have hzero : ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hsmall)
  have hpositive : 0 < ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (lineOccupancyConstant_pos n)).ne'
      (sphereMeasure_univ_pos (show 1 ≤ n by omega)).ne'
  exact hpositive.not_ge hzero
theorem kakeyaMaximal_implies_kakeya (hK : OAI.MeasureTheory.Kakeya.KakeyaMaximalConjecture) : OAI.MeasureTheory.Kakeya.KakeyaConjecture := by
  intro n hn F hF
  apply le_antisymm
  · calc
      dimH F ≤ dimH (Set.univ : Set (Space n)) := dimH_mono (Set.subset_univ F)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp only [Space, finrank_euclideanSpace_fin]
  · apply ENNReal.le_of_forall_nnreal_lt
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hdn : (d : ℝ) < n := by exact_mod_cast hd
      exact le_dimH_of_hausdorffMeasure_ne_zero
        (maximal_implies_hausdorffMeasure_ne_zero hK hn hdpos hdn hF)
theorem restriction_implies_kakeya (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) : OAI.MeasureTheory.Kakeya.KakeyaConjecture :=
  kakeyaMaximal_implies_kakeya (restriction_implies_kakeyaMaximal hR)
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Asymptotic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem axisSphereCosineKernel_one_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Space n} (hv : ‖v‖ = 1) : 0 < axisSphereCosineKernel v 1 := by
  have hm : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
    exact ENNReal.toReal_pos (OAI.MeasureTheory.Kakeya.sphereMeasure_univ_pos hn).ne'
      (measure_ne_top _ _)
  have hb : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ω) := by
    filter_upwards [ae_sphere_inner_bound v] with ω hω
    rw [hv] at hω
    have hsq : (inner ℝ v ω) ^ 2 ≤ 1 := by
      have := sq_le_sq₀ (abs_nonneg (inner ℝ v ω)) zero_le_one |>.mpr hω
      simpa only [sq_abs, one_pow] using this
    linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ω)]
  have H := integral_mono_ae (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (1 / 2 : ℝ)) (integrable_sphere_cosine v) hb
  have hl : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ / 2 ≤ sphereCosineKernel v := by
    simpa only [sphereCosineKernel, integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using H
  simpa only [axisSphereCosineKernel, one_smul] using (half_pos hm).trans_le hl
theorem sphereCosine_axis_asymptotic {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) - 1) / 2) * axisSphereCosineKernel (b i) r -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) - 1) / 2) * sphereCosineLineDeriv 0 (b i) r +
        (((n : ℝ) - 1) / 2) * r ^ (((n : ℝ) - 1) / 2 - 1) *
          axisSphereCosineKernel (b i) r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
    (fun t _ => hasDerivAt_axisSphereCosineKernel (b i) t)
  · intro t ht
    convert hasDerivAt_sphereCosine_bessel b i (by linarith : 0 < t) using 1
    ring
  · exact Or.inl (axisSphereCosineKernel_one_pos hn (b.norm_eq_one i)).ne'
theorem sphereCosine_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) - 1) / 2) * sphereCosineKernel x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_axis_asymptotic hn b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphereCosineKernel_radial (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Fourier ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem integral_sphere_sine_eq_zero {n : ℕ} (x : Space n) :
    (∫ ω, Real.sin (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0 := by
  let e : Space n ≃ₗᵢ[ℝ] Space n := LinearIsometryEquiv.neg ℝ
  have H := (measurePreserving_sphere_orthogonal e).integral_comp
    e.toHomeomorph.measurableEmbedding (fun ω => Real.sin (inner ℝ x ω))
  have He (ω : Space n) : e ω = -ω := rfl
  simp only [He, inner_neg_right, Real.sin_neg, integral_neg] at H
  linarith
theorem sphericalExtension_one_eq_cosine {n : ℕ} (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x =
      (sphereCosineKernel x : ℂ) := by
  have hi : Integrable (fun ω : Space n => Complex.exp (Complex.I *
      (inner ℝ x ω : ℂ))) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (1 : ℝ)).mono'
      (by fun_prop)
    filter_upwards [] with ω
    simp [Complex.norm_exp]
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_one]
  apply Complex.ext
  · change RCLike.re (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    rw [← integral_re hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).re ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = sphereCosineKernel x
    simp only [Complex.exp_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Real.exp_zero,
      Complex.mul_im, zero_add, sphereCosineKernel]
  · change RCLike.im (∫ ω : Space n, Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    rw [← integral_im hi]
    change (∫ ω : Space n, (Complex.exp (Complex.I *
        (inner ℝ x ω : ℂ))).im ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
    simpa [Complex.exp_im] using integral_sphere_sine_eq_zero x
theorem abs_sphereCosineKernel_le_mass {n : ℕ} (x : Space n) :
    |sphereCosineKernel x| ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := by
  have H := OAI.Analysis.Fourier.Restriction.norm_sphericalExtension_le (fun _ : Space n => (1 : ℂ)) x
  rw [sphericalExtension_one_eq_cosine] at H
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one, integral_const,
    smul_eq_mul, mul_one] using H
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Radial.Sphere.Decay ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial
theorem sphereCosineKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |sphereCosineKernel x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := sphereCosine_radial_asymptotic hn
  let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ
  let K := D + |A| + |B|
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_sphereCosineKernel_le_mass x) (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  ring_nf
theorem sphericalExtension_one_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x‖ ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, h⟩ := sphereCosineKernel_polynomial_decay hn
  refine ⟨C, hC, fun x => ?_⟩
  rw [sphericalExtension_one_eq_cosine, Complex.norm_real, Real.norm_eq_abs]
  exact h x
theorem sphericalExtension_one_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
          OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x -
        ((A * Real.cos ‖x‖ + B * Real.sin ‖x‖ : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_radial_asymptotic hn
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphericalExtension_one_eq_cosine, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact h x hx
end OAI.Analysis.Fourier.Radial
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Pairing ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem angularFourier_star {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) =
      ∫ x, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * f x := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  change (starRingEnd ℂ) (∫ x, Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * star (f x)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]
theorem integral_sphericalExtension_pairing {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∫ x, f x * OAI.Analysis.Fourier.Restriction.sphericalExtension g x =
      ∫ ω, g ω * star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hi : Integrable (fun z : Space n × Space n ↦
      f z.1 * (Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)) * g z.2))
      (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ ω, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
    _ = ∫ ω, (∫ x, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [angularFourier_star, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeightedKernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem norm_angularFourier_le_integral_norm {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤ ∫ y, ‖f y‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [norm_mul, Complex.norm_exp]
  simp
theorem integrable_angularFourier_sphere {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (∫ y, ‖f y‖)).mono'
    (continuous_angularFourier hf).aestronglyMeasurable
  exact Eventually.of_forall (norm_angularFourier_le_integral_norm f)
theorem spherical_character_sub {n : ℕ} (x y ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (x - y) ω : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring
theorem sphericalExtension_fourier_mul {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x =
      ∫ y, f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y) := by
  let F : Space n × Space n → ℂ := fun z ↦ f z.1 *
    (Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ)) * g z.2)
  have hi : Integrable F (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [F, norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ ω, ∫ y, F (y, ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [F]
      rw [← spherical_character_sub]
      ring
    _ = ∫ y, ∫ ω, F (y, ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [F, OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.PolynomialWeight ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem polynomial_decay_sub_le {n : ℕ} (x y : Space n) {a : ℝ} (ha : 0 ≤ a) :
    (1 + ‖x - y‖) ^ (-a) ≤ (1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hxy : 0 < 1 + ‖x - y‖ := by positivity
  have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hbase : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg y)]
  have H := Real.rpow_le_rpow hx.le hbase ha
  rw [Real.mul_rpow hxy.le hy.le] at H
  rw [Real.rpow_neg hx.le, Real.rpow_neg hxy.le]
  have hxa : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos hx a
  have hxya : 0 < (1 + ‖x - y‖) ^ a := Real.rpow_pos_of_pos hxy a
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hxya hxa]
  simpa only [one_mul, mul_comm] using H
theorem sphericalExtension_fourier_mul_decay {n : ℕ} {f g : Space n → ℂ} {a C : ℝ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hfw : Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ a))
    (hdecay : ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ C * (1 + ‖x‖) ^ (-a)) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x‖ ≤
      (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) := by
  rw [sphericalExtension_fourier_mul hf hg]
  have hi : Integrable (fun y ↦ f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)) := by
    have H := hf.bdd_mul
      (((continuous_sphericalExtension hg).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ norm_sphericalExtension_le g (x - y))
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, mul_comm] using H
  calc
    _ ≤ ∫ y, ‖f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * (1 + ‖x‖) ^ (-a)) * (‖f y‖ * (1 + ‖y‖) ^ a) := by
      apply integral_mono hi.norm (hfw.const_mul _)
      intro y
      dsimp only
      rw [norm_mul]
      calc
        _ ≤ ‖f y‖ * (C * (1 + ‖x - y‖) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hdecay (x - y)) (norm_nonneg _)
        _ ≤ ‖f y‖ * (C * ((1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a)) := by
          gcongr
          exact polynomial_decay_sub_le x y ha
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring
theorem sphericalExtension_fourier_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) x‖ ≤
        (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hdecay⟩ := OAI.Analysis.Fourier.Radial.sphericalExtension_one_polynomial_decay hn
  refine ⟨C, hC, ?_⟩
  intro f hf hfw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have H := sphericalExtension_fourier_mul_decay hf (integrable_const (1 : ℂ))
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hC.le hfw (by simpa only [neg_div] using hdecay) x
  simpa only [mul_one, neg_div] using H
theorem sphericalExtension_fourier_product_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Space n → ℂ, Integrable f → Integrable g →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      Integrable (fun y ↦ ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ω) x‖ ≤
        (C * (∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2))) *
            (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_decay hn
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfw hgw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ C * ∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2) := by
    positivity
  have H := sphericalExtension_fourier_mul_decay hf (integrable_angularFourier_sphere hg)
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hpos hfw
    (by simpa only [neg_div] using HC g hg hgw) x
  convert H using 1 ; ring_nf
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.SchwartzWeight ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_schwartz_polynomial_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ ‖f x‖ * (1 + ‖x‖) ^ a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have H : Integrable (fun x : Space n ↦ 2 ^ k * (‖f x‖ + ‖x‖ ^ k * ‖f x‖)) :=
    (f.integrable.norm.add (f.integrable_pow_mul volume k)).const_mul _
  apply H.mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ a ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk.le
  have hsum : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      have h2 : 0 ≤ ‖x‖ ^ k := by positivity
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
    · have h1 : (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at h1
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  calc
    _ ≤ ‖f x‖ * (2 ^ k * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left (hpow.trans hsum) (norm_nonneg _)
    _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeightDilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem polynomial_weight_dilate_le {n : ℕ} (x : Space n) {R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (1 + ‖R • x‖) ^ a ≤ R ^ a * (1 + ‖x‖) ^ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
  have H := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R * ‖x‖)
    (show 1 + R * ‖x‖ ≤ R * (1 + ‖x‖) by nlinarith) ha
  rwa [Real.mul_rpow (by linarith : 0 ≤ R) (by positivity)] at H
theorem integrable_polynomial_weight_dilate {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f x‖ * (1 + ‖R • x‖) ^ a) := by
  apply ((integrable_schwartz_polynomial_weight f ha).const_mul (R ^ a)).mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring
theorem integral_polynomial_weight_dilate_le {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a) ≤
      R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_polynomial_weight_dilate f hR ha)
    ((integrable_schwartz_polynomial_weight f ha).const_mul _)
  intro x
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring
theorem integral_dilated_schwartz_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) =
      R ^ n * ∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a := by
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) R (hR := hR.le)
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Space,
    finrank_euclideanSpace_fin, smul_eq_mul] at H
  rw [H]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
theorem dilated_schwartz_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  have hR0 : 0 < R := by linarith
  constructor
  · exact integrable_schwartz_polynomial_weight (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR0.ne') f) ha
  · rw [integral_dilated_schwartz_weight f hR0]
    calc
      _ ≤ R ^ n * (R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a) :=
        mul_le_mul_of_nonneg_left (integral_polynomial_weight_dilate_le f hR ha) (by positivity)
      _ = _ := by ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FourierBump ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v : Space n) : Space n → ℂ :=
  restrictionModulate (-v) (fun x ↦ f (R⁻¹ • x))
theorem angularFourier_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) {R : ℝ}
    (hR : 0 < R) (v ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (R • (ξ - v)) := by
  rw [translatedFrequencyBump, angularFourier_restrictionModulate,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate f (inv_pos.mpr hR)]
  simp only [inv_pow, inv_inv, sub_eq_add_neg]
theorem norm_translatedFrequencyBump {n : ℕ} (f : Space n → ℂ) (R : ℝ) (v x : Space n) :
    ‖translatedFrequencyBump f R v x‖ = ‖f (R⁻¹ • x)‖ := norm_restrictionModulate _ _ _
theorem integrable_translatedFrequencyBump {n : ℕ} {f : Space n → ℂ} (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (v : Space n) : Integrable (translatedFrequencyBump f R v) :=
  integrable_restrictionModulate _ (hf.comp_smul (inv_ne_zero hR.ne'))
theorem translatedFrequencyBump_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) (v : Space n) :
    Integrable (fun x ↦ ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x, ‖translatedFrequencyBump f R v x‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x, ‖f x‖ * (1 + ‖x‖) ^ a := by
  simp only [norm_translatedFrequencyBump]
  exact dilated_schwartz_weight_bound f hR ha
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.FourierProduct ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem integrable_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFu : Integrable (⇑(𝓕 u : SchwartzMap (Space n) ℂ)) volume := (𝓕 u).integrable
  have H := hFu.comp_smul (inv_ne_zero hπ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularFourier u = fun ξ ↦ (𝓕 u : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    exact angularFourier_eq_scaled u ξ
  rwa [he]
theorem angularInverse_angularFourier_schwartz {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (x : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u) x = u x := by
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change 𝓕⁻ (𝓕 (u : Space n → ℂ)) x = u x
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
  rw [FourierTransform.fourierInv_fourier_eq]
theorem angularFourier_mul_angularInverse {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, g ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ) := by
  let F : Space n × Space n → ℂ := fun p ↦
    Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ)) * f p.1 * g p.2
  have hi : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun p : Space n × Space n ↦
          Complex.exp (-Complex.I * ((inner ℝ p.1 (ω - p.2) : ℝ) : ℂ))) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards [] with p
      simp [F, Complex.norm_exp]
  have hphase (x ξ : Space n) :
      Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((inner ℝ x (ω - ξ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ x, ∫ ξ, F (x, ξ) := by
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul]
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F]
      rw [← hphase]
      ring
    _ = (((2 * Real.pi) ^ n)⁻¹ : ℝ) • ∫ ξ, ∫ x, F (x, ξ) := by
      rw [integral_integral_swap hi]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [F, OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicReconstruction ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem integrable_angularKernel_mul {n : ℕ} {g : Space n → ℂ}
    (hg : Integrable g) (x : Space n) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) := by
  apply hg.norm.mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · filter_upwards [] with ξ
    simp [Complex.norm_exp]
theorem angularInverse_sub_of_integrable {n : ℕ} {g k : Space n → ℂ}
    (hg : Integrable g) (hk : Integrable k) (x : Space n) :
    angularInverse (fun ξ ↦ g ξ - k ξ) x = angularInverse g x - angularInverse k x := by
  simp only [angularInverse, mul_sub,
    integral_sub (integrable_angularKernel_mul hg x) (integrable_angularKernel_mul hk x), smul_sub]
theorem integrable_wave_cutoff_symbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ ξ, ‖χ ξ‖ ≤ C)
    (h t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      χ (h • ξ) * angularFourier f ξ) := by
  have hF := OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f
  apply (hF.norm.const_mul C).mono'
  · exact (by fun_prop : Continuous (fun ξ : Space n ↦
      Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) * χ (h • ξ))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · filter_upwards [] with ξ
    simpa only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul] using
      mul_le_mul_of_nonneg_right (hC (h • ξ)) (norm_nonneg (angularFourier f ξ))
theorem halfWaveIntegral_projected {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave χ h t f x := by
  simp only [halfWaveIntegral, frequencyHalfWave,
    OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f, mul_assoc]
theorem continuous_frequencyHalfWave_schwartz {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ frequencyHalfWave χ h z.2 f z.1) := by
  simpa only [halfWaveIntegral_projected hχ hc hh f] using
    continuous_halfWaveIntegral (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
theorem smoothing_annular_wave_eq_sub {n : ℕ} (j : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale (j + 1)) t f x -
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale j) t f x := by
  have hI (h : ℝ) := integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
    norm_smoothingLowCutoff_le_one h t f
  unfold frequencyHalfWave
  rw [← angularInverse_sub_of_integrable (hI _) (hI _) x]
  congr 1
  funext ξ
  simp only [smoothingAnnularCutoff, smoothingDyadicScale_succ, smul_smul]
  ring
theorem smoothing_wave_dyadic_partition {n : ℕ} (N : ℕ) (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x =
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN, smoothing_annular_wave_eq_sub]
    ring
theorem tendsto_smoothing_low_wave {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦
      frequencyHalfWave smoothingLowCutoff (smoothingDyadicScale N) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  unfold frequencyHalfWave halfWaveIntegral angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖angularFourier f ξ‖)
  · intro N
    exact (integrable_angularKernel_mul
      (integrable_wave_cutoff_symbol (contDiff_smoothingLowCutoff n).continuous
        norm_smoothingLowCutoff_le_one _ t f) x).aestronglyMeasurable
  · exact (OAI.Analysis.Fourier.Restriction.integrable_angularFourier_schwartz f).norm
  · intro N
    filter_upwards [] with ξ
    have H := mul_le_mul_of_nonneg_right
      (norm_smoothingLowCutoff_le_one (smoothingDyadicScale N • ξ))
      (norm_nonneg (angularFourier f ξ))
    simpa [norm_mul, Complex.norm_exp] using H
  · filter_upwards [] with ξ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
    simp only [hN, mul_one]
theorem tendsto_smoothing_wave_dyadic_partition {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ frequencyHalfWave smoothingLowCutoff 1 t f x +
      ∑ j ∈ Finset.range N,
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) t f x)
      atTop (𝓝 (halfWaveIntegral t f x)) := by
  simpa only [smoothing_wave_dyadic_partition] using tendsto_smoothing_low_wave t f x
theorem eLpNorm_le_base_add_tsum_of_tendsto {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {u₀ v : X → E} {u : ℕ → X → E}
    (h₀ : AEStronglyMeasurable u₀ μ) (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlim : ∀ x, Tendsto (fun N ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
      atTop (𝓝 (v x))) :
    eLpNorm v p μ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ := by
  apply Lp.eLpNorm_le_of_ae_tendsto
    (f := fun N x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x)
    (Eventually.of_forall fun N ↦ ?_)
    (fun N ↦ h₀.add (Finset.aestronglyMeasurable_fun_sum _ (fun j _ ↦ hu j)))
    (Eventually.of_forall hlim)
  have he : (fun x ↦ u₀ x + ∑ j ∈ Finset.range N, u j x) =
      u₀ + ∑ j ∈ Finset.range N, u j := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    eLpNorm (u₀ + ∑ j ∈ Finset.range N, u j) p μ ≤
        eLpNorm u₀ p μ + eLpNorm (∑ j ∈ Finset.range N, u j) p μ :=
      eLpNorm_add_le (μ := μ) (p := p) h₀
        (Finset.aestronglyMeasurable_sum _ (fun j _ ↦ hu j)) hp
    _ ≤ eLpNorm u₀ p μ + ∑ j ∈ Finset.range N, eLpNorm (u j) p μ :=
      add_le_add le_rfl (eLpNorm_sum_le (μ := μ) (p := p)
        (fun j _ ↦ hu j) hp)
    _ ≤ eLpNorm u₀ p μ + ∑' j, eLpNorm (u j) p μ :=
      add_le_add le_rfl (ENNReal.sum_le_tsum (s := Finset.range N)
        (f := fun j ↦ eLpNorm (u j) p μ))
theorem aestronglyMeasurable_smoothing_low {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) {h : ℝ} (hh : 0 < h) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingLowCutoff h z.2 f z.1) (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingLowCutoff n)
    (h := h) (contDiff_smoothingLowCutoff n) (hasCompactSupport_smoothingLowCutoff n)
    hh f).aestronglyMeasurable
theorem aestronglyMeasurable_smoothing_annular {n : ℕ}
    (f : SchwartzMap (Space n) ℂ) (j : ℕ) :
    AEStronglyMeasurable (fun z : Space n × ℝ ↦
      frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
      (observationMeasure n) :=
  (continuous_frequencyHalfWave_schwartz (n := n) (χ := @smoothingAnnularCutoff n)
    (h := smoothingDyadicScale j) (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (smoothingDyadicScale_pos j) f).aestronglyMeasurable
theorem eLpNorm_halfWave_le_dyadic {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) +
      ∑' j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) := by
  exact eLpNorm_le_base_add_tsum_of_tendsto
    (aestronglyMeasurable_smoothing_low f (by norm_num))
    (aestronglyMeasurable_smoothing_annular f)
    (continuous_halfWaveIntegral f).aestronglyMeasurable hp
    (fun z ↦ tendsto_smoothing_wave_dyadic_partition z.2 f z.1)
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicWeights ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
public def smoothingDyadicLog (j : ℕ) : ℝ := 1 + Real.log (1 / smoothingDyadicScale j)
theorem smoothingDyadicLog_eq (j : ℕ) :
    smoothingDyadicLog j = 1 + (j : ℝ) * Real.log 2 := by
  simp [smoothingDyadicLog, smoothingDyadicScale, Real.log_pow]
theorem smoothingDyadicLog_pos (j : ℕ) : 0 < smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  positivity
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h
theorem smoothingDyadicLog_le (j : ℕ) : smoothingDyadicLog j ≤ (j : ℝ) + 1 := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
theorem smoothingDyadicLog_ge (j : ℕ) :
    Real.log 2 * ((j : ℝ) + 1) ≤ smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one]
theorem smoothingDyadicScale_rpow (j : ℕ) (ε : ℝ) :
    smoothingDyadicScale j ^ ε = ((2 : ℝ)⁻¹ ^ ε) ^ j := by
  rw [smoothingDyadicScale, ← Real.rpow_natCast_mul (by norm_num)]
  rw [mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num)]
theorem summable_smoothing_log_rpow {q : ℝ} (hq : q < -1) :
    Summable (fun j : ℕ ↦ smoothingDyadicLog j ^ q) := by
  have hs : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ q) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hq)
  have hc := hs.mul_left (Real.log 2 ^ q)
  apply Summable.of_nonneg_of_le
    (fun j ↦ Real.rpow_nonneg (smoothingDyadicLog_pos j).le q) (fun j ↦ ?_) hc
  calc
    smoothingDyadicLog j ^ q ≤ (Real.log 2 * ((j : ℝ) + 1)) ^ q :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (smoothingDyadicLog_ge j) (by linarith)
    _ = Real.log 2 ^ q * ((j : ℝ) + 1) ^ q :=
      Real.mul_rpow (Real.log_pos (by norm_num)).le (by positivity)
theorem summable_smoothing_log_weights (A : ℕ) {B : ℝ} (hB : (A : ℝ) + 1 < B) :
    Summable (fun j : ℕ ↦ smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B)) := by
  have he (j : ℕ) : smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B) =
      smoothingDyadicLog j ^ ((A : ℝ) - B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (smoothingDyadicLog_pos j)]
    congr 1
  simp_rw [he]
  exact summable_smoothing_log_rpow (by linarith)
theorem summable_shifted_pow_mul_geometric (A : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ A * r ^ j) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹
  exact ht.congr fun j ↦ by simp only [Nat.cast_add, Nat.cast_one, pow_succ]; field_simp
theorem summable_smoothing_sobolev_weights (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A) := by
  let r : ℝ := (2 : ℝ)⁻¹ ^ ε
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hs := summable_shifted_pow_mul_geometric A hr hr1
  apply Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (smoothingDyadicScale_pos j).le ε)
      (pow_nonneg (smoothingDyadicLog_pos j).le A)) (fun j ↦ ?_) hs
  rw [smoothingDyadicScale_rpow]
  change r ^ j * smoothingDyadicLog j ^ A ≤ ((j : ℝ) + 1) ^ A * r ^ j
  rw [mul_comm (r ^ j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (smoothingDyadicLog_pos j).le (smoothingDyadicLog_le j) A)
    (pow_nonneg hr.le j)
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicAssembly ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem smoothing_bound_of_dyadic_bounds {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Space n → ℂ} (hg : MemLp g p volume)
    {w : ℕ → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw : Summable w)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hlow : eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal C₀ * eLpNorm g p volume)
    (hann : ∀ j, eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
  have hsum : (∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume) =
      ENNReal.ofReal (C₁ * ∑' j, w j) * eLpNorm g p volume := by
    simp_rw [ENNReal.ofReal_mul hC₁]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg hw₀ hw, ← ENNReal.ofReal_mul hC₁]
  have hb : eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
      p (observationMeasure n) ≤
      ENNReal.ofReal (C₀ + C₁ * ∑' j, w j) * eLpNorm g p volume := by
    calc
      _ ≤ eLpNorm (fun z : Space n × ℝ ↦
          frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1) p (observationMeasure n) +
          ∑' j, eLpNorm (fun z : Space n × ℝ ↦
            frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
            p (observationMeasure n) := eLpNorm_halfWave_le_dyadic f hp
      _ ≤ ENNReal.ofReal C₀ * eLpNorm g p volume +
          ∑' j, ENNReal.ofReal (C₁ * w j) * eLpNorm g p volume :=
        add_le_add hlow (ENNReal.tsum_le_tsum hann)
      _ = _ := by
        rw [hsum, ← add_mul, ← ENNReal.ofReal_add hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))]
  refine ⟨⟨(continuous_halfWaveIntegral f).aestronglyMeasurable, ?_⟩, hb⟩
  exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.SchwartzGrowth ===
section
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.Fourier.BesselPotential
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem temperate_fderiv {f : E → F} (hf : f.HasTemperateGrowth) :
    (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hf.1).2, fun n => ?_⟩
  obtain ⟨k,C,hC⟩ := hf.2 (n+1)
  refine ⟨k,C,fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hC x
theorem temperate_rpow_of_half_lt {f : E → ℝ} (hf : f.HasTemperateGrowth)
    (hpos : ∀ x, 1/2 < f x) (r : ℝ) :
    (fun x => (f x) ^ r).HasTemperateGrowth := by
  let t : Set ℝ := {y | 1/2 < y}
  have ht : Set.range f ⊆ t := by
    rintro _ ⟨x,rfl⟩
    exact hpos x
  have hdiff : ContDiffOn ℝ ∞ (fun x : ℝ => x^r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx => (lt_trans (by norm_num) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1/2 : ℝ)).uniqueDiffOn
  apply Function.HasTemperateGrowth.comp' ht hunique hdiff _ hf
  intro N
  obtain ⟨k,hk⟩ := exists_nat_ge (max r ((N-r)*Real.log 2/Real.log (3/2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N-r) ≤ Real.log (3/2) * k := by
    have := le_sup_right.trans hk
    field_simp at this
    grind
  refine ⟨k,∑ k ∈ Finset.range (N+1), ‖Polynomial.eval r (descPochhammer ℝ k)‖,
    by positivity, ?_⟩
  intro n hn x hx
  have hdx : ContDiffAt ℝ n (fun x : ℝ => x^r) x :=
    Real.contDiffAt_rpow_const (Or.inl (lt_trans (by norm_num) hx).ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique hdx hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · exact Finset.single_le_sum (f := fun k => ‖Polynomial.eval r (descPochhammer ℝ k)‖)
      (fun _ _ => by positivity)
      (show n ∈ Finset.range (N+1) by grind)
  have hx' : 1/2 < x := hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  by_cases! h : 0 ≤ r-n
  · have hle : r-n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) hle)
  have h : 0 < n-r := by grind
  calc
    _ = x^(-(n-r)) := by
      rw [neg_sub]
      congr
      simpa using hx''.le
    _ ≤ (2:ℝ)^(n-r) := by
      simp only [one_div,Set.mem_ofPred_eq,t] at hx
      rw [Real.rpow_neg_eq_inv_rpow]
      gcongr
      exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
    _ = Real.exp (Real.log 2 * (n-r)) := by
      rw [Real.rpow_def_of_pos]
      norm_num
    _ ≤ Real.exp (Real.log (3/2) * k) := by
      gcongr 1
      apply le_trans _ hk₂
      gcongr
    _ ≤ (3/2)^k := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos]
      norm_num
    _ ≤ _ := by
      gcongr
      grind
theorem temperate_log_of_one_le {f : E → ℝ} (hf : f.HasTemperateGrowth)
    (hpos : ∀ x, 1 ≤ f x) :
    (fun x => Real.log (f x)).HasTemperateGrowth := by
  have hne (x : E) : f x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos x))
  have hinv : (fun x => (f x)⁻¹).HasTemperateGrowth := by
    simpa only [Real.rpow_neg_one] using
      temperate_rpow_of_half_lt hf (fun x => lt_of_lt_of_le (by norm_num) (hpos x)) (-1)
  have hd : fderiv ℝ (fun x => Real.log (f x)) =
      fun x => (f x)⁻¹ • fderiv ℝ f x := by
    funext x
    exact ((hf.1.differentiable (by simp) x).hasFDerivAt.log (hne x)).fderiv
  have hdtemp : (fderiv ℝ (fun x => Real.log (f x))).HasTemperateGrowth := by
    rw [hd]
    exact hinv.smul (temperate_fderiv hf)
  obtain ⟨k,C,hC⟩ := hf.2 0
  apply Function.HasTemperateGrowth.of_fderiv hdtemp
    (fun x => (hf.1.differentiable (by simp) x).log (hne x)) (k := k) (C := C)
  intro x
  have hx : 0 ≤ f x := (zero_le_one.trans (hpos x))
  calc
    ‖Real.log (f x)‖ = Real.log (f x) := Real.norm_of_nonneg (Real.log_nonneg (hpos x))
    _ ≤ f x := Real.log_le_self hx
    _ ≤ C * (1+‖x‖)^k := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg hx] using hC x
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.SchwartzMultiplier ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
namespace OAI.Analysis.Fourier.BesselPotential
public def angularSchwartzMultiplier {n : ℕ} (m : Space n → ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => m ((2*Real.pi) • ξ)) f
theorem angularSchwartzMultiplier_temperate {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) :
    (fun ξ => m ((2*Real.pi) • ξ)).HasTemperateGrowth :=
  hm.comp (by fun_prop)
theorem angularSchwartzMultiplier_eq_integral {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    angularSchwartzMultiplier m f x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ) x := by
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    SchwartzMap.fourierInv_coe,OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    rw [SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm)]
    dsimp only
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled,SchwartzMap.fourier_coe]
theorem angularFourier_angularSchwartzMultiplier {n : ℕ} {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (angularSchwartzMultiplier m f) ξ = m ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2*Real.pi) • ((2*Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
  conv_lhs => rw [← he]
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (angularSchwartzMultiplier m f) : SchwartzMap (Space n) ℂ)
    ((2*Real.pi)⁻¹ • ξ) = _
  rw [angularSchwartzMultiplier,SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (angularSchwartzMultiplier_temperate hm),he]
  congr 1
  rw [SchwartzMap.fourier_coe,← OAI.Analysis.Fourier.Wave.angularFourier_scaled,he]
public def besselPotentialSchwartz {n : ℕ} (s : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2)) f
theorem besselPotentialSchwartz_eq {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (besselPotentialSchwartz s f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f x
theorem angularFourier_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) ξ =
      ((1+‖ξ‖^2)^(s/2) : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← besselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (s/2)) f ξ
theorem memLp_besselPotential {n : ℕ} (s : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.besselPotential s f) p volume := by
  rw [← besselPotentialSchwartz_eq]
  exact (besselPotentialSchwartz s f).memLp p
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.Schwartz ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
namespace OAI.Analysis.Fourier.BesselPotential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem temperate_log_bessel_weight (s B : ℝ) :
    (fun ξ : H => (1+‖ξ‖^2)^(s/2) *
      Real.log (2+Real.sqrt (1+‖ξ‖^2))^B).HasTemperateGrowth := by
  have hroot : (fun ξ : H => Real.sqrt (1+‖ξ‖^2)).HasTemperateGrowth := by
    simpa only [Real.sqrt_eq_rpow] using
      Function.hasTemperateGrowth_one_add_norm_sq_rpow H (1/2)
  have hbase : (fun ξ : H => 2+Real.sqrt (1+‖ξ‖^2)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 2).add hroot
  have hthree (ξ : H) : 3 ≤ 2+Real.sqrt (1+‖ξ‖^2) := by
    have h : Real.sqrt 1 ≤ Real.sqrt (1+‖ξ‖^2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
    norm_num only [Real.sqrt_one] at h
    linarith
  have hlog := temperate_log_of_one_le hbase (fun ξ => by linarith [hthree ξ])
  have hlower (ξ : H) : (1:ℝ)/2 < Real.log (2+Real.sqrt (1+‖ξ‖^2)) := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
    have h₂ : Real.log 3 ≤ Real.log (2+Real.sqrt (1+‖ξ‖^2)) :=
      Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show 0 < 2+Real.sqrt (1+‖ξ‖^2) by positivity) (hthree ξ)
    norm_num at h₁
    linarith
  exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow H (s/2)).mul
    (temperate_rpow_of_half_lt hlog hlower B)
public def logBesselPotentialSchwartz {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  angularSchwartzMultiplier (fun ξ => (1+‖ξ‖^2)^(s/2) *
    Real.log (2+Real.sqrt (1+‖ξ‖^2))^B) f
theorem logBesselPotentialSchwartz_eq {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (logBesselPotentialSchwartz s B f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f := by
  funext x
  exact angularSchwartzMultiplier_eq_integral (temperate_log_bessel_weight s B) f x
theorem angularFourier_logBesselPotential {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) ξ =
      ((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) •
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [← logBesselPotentialSchwartz_eq]
  exact angularFourier_angularSchwartzMultiplier (temperate_log_bessel_weight s B) f ξ
theorem memLp_logBesselPotential {n : ℕ} (s B : ℝ)
    (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume := by
  rw [← logBesselPotentialSchwartz_eq]
  exact (logBesselPotentialSchwartz s B f).memLp p
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.Annular ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory
open scoped ContDiff ENNReal
namespace OAI.Analysis.Fourier.BesselPotential
theorem inverse_annular_bessel_symbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    (h^σ : ℝ) • (OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
      (((1+‖ξ‖^2)^(σ/2) : ℝ) • (1 : ℂ))) = χ (h • ξ) := by
  have hbase : 0 < 1+‖ξ‖^2 := by positivity
  have h₁ : (h^σ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  have h₂ : ((1+‖ξ‖^2)^(σ/2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  rw [OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol_scaling χ (-σ) hh]
  rw [Real.rpow_neg hh.le,show -σ/2 = -(σ/2) by ring,Real.rpow_neg hbase.le]
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr h₁,Complex.ofReal_ne_zero.mpr h₂]
theorem frequencyHalfWave_eq_inverse_bessel {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x = h^σ •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  rw [← OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real]
  congr 1
  funext ξ
  rw [angularFourier_besselPotential]
  have hc := inverse_annular_bessel_symbol χ σ hh ξ
  simp only [Complex.real_smul,mul_one] at hc ⊢
  calc
    χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ =
      ((h^σ : ℝ) : ℂ) * (OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,h • ξ) *
        (((1+‖ξ‖^2)^(σ/2) : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by rw [hc]
    _ = _ := by ring
theorem annularProject_inverse_bessel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^σ) * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (OAI.Analysis.Fourier.BochnerRiesz.contDiff_annularSobolevSymbol hχ hzero (-σ))
    (OAI.Analysis.Fourier.BochnerRiesz.tsupport_annularSobolevSymbol χ (-σ))
  refine ⟨C,hC,?_⟩
  intro h hh hone f p hp hptop
  have hint : Integrable (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    rw [← besselPotentialSchwartz_eq]
    exact (besselPotentialSchwartz σ f).integrable
  have heq : (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f : Space n → ℂ) = h^σ •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.annularSobolevSymbol χ (-σ) (h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) := by
    funext x
    rw [OAI.Analysis.Fourier.BochnerRiesz.annularProject_eq_frequencyHalfWave hχ hc hh]
    exact frequencyHalfWave_eq_inverse_bessel χ σ hh f x
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h^σ) * (ENNReal.ofReal C *
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume) :=
      mul_le_mul' le_rfl (hbound h ⟨hh.le,hone⟩ h hh _ hint p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.AnnularLogSymbol ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace OAI.Analysis.Fourier.BesselPotential
public def annularLogBase {n : ℕ} (z : (ℝ × ℝ) × Space n) : ℝ :=
  Real.log (2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2))
public def annularLogBlend {n : ℕ} (z : (ℝ × ℝ) × Space n) : ℝ :=
  Real.cos z.1.2 ^ 2 + Real.sin z.1.2 ^ 2 * annularLogBase z
public def annularLogSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    (z : (ℝ × ℝ) × Space n) : ℂ :=
  (((z.1.1^4 + ‖z.2‖^2)^(-s/2) * annularLogBlend z ^ (-B) : ℝ) : ℂ) * χ z.2
theorem annularLogBase_pos {n : ℕ} (z : (ℝ × ℝ) × Space n)
    (hz : 1 < ‖z.2‖) : 0 < annularLogBase z := by
  have hs : ‖z.2‖ ≤ Real.sqrt (z.1.1^4 + ‖z.2‖^2) := by
    calc
      ‖z.2‖ = Real.sqrt (‖z.2‖^2) := (Real.sqrt_sq (norm_nonneg z.2)).symm
      _ ≤ _ := Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (show (0:ℝ) ≤ z.1.1^4 by positivity))
  apply Real.log_pos
  linarith [sq_nonneg z.1.1]
theorem annularLogBlend_pos {n : ℕ} (z : (ℝ × ℝ) × Space n)
    (hz : 1 < ‖z.2‖) : 0 < annularLogBlend z := by
  have hl := annularLogBase_pos z hz
  have hi := Real.cos_sq_add_sin_sq z.1.2
  dsimp only [annularLogBlend]
  by_cases hs : Real.sin z.1.2 = 0
  · simpa only [hs,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] using
      (show 0 < Real.cos z.1.2 ^ 2 by nlinarith)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hs) hl)
theorem tsupport_annularLogSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ) :
    tsupport (annularLogSobolevSymbol χ s B) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial,?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : (ℝ × ℝ) × Space n =>
      (((z.1.1^4 + ‖z.2‖^2)^(-s/2) * annularLogBlend z ^ (-B) : ℝ) : ℂ)) hz)
theorem contDiff_annularLogSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ContDiff ℝ ∞ (annularLogSobolevSymbol χ s B) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hnorm := haway z.2 hz
    have hb : 0 < z.1.1^4 + ‖z.2‖^2 :=
      add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (by linarith))
    have hd : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space n =>
        z.1.1^4 + ‖z.2‖^2) z :=
      (contDiffAt_fst.fst.pow 4).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hr := hd.sqrt hb.ne'
    have hh : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space n =>
        2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2)) z :=
      (contDiffAt_const.mul (contDiffAt_fst.fst.pow 2)).add hr
    have hhpos : 0 < 2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2) :=
      add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr hb)
    have hlog : ContDiffAt ℝ ∞ annularLogBase z := hh.log hhpos.ne'
    have hblend : ContDiffAt ℝ ∞ annularLogBlend z :=
      (contDiffAt_fst.snd.cos.pow 2).add
        ((contDiffAt_fst.snd.sin.pow 2).mul hlog)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hd.rpow_const_of_ne hb.ne').mul
        (hblend.rpow_const_of_ne (annularLogBlend_pos z hnorm).ne'))).mul
      (hχ.contDiffAt.comp z contDiffAt_snd)
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (continuous_snd.tendsto z)
    have hzero : annularLogSobolevSymbol χ s B =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [he] with q hq
      change χ q.2 = 0 at hq
      simp only [annularLogSobolevSymbol,hq,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
theorem annularLogSobolevSymbol_uniform_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (Real.pi/2),
      ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ, Integrable f →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (q,ξ))
        h 0 f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume :=
  OAI.Analysis.Fourier.BochnerRiesz.uniform_frequencyHalfWave_zero_bound (isCompact_Icc.prod isCompact_Icc) hc
    (contDiff_annularLogSobolevSymbol hχ haway s B)
    (tsupport_annularLogSobolevSymbol χ s B)
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.AnnularLogScaling ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace OAI.Analysis.Fourier.BesselPotential
public def annularLogScale (h : ℝ) : ℝ := 1+Real.log (1/h)
public def annularLogParameter (h : ℝ) : ℝ × ℝ :=
  (Real.sqrt h,Real.arcsin (Real.sqrt (annularLogScale h)⁻¹))
theorem annularLogScale_one_le {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) :
    1 ≤ annularLogScale h := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using hone)
  exact le_add_of_nonneg_right (Real.log_nonneg hi)
theorem annularLogParameter_mem {h : ℝ} (_ : 0 < h) (hone : h ≤ 1) :
    annularLogParameter h ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (Real.pi/2) := by
  refine ⟨⟨Real.sqrt_nonneg h,?_⟩,
    ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _),Real.arcsin_le_pi_div_two _⟩⟩
  change Real.sqrt h ≤ 1
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hone
theorem annularLogParameter_sin_sq {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) :
    Real.sin (annularLogParameter h).2 ^ 2 = (annularLogScale h)⁻¹ := by
  have hL := annularLogScale_one_le hh hone
  have hi : 0 ≤ (annularLogScale h)⁻¹ := inv_nonneg.mpr (by linarith)
  have his : (annularLogScale h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hs : Real.sqrt (annularLogScale h)⁻¹ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt his
  dsimp only [annularLogParameter]
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((annularLogScale h)⁻¹)]) hs,
    Real.sq_sqrt hi]
theorem annularLogParameter_radial {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    (annularLogParameter h).1^4 + ‖h • ξ‖^2 = h^2 * (1+‖ξ‖^2) := by
  have hs : (Real.sqrt h)^4 = h^2 := by
    calc
      (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 := by ring
      _ = h^2 := by rw [Real.sq_sqrt hh.le]
  dsimp only [annularLogParameter]
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  ring
theorem annularLogBase_scaling {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularLogBase (annularLogParameter h,h • ξ) =
      Real.log h + Real.log (2+Real.sqrt (1+‖ξ‖^2)) := by
  unfold annularLogBase
  rw [annularLogParameter_radial hh]
  change Real.log (2*(Real.sqrt h)^2 + Real.sqrt (h^2*(1+‖ξ‖^2))) = _
  rw [Real.sq_sqrt hh.le,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le]
  have he : 2*h+h*Real.sqrt (1+‖ξ‖^2) = h*(2+Real.sqrt (1+‖ξ‖^2)) := by ring
  rw [he,Real.log_mul hh.ne' (by positivity)]
theorem annularLogBlend_scaling {n : ℕ} {h : ℝ} (hh : 0 < h) (hone : h ≤ 1)
    (ξ : Space n) :
    annularLogBlend (annularLogParameter h,h • ξ) =
      Real.log (2+Real.sqrt (1+‖ξ‖^2)) / annularLogScale h := by
  have hs := annularLogParameter_sin_sq hh hone
  have hc : Real.cos (annularLogParameter h).2^2 = 1-(annularLogScale h)⁻¹ := by
    linarith [Real.cos_sq_add_sin_sq (annularLogParameter h).2]
  have hscale : annularLogScale h = 1-Real.log h := by
    simp [annularLogScale,one_div,Real.log_inv,sub_eq_add_neg]
  have hne : annularLogScale h ≠ 0 := ne_of_gt (by linarith [annularLogScale_one_le hh hone])
  dsimp only [annularLogBlend]
  rw [hc,hs,annularLogBase_scaling hh]
  field_simp
  nlinarith
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.BesselPotential.AnnularLog ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace OAI.Analysis.Fourier.BesselPotential
theorem inverse_annular_log_bessel_symbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) (ξ : Space n) :
    (h^s * annularLogScale h ^ (-B) : ℝ) •
      (annularLogSobolevSymbol χ s B (annularLogParameter h,h • ξ) *
        (((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) •
          (1 : ℂ))) = χ (h • ξ) := by
  have hr : 0 < 1+‖ξ‖^2 := by positivity
  have hl : 0 < Real.log (2+Real.sqrt (1+‖ξ‖^2)) :=
    Real.log_pos (by linarith [Real.sqrt_nonneg (1+‖ξ‖^2)])
  have hL : 0 < annularLogScale h :=
    lt_of_lt_of_le zero_lt_one (annularLogScale_one_le hh hone)
  have hpow : (h^2 : ℝ)^(-s/2) = h^(-s) := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  have h₁ : (h^s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh s).ne'
  have h₂ : ((1+‖ξ‖^2)^(s/2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h₃ : (Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hl B).ne'
  have h₄ : (annularLogScale h ^ B : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL B).ne'
  rw [annularLogSobolevSymbol,annularLogParameter_radial hh,
    annularLogBlend_scaling hh hone,Real.mul_rpow (sq_nonneg h) hr.le,hpow,
    Real.div_rpow hl.le hL.le,show -s/2 = -(s/2) by ring]
  simp only [Real.rpow_neg hh.le,Real.rpow_neg hr.le,Real.rpow_neg hl.le,
    Real.rpow_neg hL.le,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_inv,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr h₁,Complex.ofReal_ne_zero.mpr h₂,
    Complex.ofReal_ne_zero.mpr h₃,Complex.ofReal_ne_zero.mpr h₄]
theorem frequencyHalfWave_eq_inverse_log_bessel {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x = (h^s * annularLogScale h^(-B)) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (annularLogParameter h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  rw [← OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real]
  congr 1
  funext ξ
  rw [angularFourier_logBesselPotential]
  have hc := inverse_annular_log_bessel_symbol χ s B hh hone ξ
  simp only [Complex.real_smul,mul_one] at hc ⊢
  calc
    χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ =
      ((h^s * annularLogScale h^(-B) : ℝ) : ℂ) *
        (annularLogSobolevSymbol χ s B (annularLogParameter h,h • ξ) *
          (((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) : ℂ)) *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by rw [hc]
    _ = _ := by ring
theorem annularProject_inverse_log_bessel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume := by
  obtain ⟨C,hC,hbound⟩ := annularLogSobolevSymbol_uniform_bound hχ hc haway s B
  refine ⟨C,hC,?_⟩
  intro h hh hone f p hp hptop
  have hint : Integrable (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) := by
    rw [← logBesselPotentialSchwartz_eq]
    exact (logBesselPotentialSchwartz s B f).integrable
  have heq : (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f : Space n → ℂ) =
      (h^s * annularLogScale h^(-B)) •
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (annularLogParameter h,ξ))
          h 0 (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) := by
    funext x
    rw [OAI.Analysis.Fourier.BochnerRiesz.annularProject_eq_frequencyHalfWave hχ hc hh]
    exact frequencyHalfWave_eq_inverse_log_bessel χ s B hh hone f x
  have hn : 0 ≤ h^s * annularLogScale h^(-B) := mul_nonneg
    (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (by linarith [annularLogScale_one_le hh hone]) _)
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal hn]
  calc
    _ ≤ ENNReal.ofReal (h^s * annularLogScale h^(-B)) *
        (ENNReal.ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume) :=
      mul_le_mul' le_rfl (hbound _ (annularLogParameter_mem hh hone) h hh _ hint p hp hptop)
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hn]
      congr 2
      unfold annularLogScale
      ring
theorem norm_gt_one_of_mem_tsupport_vanishing_two {n : ℕ} {χ : Space n → ℂ}
    (hsmall : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0) {ξ : Space n} (hξ : ξ ∈ tsupport χ) :
    1 < ‖ξ‖ := by
  by_contra! hn
  have hnear : ∀ᶠ η in 𝓝 ξ, ‖η‖ < 2 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖ξ‖ < 2 by linarith)
  have hzero : χ =ᶠ[𝓝 ξ] 0 := hnear.mono fun η hη => hsmall η hη.le
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hξ
theorem annularProject_inverse_log_bessel_bound_of_vanishing {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsmall : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume :=
  annularProject_inverse_log_bessel_bound hχ hc
    (fun _ hξ => norm_gt_one_of_mem_tsupport_vanishing_two hsmall hξ) s B
end OAI.Analysis.Fourier.BesselPotential
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicSupport ===
section
open OAI.Analysis.Fourier.Wave
open Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem smoothingLowCutoff_eq_one_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingLowCutoff ξ = 1 := by
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]
theorem smoothingLowCutoff_eq_zero_of_sixteen_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 16 ≤ ‖ξ‖) : smoothingLowCutoff ξ = 0 := by
  have h := (smoothingLowBump n).zero_of_le_dist (by
    simpa only [dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_zero]
theorem smoothingAnnularCutoff_eq_zero_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one_of_norm_le_eight hh,
    smoothingLowCutoff_eq_one_of_norm_le_eight hξ, sub_self]
theorem smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 32 ≤ ‖ξ‖) : smoothingAnnularCutoff ξ = 0 := by
  have hh : 16 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_zero_of_sixteen_le_norm hh,
    smoothingLowCutoff_eq_zero_of_sixteen_le_norm (by linarith : 16 ≤ ‖ξ‖), sub_self]
theorem tsupport_smoothingAnnularCutoff_subset (n : ℕ) :
    tsupport (@smoothingAnnularCutoff n) ⊆ {ξ : Space n | 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32} := by
  apply closure_minimal _
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32
  constructor
  · by_contra! hsmall
    exact hξ (smoothingAnnularCutoff_eq_zero_of_norm_le_eight hsmall.le)
  · by_contra! hlarge
    exact hξ (smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm hlarge.le)
theorem exists_smoothing_enlarged_cutoff (n : ℕ) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, smoothingAnnularCutoff ξ ≠ 0 → χ ξ = 1) ∧
      (∀ ξ, ‖ξ‖ ≤ 4 → χ ξ = 0) := by
  obtain ⟨χ, hχ, hc, hz, hone, hband⟩ := OAI.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff
    (n := n) (a := 4) (b := 8) (c := 32) (d := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ, hχ, hc, hz, ?_, ?_⟩
  · intro ξ hξ
    have h := tsupport_smoothingAnnularCutoff_subset n (subset_closure hξ)
    exact hone ξ h.1 h.2
  · intro ξ hξ
    by_contra hn
    exact (not_lt_of_ge hξ) (hband ξ hn).1
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicEstimates ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem frequencyHalfWave_annularProject {n : ℕ} {φ χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (heq : ∀ ξ, φ ξ ≠ 0 → χ ξ = 1) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) (x : Space n) :
    frequencyHalfWave φ h t (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) x =
      frequencyHalfWave φ h t f x := by
  unfold frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hχ hc hh f]
  by_cases hz : φ (h • ξ) = 0
  · simp only [hz, mul_zero, zero_mul]
  · rw [heq (h • ξ) hz, one_mul]
theorem smoothing_dyadic_sobolev_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (ε : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A)) *
        eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  obtain ⟨B,hB,hb⟩ := OAI.Analysis.Fourier.BesselPotential.annularProject_inverse_bessel_bound hχ hc hzero (s+ε)
  refine ⟨C*B, mul_nonneg hC hB, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hb h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^(s+ε) = h^ε := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (B*h^(s+ε)) * eLpNorm (besselPotential (s+ε) f) p volume) :=
      mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(B*h^(s+ε)) =
        C*B*(h^ε*(1+Real.log (1/h))^A)
      calc
        _ = C*B*(h^(-s)*h^(s+ε))*(1+Real.log (1/h))^A := by ring
        _ = _ := by rw [hpow]; ring
theorem smoothing_dyadic_log_estimate {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff (smoothingDyadicScale j) z.2 f z.1)
        p (observationMeasure n) ≤
      ENNReal.ofReal (D * (smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B))) *
        eLpNorm (logBesselPotential s B f) p volume := by
  obtain ⟨χ,hχ,hc,hzero,heq,hsmall⟩ := exists_smoothing_enlarged_cutoff n
  have hsmall' : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0 := fun ξ hξ ↦ hsmall ξ (by linarith)
  obtain ⟨D,hD,hd⟩ :=
    OAI.Analysis.Fourier.BesselPotential.annularProject_inverse_log_bessel_bound_of_vanishing hχ hc hsmall' s B
  refine ⟨C*D, mul_nonneg hC hD, ?_⟩
  intro j f
  let h := smoothingDyadicScale j
  have hh : 0 < h := smoothingDyadicScale_pos j
  have hone : h ≤ 1 := smoothingDyadicScale_le_one j
  have hL : 0 < 1+Real.log (1/h) := smoothingDyadicLog_pos j
  have hF := hfreq h hh hone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f)
  simp only [frequencyHalfWave_annularProject hχ hc heq hh f] at hF
  have hI := hd h hh hone f p hp hpt
  have hnon : 0 ≤ C * h^(-s) * (1+Real.log (1/h))^A := by positivity
  have hpow : h^(-s) * h^s = 1 := by rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
  calc
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) * eLpNorm
        (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume := hF
    _ ≤ ENNReal.ofReal (C*h^(-s)*(1+Real.log (1/h))^A) *
        (ENNReal.ofReal (D*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (logBesselPotential s B f) p volume) := mul_le_mul' le_rfl hI
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hnon]
      congr 2
      change C*h^(-s)*(1+Real.log (1/h))^A*(D*h^s*(1+Real.log (1/h))^(-B)) =
        C*D*((1+Real.log (1/h))^A*(1+Real.log (1/h))^(-B))
      calc
        _ = C*D*(h^(-s)*h^s)*((1+Real.log (1/h))^A*(1+Real.log (1/h))^(-B)) := by ring
        _ = _ := by rw [hpow, mul_one]
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Globalization ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem localSmoothing_sobolev_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (besselPotential (s+ε) f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (s+ε) f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (besselPotential (s+ε) f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_sobolev_estimate hp hpt s A hC hfreq ε
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (Real.rpow_nonneg (smoothingDyadicScale_pos j).le _)
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_sobolev_weights A hε
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := OAI.Analysis.Fourier.BesselPotential.memLp_besselPotential (s+ε) f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl
theorem localSmoothing_log_of_frequency_bounds {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) (s : ℝ) (A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfreq : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦
        frequencyHalfWave smoothingAnnularCutoff h z.2 f z.1) p (observationMeasure n) ≤
      ENNReal.ofReal (C * h^(-s) * (1+Real.log (1/h))^A) * eLpNorm f p volume)
    {B : ℝ} (hB : (A : ℝ)+1 < B) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hlow : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave smoothingLowCutoff 1 z.2 f z.1)
        p (observationMeasure n) ≤ ENNReal.ofReal C₀ * eLpNorm (logBesselPotential s B f) p volume) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (logBesselPotential s B f) p volume ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) p (observationMeasure n) ≤
        ENNReal.ofReal D * eLpNorm (logBesselPotential s B f) p volume := by
  obtain ⟨C₁,hC₁,hann⟩ := smoothing_dyadic_log_estimate hp hpt s A hC hfreq B
  let w : ℕ → ℝ := fun j ↦ smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B)
  have hw₀ (j : ℕ) : 0 ≤ w j := mul_nonneg
    (pow_nonneg (smoothingDyadicLog_pos j).le _)
    (Real.rpow_nonneg (smoothingDyadicLog_pos j).le _)
  have hw : Summable w := summable_smoothing_log_weights A hB
  let D : ℝ := C₀ + C₁ * ∑' j, w j
  have hD : 0 ≤ D := add_nonneg hC₀ (mul_nonneg hC₁ (tsum_nonneg hw₀))
  refine ⟨D+1, by linarith, ?_⟩
  intro f
  have hmem := OAI.Analysis.Fourier.BesselPotential.memLp_logBesselPotential s B f p
  obtain ⟨hsol,hbound⟩ := smoothing_bound_of_dyadic_bounds f hp hmem hw₀ hw hC₀ hC₁
    (hlow f) (fun j ↦ hann j f)
  refine ⟨hmem,hsol,hbound.trans ?_⟩
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show D ≤ D+1 by linarith)) le_rfl
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Density ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem bound_of_schwartz_dense {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (T : (Space n → ℂ) → Y → ℂ)
    (hadd : ∀ g h, Integrable g → Integrable h → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hTm : ∀ g, Integrable g → AEStronglyMeasurable (T g) ν)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (T g) p ν ≤ A * eLpNorm g p volume)
    (hrough : ∀ g, Measurable g → Integrable g → MemLp g p volume →
      eLpNorm (T g) p ν ≤ B * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (T f) p ν ≤ A * eLpNorm f p volume := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η,hη,herror⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + B) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hε
  obtain ⟨g,hg⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hfp.aestronglyMeasurable (hfp.aestronglyMeasurable.sub g.continuous.aestronglyMeasurable) hp).trans (add_le_add le_rfl hg)
  have hid : (fun x => g x + (f - (g : Space n → ℂ)) x) = f := by ext x; simp
  have hsum : T f = fun y => T g y + T (f - (g : Space n → ℂ)) y := by
    funext y
    simpa only [hid] using hadd g (f - (g : Space n → ℂ)) g.integrable (hfi.sub g.integrable) y
  rw [hsum]
  calc
    _ ≤ eLpNorm (T g) p ν + eLpNorm (T (f - (g : Space n → ℂ))) p ν :=
      eLpNorm_add_le (hTm g g.integrable) (hTm _ (hfi.sub g.integrable)) hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume :=
      add_le_add (hsharp g) (hrough _ (hfm.sub g.continuous.measurable)
        (hfi.sub g.integrable) (hfp.sub (g.memLp p volume)))
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Exponents ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (lt_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr
  nlinarith
theorem smoothingOrder_of_le_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) (hpq : p ≤ OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hpq
  have hdiv : ((n:ℝ)-1)/2 ≤ n/p := (le_div_iff₀ hp).mpr (by nlinarith)
  exact max_eq_left (sub_nonpos.mpr hdiv)
theorem smoothingOrder_of_ge_critical {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) : OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p = ((n:ℝ)-1)/2-n/p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  have hmul := (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hqp
  have hdiv : (n:ℝ)/p ≤ (n-1)/2 := (div_le_iff₀ hp).mpr (by nlinarith)
  exact max_eq_right (sub_nonneg.mpr hdiv)
theorem high_frequency_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n ≤ p) :
    (-((n:ℝ)-1)/2) * (1-OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p) = -OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := lt_trans (by norm_num) ((criticalExponent_gt_two hn).trans_le hqp)
  rw [smoothingOrder_of_ge_critical hn hqp]
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  have hn0 : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp [hn0, hp.ne']
theorem interpolation_factor_le {C D L h a θ : ℝ} {k : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L) (hh : 0 < h)
    (_ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (C * L ^ k) ^ θ * (D * h ^ a) ^ (1-θ) ≤
      (C ^ θ * D ^ (1-θ)) * h ^ (a*(1-θ)) * L ^ k := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  rw [Real.mul_rpow hC.le (pow_nonneg hL0 _),
    Real.mul_rpow hD.le (Real.rpow_nonneg hh.le _),
    ← Real.rpow_natCast L k, ← Real.rpow_mul hL0, ← Real.rpow_mul hh.le]
  have hb : L ^ ((k:ℝ)*θ) ≤ L ^ (k:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (mul_le_of_le_one_right (Nat.cast_nonneg k) hθ1)
  calc
    _ = (C^θ * D^(1-θ)) * h^(a*(1-θ)) * L^((k:ℝ)*θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
theorem logarithm_weight_one_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    1 ≤ 1 + Real.log (1/h) := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using h1)
  linarith [Real.log_nonneg hi]
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.InterpolationHead ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem lintegral_power_Ici {b q : ℝ} (hb : 0 < b) (hq : q < -1) :
    (∫⁻ t : ℝ in Ici b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (-q - 1)) := by
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hi := integrableOn_Ioi_rpow_of_lt hq hb
  calc
    _ = ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ENNReal.ofReal_rpow_of_pos (hb.trans ht)
    _ = ENNReal.ofReal (∫ t : ℝ in Ioi b, t ^ q) :=
      (ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hb.trans ht).le _)).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hq hb]
      congr 1
      rw [show -q - 1 = -(q + 1) by ring, div_neg, neg_div]
theorem lintegral_weighted_head_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.1) ^ (2 : ℝ) * ENNReal.ofReal z.2 ^ (p - 3))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const (2 : ℝ)).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - 3))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) *
        ENNReal.ofReal t ^ (p - 3) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const (2 : ℝ))]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F, Set.indicator_apply, hx0, show 0 < p by linarith]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t ↦ ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal t ^ (p - 3)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      lintegral_power_Ici hx (by linarith)]
    have hd : 0 < 2 - p := by linarith
    simp only [show p - 3 + 1 = p - 2 by ring, show -(p - 3) - 1 = 2 - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ (2 : ℝ) * ENNReal.ofReal (f x) ^ (p - 2) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv, one_mul]
    rw [← mul_assoc, he, mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t ↦ F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.WeakInterpolation ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem measurable_tailMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | z.1 < f z.2}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | t < f x}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_lt measurable_const hf)]
theorem measurable_headMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    Measurable (fun t : ℝ ↦ ∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ a ∂μ) := by
  let F : ℝ × X → ℝ≥0∞ := {z | f z.2 ≤ z.1}.indicator
    (fun z ↦ ENNReal.ofReal (f z.2) ^ a)
  have hF : Measurable F := ((hf.comp measurable_snd).ennreal_ofReal.pow_const a).indicator
    (measurableSet_le (hf.comp measurable_snd) measurable_fst)
  have h := hF.lintegral_prod_right' (ν := μ)
  convert h using 1
  funext t
  change _ = ∫⁻ x, {x | f x ≤ t}.indicator (fun x ↦ ENNReal.ofReal (f x) ^ a) x ∂μ
  rw [lintegral_indicator (measurableSet_le hf measurable_const)]
theorem power_moment_le_of_two_truncations
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have htail : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) := by
    convert (measurable_tailMoment μ hf 1).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 2)) using 1
    funext t
    simp only [Pi.mul_apply, ENNReal.rpow_one, id_eq]
  have hhead : Measurable (fun t : ℝ ↦
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
    convert (measurable_headMoment μ hf 2).mul
      (measurable_id.ennreal_ofReal.pow_const (p - 3)) using 1
    funext t
    rfl
  have hAtail : Measurable (fun t : ℝ ↦ (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2))) := by
    exact measurable_const.mul htail
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) *
          ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ (p - 2)) +
        (B * ENNReal.ofReal p) *
          ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ) * ENNReal.ofReal t ^ (p - 3)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 := ENNReal.ofReal_ne_zero_iff.mpr ht
      have he1 : ENNReal.ofReal t ^ (p - 2) = ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1 ht0 ENNReal.ofReal_ne_top
      have he2 : ENNReal.ofReal t ^ (p - 3) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ (2 : ℝ) := by
        simpa only [show p - 1 - 2 = p - 3 by ring] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 2 ht0 ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) +
            B / ENNReal.ofReal t ^ (2 : ℝ) *
              (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ (2 : ℝ) ∂μ)) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by gcongr; exact hweak t ht
        _ = _ := by
          rw [he1, he2]
          simp only [div_eq_mul_inv]
          ring
    _ = (A * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) +
        (B * ENNReal.ofReal p) * (ENNReal.ofReal (1 / (2 - p)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_add_left hAtail,
        lintegral_const_mul _ htail, lintegral_const_mul _ hhead,
        OAI.Analysis.Fourier.SquareFunction.lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2),
        lintegral_weighted_head_square μ hf hfn hp hp2]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      have h1 : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - 1)) = ENNReal.ofReal (p / (p - 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      have h2 : ENNReal.ofReal p * ENNReal.ofReal (1 / (2 - p)) = ENNReal.ofReal (p / (2 - p)) := by
        rw [← ENNReal.ofReal_mul hp0.le]
        congr 1
        ring
      simp only [← mul_assoc, add_mul]
      rw [mul_assoc A (ENNReal.ofReal p) (ENNReal.ofReal (1 / (p - 1))), h1,
        mul_assoc B (ENNReal.ofReal p) (ENNReal.ofReal (1 / (2 - p))), h2]
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Moments ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem weighted_tail_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (p - q)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (p - q)) * ENNReal.ofReal (f x) ^ p := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo (hfn x) (by linarith)]
    have hd : 0 < p - q := sub_pos.mpr hqp
    simp only [show p - q - 1 + 1 = p - q by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hd.le,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le hd.le]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
theorem weighted_head_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) =
      ENNReal.ofReal (1 / (q - p)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | f z.1 ≤ z.2}.indicator
    (fun z => ENNReal.ofReal (f z.1) ^ q * ENNReal.ofReal z.2 ^ (p - q - 1))
  have hq : 0 < q := hp.trans hpq
  have hF : Measurable F :=
    (((hf.comp measurable_fst).ennreal_ofReal.pow_const q).mul
      (measurable_snd.ennreal_ofReal.pow_const (p - q - 1))).indicator
      (measurableSet_le (hf.comp measurable_fst) measurable_snd)
  have hleft (t : ℝ) : (∫⁻ x, F (x,t) ∂μ) =
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1) := by
    change (∫⁻ x, {x | f x ≤ t}.indicator
      (fun x => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_le hf measurable_const),
      lintegral_mul_const _ (hf.ennreal_ofReal.pow_const q)]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x,t)) =
      ENNReal.ofReal (1 / (q - p)) * ENNReal.ofReal (f x) ^ p := by
    by_cases hx0 : f x = 0
    · simp [F,Set.indicator_apply,hx0,hp,hq]
    have hx : 0 < f x := lt_of_le_of_ne (hfn x) (Ne.symm hx0)
    change (∫⁻ t in Ioi (0 : ℝ), (Ici (f x)).indicator
      (fun t => ENNReal.ofReal (f x) ^ q * ENNReal.ofReal t ^ (p - q - 1)) t) = _
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (by intro t ht; exact hx.trans_le ht),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
      OAI.Analysis.Fourier.Restriction.lintegral_power_Ici hx (by linarith)]
    have hd : 0 < q - p := sub_pos.mpr hpq
    simp only [show p - q - 1 + 1 = p - q by ring,
      show -(p - q - 1) - 1 = q - p by ring]
    rw [ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_rpow_of_pos hx,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one]
    have he : ENNReal.ofReal (f x) ^ q * ENNReal.ofReal (f x) ^ (p - q) =
        ENNReal.ofReal (f x) ^ p := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hx) ENNReal.ofReal_ne_top]
      congr 1
      ring
    simp only [div_eq_mul_inv,one_mul]
    rw [← mul_assoc,he,mul_comm]
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x,t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x,t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x,t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const p)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Weak ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem power_moment_le_of_tail
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q))) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq.trans hqp
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
        ENNReal.ofReal t ^ (p - q - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q).mul
      (measurable_id.ennreal_ofReal.pow_const (p - q - 1))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (A * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q ∂μ) *
          ENNReal.ofReal t ^ (p - q - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q * ∫⁻ x in {x | t < f x},
            ENNReal.ofReal (f x) ^ q ∂μ) * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
              gcongr; exact hweak t ht0
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_const_mul _ ht,weighted_tail_power μ hf hfn hq hqp]
      have he : ENNReal.ofReal p * ENNReal.ofReal (1 / (p - q)) =
          ENNReal.ofReal (p / (p - q)) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      rw [← mul_assoc, mul_assoc A,he]
theorem power_moment_le_of_two_tails
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    {f : X → ℝ} {u : Y → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfn : ∀ x, 0 ≤ f x) (hun : ∀ y, 0 ≤ u y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (hweak : ∀ t > 0, ν {y | t < u y} ≤
      A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
      B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (u y) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - q₀)) + B * ENNReal.ofReal (p / (q₁ - p))) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have ht : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_tailMoment μ hf q₀).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hh : Measurable (fun t : ℝ =>
      (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
        ENNReal.ofReal t ^ (p - q₁ - 1)) :=
    (OAI.Analysis.Fourier.Restriction.measurable_headMoment μ hf q₁).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  have hAt : Measurable (fun t : ℝ => (A * ENNReal.ofReal p) *
      ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
        ENNReal.ofReal t ^ (p - q₀ - 1))) := measurable_const.mul ht
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | t < u y} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1) := OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake ν hu hun hp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
        (A * ENNReal.ofReal p) * ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) *
          ENNReal.ofReal t ^ (p - q₀ - 1)) +
        (B * ENNReal.ofReal p) * ((∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ) *
          ENNReal.ofReal t ^ (p - q₁ - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      have he (q : ℝ) : ENNReal.ofReal t ^ (p - q - 1) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t ^ q := by
        simpa only [show p - 1 - q = p - q - 1 by ring] using
          ENNReal.rpow_sub (p - 1) q (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
      calc
        _ ≤ (A / ENNReal.ofReal t ^ q₀ * (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ^ q₀ ∂μ) +
            B / ENNReal.ofReal t ^ q₁ * (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (f x) ^ q₁ ∂μ)) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr; exact hweak t ht0
        _ = _ := by rw [he q₀,he q₁]; simp only [div_eq_mul_inv]; ring
    _ = _ := by
      rw [lintegral_add_left hAt,lintegral_const_mul _ ht,lintegral_const_mul _ hh,
        weighted_tail_power μ hf hfn hq₀ h₀p,weighted_head_power μ hf hfn hp hp₁]
      have he (q : ℝ) : ENNReal.ofReal p * ENNReal.ofReal (1 / q) =
          ENNReal.ofReal (p / q) := by
        rw [← ENNReal.ofReal_mul hp.le]
        congr 1
        ring
      simp only [← mul_assoc,add_mul]
      rw [mul_assoc A (ENNReal.ofReal p),he,mul_assoc B (ENNReal.ofReal p),he]
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Markov ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem measure_norm_gt_le_moment {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {g : Y → ℂ} (hg : Measurable g)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    ν {y | t < ‖g y‖} ≤ (∫⁻ y, ‖g y‖ₑ ^ p ∂ν) / ENNReal.ofReal t ^ p := by
  have hsubset : {y | t < ‖g y‖} ⊆ {y | ENNReal.ofReal t ^ p ≤ ‖g y‖ₑ ^ p} := by
    intro y hy
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy.le
  exact (measure_mono hsubset).trans (meas_ge_le_lintegral_div
    (hg.enorm.pow_const p).aemeasurable (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.OperatorInterpolation ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
theorem operator_half_moment_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ y, ENNReal.ofReal (‖T f y‖ / 2) ^ p ∂ν) ≤
      (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have H := power_moment_le_of_two_truncations μ ν hf.norm
    ((hTm f hf1).norm.div_const 2) (fun x ↦ norm_nonneg _) (fun y ↦ by positivity) hp hp2
      (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hhi := integrable_amplitudeHigh hf hf1 t
  have hlo := integrable_amplitudeLow hf hf1 t
  have hlo2 := memLp_amplitudeLow_two hf hf1 ht.le
  have htriangle (y : Y) : ‖T f y‖ ≤
      ‖T (amplitudeHigh f t) y‖ + ‖T (amplitudeLow f t) y‖ := by
    have heq := hadd (amplitudeHigh f t) (amplitudeLow f t) hhi hlo y
    rw [amplitudeHigh_add_low] at heq
    rw [heq]
    exact norm_add_le _ _
  have hhigh : ν {y | t < ‖T (amplitudeHigh f t) y‖} ≤
      A / ENNReal.ofReal t * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ∂μ := by
    have HM := measure_norm_gt_le_moment ν (hTm _ hhi) (by norm_num : (0 : ℝ) < 1) ht
    simp only [ENNReal.rpow_one] at HM
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeHigh f t) y‖ₑ ∂ν) / ENNReal.ofReal t := HM
      _ ≤ (A * ∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) / ENNReal.ofReal t := by gcongr; exact h1 _ hhi
      _ = _ := by rw [lintegral_amplitudeHigh μ hf]; simp only [div_eq_mul_inv]; ring
  have hlow : ν {y | t < ‖T (amplitudeLow f t) y‖} ≤
      B / ENNReal.ofReal t ^ (2 : ℝ) *
        ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (amplitudeLow f t) y‖ₑ ^ (2 : ℝ) ∂ν) / ENNReal.ofReal t ^ (2 : ℝ) :=
        measure_norm_gt_le_moment ν (hTm _ hlo) (by norm_num) ht
      _ ≤ (B * ∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ (2 : ℝ) ∂μ) /
          ENNReal.ofReal t ^ (2 : ℝ) := by gcongr; exact h2 _ hlo hlo2
      _ = _ := by rw [lintegral_amplitudeLow_sq μ hf]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (amplitudeHigh f t) y‖} ∪ {y | t < ‖T (amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      change t < ‖T f y‖ / 2 at hy
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      have := htriangle y
      linarith
    _ ≤ ν {y | t < ‖T (amplitudeHigh f t) y‖} + ν {y | t < ‖T (amplitudeLow f t) y‖} :=
      measure_union_le _ _
    _ ≤ _ := add_le_add hhigh hlow
theorem eLpNorm_le_of_half_moment
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {f : X → ℂ} {u : Y → ℂ} (hf : AEStronglyMeasurable f μ) (hu : Measurable u)
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν) ≤
      C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) :
    eLpNorm u (ENNReal.ofReal p) ν ≤
      2 * C ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (‖u y‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) ν ^ p ≤
      ((2 : ℝ≥0∞) ^ p * C) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
      OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hf]
    calc
      _ = ∫⁻ y, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν := by
        apply lintegral_congr
        intro y
        have hx : ENNReal.ofReal ‖u y‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u y‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ y, ENNReal.ofReal (‖u y‖ / 2) ^ p ∂ν :=
        lintegral_const_mul _ hm
      _ ≤ (2 : ℝ≥0∞) ^ p * (C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by gcongr
      _ = _ := by ring
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
theorem eLpNorm_operator_le_of_L1_L2
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x ↦ g x + h x) y = T g y + T h y)
    {A B : ℝ≥0∞}
    (h1 : ∀ g, Integrable g μ → (∫⁻ y, ‖T g y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ)
    (h2 : ∀ g, Integrable g μ → MemLp g 2 μ →
      (∫⁻ y, ‖T g y‖ₑ ^ (2 : ℝ) ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hf1 : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf1) (by linarith)
    (operator_half_moment_le μ ν T hTm hadd h1 h2 hf hf1 hp hp2)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Operator ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem moment_amplitudeHigh {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  congr 1
  funext x
  by_cases hx : t < ‖f x‖ <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeHigh,hx,hq]
theorem moment_amplitudeLow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : Measurable f) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q ∂μ) =
      ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q ∂μ := by
  rw [← lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  congr 1
  funext x
  by_cases hx : ‖f x‖ ≤ t <;> simp [OAI.Analysis.Fourier.Restriction.amplitudeLow,hx,hq]
theorem operator_two_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (h₀p : q₀ < p) (hp₁ : p < q₁)
    {A B : ℝ≥0∞}
    (h0 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₀ ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q₀ ∂μ)
    (h1 : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ → MemLp g (.ofReal q₁) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q₁ ∂ν) ≤ B * ∫⁻ x, ‖g x‖ₑ ^ q₁ ∂μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : MemLp f (.ofReal q₀) μ) (hf1 : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q₀)) + B * .ofReal (p / (q₁ - p))) ^ (1 / p) *
        eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq₀.trans h₀p
  have hq₁ : 0 < q₁ := hp.trans hp₁
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_two_tails μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq₀ h₀p hp₁ (A := A) (B := B)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := h0 _ hmH hiH (hf0.indicator hsH) (hf1.indicator hsH)
  have hL := h1 _ hmL hiL (hf0.indicator hsL) (hf1.indicator hsL)
  have high : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ≤
      A / .ofReal t ^ q₀ * ∫⁻ x in {x | t < ‖f x‖}, ‖f x‖ₑ ^ q₀ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q₀ ∂ν) / .ofReal t ^ q₀ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq₀ ht
      _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q₀ ∂μ) / .ofReal t ^ q₀ := by gcongr
      _ = _ := by rw [moment_amplitudeHigh μ hf t hq₀]; simp only [div_eq_mul_inv]; ring
  have low : ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖} ≤
      B / .ofReal t ^ q₁ * ∫⁻ x in {x | ‖f x‖ ≤ t}, ‖f x‖ₑ ^ q₁ ∂μ := by
    calc
      _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ₑ ^ q₁ ∂ν) / .ofReal t ^ q₁ :=
        OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmL hiL) hq₁ ht
      _ ≤ (B * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeLow f t x‖ₑ ^ q₁ ∂μ) / .ofReal t ^ q₁ := by gcongr
      _ = _ := by rw [moment_amplitudeLow μ hf t hq₁]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ν ({y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} ∪ {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖}) := by
      apply measure_mono
      intro y hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      by_contra hc
      have hc' := not_or.mp hc
      have hh : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ ≤ t := le_of_not_gt hc'.1
      have hl : ‖T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y‖ ≤ t := le_of_not_gt hc'.2
      change t < ‖T f y‖ / 2 at hy
      linarith
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add high low)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Infinity ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem operator_infinity_moment_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) {A : ℝ≥0∞}
    (hqbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖T g y‖ₑ ^ q ∂ν) ≤ A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      2 * (A * .ofReal (p / (p - q))) ^ (1 / p) * eLpNorm f (.ofReal p) μ := by
  have hp : 0 < p := hq.trans hqp
  apply OAI.Analysis.Fourier.Restriction.eLpNorm_le_of_half_moment μ ν hf.aestronglyMeasurable (hTm f hf hfi) hp
  have H := power_moment_le_of_tail μ ν hf.norm ((hTm f hf hfi).norm.div_const 2)
    (fun x => norm_nonneg _) (fun y => by positivity) hq hqp (A := A)
  simp only [ofReal_norm] at H
  apply H
  intro t ht
  have hsH : MeasurableSet {x | t < ‖f x‖} := measurableSet_lt measurable_const hf.norm
  have hsL : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hmH : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) := hf.indicator hsH
  have hmL : Measurable (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) := hf.indicator hsL
  have hiH := OAI.Analysis.Fourier.Restriction.integrable_amplitudeHigh hf hfi t
  have hiL := OAI.Analysis.Fourier.Restriction.integrable_amplitudeLow hf hfi t
  have hH := hqbound _ hmH hiH (hfq.indicator hsH)
  have hL := hinf _ hmL hiL t ht (fun x => by
    by_cases hx : ‖f x‖ ≤ t
    · simp [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx]
    · simpa [OAI.Analysis.Fourier.Restriction.amplitudeLow, hx] using ht.le)
  calc
    _ ≤ ν {y | t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖} := by
      apply measure_mono_ae
      filter_upwards [hL] with y hlow
      intro hy
      have he := hadd (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) hiH hiL y
      rw [OAI.Analysis.Fourier.Restriction.amplitudeHigh_add_low] at he
      have hn := norm_add_le (T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y) (T (OAI.Analysis.Fourier.Restriction.amplitudeLow f t) y)
      rw [← he] at hn
      change t < ‖T f y‖ / 2 at hy
      change t < ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖
      linarith
    _ ≤ (∫⁻ y, ‖T (OAI.Analysis.Fourier.Restriction.amplitudeHigh f t) y‖ₑ ^ q ∂ν) / .ofReal t ^ q :=
      OAI.Analysis.Fourier.Restriction.measure_norm_gt_le_moment ν (hTm _ hmH hiH) hq ht
    _ ≤ (A * ∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.amplitudeHigh f t x‖ₑ ^ q ∂μ) / .ofReal t ^ q := by gcongr
    _ = _ := by rw [moment_amplitudeHigh μ hf t hq]; simp only [div_eq_mul_inv]; ring
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Scale ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem moment_le_of_norm_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) {q : ℝ} (hq : 0 < q) {A : ℝ≥0∞}
    (hb : eLpNorm g (.ofReal q) ν ≤ A * eLpNorm f (.ofReal q) μ) :
    (∫⁻ y, ‖g y‖ₑ ^ q ∂ν) ≤ A ^ q * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have H := ENNReal.rpow_le_rpow hb hq.le
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hf.aestronglyMeasurable,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hq hg.aestronglyMeasurable] using H
theorem norm_real_normalized_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M)
    {A N : ℝ≥0∞} (hf : eLpNorm f p μ ≤ A * N) :
    eLpNorm (M⁻¹ • f) p μ ≤ (.ofReal M)⁻¹ * A * N := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hM.le),
    ENNReal.ofReal_inv_of_pos hM]
  exact (mul_le_mul' le_rfl hf).trans_eq (mul_assoc _ _ _).symm
theorem norm_restore_real_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (p : ℝ≥0∞) {M : ℝ} (hM : 0 < M) :
    eLpNorm f p μ = .ofReal M * eLpNorm (M⁻¹ • f) p μ := by
  have he : f = M • (M⁻¹ • f) := by simp [smul_smul, hM.ne']
  conv_lhs => rw [he]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM.le]
public def finiteInterpolationConstant (q₀ p q₁ : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q₀)) + .ofReal (p / (q₁ - p))) ^ (1 / p)
theorem finiteInterpolationConstant_ne_top {q₀ p q₁ : ℝ} (hp : 0 < p) :
    finiteInterpolationConstant q₀ p q₁ ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩))
theorem operator_common_endpoint_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q₀ p q₁ M : ℝ} (hq₀ : 0 < q₀) (h0p : q₀ < p) (hp1 : p < q₁) (hM : 0 < M)
    (hbound₀ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₀) ν ≤ .ofReal M * eLpNorm g (.ofReal q₀) μ)
    (hbound₁ : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q₀) μ →
      MemLp g (.ofReal q₁) μ → eLpNorm (T g) (.ofReal q₁) ν ≤ .ofReal M * eLpNorm g (.ofReal q₁) μ)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf₀ : MemLp f (.ofReal q₀) μ) (hf₁ : MemLp f (.ofReal q₁) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤
      finiteInterpolationConstant q₀ p q₁ * .ofReal M * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => M⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change M⁻¹ • T (fun x => g x + h x) y = M⁻¹ • T g y + M⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hn {q : ℝ} {g : X → ℂ}
      (hb : eLpNorm (T g) (.ofReal q) ν ≤ .ofReal M * eLpNorm g (.ofReal q) μ) :
      eLpNorm (S g) (.ofReal q) ν ≤ 1 * eLpNorm g (.ofReal q) μ := by
    exact (norm_real_normalized_le ν (T g) (.ofReal q) hM hb).trans_eq (by
      rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top])
  have H := operator_two_moment_bound μ ν S hSm hSa hq₀ h0p hp1
    (A := 1) (B := 1)
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        hq₀ (hn (hbound₀ g hg hi h0 h1))))
    (fun g hg hi h0 h1 => by
      simpa only [ENNReal.one_rpow] using (moment_le_of_norm_le μ ν hg (hSm g hg hi)
        (hq₀.trans (h0p.trans hp1)) (hn (hbound₁ g hg hi h0 h1))))
    hf hfi hf₀ hf₁
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hM]
  have H' := mul_le_mul' (le_refl (.ofReal M)) H
  simpa only [S, one_mul, finiteInterpolationConstant] using H'.trans_eq (by ring_nf)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Product ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem observation_norm_le_of_slices {n : ℕ} {u : Space n × ℝ → ℂ}
    (hu : Measurable u) {p : ℝ} (hp : 0 < p) {A : ℝ≥0∞}
    (hbound : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (fun x => u (x,t)) (.ofReal p) volume ≤ A) :
    eLpNorm u (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A := by
  have H : (∫⁻ z, ‖u z‖ₑ ^ p ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A ^ p := by
    rw [OAI.Analysis.Fourier.LocalSmoothing.observationMeasure, lintegral_prod_symm' _ (hu.enorm.pow_const p)]
    calc
      _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, A ^ p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have h := ENNReal.rpow_le_rpow (hbound t ht) hp.le
        have hm : Measurable (fun x : Space n => u (x,t)) :=
          hu.comp (measurable_id.prodMk measurable_const)
        rwa [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hm.aestronglyMeasurable] at h
      _ = _ := by norm_num [Real.volume_Icc]
  have H' := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simpa only [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'
theorem observation_ae_time {n : ℕ} :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, z.2 ∈ Icc (1 : ℝ) 2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Localization ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public noncomputable def torusInput {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : UnitAddTorus (Fin n)) : F :=
  f ((100 : ℝ) • WithLp.toLp 2
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val)
theorem torusInput_coe {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)) :
    torusInput f (fun i => (x i : UnitAddCircle)) = f ((100 : ℝ) • WithLp.toLp 2 x) := by
  have he : (fun i => (x i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm ⟨x, hx⟩ := rfl
  unfold torusInput
  rw [he, MeasurableEquiv.apply_symm_apply]
theorem measurable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f) :
    Measurable (torusInput f) := by
  have hc : Continuous (fun x : Fin n → ℝ => (100 : ℝ) • WithLp.toLp 2 x) := by fun_prop
  exact hf.comp (hc.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).measurable))
theorem integral_torusInput_pairing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : Function.support f ⊆ coordinateCube n 5) (g : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, g x * torusInput f x) = ((100 : ℂ) ^ n)⁻¹ *
      ∫ Y, g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y := by
  rw [UnitAddTorus.integral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) *
      torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    dsimp only
    rw [torusInput_coe f x hx]
  rw [integral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ =>
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hf : f ((100 : ℝ) • WithLp.toLp 2 x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
    have hi := hs hf i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hfx
    exact hx (hsupport hfx))]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • x) =
      (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y) ((100 : ℝ) • x) := by
    have he : (1 / 100 : ℝ) • ((100 : ℝ) • x) = x := by module
    dsimp only
    rw [he]
    rfl
  simp_rw [hpoint]
  have hi := Measure.integral_comp_smul_of_nonneg volume
    (fun Y : EuclideanSpace ℝ (Fin n) => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y)
    (100 : ℝ) (hR := by norm_num)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hi
theorem lintegral_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hs : Function.support f ⊆ coordinateCube n 5) :
    (∫⁻ x, torusInput f x) = ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, f Y := by
  rw [UnitAddTorus.lintegral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    exact torusInput_coe f x hx
  rw [lintegral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hi := hs hx i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setLIntegral_eq_of_support_subset hsupport]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hi := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    (Homeomorph.smulOfNeZero (100 : ℝ) (by norm_num)).toMeasurableEquiv
  change (∫⁻ x, f x ∂Measure.map (fun x => (100 : ℝ) • x) volume) =
    (∫⁻ x, f ((100 : ℝ) • x)) at hi
  change (∫⁻ x, f ((100 : ℝ) • x)) = _
  rw [← hi]
  rw [Measure.map_addHaar_smul volume (by norm_num), lintegral_smul_measure]
  simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]
theorem eLpNorm_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : Measurable f) (hs : Function.support f ⊆ coordinateCube n 5)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (torusInput f) p volume =
      (((100 : ℝ≥0∞) ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop]
  have hsp : Function.support (fun x => ‖f x‖ₑ ^ p.toReal) ⊆ coordinateCube n 5 := by
    intro x hx
    apply hs
    intro hf
    apply hx
    simp [hf, ENNReal.toReal_pos hp hptop]
  have he : (fun x => ‖torusInput f x‖ₑ ^ p.toReal) =
      torusInput (fun x => ‖f x‖ₑ ^ p.toReal) := rfl
  rw [he, lintegral_torusInput _ hsp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
theorem integrable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Measurable f) (hf : Integrable f)
    (hs : Function.support f ⊆ coordinateCube n 5) : Integrable (torusInput f) := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_torusInput f hm hs one_ne_zero ENNReal.one_ne_top]
  apply ENNReal.mul_lt_top
  · norm_num; positivity
  · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top
theorem torusProjection_sub {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    torusProjection X - torusProjection Y = torusProjection (X - Y) := by
  ext i
  simp [torusProjection]
theorem periodicHalfWave_local_comparison {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Measurable f) (hf : Integrable f)
    (hsf : Function.support f ⊆ coordinateCube n 5)
    {h T : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ coordinateCube n (1 / 2)) :
    periodicHalfWave φ h T (torusInput f) (torusProjection ((1 / 100 : ℝ) • X)) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X +
        (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * periodizationError volume φ f h T X := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := volume) hφ hzero hs 0
  have hR := (hb f hf (Filter.Eventually.of_forall fun Y hY => hsf hY)
    X T h hX hT₀ hT₁ hh hh₁).1
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  rw [periodicHalfWave_eq_kernel_integral hs hh T (integrable_torusInput hm hf hsf),
    integral_torusInput_pairing f hsf]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  have hq (Y : EuclideanSpace ℝ (Fin n)) :
      torusProjection ((1 / 100 : ℝ) • X) - torusProjection ((1 / 100 : ℝ) • Y) =
        torusProjection ((1 / 100 : ℝ) • (X - Y)) := by
    rw [torusProjection_sub, smul_sub]
  simp_rw [hq, periodicKernel_eq_kernel_add_remainder hs hφ hzero hh, mul_assoc,
    add_mul]
  rw [integral_const_mul, integral_add hK hR,
    (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2]
  unfold periodizationError
  ring
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Lp ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem lintegral_local_torus_pullback_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ Y in coordinateCube n (1 / 2), g (torusProjection ((1 / 100 : ℝ) • Y))) ≤
      (100 : ℝ≥0∞) ^ n * ∫⁻ x, g x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (coordinateCube n (1 / 2)).indicator (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)))
  have hsF : Function.support F ⊆ coordinateCube n 5 := by
    intro Y hY i
    have hmem : Y ∈ coordinateCube n (1 / 2) := Set.support_indicator_subset hY
    exact (hmem i).trans (by norm_num)
  have hpoint (x : UnitAddTorus (Fin n)) : torusInput F x ≤ g x := by
    let r := WithLp.toLp 2
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val
    have hq : torusProjection r = x := by
      exact (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm_apply_apply x
    change F ((100 : ℝ) • r) ≤ g x
    by_cases hr : (100 : ℝ) • r ∈ coordinateCube n (1 / 2)
    · simp only [F, Set.indicator_of_mem hr]
      have he : (1 / 100 : ℝ) • ((100 : ℝ) • r) = r := by module
      rw [he, hq]
    · simp only [F, Set.indicator_of_notMem hr, zero_le]
  have hi : ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, F Y ≤ ∫⁻ x, g x := by
    rw [← lintegral_torusInput F hsF]
    exact lintegral_mono hpoint
  have hm := mul_le_mul_right hi ((100 : ℝ≥0∞) ^ n)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul] at hm
  simpa only [F, lintegral_indicator (measurableSet_coordinateCube n (1 / 2))] using hm
public noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume
theorem measurable_periodicHalfWave_spacetime {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicSymbol φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold periodicSymbol
    fun_prop
  exact hc.measurable
theorem eLpNorm_local_torus_pullback_le {n : ℕ}
    (g : ℝ × UnitAddTorus (Fin n) → ℂ) (hg : Measurable g)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) p (localSpacetimeMeasure volume) ≤
      ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm g p (periodicSpacetimeMeasure n) := by
  have hpull : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) :=
    hg.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow
  · rw [localSpacetimeMeasure, periodicSpacetimeMeasure,
      lintegral_prod _ (hpull.enorm.pow_const _).aemeasurable,
      lintegral_prod _ (hg.enorm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro T
    exact lintegral_local_torus_pullback_le (fun x => ‖g (T, x)‖ₑ ^ p.toReal)
  · positivity
theorem frequencyHalfWave_local_transfer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := periodizationError_local_bound hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro p hp hptop f hm hf hsupport h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hsAE : ∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5 :=
    Filter.Eventually.of_forall fun Y hY => hsupport hY
  have hfi : Integrable f := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsAE
  let G := fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (torusInput f) q.2
  let E := fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume φ f h q.1 q.2
  have hG : Measurable G := measurable_periodicHalfWave_spacetime φ h (torusInput f)
  have hboth : ∀ᵐ q ∂localSpacetimeMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))),
      q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun T hT =>
        (ae_restrict_mem (measurableSet_coordinateCube _ _)).mono fun X hX => ⟨hT, hX⟩)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =ᵐ[
      localSpacetimeMeasure volume]
      (fun q => G (q.1, torusProjection ((1 / 100 : ℝ) • q.2)) - P * E q) := by
    filter_upwards [hboth] with q hq
    have he := periodicHalfWave_local_comparison hφ hs hzero hm hfi hsupport hh hh₁
      (by linarith [hq.1.1]) hq.1.2 hq.2
    dsimp [G, E, P]
    exact (eq_sub_iff_add_eq.mpr he.symm)
  have hG'm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      G (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) (localSpacetimeMeasure volume) :=
    (hG.comp (measurable_fst.prodMk (continuous_torusProjection.measurable.comp
      ((continuous_const_smul (1 / 100 : ℝ)).measurable.comp measurable_snd)))).aestronglyMeasurable
  have hE'm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => P * E q)
      (localSpacetimeMeasure volume) :=
    (hbound f p hp hf hsAE h hh hh₁).1.aestronglyMeasurable.const_mul P
  rw [eLpNorm_congr_ae heq]
  have hsub := eLpNorm_sub_le (μ := localSpacetimeMeasure volume) hG'm hE'm hp
  refine hsub.trans (add_le_add (eLpNorm_local_torus_pullback_le G hG hp0 hptop) ?_)
  have hmul : eLpNorm (fun q => P * E q) p (localSpacetimeMeasure volume) =
      ENNReal.ofReal ‖P‖ * eLpNorm E p (localSpacetimeMeasure volume) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, ofReal_norm]
    have hpull : ∫⁻ q, ‖P * E q‖ₑ ^ p.toReal ∂localSpacetimeMeasure volume =
        ‖P‖ₑ ^ p.toReal * ∫⁻ q, ‖E q‖ₑ ^ p.toReal ∂localSpacetimeMeasure volume := by
      have : (fun q => ‖P * E q‖ₑ ^ p.toReal) = fun q => ‖P‖ₑ ^ p.toReal * ‖E q‖ₑ ^ p.toReal :=
        funext fun q => by rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
      rw [this, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top)]
    rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hp0 hptop).ne', ENNReal.rpow_one]
  rw [hmul]
  calc
    _ ≤ ENNReal.ofReal ‖P‖ * (ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume) := by
      gcongr
      exact (hbound f p hp hf hsAE h hh hh₁).2
    _ = ENNReal.ofReal (‖P‖ * C * h ^ N) * eLpNorm f p volume := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring
theorem local_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := frequencyHalfWave_local_transfer hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf hsf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hinput : MemLp (torusInput f) p volume := by
    refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_torusInput f hm hsf hp0 hptop]
    exact ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top
  have hscale : ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
      eLpNorm (torusInput f) p volume = eLpNorm f p volume := by
    rw [eLpNorm_torusInput f hm hsf hp0 hptop, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), ENNReal.one_rpow, one_mul]
  calc
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := hb p hp hptop f hm hf hsf h hh hh₁
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          (B * eLpNorm (torusInput f) p volume) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
      gcongr
      exact hper (torusInput f) (measurable_torusInput hm) hinput
    _ = _ := by rw [mul_left_comm _ B, hscale, add_mul]
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Cubes ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
public def translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - integerVector k ∈ coordinateCube n r}
theorem measurableSet_translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (translatedCube n r k) :=
  (measurableSet_coordinateCube n r).preimage (by fun_prop)
theorem exists_translatedCube (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, x ∈ translatedCube n (1 / 2) k := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, ?_⟩
  intro i
  change |x i - (⌊x i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  have h₁ := Int.floor_le (x i + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x i + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem lintegral_le_tsum_translatedCube {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x, u x) ≤ ∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n (1 / 2) k, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n (1 / 2) _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n (1 / 2) k)).aemeasurable]
  apply lintegral_mono
  intro x
  obtain ⟨k, hk⟩ := exists_translatedCube n x
  calc
    u x = (translatedCube n (1 / 2) k).indicator u x := (Set.indicator_of_mem hk _).symm
    _ ≤ ∑' j : Fin n → ℤ, (translatedCube n (1 / 2) j).indicator u x :=
      ENNReal.le_tsum (f := fun j => (translatedCube n (1 / 2) j).indicator u x) k
theorem enlarged_cube_multiplicity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ≥0∞) :
    (∑' k : Fin n → ℤ, (translatedCube n 5 k).indicator (fun _ => a) x) ≤
      (11 : ℝ≥0∞) ^ n * a := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 5) (⌊x i⌋ + 5)
  have hS : ∀ k, x ∈ translatedCube n 5 k → k ∈ S := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hk i
    change |x i - (k i : ℝ)| ≤ 5 at hi
    have hl := Int.floor_le (x i)
    have hu := Int.lt_floor_add_one (x i)
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊x i⌋ : ℝ) - 5 ≤ k i by linarith [abs_le.mp hi])
    · have hh : k i < ⌊x i⌋ + 6 := by
        exact_mod_cast (show (k i : ℝ) < (⌊x i⌋ : ℝ) + 6 by linarith [abs_le.mp hi])
      omega
  have hcard : S.card = 11 ^ n := by
    simp [S, Fintype.card_piFinset, Int.card_Icc, show ∀ z : ℤ, z + 5 + 1 - (z - 5) = 11 by omega]
  rw [tsum_eq_sum (s := S) (fun k hk => Set.indicator_of_notMem (fun hx => hk (hS k hx)) _)]
  calc
    _ ≤ ∑ k ∈ S, a := Finset.sum_le_sum fun k _ => Set.indicator_le_self _ _ x
    _ = (11 : ℝ≥0∞) ^ n * a := by simp [hcard]
theorem tsum_lintegral_enlargedCube_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n 5 k, u x) ≤
      (11 : ℝ≥0∞) ^ n * ∫⁻ x, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n 5 _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n 5 k)).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  exact enlarged_cube_multiplicity x (u x)
public noncomputable def cubeSpacetimeMeasure (n : ℕ) (k : Fin n → ℤ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict (translatedCube n (1 / 2) k))
theorem lintegral_spacetime_le_tsum_cubes {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ q, u q ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, u q ∂cubeSpacetimeMeasure n k := by
  rw [lintegral_prod _ hu.aemeasurable]
  calc
    _ ≤ ∫⁻ T in Set.Icc (1 : ℝ) 2,
        ∑' k : Fin n → ℤ, ∫⁻ X in translatedCube n (1 / 2) k, u (T, X) := by
      apply lintegral_mono
      intro T
      exact lintegral_le_tsum_translatedCube (hu.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      rw [lintegral_tsum]
      · congr 1
        funext k
        exact (lintegral_prod _ hu.aemeasurable).symm
      · intro k
        exact (hu.lintegral_prod_right').aemeasurable
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]
theorem eLpNorm_le_of_cube_bounds {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm u p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm u p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖u q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖u q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_spacetime_le_tsum_cubes (hu.enorm.pow_const _)
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop hu.aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right
        (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  simpa only [mul_assoc] using hroot
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Assembly ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)
theorem frequencyHalfWave_translate {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hf : Integrable f)
    (c X : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (fun Y => f (c + Y)) X =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f (c + X) := by
  have hshift : Integrable (fun Y => f (c + Y)) :=
    (measurePreserving_add_left volume c).integrable_comp_of_integrable hf
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hshift X).2,
    (frequencyHalfWave_eq_integral_kernel hφ hs hh T hf (c + X)).2]
  congr 1
  have hi := (measurePreserving_add_left volume c).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding
    (fun Y => semiclassicalWaveKernel volume φ h T (c + X - Y) * f Y)
  simpa only [add_sub_add_left_eq_sub] using hi
theorem lintegral_translatedCube {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (r : ℝ) (k : Fin n → ℤ) :
    (∫⁻ X in coordinateCube n r, u (integerVector k + X)) =
      ∫⁻ X in translatedCube n r k, u X := by
  have hi := (measurePreserving_add_left volume (integerVector k)).setLIntegral_comp_preimage_emb
    (Homeomorph.addLeft (integerVector k)).measurableEmbedding u (translatedCube n r k)
  have he : (fun X => integerVector k + X) ⁻¹' translatedCube n r k = coordinateCube n r := by
    ext X
    simp [translatedCube, add_sub_cancel_left]
  rw [he] at hi
  exact hi
theorem eLpNorm_spacetime_translate {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2))
      p (localSpacetimeMeasure volume) = eLpNorm u p (cubeSpacetimeMeasure n k) := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2)) :=
    hu.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    localSpacetimeMeasure, cubeSpacetimeMeasure,
    lintegral_prod _ (hm.enorm.pow_const _).aemeasurable,
    lintegral_prod _ (hu.enorm.pow_const _).aemeasurable]
  congr 1
  apply lintegral_congr
  intro T
  exact lintegral_translatedCube (fun X => ‖u (T, X)‖ₑ ^ p.toReal) _ k
public noncomputable def localizedData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (translatedCube n 5 k).indicator f
public noncomputable def centeredData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (coordinateCube n 5).indicator (fun X => f (integerVector k + X))
theorem centeredData_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (X : EuclideanSpace ℝ (Fin n)) :
    centeredData f k X = localizedData f k (integerVector k + X) := by
  classical
  by_cases hx : X ∈ coordinateCube n 5
  · have hy : integerVector k + X ∈ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · have hy : integerVector k + X ∉ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
theorem eLpNorm_centeredData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (centeredData f k) p volume = eLpNorm f p (volume.restrict (translatedCube n 5 k)) := by
  rw [centeredData, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_coordinateCube _ _)]
  have hm : Measurable (fun X => f (integerVector k + X)) := hf.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  congr 1
  exact lintegral_translatedCube (fun x => ‖f x‖ₑ ^ p.toReal) 5 k
public noncomputable def nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊X i + 1 / 2⌋
theorem measurable_nearestCube {n : ℕ} : Measurable (@nearestCube n) := by
  apply measurable_pi_lambda
  intro i
  unfold nearestCube
  fun_prop
theorem mem_nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    X ∈ translatedCube n (1 / 2) (nearestCube X) := by
  intro i
  change |X i - (⌊X i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [Int.floor_le (X i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (X i + 1 / 2)]⟩
public noncomputable def cubeAssembly {n : ℕ}
    (v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ := v (nearestCube q.2) q
theorem measurable_cubeAssembly {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) : Measurable (cubeAssembly v) := by
  classical
  have he : cubeAssembly v = fun q => ∑' k : Fin n → ℤ,
      {q : ℝ × EuclideanSpace ℝ (Fin n) | nearestCube q.2 = k}.indicator (v k) q := by
    funext q
    rw [tsum_eq_single (nearestCube q.2)]
    · simp [cubeAssembly]
    · intro k hk
      exact Set.indicator_of_notMem (by exact Ne.symm hk) _
  rw [he]
  apply Measurable.tsum
  intro k
  exact (hv k).indicator (measurableSet_eq_fun (measurable_nearestCube.comp measurable_snd) measurable_const)
theorem lintegral_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) (s : ℝ) :
    (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ s ∂cubeSpacetimeMeasure n k := by
  let W := fun k : Fin n → ℤ => fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
    {q | q.2 ∈ translatedCube n (1 / 2) k}.indicator (fun q => ‖v k q‖ₑ ^ s) q
  have hW (k) : Measurable (W k) :=
    ((hv k).enorm.pow_const _).indicator ((measurableSet_translatedCube _ _ _).preimage measurable_snd)
  have hp (q : ℝ × EuclideanSpace ℝ (Fin n)) : ‖cubeAssembly v q‖ₑ ^ s ≤ ∑' k, W k q := by
    calc
      _ = W (nearestCube q.2) q := by
        exact (Set.indicator_of_mem (show q ∈ {z : ℝ × EuclideanSpace ℝ (Fin n) |
          z.2 ∈ translatedCube n (1 / 2) (nearestCube q.2)} from mem_nearestCube q.2)
          (fun z => ‖v (nearestCube q.2) z‖ₑ ^ s)).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun k => W k q) _
  apply (lintegral_mono hp).trans
  rw [lintegral_tsum fun k => (hW k).aemeasurable]
  apply le_of_eq
  congr 1
  funext k
  rw [lintegral_prod _ (hW k).aemeasurable]
  change _ = ∫⁻ q, ‖v k q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod
    (volume.restrict (translatedCube n (1 / 2) k))
  rw [lintegral_prod _ ((hv k).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro T
  have he : (fun X => W k (T, X)) = (translatedCube n (1 / 2) k).indicator (fun X => ‖v k (T, X)‖ₑ ^ s) := by
    funext X
    rfl
  rw [he, lintegral_indicator (measurableSet_translatedCube _ _ _)]
theorem eLpNorm_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hv : ∀ k, Measurable (v k))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm (v k) p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm (cubeAssembly v) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_cubeAssembly_le hv _
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop (hv k).aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  simpa only [mul_assoc] using hroot
theorem measurable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) (k : Fin n → ℤ) : Measurable (localizedData f k) :=
  hf.indicator (measurableSet_translatedCube _ _ _)
theorem integrable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) (k : Fin n → ℤ) :
    Integrable (localizedData f k) := by
  have hL : MemLp (localizedData f k) p volume :=
    hf.indicator (measurableSet_translatedCube n 5 k)
  have hvol : volume (translatedCube n 5 k) < ⊤ := by
    have he : volume (translatedCube n 5 k) = volume (coordinateCube n 5) := by
      exact (measurePreserving_sub_right volume (integerVector k)).measure_preimage
        (measurableSet_coordinateCube _ _).nullMeasurableSet
    rw [he, volume_coordinateCube]
    finiteness
  exact integrable_of_memLp_of_ae_support (measurableSet_translatedCube n 5 k) hvol hp hL
    (Filter.Eventually.of_forall fun X hX => Set.support_indicator_subset hX)
public noncomputable def nearWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
  cubeAssembly fun k q => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2
theorem nearWave_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      eLpNorm (nearWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := local_bound_of_periodic_bound hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas (k : Fin n → ℤ) : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2) :=
    measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
      (measurable_localizedData hm k) (integrable_localizedData hp hf k)
  apply eLpNorm_cubeAssembly_le hmeas hm hp0 hptop
  intro k
  have hmc : Measurable (centeredData f k) :=
    (hm.comp (by fun_prop)).indicator (measurableSet_coordinateCube n 5)
  have hpc : MemLp (centeredData f k) p volume := by
    refine ⟨hmc.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_centeredData hm hp0 hptop]
    exact (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  have hc := hb p hp hptop h hh hh₁ B hper (centeredData f k) hmc hpc
    (Set.support_indicator_subset)
  rw [eLpNorm_centeredData hm hp0 hptop] at hc
  rw [← eLpNorm_spacetime_translate (hmeas k) hp0 hptop k]
  convert hc using 1
  congr 1
  funext q
  have he : centeredData f k = fun X => localizedData f k (integerVector k + X) :=
    funext (centeredData_eq f k)
  rw [he]
  exact (frequencyHalfWave_translate hφ.continuous hs hh (integrable_localizedData hp hf k)
    (integerVector k) q.2 q.1).symm
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Wave ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
open OAI.Analysis.Fourier.WavePackets
public def waveKernel {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) (x : Space n) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h t x
theorem continuous_waveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (h t : ℝ) :
    Continuous (waveKernel φ h t) := by
  have hc : Continuous (fun z : ℝ × Space n => OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h z.1 z.2) :=
    OAI.Analysis.Fourier.WavePackets.continuous_semiclassicalWaveKernel_spacetime (E := Space n) (μ := volume) hφ hs h
  have ht : Continuous (fun x : Space n => (t,x)) := continuous_const.prodMk continuous_id
  simpa only [waveKernel, Function.comp_def] using!
    (hc.comp ht).const_mul ((((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹)
theorem frequencyHalfWave_eq_convolveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f = OAI.Analysis.Fourier.SquareFunction.convolveKernel (waveKernel φ h t) f := by
  funext x
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2]
  unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel waveKernel
  simp_rw [smul_eq_mul, ← mul_assoc, mul_comm (f _) (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹,
    mul_assoc, mul_comm (f _) (OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel _ _ _ _ _)]
  rw [integral_const_mul]
theorem frequencyHalfWave_add {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (fun y => f y + g y) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f x + OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t g x := by
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (f + g) x = _
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t (hf.add hg) x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).2]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).1
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).1, mul_add]
theorem measurable_frequencyWave {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) :
    Measurable (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) := by
  have H : Measurable (fun z : ℝ × Space n => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.1 f z.2) :=
    OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime (n := n) hφ hs hh hf hi
  simpa only [Function.comp_def, Prod.swap] using
    H.comp (show Measurable (Prod.swap : Space n × ℝ → ℝ × Space n) from measurable_swap)
theorem halfWave_annularProject {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hφ hs hh]
  exact (mul_assoc _ _ _).symm
theorem frequencyWave_two {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal A * eLpNorm f 2 volume := by
  obtain ⟨A,hA,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hφ hs
  refine ⟨A,hA,?_⟩
  intro h hh f
  have he : (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) =
      fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) z.1 := by
    funext z
    exact congrFun (halfWave_annularProject hφ hs hh f z.2).symm z.1
  rw [he]
  refine ⟨OAI.Analysis.Fourier.LocalSmoothing.memLp_halfWaveIntegral_spacetime_two _, ?_⟩
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral_spacetime_eLpNorm_two]
  exact hbound h hh f 2 (by norm_num) (by norm_num)
theorem frequencyWave_slice_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) (t : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f) p volume ≤
      eLpNorm (waveKernel φ h t) 1 volume * eLpNorm f p volume := by
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh t hi]
  exact OAI.Analysis.Fourier.SquareFunction.eLpNorm_convolveKernel_le (continuous_waveKernel hφ hs h t) hf hp hpt
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularGrid ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff
public def angularGridBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x
theorem contDiff_angularGridBump : ContDiff ℝ ∞ angularGridBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
theorem angularGridBump_nonneg (x : ℝ) : 0 ≤ angularGridBump x := by
  exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
theorem angularGridBump_le_one (x : ℝ) : angularGridBump x ≤ 1 := by
  have := Real.smoothTransition.le_one (x + 1)
  have := Real.smoothTransition.nonneg x
  dsimp [angularGridBump]
  linarith
theorem angularGridBump_eq_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    angularGridBump x = 0 := by
  rcases hx with hx | hx
  · simp only [angularGridBump,
      Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith), sub_self]
  · simp only [angularGridBump,
      Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      Real.smoothTransition.one_of_one_le hx, sub_self]
theorem angularGridBump_ne_zero {x : ℝ} (hx : angularGridBump x ≠ 0) :
    |x| < 1 := by
  by_contra hn
  have hn := le_of_not_gt hn
  exact hx (angularGridBump_eq_zero (by
    rcases le_abs.mp hn with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)))
theorem sum_angularGridBump_range (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, angularGridBump (x - j) =
      Real.smoothTransition (x + 1) - Real.smoothTransition (x - N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, angularGridBump]
    have he : x - (↑(N + 1) : ℝ) + 1 = x - N := by push_cast; ring
    rw [he]
    ring
theorem sum_angularGridBump_fin (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ j : Fin (2 * M + 1), angularGridBump (x - ((j : ℕ) - (M : ℝ))) = 1 := by
  have he (j : ℕ) : x - (j - (M : ℝ)) = (x + M) - j := by ring
  simp_rw [he]
  rw [← Finset.sum_range (fun j : ℕ => angularGridBump (x + M - j)),
    sum_angularGridBump_range]
  have hlo : 1 ≤ x + M + 1 := by have := (abs_le.mp hx).1; linarith
  have hhi : x + M - (↑(2 * M + 1) : ℝ) + 1 ≤ 0 := by
    have := (abs_le.mp hx).2
    push_cast
    linarith
  rw [Real.smoothTransition.one_of_one_le hlo, Real.smoothTransition.zero_of_nonpos hhi]
  norm_num
public def angularGridProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, angularGridBump (x i)
theorem contDiff_angularGridProduct (d : ℕ) :
    ContDiff ℝ ∞ (angularGridProduct (d := d)) := by
  apply contDiff_prod
  intro i _
  exact contDiff_angularGridBump.comp (contDiff_apply ℝ ℝ i)
theorem angularGridProduct_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ angularGridProduct x := Finset.prod_nonneg (fun _ _ => angularGridBump_nonneg _)
theorem angularGridProduct_ne_zero {d : ℕ} {x : Fin d → ℝ}
    (hx : angularGridProduct x ≠ 0) (i : Fin d) : |x i| < 1 := by
  apply angularGridBump_ne_zero
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
theorem sum_angularGridProduct (d M : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ M) :
    ∑ k : Fin d → Fin (2 * M + 1),
      angularGridProduct (fun i => x i - ((k i : ℕ) - (M : ℝ))) = 1 := by
  unfold angularGridProduct
  dsimp only
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * M + 1)) =>
    angularGridBump (x i - ((j : ℕ) - (M : ℝ))))]
  simp_rw [sum_angularGridBump_fin M (hx _)]
  simp
theorem tsupport_angularGridProduct_subset (d : ℕ) :
    tsupport (angularGridProduct (d := d)) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor <;> intro i
  · exact (abs_lt.mp (angularGridProduct_ne_zero hx i)).1.le
  · exact (abs_lt.mp (angularGridProduct_ne_zero hx i)).2.le
theorem hasCompactSupport_angularGridProduct (d : ℕ) :
    HasCompactSupport (angularGridProduct (d := d)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_angularGridProduct_subset d)
public def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊
public def angularGridCenter {d : ℕ} (R γ : ℝ)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) : ℝ :=
  γ * ((k i : ℕ) - (angularGridSize R γ : ℝ))
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d
theorem angularGridCenter_bound {d : ℕ} {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
    |angularGridCenter R γ k i| ≤ R + 1 := by
  have hk : (k i : ℕ) ≤ 2 * angularGridSize R γ := Nat.le_of_lt_succ (k i).isLt
  have hk' : ((k i : ℕ) : ℝ) ≤ 2 * (angularGridSize R γ : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ ((k i : ℕ) : ℝ) := by positivity
  have hd : |((k i : ℕ) : ℝ) - angularGridSize R γ| ≤ angularGridSize R γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hm := mul_le_mul_of_nonneg_left hM hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at hm
  dsimp [angularGridCenter]
  rw [abs_mul, abs_of_pos hγ]
  exact (mul_le_mul_of_nonneg_left hd hγ.le).trans (by linarith)
theorem sum_scaled_angularGridProduct {d : ℕ} {R γ : ℝ} (hγ : 0 < γ)
    {x : Fin d → ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularGridProduct (fun i => (x i - angularGridCenter R γ k i) / γ) = 1 := by
  have he (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
      (x i - angularGridCenter R γ k i) / γ =
        x i / γ - ((k i : ℕ) - (angularGridSize R γ : ℝ)) := by
    dsimp [angularGridCenter]
    field_simp
  simp_rw [he]
  apply sum_angularGridProduct
  intro i
  rw [abs_div, abs_of_pos hγ]
  exact (div_le_div_of_nonneg_right (hx i) hγ.le).trans (Nat.le_ceil _)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.LinearKernel ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PeriodicKernel ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicKernelCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
public noncomputable def torusRepresentative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val
theorem measurable_torusRepresentative {n : ℕ} : Measurable (@torusRepresentative n) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).measurable)
theorem torusProjection_representative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusProjection (torusRepresentative x) = x := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).symm
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x) = x
  exact MeasurableEquiv.symm_apply_apply _ x
public noncomputable def latticePeriodization {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (integerVector k + torusRepresentative x)
theorem measurable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) : Measurable (latticePeriodization K) := by
  apply Measurable.tsum
  intro k
  exact hK.comp (measurable_const.add measurable_torusRepresentative)
theorem latticePeriodization_projection {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    latticePeriodization K (torusProjection x) = ∑' k : Fin n → ℤ, K (integerVector k + x) := by
  obtain ⟨k, hk⟩ := torusProjection_fiber (torusProjection_representative (torusProjection x))
  unfold latticePeriodization
  rw [hk, lattice_sum_periodic]
theorem eLpNorm_latticePeriodization_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) :
    eLpNorm (latticePeriodization K) 1 volume ≤ eLpNorm K 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm, lintegral_torus_eq_unitCell,
    lintegral_eq_tsum_unitCell]
  simp_rw [latticePeriodization_projection]
  calc
    _ ≤ ∫⁻ x in unitCell n, ∑' k : Fin n → ℤ, ‖K (integerVector k + x)‖ₑ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := by
      rw [lintegral_tsum]
      intro k
      exact (hK.enorm.comp (measurable_const.add measurable_id)).aemeasurable
theorem integrable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) (hi : Integrable K) : Integrable (latticePeriodization K) := by
  apply memLp_one_iff_integrable.mp
  exact ⟨(measurable_latticePeriodization hK).aestronglyMeasurable,
    (eLpNorm_latticePeriodization_le hK).trans_lt (memLp_one_iff_integrable.mpr hi).eLpNorm_lt_top⟩
theorem eLpNorm_periodized_convolution_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume := by
  have : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant :=
    ⟨by
      have h1 : Measure.map Neg.neg (volume : Measure (AddCircle (1 : ℝ))) = volume :=
        Measure.map_neg_eq_self _
      exact (Measure.pi_map_pi fun _ => measurable_neg.aemeasurable).trans (by simp [h1]; rfl)⟩
  exact (eLpNorm_complexConvolution_le_of_measurable (measurable_latticePeriodization hK) hf hp hp_top).trans
    (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)
theorem enorm_complexConvolution_le_of_enorm_bound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {k f : G → ℂ} (hk : Measurable k) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) (x : G) :
    ‖complexConvolution k f μ x‖ₑ ≤ eLpNorm k 1 μ * B := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * B ∂μ := lintegral_mono fun y => by
      rw [enorm_mul]
      exact mul_le_mul' le_rfl (hf (x - y))
    _ = _ := lintegral_mul_const B hk.enorm
theorem eLpNorm_periodized_convolution_top_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K)
    {f : UnitAddTorus (Fin n) → ℂ} (hfm : Measurable f) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) ∞ volume ≤
      eLpNorm K 1 volume * B := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact Filter.Eventually.of_forall fun x =>
    (enorm_complexConvolution_le_of_enorm_bound (measurable_latticePeriodization hK) hf x).trans
      (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorMultiplier ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable local instance sectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance sectorTorusNegInvariant (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq
public noncomputable def periodicSchwartzKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (periodicSchwartzSymbol hs hφ hz hh T)
theorem periodicHalfWave_eq_periodized_convolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) :
    periodicHalfWave φ h T f = complexConvolution
      (latticePeriodization (periodicSchwartzKernel hs hφ hz hh T)) f volume := by
  let K : EuclideanSpace ℝ (Fin n) → ℂ := periodicSchwartzKernel hs hφ hz hh T
  have hk (z : UnitAddTorus (Fin n)) : periodicKernel φ h T z =
      ((100 : ℂ) ^ n)⁻¹ * latticePeriodization K z := by
    obtain ⟨y, rfl⟩ := torusProjection_surjective z
    rw [periodicKernel_eq_inverseSymbol_sum hs hφ hz hh, latticePeriodization_projection,
      tsum_mul_left]
    rfl
  funext x
  rw [periodicHalfWave_eq_kernel_integral hs hh T hf]
  simp_rw [hk, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  change (∫ y, latticePeriodization K (x - y) * f y) =
    ∫ y, latticePeriodization K y * f (x - y)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y => latticePeriodization K y * f (x - y)) volume x
theorem periodicSchwartzSymbol_zero_kernel_norm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (periodicSchwartzKernel hs hφ hz hh 0) 1 volume =
      eLpNorm (𝓕⁻ φ) 1 volume := by
  let a := h * (2 * Real.pi / 100)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n)) (Units.mk0 a ha)
  have he : (periodicSchwartzSymbol hs hφ hz hh 0 : EuclideanSpace ℝ (Fin n) → ℂ) = φ ∘ A := by
    funext ξ
    change waveAmplitude φ h 0 (a • ξ) = φ (a • ξ)
    simp [waveAmplitude]
  have hi : Measurable (𝓕⁻ φ) := by
    have heq : ((𝓕⁻ (hs.toSchwartzMap hφ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φ := by
      rw [SchwartzMap.fourierInv_coe]
      rfl
    rw [← heq]
    exact (𝓕⁻ (hs.toSchwartzMap hφ)).continuous.measurable
  unfold periodicSchwartzKernel
  rw [SchwartzMap.fourierInv_coe, he]
  exact eLpNorm_fourierInv_comp_linearEquiv A φ hi
theorem periodic_cutoff_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (periodicHalfWave φ h 0 f) p volume ≤
      eLpNorm (𝓕⁻ φ) 1 volume * eLpNorm f p volume := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have hb := eLpNorm_periodized_convolution_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hp hp_top
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at hb
theorem periodic_cutoff_top_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {B : ℝ≥0∞}
    (hb : ∀ x, ‖f x‖ₑ ≤ B) :
    eLpNorm (periodicHalfWave φ h 0 f) ⊤ volume ≤ eLpNorm (𝓕⁻ φ) 1 volume * B := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have he := eLpNorm_periodized_convolution_top_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hb
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at he
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.UniformSectorKernel ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff RealInnerProductSpace
theorem fourierInv_eq_normalized_angularInverse {n : ℕ} (φ : Space n → ℂ) (x : Space n) :
    𝓕⁻ φ x = ((2 * Real.pi) ^ n) • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ ((2 * Real.pi) • x) := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by positivity)), one_smul,
    Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, Complex.ofReal_mul]
  rw [real_inner_comm ξ x]
  congr 2
  ring
theorem eLpNorm_fourierInv_eq_angularInverse {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) : eLpNorm (𝓕⁻ φ) 1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  let h : ℝ := (2 * Real.pi)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 𝓕⁻ φ = fun x => (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) := by
    funext x
    rw [fourierInv_eq_normalized_angularInverse]
    simp only [h, inv_pow, inv_inv]
  rw [he]
  exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_normalized_dilate_one _
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).measurable hh
theorem uniform_linearly_rescaled_inverse_kernel_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      eLpNorm (𝓕⁻ (fun ξ => a (q, A ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A
  let φ : Space n → ℂ := fun ξ => a (q, ξ)
  have hcont : ContDiff ℝ ∞ φ := ha.comp (contDiff_const.prodMk contDiff_id)
  have hcompact : HasCompactSupport φ := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a (continuous_const.prodMk continuous_id) hξ)).2
  have hφint : Integrable φ := hcont.continuous.integrable_of_hasCompactSupport hcompact
  have hmeas : Measurable (𝓕⁻ φ) := by
    have he : ((𝓕⁻ (hcompact.toSchwartzMap hcont) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
        𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
    rw [← he]
    exact (𝓕⁻ (hcompact.toSchwartzMap hcont)).continuous.measurable
  change eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume ≤ ENNReal.ofReal C
  rw [eLpNorm_fourierInv_comp_linearEquiv A φ hmeas, eLpNorm_fourierInv_eq_angularInverse hφint]
  exact (hc q hq).2
section Periodic
noncomputable local instance uniformSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance uniformSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance uniformSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem uniform_linearly_rescaled_periodic_cutoff_bound {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    (hzero : (0 : Space n) ∉ S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ A : Space n ≃L[ℝ] Space n,
      ∀ h : ℝ, 0 < h → ∀ f : UnitAddTorus (Fin n) → ℂ, Measurable f → Integrable f →
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          eLpNorm (periodicHalfWave (fun ξ => a (q, A ξ)) h 0 f) p volume ≤
            ENNReal.ofReal C * eLpNorm f p volume) ∧
        (∀ B : ℝ≥0∞, (∀ x, ‖f x‖ₑ ≤ B) →
          eLpNorm (periodicHalfWave (fun ξ => a (q, A ξ)) h 0 f) ⊤ volume ≤
            ENNReal.ofReal C * B) := by
  obtain ⟨C, hC, hc⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq A h hh f hf hfi
  have hcomp : Continuous (fun ξ : Space n => (q, A ξ)) := continuous_const.prodMk A.continuous
  have hdiff : ContDiff ℝ ∞ (fun ξ : Space n => a (q, A ξ)) :=
    ha.comp (contDiff_const.prodMk A.contDiff)
  have hcompact : HasCompactSupport (fun ξ : Space n => a (q, A ξ)) := by
    apply (hS.image A.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ⟨A ξ, (hs (tsupport_comp_subset_preimage a hcomp hξ)).2, A.symm_apply_apply ξ⟩
  have hz : (0 : Space n) ∉ tsupport (fun ξ : Space n => a (q, A ξ)) := by
    intro h0
    have hzS := (hs (tsupport_comp_subset_preimage a hcomp h0)).2
    exact hzero (by simpa using hzS)
  constructor
  · intro p hp hptop
    exact (periodic_cutoff_norm_bound hcompact hdiff hz hh hf hfi hp hptop).trans
      (mul_le_mul' (hc q hq A) le_rfl)
  · intro B hB
    exact (periodic_cutoff_top_norm_bound hcompact hdiff hz hh hf hfi hB).trans
      (mul_le_mul' (hc q hq A) le_rfl)
end Periodic
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularRescaling ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
public def angularChartRescale {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases (ξ 0) (fun i => γ * ξ i.succ + c i * ξ 0))
@[simp] theorem angularChartRescale_zero {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) : angularChartRescale γ c ξ 0 = ξ 0 := rfl
@[simp] theorem angularChartRescale_succ {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d + 1)) (i : Fin d) :
    angularChartRescale γ c ξ i.succ = γ * ξ i.succ + c i * ξ 0 := by
  simp [angularChartRescale]
theorem contDiff_angularChartRescale (d : ℕ) :
    ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
      angularChartRescale q.1.1 q.1.2 q.2) := by
  have heval (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun ξ : Space (d + 1) => ξ j) := by
    fun_prop
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [angularChartRescale_zero, Function.comp_def] using
      ((heval 0).comp contDiff_snd :
        ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d + 1) => q.2 0))
  · simp only [angularChartRescale_succ]
    exact (contDiff_fst.fst.mul ((heval j.succ).comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd).mul
        ((heval 0).comp contDiff_snd))
public def angularChartLinearEquiv {d : ℕ} (γ : ℝ) (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := angularChartRescale γ c
    invFun := angularChartRescale γ⁻¹ (fun i => -γ⁻¹ * c i)
    map_add' := by
      intro x y
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.add_apply]
        ring
    map_smul' := by
      intro r x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring
    right_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [angularChartRescale_succ, angularChartRescale_zero]
        field_simp
        ring }
public def angularChartFamily {d : ℕ} (b : Space (d + 1) → ℂ)
    (q : (ℝ × (Fin d → ℝ)) × Space (d + 1)) : ℂ :=
  b (angularChartRescale q.1.1 q.1.2 q.2) *
    (angularGridProduct (fun i => q.2 i.succ / q.2 0) : ℂ)
public def angularChartSymbol {d : ℕ} (b : Space (d + 1) → ℂ)
    (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d + 1)) : ℂ :=
  b ξ * (angularGridProduct (fun i => (ξ i.succ / ξ 0 - c i) / γ) : ℂ)
theorem contDiff_angularChartFamily {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ContDiff ℝ ∞ (angularChartFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 0 = 0
  · have hnot : angularChartRescale q.1.1 q.1.2 q.2 ∉ tsupport b := by
      intro hm
      have := hs _ hm
      simp only [angularChartRescale_zero, hq] at this
      linarith
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (Fin d → ℝ)) × Space (d + 1) => (0 : ℂ)) q).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (contDiff_angularChartRescale d).continuous.continuousAt] with p hp
    change b (angularChartRescale p.1.1 p.1.2 p.2) = 0 at hp
    simp only [angularChartFamily, hp, zero_mul]
  · apply (hb.comp (contDiff_angularChartRescale d)).contDiffAt.mul
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp
    apply (contDiff_angularGridProduct d).contDiffAt.comp
    apply contDiffAt_pi.mpr
    intro i
    have hi : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 i.succ) q := by fun_prop
    have h0 : ContDiffAt ℝ ∞ (fun p : (ℝ × (Fin d → ℝ)) × Space (d + 1) =>
        p.2 0) q := by fun_prop
    exact hi.div h0 hq
theorem angularChartFamily_common_support {d : ℕ} {b : Space (d + 1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (angularChartFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) := by
  have hc : IsClosed (WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)) :=
    (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ))).isClosed
  apply closure_minimal _ (isClosed_univ.prod hc)
  rintro ⟨q, ξ⟩ hξ
  have hb : b (angularChartRescale q.1 q.2 ξ) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hg : angularGridProduct (fun i => ξ i.succ / ξ 0) ≠ 0 := by
    intro hz
    exact hξ (by simp [angularChartFamily, hz])
  have hslab : ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by simpa using hs _ (subset_tsupport b hb)
  have h0 : |ξ 0| ≤ B := hslab.2
  refine ⟨Set.mem_univ _, ξ.ofLp, ?_, by simp⟩
  have hall (i : Fin (d + 1)) : |ξ i| ≤ B := by
    refine Fin.cases h0 (fun j => ?_) i
    have hratio := (angularGridProduct_ne_zero hg j).le
    rw [abs_div] at hratio
    have habs : 0 < |ξ 0| := abs_pos.mpr hslab.1
    exact ((div_le_iff₀ habs).mp hratio).trans (by simpa using h0)
  exact ⟨fun i => (abs_le.mp (hall i)).1, fun i => (abs_le.mp (hall i)).2⟩
theorem angularChartSymbol_eq_rescaled {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    angularChartSymbol b γ c = fun ξ =>
      angularChartFamily b ((γ, c), (angularChartLinearEquiv γ hγ c).symm ξ) := by
  funext ξ
  let A := angularChartLinearEquiv γ hγ c
  have hA : angularChartRescale γ c (A.symm ξ) = ξ := A.apply_symm_apply ξ
  change b ξ * _ = b (angularChartRescale γ c (A.symm ξ)) * _
  rw [hA]
  by_cases hξ : ξ 0 = 0
  · simp [hb0 ξ hξ]
  · congr 2
    congr 1
    funext i
    change (ξ i.succ / ξ 0 - c i) / γ =
      (γ⁻¹ * ξ i.succ + (-γ⁻¹ * c i) * ξ 0) / ξ 0
    field_simp
    ring
theorem uniform_angularChartSymbol_kernel {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) →
      MeasureTheory.eLpNorm (𝓕⁻ (angularChartSymbol b γ c)) 1 MeasureTheory.volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    refine ⟨ne_of_gt (ha.trans_le (hs ξ hξ)), ?_⟩
    have hcoord : |ξ 0| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    exact hcoord.trans (hbound ξ hξ)
  let K : Set (ℝ × (Fin d → ℝ)) := Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R)
  let S : Set (Space (d + 1)) :=
    WithLp.toLp 2 '' Icc (fun _ : Fin (d + 1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC, hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS
    (contDiff_angularChartFamily hb ha hs) (angularChartFamily_common_support hslab)
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγ1 c hcR
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have hh := hs ξ (subset_tsupport b hn)
    rw [hξ] at hh
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ.ne' c]
  apply hkernel (γ, c)
  exact ⟨⟨hγ.le, hγ1⟩, ⟨fun i => (abs_le.mp (hcR i)).1, fun i => (abs_le.mp (hcR i)).2⟩⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularChart ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology ENNReal FourierTransform
theorem tsupport_angularChartSymbol_subset {d : ℕ}
    (b : Space (d + 1) → ℂ) (γ : ℝ) (c : Fin d → ℝ) :
    tsupport (angularChartSymbol b γ c) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport b)
  intro ξ hξ
  apply subset_tsupport b
  intro hz
  exact hξ (by simp [angularChartSymbol, hz])
theorem contDiff_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) :
    ContDiff ℝ ∞ (angularChartSymbol b γ c) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hn
    have h := hs ξ (subset_tsupport b hn)
    rw [hξ] at h
    linarith
  rw [angularChartSymbol_eq_rescaled hb0 hγ c]
  exact (contDiff_angularChartFamily hb ha hs).comp
    (contDiff_const.prodMk (angularChartLinearEquiv γ hγ c).symm.contDiff)
theorem angularChartSymbol_narrow {d : ℕ} {b : Space (d + 1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin d → ℝ) {ξ : Space (d + 1)}
    (hξ : ξ ∈ tsupport (angularChartSymbol b γ c)) (i : Fin d) :
    |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0 := by
  have hclosed : IsClosed {η : Space (d + 1) | |η i.succ - c i * η 0| ≤ γ * η 0} := by
    apply isClosed_le <;> fun_prop
  apply closure_minimal ?_ hclosed hξ
  intro η hη
  have hb : b η ≠ 0 := by intro hz; exact hη (by simp [angularChartSymbol, hz])
  have h0 : 0 < η 0 := ha.trans_le (hs η (subset_tsupport b hb))
  have hg : angularGridProduct (fun j => (η j.succ / η 0 - c j) / γ) ≠ 0 := by
    intro hz
    exact hη (by simp [angularChartSymbol, hz])
  have hi := (angularGridProduct_ne_zero hg i).le
  rw [abs_div, abs_of_pos hγ] at hi
  have hi' : |η i.succ / η 0 - c i| ≤ γ := by
    simpa only [one_mul] using (div_le_iff₀ hγ).mp hi
  have he : η i.succ - c i * η 0 = (η i.succ / η 0 - c i) * η 0 := by
    field_simp
  change |η i.succ - c i * η 0| ≤ γ * η 0
  rw [he, abs_mul, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right hi' h0.le
theorem sum_angularChartSymbol {d : ℕ} {b : Space (d + 1) → ℂ}
    {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R) :
    (fun ξ => ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularChartSymbol b γ (angularGridCenter R γ k) ξ) = b := by
  funext ξ
  by_cases hb : b ξ = 0
  · simp [angularChartSymbol, hb]
  · have hp := sum_scaled_angularGridProduct hγ (hR ξ (subset_tsupport b hb))
    simp only [angularChartSymbol, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [hp]
    simp
theorem angular_chart_partition {d : ℕ} {b : Space (d + 1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      let I := Fin d → Fin (2 * angularGridSize R γ + 1)
      let φ := fun k : I => angularChartSymbol b γ (angularGridCenter R γ k)
      (Fintype.card I : ℝ) ≤ ((2 * R + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : I, φ k ξ) = b ∧
      ∀ k : I, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧
        tsupport (φ k) ⊆ tsupport b ∧
        MeasureTheory.eLpNorm (𝓕⁻ (φ k)) 1 MeasureTheory.volume ≤ ENNReal.ofReal C ∧
        ∀ ξ ∈ tsupport (φ k), ∀ i : Fin d,
          |ξ i.succ - angularGridCenter R γ k i * ξ 0| ≤ γ * ξ 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let R := B / a
  have hR : 0 ≤ R := div_nonneg hB.le ha.le
  have hratio : ∀ ξ ∈ tsupport b, ∀ i : Fin d, |ξ i.succ / ξ 0| ≤ R := by
    intro ξ hξ i
    have h0 : 0 < ξ 0 := ha.trans_le (hs ξ hξ)
    have hi : |ξ i.succ| ≤ B := by
      have hh : |ξ i.succ| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i.succ
      exact hh.trans (hbound ξ hξ)
    rw [abs_div, abs_of_pos h0]
    exact div_le_div₀ hB.le hi ha (hs ξ hξ)
  obtain ⟨C, hC, hk⟩ := uniform_angularChartSymbol_kernel hb hc ha hs (R + 1)
  refine ⟨R, C, hR, hC, ?_⟩
  intro γ hγ hγ1
  dsimp only
  refine ⟨angularGrid_card_bound d hR hγ hγ1, sum_angularChartSymbol hγ hratio, ?_⟩
  intro k
  refine ⟨contDiff_angularChartSymbol hb ha hs hγ.ne' _, ?_,
    tsupport_angularChartSymbol_subset _ _ _, ?_, ?_⟩
  · exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset _ _ _)
  · exact hk γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k)
  · exact fun ξ hξ i => angularChartSymbol_narrow ha hs hγ _ hξ i
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularAtlas ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set
open scoped ContDiff Manifold
theorem exists_positive_axis_rotation {d : ℕ} {ξ : Space (d + 1)} (hξ : ξ ≠ 0) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), 0 < R ξ 0 := by
  let e : Space (d + 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖ξ‖ = ‖‖ξ‖ • e‖ := by simp [norm_smul, he]
  let R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
    Submodule.reflection (ℝ ∙ (ξ - ‖ξ‖ • e))ᗮ
  have hR : R ξ = ‖ξ‖ • e := Submodule.reflection_sub hn
  refine ⟨R, ?_⟩
  rw [hR]
  simpa [e] using norm_pos_iff.mpr hξ
theorem compact_positive_axis_lower_bound {d : ℕ} {b : Space (d + 1) → ℂ}
    (hc : HasCompactSupport b) (hp : ∀ ξ ∈ tsupport b, 0 < ξ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ ξ ∈ tsupport b, a ≤ ξ 0 := by
  by_cases hne : (tsupport b).Nonempty
  · have he : ContinuousOn (fun ξ : Space (d + 1) => ξ 0) (tsupport b) := by
      fun_prop
    obtain ⟨ξ, hξ, hmin⟩ := hc.exists_isMinOn hne he
    exact ⟨ξ 0, hp ξ hξ, hmin⟩
  · exact ⟨1, by norm_num, fun ξ hξ => False.elim (hne ⟨ξ, hξ⟩)⟩
theorem finite_angular_atlas {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ s : Finset (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
      ∃ b : s → Space (d + 1) → ℂ, ∃ a : s → ℝ,
      (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        0 < a i ∧ (∀ ξ ∈ tsupport (b i), a i ≤ ξ 0) ∧
        tsupport (fun ξ => b i (i.val ξ)) ⊆ tsupport φ) ∧
      (fun ξ => ∑ i : s, b i (i.val ξ)) = φ := by
  classical
  let U := fun R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) =>
    {ξ : Space (d + 1) | 0 < R ξ 0}
  have hU : ∀ R, IsOpen (U R) := by
    intro R
    apply isOpen_lt continuous_const
    fun_prop
  have hcover : tsupport φ ⊆ ⋃ R, U R := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro he; subst ξ; exact hz hξ
    obtain ⟨R, hR⟩ := exists_positive_axis_rotation hξ0
    exact mem_iUnion.mpr ⟨R, hR⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU hcover
  have hcover' : tsupport φ ⊆ ⋃ i : s, U i.val := by
    intro ξ hξ
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hs hξ)
    obtain ⟨hRs, hξR⟩ := mem_iUnion.mp hR
    exact mem_iUnion.mpr ⟨⟨R, hRs⟩, hξR⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, Space (d + 1))) (isClosed_tsupport φ) (fun i : s => U i.val)
      (fun i => hU i.val) hcover'
  let g : s → Space (d + 1) → ℂ := fun i ξ => (ρ i ξ : ℂ) * φ ξ
  have hg (i : s) : ContDiff ℝ ∞ (g i) := by
    have hr : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.mp (ρ i).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp hr).mul hφ
  have hgc (i : s) : HasCompactSupport (g i) := hc.mul_left
  have hgφ (i : s) : tsupport (g i) ⊆ tsupport φ := tsupport_mul_subset_right
  have hgU (i : s) : tsupport (g i) ⊆ U i.val := by
    apply Set.Subset.trans ?_ (hρ i)
    apply closure_minimal _ (isClosed_tsupport (ρ i))
    intro ξ hξ
    apply subset_tsupport (ρ i)
    intro he
    exact hξ (by simp [g, he])
  let b : s → Space (d + 1) → ℂ := fun i ξ => g i (i.val.symm ξ)
  have hbc (i : s) : HasCompactSupport (b i) :=
    (hgc i).comp_homeomorph i.val.symm.toHomeomorph
  have hbp (i : s) : ∀ ξ ∈ tsupport (b i), 0 < ξ 0 := by
    intro ξ hξ
    have hgξ : i.val.symm ξ ∈ tsupport (g i) :=
      tsupport_comp_subset_preimage (g i) i.val.symm.continuous hξ
    have ht := hgU i hgξ
    change 0 < i.val (i.val.symm ξ) 0 at ht
    simpa using ht
  choose a ha hamin using fun i => compact_positive_axis_lower_bound (hbc i) (hbp i)
  refine ⟨s, b, a, ?_, ?_⟩
  · intro i
    refine ⟨(hg i).comp i.val.symm.contDiff, hbc i, ha i, hamin i, ?_⟩
    have he : (fun ξ => b i (i.val ξ)) = g i := by
      funext ξ
      simp [b]
    rw [he]
    exact hgφ i
  · funext ξ
    change (∑ i : s, (ρ i (i.val.symm (i.val ξ)) : ℂ) *
      φ (i.val.symm (i.val ξ))) = φ ξ
    simp only [LinearIsometryEquiv.symm_apply_apply, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    · have hsum := ρ.sum_eq_one (subset_tsupport φ hξ)
      rw [finsum_eq_sum_of_fintype] at hsum
      rw [hsum]
      simp
end OAI.Analysis.Fourier.WavePackets
end
end

-- Lean 4.33 compatibility: Quaternion component simp lemmas (scoped/non-simp in 4.33)
namespace OAI.QCompat
open _root_.Quaternion
@[simp] theorem re_zero : (0 : _root_.Quaternion ℝ).re = 0 := rfl
@[simp] theorem imI_zero : (0 : _root_.Quaternion ℝ).imI = 0 := rfl
@[simp] theorem imJ_zero : (0 : _root_.Quaternion ℝ).imJ = 0 := rfl
@[simp] theorem imK_zero : (0 : _root_.Quaternion ℝ).imK = 0 := rfl
@[simp] theorem re_one : (1 : _root_.Quaternion ℝ).re = 1 := rfl
@[simp] theorem imI_one : (1 : _root_.Quaternion ℝ).imI = 0 := rfl
@[simp] theorem imJ_one : (1 : _root_.Quaternion ℝ).imJ = 0 := rfl
@[simp] theorem imK_one : (1 : _root_.Quaternion ℝ).imK = 0 := rfl
@[simp] theorem re_mul (a b : _root_.Quaternion ℝ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := _root_.Quaternion.re_mul a b
@[simp] theorem imI_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := _root_.Quaternion.imI_mul a b
@[simp] theorem imJ_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := _root_.Quaternion.imJ_mul a b
@[simp] theorem imK_mul (a b : _root_.Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := _root_.Quaternion.imK_mul a b
@[simp] theorem re_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).re = s * a.re := _root_.Quaternion.re_smul a s
@[simp] theorem imI_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imI = s * a.imI := _root_.Quaternion.imI_smul a s
@[simp] theorem imJ_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imJ = s * a.imJ := _root_.Quaternion.imJ_smul a s
@[simp] theorem imK_smul (s : ℝ) (a : _root_.Quaternion ℝ) : (s • a).imK = s * a.imK := _root_.Quaternion.imK_smul a s
public def mkQ (r i j k : ℝ) : _root_.Quaternion ℝ := ⟨r, i, j, k⟩
@[simp] theorem re_mkQ (r i j k : ℝ) : (mkQ r i j k).re = r := rfl
@[simp] theorem imI_mkQ (r i j k : ℝ) : (mkQ r i j k).imI = i := rfl
@[simp] theorem imJ_mkQ (r i j k : ℝ) : (mkQ r i j k).imJ = j := rfl
@[simp] theorem imK_mkQ (r i j k : ℝ) : (mkQ r i j k).imK = k := rfl
end OAI.QCompat

-- === MOD: OAI.Analysis.Calculus.Quaternion.Algebra ===
section
namespace OAI.Analysis.Calculus.Quaternion
open scoped Matrix
noncomputable section
public abbrev Q := Quaternion ℝ
public def gradientMap {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) (a : m) : Q := ∑ α, ξ (a, α) • e α
public def hessianMap {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) : Matrix m m Q :=
  fun a b => ∑ α, ∑ β, H (a, α) (b, β) • (e α * star (e β))
public def outer {m : Type*} (g : m → Q) : Matrix m m Q :=
  fun a b => g a * star (g b)
private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
private theorem coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Q) = ∑ i ∈ t, (f i : Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Quaternion.coe_add]
public def fourSlots : Fin 4 → Q := ![1, OAI.QCompat.mkQ 0 1 0 0, OAI.QCompat.mkQ 0 0 1 0, OAI.QCompat.mkQ 0 0 0 1]
public def threeSlots : Fin 3 → Q := ![1, OAI.QCompat.mkQ 0 1 0 0, OAI.QCompat.mkQ 0 0 1 0]
private theorem re_mul_star_q (a b : Q) :
    (a * star b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [_root_.Quaternion.re_mul]
  simp only [_root_.Quaternion.re_star, _root_.Quaternion.imI_star,
    _root_.Quaternion.imJ_star, _root_.Quaternion.imK_star]
  ring
theorem fourSlots_orthonormal (α β : Fin 4) :
    (fourSlots α * star (fourSlots β)).re = if α = β then 1 else 0 := by
  rw [re_mul_star_q]
  fin_cases α <;> fin_cases β <;>
    simp [fourSlots]
theorem threeSlots_orthonormal (α β : Fin 3) :
    (threeSlots α * star (threeSlots β)).re = if α = β then 1 else 0 := by
  rw [re_mul_star_q]
  fin_cases α <;> fin_cases β <;>
    simp [threeSlots]
theorem gradientMap_threeSlots {m : Type*} (ξ : m × Fin 3 → ℝ) (a : m) :
    gradientMap threeSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), 0⟩ := by
  ext <;> simp [gradientMap, threeSlots, Fin.sum_univ_three]
theorem gradientMap_fourSlots {m : Type*} (ξ : m × Fin 4 → ℝ) (a : m) :
    gradientMap fourSlots ξ a = ⟨ξ (a, 0), ξ (a, 1), ξ (a, 2), ξ (a, 3)⟩ := by
  ext <;> simp [gradientMap, fourSlots, Fin.sum_univ_four]
theorem gradientMap_threeSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) threeSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_threeSlots, gradientMap_threeSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
theorem gradientMap_fourSlots_injective {m : Type*} :
    Function.Injective (gradientMap (m := m) fourSlots) := by
  intro ξ η h
  funext ⟨a, α⟩
  have ha := congrFun h a
  rw [gradientMap_fourSlots, gradientMap_fourSlots] at ha
  fin_cases α
  · exact congrArg (fun q : Q => q.re) ha
  · exact congrArg (fun q : Q => q.imI) ha
  · exact congrArg (fun q : Q => q.imJ) ha
  · exact congrArg (fun q : Q => q.imK) ha
theorem hessianMap_diagonal_re {m s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (a : m) :
    (hessianMap e H a a).re = ∑ α, H (a, α) (a, α) := by
  simp only [hessianMap, re_sum, Quaternion.re_smul, smul_eq_mul, he]
  simp
theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]
theorem outer_eq_zero_iff {m : Type*} (g : m → Q) : outer g = 0 ↔ g = 0 := by
  constructor
  · intro h
    funext a
    have ha : g a * star (g a) = 0 := congrFun (congrFun h a) a
    rcases mul_eq_zero.mp ha with hg | hg
    · exact hg
    · simpa using congrArg star hg
  · rintro rfl
    apply Matrix.ext
    intro a b
    simp [outer]
theorem hessianMap_isHermitian {m s : Type*} [Fintype s] (e : s → Q)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    (hessianMap e H).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, hessianMap, star_sum,
    Quaternion.star_smul, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [hH.apply]
theorem hessianMap_trace {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    Matrix.trace (hessianMap e H) = ((Matrix.trace H : ℝ) : Q) := by
  have hd (a : m) : hessianMap e H a a =
      ((∑ α, H (a, α) (a, α) : ℝ) : Q) := by
    have hh := (hessianMap_isHermitian e H hH).apply a a
    rw [Quaternion.star_eq_self] at hh
    rw [hh, hessianMap_diagonal_re e he]
  simp only [Matrix.trace, Matrix.diag, hd, Fintype.sum_prod_type]
  rw [coe_sum]
theorem hessianMap_rankOne {m s : Type*} [Fintype s] (e : s → Q)
    (ξ : m × s → ℝ) :
    hessianMap e (fun a b => ξ a * ξ b) = outer (gradientMap e ξ) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, outer, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]
theorem hessianMap_rankOne_threeSlots_ne_zero {m : Type*}
    (ξ : m × Fin 3 → ℝ) (hξ : ξ ≠ 0) :
    hessianMap threeSlots (fun a b => ξ a * ξ b) ≠ 0 := by
  intro h
  rw [hessianMap_rankOne, outer_eq_zero_iff] at h
  apply hξ
  apply gradientMap_threeSlots_injective
  rw [h]
  funext a
  simp [gradientMap]
theorem hessianMap_rankOne_fourSlots_ne_zero {m : Type*}
    (ξ : m × Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    hessianMap fourSlots (fun a b => ξ a * ξ b) ≠ 0 := by
  intro h
  rw [hessianMap_rankOne, outer_eq_zero_iff] at h
  apply hξ
  apply gradientMap_fourSlots_injective
  rw [h]
  funext a
  simp [gradientMap]
theorem hessianMap_tensor {m s : Type*} [Fintype s] (e : s → Q)
    (ξ η : m × s → ℝ) :
    hessianMap e (Matrix.of (fun a b => ξ a * η b)) =
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, Matrix.of_apply, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]
theorem hessianMap_add {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) :
    hessianMap e (A + B) = hessianMap e A + hessianMap e B := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, add_smul, Finset.sum_add_distrib]
theorem hessianMap_smul {m s : Type*} [Fintype s] (e : s → Q)
    (A : Matrix (m × s) (m × s) ℝ) (c : ℝ) :
    hessianMap e (c • A) = c • hessianMap e A := by
  apply Matrix.ext
  intro a b
  simp [hessianMap, Finset.smul_sum, mul_smul]
theorem hessian_product_algebra {m s : Type*} [Fintype s] (e : s → Q)
    (A B : Matrix (m × s) (m × s) ℝ) (u v : ℝ) (ξ η : m × s → ℝ) :
    hessianMap e (u • B + v • A + Matrix.of (fun a b => ξ a * η b) +
      Matrix.of (fun a b => η a * ξ b)) =
      u • hessianMap e B + v • hessianMap e A +
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) +
      Matrix.of (fun a b => gradientMap e η a * star (gradientMap e ξ b)) := by
  rw [hessianMap_add, hessianMap_add, hessianMap_add,
    hessianMap_smul, hessianMap_smul, hessianMap_tensor, hessianMap_tensor]
theorem outer_mulVec {m : Type*} [Fintype m] (g x : m → Q) (a : m) :
    (outer g *ᵥ x) a = g a * ∑ b, star (g b) * x b := by
  simp [Matrix.mulVec, dotProduct, outer, Finset.mul_sum, mul_assoc]
theorem outer_quadratic {m : Type*} [Fintype m] (g x : m → Q) :
    ∑ a, star (x a) * (outer g *ᵥ x) a =
      star (∑ a, star (g a) * x a) * (∑ a, star (g a) * x a) := by
  simp only [outer_mulVec, star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc]
theorem outer_quadratic_nonneg {m : Type*} [Fintype m] (g x : m → Q) :
    0 ≤ (∑ a, star (x a) * (outer g *ᵥ x) a).re := by
  rw [outer_quadratic]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  nlinarith [sq_nonneg (∑ a, star (g a) * x a).re,
    sq_nonneg (∑ a, star (g a) * x a).imI,
    sq_nonneg (∑ a, star (g a) * x a).imJ,
    sq_nonneg (∑ a, star (g a) * x a).imK]
theorem outer_image_tangent {m : Type*} [Fintype m] (ℓ g x : m → Q)
    (h : ∑ a, ℓ a * g a = 0) :
    ∑ a, ℓ a * (outer g *ᵥ x) a = 0 := by
  simp only [outer_mulVec, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
public def realCoefficients {m s : Type*} (e : s → Q) (A : Matrix m m Q) :
    Matrix (m × s) (m × s) ℝ :=
  fun a b => (star (e a.2) * A a.1 b.1 * e b.2).re
theorem realCoefficients_isSymm {m s : Type*} (e : s → Q) (A : Matrix m m Q)
    (hA : A.IsHermitian) : (realCoefficients e A).IsSymm := by
  apply Matrix.ext
  intro a b
  change (star (e b.2) * A b.1 a.1 * e a.2).re =
    (star (e a.2) * A a.1 b.1 * e b.2).re
  rw [← Quaternion.re_star (star (e a.2) * A a.1 b.1 * e b.2)]
  simp only [star_mul, star_star, hA.apply b.1 a.1, mul_assoc]
public def strongDivergence {m s : Type*} [Fintype m] [Fintype s] (e : s → Q)
    (dA : m × s → Matrix m m Q) (b : m) : Q :=
  ∑ a, ∑ α, star (e α) * dA (a, α) a b
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl
end
end OAI.Analysis.Calculus.Quaternion
end

-- === MOD: OAI.Analysis.Calculus.Current.Algebra ===
section
namespace OAI.Analysis.Calculus.Current
open scoped Matrix
noncomputable section
public abbrev Index (d : ℕ) := Option (Option (Fin d))
public def phaseRow {d : ℕ} (w : Fin d → ℂ) : Index d → ℂ
  | none => -(∑ i, w i * w i) / 2
  | some none => 1
  | some (some i) => w i
public def tangentVector {d : ℕ} (v W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -(∑ i, W i * v i) / 2
  | some (some i) => (v i + W i) / 2
theorem phase_polarization {d : ℕ} (w W v : Fin d → ℂ) :
    ∑ a, phaseRow w a * tangentVector v W a =
      -(∑ i, (w i - W i) * (w i - v i)) / 2 := by
  simp only [Fintype.sum_option, phaseRow, tangentVector, mul_one, one_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv,
    mul_add, add_mul, Finset.sum_add_distrib]
  simp_rw [show ∀ i, W i * w i = w i * W i from fun i => mul_comm _ _]
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring
theorem phase_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow v a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp
theorem background_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow W a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp
theorem superposition_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → ℂ) :
    ∑ a, phaseRow W a * (∑ j, tangentVector (v j) W a * amplitude j) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, background_tangent, zero_mul]
  simp
public def complexK : ℂ →+* Quaternion ℝ where
  toFun z := OAI.QCompat.mkQ z.re 0 0 z.im
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [Complex.mul_re, Complex.mul_im]
public def qi : Quaternion ℝ := OAI.QCompat.mkQ 0 1 0 0
theorem complexK_star (z : ℂ) : star (complexK z) = complexK (star z) := by
  ext <;> simp [complexK]
theorem qi_complexK (z : ℂ) : qi * complexK z = complexK (star z) * qi := by
  ext <;> simp [complexK, qi]
theorem movingUnit_square (e : ℂ) (he : Complex.normSq e = 1) :
    (complexK e * qi) ^ 2 = -1 := by
  simp only [Complex.normSq_apply] at he
  ext <;> simp [complexK, qi, pow_two] <;> nlinarith
theorem movingEmbedding_mul (e : ℂ) (he : Complex.normSq e = 1) (z w : ℂ) :
    ((z.re : Quaternion ℝ) + (complexK e * qi) * (z.im : Quaternion ℝ)) *
      ((w.re : Quaternion ℝ) + (complexK e * qi) * (w.im : Quaternion ℝ)) =
    (((z * w).re : Quaternion ℝ) +
      (complexK e * qi) * ((z * w).im : Quaternion ℝ)) := by
  simp only [Complex.normSq_apply] at he
  have hp := congrArg (fun t : ℝ => t * z.im * w.im) he
  ext <;> simp [complexK, qi] <;> nlinarith [hp]
theorem paired_current_expansion (a b c d e : ℂ) (f g : ℝ) :
    complexK a * ((f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK d) +
    complexK c * ((f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK b) =
    complexK ((a * star d + c * star b) * (f : ℂ)) +
      complexK ((a * d - c * b) * (g : ℂ) * e) * qi := by
  ext <;> simp [complexK, qi] <;> ring
public def currentColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ)
    (amplitude : ι → Quaternion ℝ) : Index d → Quaternion ℝ :=
  fun a => ∑ j, complexK (tangentVector (v j) W a) * star (amplitude j)
theorem currentColumn_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * currentColumn W v amplitude a = 0 := by
  simp only [currentColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
    background_tangent, map_zero, zero_mul, Finset.sum_const_zero]
public def currentMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.outer (currentColumn W v amplitude)
theorem currentMatrix_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    (currentMatrix W v amplitude).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.outer_isHermitian _
theorem currentMatrix_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (x a) * (currentMatrix W v amplitude *ᵥ x) a).re :=
  OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg _ _
theorem currentMatrix_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * (currentMatrix W v amplitude *ᵥ x) a = 0 :=
  OAI.Analysis.Calculus.Quaternion.outer_image_tangent _ _ _ (currentColumn_tangent W v amplitude)
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Holomorphic ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def phi {d : ℕ} (z : Index d → ℂ) : ℂ :=
  z (some none) + (∑ i, z (some (some i)) * z (some (some i))) / (2 * z none)
public def ratio {d : ℕ} (z : Index d → ℂ) : Fin d → ℂ :=
  fun i => z (some (some i)) / z none
private theorem phi_differential_algebra {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    h (some none) +
      ((∑ i : Fin d, (h (some (some i)) * z (some (some i)) +
        z (some (some i)) * h (some (some i)))) * (2 * z none) -
        (∑ i : Fin d, z (some (some i)) * z (some (some i))) * (2 * h none)) /
        (2 * z none) ^ 2 =
      ∑ a, phaseRow (ratio z) a * h a := by
  have hs : (∑ i : Fin d, (z (some (some i)) / z none) *
      (z (some (some i)) / z none)) =
      (∑ i : Fin d, z (some (some i)) * z (some (some i))) / (z none * z none) := by
    simp_rw [div_mul_div_comm]
    rw [Finset.sum_div]
  have hl : (∑ i : Fin d, (z (some (some i)) / z none) * h (some (some i))) =
      (∑ i : Fin d, z (some (some i)) * h (some (some i))) / z none := by
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  simp only [Fintype.sum_option, phaseRow, ratio, one_mul]
  rw [hs, hl]
  rw [Finset.sum_add_distrib]
  simp_rw [show ∀ i, h (some (some i)) * z (some (some i)) =
    z (some (some i)) * h (some (some i)) from fun _ => mul_comm _ _]
  field_simp
  ring
theorem hasDerivAt_phi_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun q : ℂ => phi (fun a => z a + q * h a))
      (∑ a, phaseRow (ratio z) a * h a) 0 := by
  have hz (a : Index d) :
      HasDerivAt (fun q : ℂ => z a + q * h a) (h a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin d) _ =>
    (hz (some (some i))).mul (hz (some (some i))))
  have hy := (hz none).const_mul (2 : ℂ)
  have hden : 2 * (z none + (0 : ℂ) * h none) ≠ 0 := by
    simpa using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY
  have hh := (hz (some none)).add (hp.div hy hden)
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
    simp [phi])).congr_deriv (by
    simpa only [Pi.mul_apply, zero_mul, add_zero] using
      (phi_differential_algebra z h hY))
theorem differentiableAt_phi {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
theorem hasDerivAt_phi_tangent {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Fin d → ℂ) :
    HasDerivAt
      (fun q : ℂ => phi (fun a => z a + q * tangentVector v (ratio z) a)) 0 0 := by
  simpa only [background_tangent] using
    hasDerivAt_phi_line z (tangentVector v (ratio z)) hY
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Divergence ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def squaredDistance {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ‖W i - (v i : ℂ)‖ ^ 2
public def gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ :=
  -(d : ℝ) * Real.log y -
    y / 2 * (κ * squaredDistance W v + κ' * squaredDistance W v')
public def gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : ℝ := Real.exp (gaussianLog κ κ' v v' y W)
theorem gaussianPair_formula {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (hy : 0 < y) (W : Fin d → ℂ) :
    gaussianPair κ κ' v v' y W = (y ^ d)⁻¹ *
      Real.exp (-(y / 2 * (κ * squaredDistance W v + κ' * squaredDistance W v'))) := by
  unfold gaussianPair gaussianLog
  rw [sub_eq_add_neg, Real.exp_add]
  congr 1
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy]
theorem gaussianPair_pos {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ) (W : Fin d → ℂ) : 0 < gaussianPair κ κ' v v' y W :=
  Real.exp_pos _
theorem hasDerivAt_squaredDistance {d : ℕ} (W : ℝ → Fin d → ℂ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) (t : ℝ)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => squaredDistance (W s) v)
      (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) t := by
  exact HasDerivAt.fun_sum fun i _ => ((hW i).sub_const (v i : ℂ)).norm_sq
theorem hasDerivAt_gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianLog κ κ' v v' (y s) (W s))
      (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i))))) t := by
  exact ((hy.log hy0).const_mul (-(d : ℝ))).sub
    ((hy.div_const 2).mul
      (((hasDerivAt_squaredDistance W W' v t hW).const_mul κ).add
        ((hasDerivAt_squaredDistance W W' v' t hW).const_mul κ')))
theorem hasDerivAt_gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianPair κ κ' v v' (y s) (W s))
      (gaussianPair κ κ' v v' (y t) (W t) *
       (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i)))))) t := by
  exact (hasDerivAt_gaussianLog κ κ' v v' y y' W W' t hy hy0 hW).exp
public def imaginaryLine {d : ℕ} (z h : Index d → ℂ) (t : ℝ) : Index d → ℂ :=
  fun a => z a + (t : ℂ) * h a
@[simp] theorem imaginaryLine_zero {d : ℕ} (z h : Index d → ℂ) :
    imaginaryLine z h 0 = z := by
  funext a
  simp [imaginaryLine]
theorem hasDerivAt_imaginaryLine {d : ℕ} (z h : Index d → ℂ) (a : Index d) :
    HasDerivAt (fun t : ℝ => imaginaryLine z h t a) (h a) 0 := by
  have hc : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  exact hc.comp_ofReal
private theorem hasDerivAt_complex_norm {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  convert hh using 1
  · funext s
    simp
  · simp
    ring
public def radiusSlope {d : ℕ} (z h : Index d → ℂ) : ℝ :=
  inner ℝ (z none) (h none) / ‖z none‖
public def ratioSlope {d : ℕ} (z h : Index d → ℂ) : Fin d → ℂ :=
  fun i => (h (some (some i)) * z none - z (some (some i)) * h none) / z none ^ 2
theorem hasDerivAt_radius_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h) 0 := by
  simpa [imaginaryLine, radiusSlope] using
    hasDerivAt_complex_norm (hasDerivAt_imaginaryLine z h none)
      (by simpa [imaginaryLine] using hY)
theorem hasDerivAt_ratio_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0)
    (i : Fin d) :
    HasDerivAt (fun t => ratio (imaginaryLine z h t) i) (ratioSlope z h i) 0 := by
  have hc (a : Index d) : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hh := ((hc (some (some i))).div (hc none) (by simpa using hY)).comp_ofReal
  simpa [ratio, imaginaryLine, ratioSlope] using hh
public def gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  gaussianPair κ κ' v v' ‖z none‖ (ratio z)
public def gaussianLogSlope {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) : ℝ :=
  -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
    ((radiusSlope z h / 2) *
      (κ * squaredDistance (ratio z) v + κ' * squaredDistance (ratio z) v') +
      ‖z none‖ / 2 *
        (κ * (∑ i, 2 * inner ℝ (ratio z i - (v i : ℂ)) (ratioSlope z h i)) +
         κ' * (∑ i, 2 * inner ℝ (ratio z i - (v' i : ℂ)) (ratioSlope z h i))))
theorem hasDerivAt_gaussianField_line {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => gaussianField κ κ' v v' (imaginaryLine z h t))
      (gaussianField κ κ' v v' z * gaussianLogSlope κ κ' v v' z h) 0 := by
  have hh := hasDerivAt_gaussianPair κ κ' v v'
    (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h)
    (fun t => ratio (imaginaryLine z h t)) (ratioSlope z h) 0
    (hasDerivAt_radius_line z h hY)
    (by simpa [imaginaryLine] using norm_ne_zero_iff.mpr hY)
    (hasDerivAt_ratio_line z h hY)
  simpa only [gaussianField, gaussianLogSlope, imaginaryLine_zero] using hh
public def barDirectional {d : ℕ} (f : (Index d → ℂ) → ℝ) (z V : Index d → ℂ) : ℂ :=
  ((deriv (fun t => f (imaginaryLine z V t)) 0 : ℝ) : ℂ) +
    Complex.I * ((deriv (fun t => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0 : ℝ) : ℂ)
theorem gaussianField_barDirectional {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) *
        ((gaussianLogSlope κ κ' v v' z V : ℂ) +
          Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ)) := by
  unfold barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]
  push_cast
  ring
theorem complex_inner_pair (a b : ℂ) :
    (inner ℝ a b : ℂ) + Complex.I * (inner ℝ a (Complex.I * b) : ℂ) = a * star b := by
  apply Complex.ext <;> simp <;> ring
public def distanceSlope {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, 2 * inner ℝ (W i - (v i : ℂ)) (h i)
theorem distanceSlope_pair {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (distanceSlope W h v : ℂ) +
      Complex.I * (distanceSlope W (fun i => Complex.I * h i) v : ℂ) =
    2 * ∑ i, (W i - (v i : ℂ)) * star (h i) := by
  simp only [distanceSlope, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (2 : ℂ) * complex_inner_pair (W i - (v i : ℂ)) (h i)
public def energySlope {d : ℕ} (y : ℝ) (W : Fin d → ℂ) (y' : ℝ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) : ℝ :=
  y' * squaredDistance W v + y * distanceSlope W W' v
theorem energySlope_pair {d : ℕ} (y y₁ y₂ : ℝ) (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (energySlope y W y₁ h v : ℂ) +
      Complex.I * (energySlope y W y₂ (fun i => Complex.I * h i) v : ℂ) =
    ((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) * (squaredDistance W v : ℂ) +
      (y : ℂ) * (2 * ∑ i, (W i - (v i : ℂ)) * star (h i)) := by
  have hd := distanceSlope_pair W h v
  simp only [energySlope, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (y : ℂ) * hd
theorem ratioSlope_I {d : ℕ} (z h : Index d → ℂ) (i : Fin d) :
    ratioSlope z (fun a => Complex.I * h a) i = Complex.I * ratioSlope z h i := by
  unfold ratioSlope
  ring
theorem radiusSlope_pair {d : ℕ} (z h : Index d → ℂ) :
    (radiusSlope z h : ℂ) +
      Complex.I * (radiusSlope z (fun a => Complex.I * h a) : ℂ) =
        z none * star (h none) / (‖z none‖ : ℂ) := by
  unfold radiusSlope
  push_cast
  rw [← mul_div_assoc, ← add_div, complex_inner_pair]
theorem ratioSlope_tangentVector {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Fin d → ℝ) (i : Fin d) :
    ratioSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) i =
      ((v i : ℂ) - ratio z i) / (2 * z none) := by
  simp only [ratioSlope, tangentVector, ratio]
  field_simp
  ring
theorem radiusSlope_tangentVector_pair {d : ℕ} (z : Index d → ℂ)
    (v : Fin d → ℝ) :
    (radiusSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) : ℂ) +
      Complex.I * (radiusSlope z
        (fun a => Complex.I * tangentVector (fun i => (v i : ℂ)) (ratio z) a) : ℂ) =
      z none / (‖z none‖ : ℂ) := by
  rw [radiusSlope_pair]
  simp [tangentVector]
theorem norm_square_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [← Complex.ofReal_pow]
  apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply] ; ring
theorem norm_div_star (Y : ℂ) (hY : Y ≠ 0) :
    (‖Y‖ : ℂ) / star Y = Y / (‖Y‖ : ℂ) := by
  have hn : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  apply (div_eq_div_iff hs hn).mpr
  simpa only [← pow_two] using norm_square_eq_mul_star Y
theorem squaredDistance_coe {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) :
    (squaredDistance W v : ℂ) =
      ∑ i, (W i - (v i : ℂ)) * star (W i - (v i : ℂ)) := by
  simp only [squaredDistance, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro i _
  exact norm_square_eq_mul_star _
private theorem gaussian_energy_cancellation {d : ℕ} (Y : ℂ) (hY : Y ≠ 0)
    (W : Fin d → ℂ) (v w : Fin d → ℝ) :
    (Y / (‖Y‖ : ℂ)) * (squaredDistance W w : ℂ) +
      (‖Y‖ : ℂ) * (2 * ∑ i, (W i - (w i : ℂ)) *
        star (((v i : ℂ) - W i) / (2 * Y))) =
    (Y / (‖Y‖ : ℂ)) * ∑ i, (W i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  rw [squaredDistance_coe]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  have hc : (‖Y‖ : ℂ) * (2 * ((W i - (w i : ℂ)) *
      star (((v i : ℂ) - W i) / (2 * Y)))) =
      ((‖Y‖ : ℂ) / star Y) * (W i - (w i : ℂ)) * ((v i : ℂ) - star (W i)) := by
    simp only [star_div₀, star_sub, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_ofReal]
    field_simp
  rw [hc, norm_div_star Y hY]
  simp only [star_sub, Complex.star_def, Complex.conj_ofReal]
  ring
theorem gaussian_energy_tangent_pair {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  dsimp only
  rw [funext (ratioSlope_I z (tangentVector (fun i => (v i : ℂ)) (ratio z)))]
  rw [energySlope_pair, radiusSlope_tangentVector_pair]
  simp_rw [ratioSlope_tangentVector z hY]
  exact gaussian_energy_cancellation (z none) hY (ratio z) v w
theorem gaussianLogSlope_energy {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) :
    gaussianLogSlope κ κ' v v' z h =
      -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
      (κ * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v +
       κ' * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v') / 2 := by
  unfold gaussianLogSlope energySlope distanceSlope
  ring
theorem gaussian_energy_tangent_pair_phase {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      -2 * (z none / (‖z none‖ : ℂ)) *
        (∑ a, phaseRow (fun i => (w i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussian_energy_tangent_pair z hY, phase_polarization]
  have hs : (∑ i, ((w i : ℂ) - ratio z i) * ((w i : ℂ) - (v i : ℂ))) =
      ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring
theorem gaussianLogSlope_tangent_pair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (gaussianLogSlope κ κ' v v' z V : ℂ) +
      Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hr := radiusSlope_tangentVector_pair z v
  have hv := gaussian_energy_tangent_pair_phase z hY v v
  have hv' := gaussian_energy_tangent_pair_phase z hY v v'
  dsimp only at hv hv'
  rw [phase_tangent] at hv
  simp only [mul_zero] at hv
  simp only [gaussianLogSlope_energy, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (-(d : ℂ) / (‖z none‖ : ℂ)) * hr -
    ((κ : ℂ) / 2) * hv - ((κ' : ℂ) / 2) * hv'
theorem gaussianField_tangent_derivative {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussianField_barDirectional κ κ' v v' z _ hY,
    gaussianLogSlope_tangent_pair κ κ' v v' z hY]
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Wirtinger ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def complexBarDirectional {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (fun a => Complex.I * V a) t)) 0
public def barD {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0 +
    Complex.I * deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0
theorem hasDerivAt_imaginaryLine_vector {d : ℕ} (z V : Index d → ℂ) :
    HasDerivAt (imaginaryLine z V) V 0 := by
  have hh := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add z
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    funext a; simp [imaginaryLine, Complex.real_smul])).congr_deriv (by simp)
theorem deriv_imaginaryLine {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 = (fderiv ℝ f z) V := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)
  simpa only [imaginaryLine_zero, Function.comp_def] using hh.deriv
private theorem single_complex_split {d : ℕ} (a : Index d) (c : ℂ) :
    Pi.single a c = c.re • (Pi.single a (1 : ℂ) : Index d → ℂ) +
      c.im • (Pi.single a Complex.I : Index d → ℂ) := by
  ext b
  by_cases h : b = a
  · subst b
    simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
    apply Complex.ext <;> simp
  · simp [Pi.single_eq_of_ne h]
private theorem realLinear_single_pair {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (a : Index d) (c : ℂ) :
    F (Pi.single a c) + Complex.I * F (Pi.single a (Complex.I * c)) =
      star c * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  rw [single_complex_split a c, single_complex_split a (Complex.I * c)]
  simp only [map_add, map_smul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  have hc : star c = (c.re : ℂ) - Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc]
  push_cast
  ring_nf
  simp
theorem realLinear_barDirectional {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (V : Index d → ℂ) :
    F V + Complex.I * F (fun a => Complex.I * V a) =
      ∑ a, star (V a) * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  conv_lhs =>
    arg 1
    rw [← Finset.univ_sum_single V, map_sum]
  conv_lhs =>
    arg 2
    arg 2
    rw [← Finset.univ_sum_single (fun a => Complex.I * V a), map_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact realLinear_single_pair F a (V a)
theorem complexBarDirectional_eq_sum {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    complexBarDirectional f z V = ∑ a, star (V a) * barD f z a := by
  simp only [complexBarDirectional, barD, deriv_imaginaryLine f z _ hf]
  exact realLinear_barDirectional _ _
theorem differentiableAt_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (gaussianField κ κ' v v') z := by
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => ‖w none‖) z :=
    (differentiableAt_apply none z).norm ℂ hY
  have hs (w : Fin d → ℝ) :
      DifferentiableAt ℝ (fun q => squaredDistance (ratio q) w) z := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.norm_sq (𝕜 := ℂ)
    unfold ratio
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      ((differentiableAt_apply (𝕜 := ℝ) (some (some i)) z).mul
        ((differentiableAt_apply (𝕜 := ℝ) none z).inv hY)).sub_const (w i : ℂ)
  have hsv := hs v
  have hsv' := hs v'
  unfold gaussianField gaussianPair gaussianLog
  fun_prop (disch := assumption)
theorem complexBarDirectional_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    complexBarDirectional (fun w => (gaussianField κ κ' v v' w : ℂ)) z V =
      barDirectional (gaussianField κ κ' v v') z V := by
  unfold complexBarDirectional barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]
theorem gaussianField_coordinate_identity {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (∑ a, star (V a) * barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hf : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z := by
    exact Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  rw [← complexBarDirectional_eq_sum _ z _ hf,
    complexBarDirectional_gaussianField κ κ' v v' z _ hY]
  exact gaussianField_tangent_derivative κ κ' v v' z hY
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Coefficients ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def tangentField {d : ℕ} (v : Fin d → ℝ) (z : Index d → ℂ) : Index d → ℂ :=
  tangentVector (fun i => (v i : ℂ)) (ratio z)
public def tangentSelfSlope {d : ℕ} (z : Index d → ℂ) (c : ℂ) : Index d → ℂ
  | none => 0
  | some none => 0
  | some (some _) => c / (2 * z none)
theorem hasDerivAt_tangentField_coordinate {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) (c : ℂ) :
    HasDerivAt
      (fun q : ℂ => tangentField v (fun b => z b + q * (Pi.single a c : Index d → ℂ) b) a)
      (tangentSelfSlope z c a) 0 := by
  cases a with
  | none =>
    simpa [tangentField, tangentVector, tangentSelfSlope] using
      hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | some a =>
    cases a with
    | none =>
      simpa [tangentField, tangentVector, tangentSelfSlope, ratio, Pi.single_apply] using
        hasDerivAt_const (0 : ℂ)
          (-(∑ i, (z (some (some i)) / z none) * (v i : ℂ)) / 2)
    | some i =>
      have hh := (((((hasDerivAt_id (0 : ℂ)).mul_const c).const_add
        (z (some (some i)))).div_const (z none)).const_add (v i : ℂ)).div_const 2
      exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        simp [tangentField, tangentVector, ratio])).congr_deriv (by
        simp only [tangentSelfSlope, one_mul]; ring)
theorem barD_conjugate_tangentField_self {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) :
    barD (fun w => star (tangentField v w a)) z a =
      star (tangentSelfSlope z 2 a) := by
  have hr := (hasDerivAt_tangentField_coordinate v z a 1).comp_ofReal.star
  have hi := (hasDerivAt_tangentField_coordinate v z a Complex.I).comp_ofReal.star
  unfold barD
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a 1) t) a)) 0 =
      star (tangentSelfSlope z 1 a) from hr.deriv]
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a Complex.I) t) a)) 0 =
      star (tangentSelfSlope z Complex.I a) from hi.deriv]
  cases a with
  | none => simp [tangentSelfSlope]
  | some a =>
    cases a with
    | none => simp [tangentSelfSlope]
    | some i =>
      simp only [tangentSelfSlope, star_div₀, star_mul, star_ofNat,
        Complex.star_def, map_one, Complex.conj_I]
      ring_nf
      simp
      ring
theorem tangentField_coefficient_divergence {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) :
    ∑ a, barD (fun w => star (tangentField v w a)) z a = (d : ℂ) / star (z none) := by
  simp only [barD_conjugate_tangentField_self, Fintype.sum_option, tangentSelfSlope]
  simp [div_eq_mul_inv, mul_inv_rev]
  left
  ring
theorem differentiableAt_tangentField_complex {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℂ (fun w => tangentField v w a) z := by
  have hratio (i : Fin d) : DifferentiableAt ℂ (fun w => ratio w i) z := by
    unfold ratio
    fun_prop (disch := assumption)
  cases a with
  | none => exact differentiableAt_const _
  | some a =>
    cases a with
    | none =>
      change DifferentiableAt ℂ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change DifferentiableAt ℂ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop
theorem differentiableAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℝ (fun w => tangentField v w a) z :=
  (differentiableAt_tangentField_complex v z hY a).restrictScalars ℝ
theorem hasDerivAt_function_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℝ f z) V) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)
theorem barD_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w * g w) z a = barD f z a * g z + f z * barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv, imaginaryLine_zero,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring
theorem weighted_tangentField_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    (∑ a, barD (fun w => star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a := by
  have hg : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  simp_rw [barD_mul _ _ z ((differentiableAt_tangentField v z hY _).star) hg]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tangentField_coefficient_divergence]
  have hgcoord := gaussianField_coordinate_identity κ κ' v v' z hY
  change (∑ a, star (tangentField v z a) *
    barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) = _ at hgcoord
  rw [hgcoord]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  have he : (d : ℂ) / star (z none) =
      (z none / (‖z none‖ : ℂ)) * ((d : ℂ) / (‖z none‖ : ℂ)) := by
    rw [← norm_div_star (z none) hY]
    field_simp
  rw [he]
  dsimp only [tangentField]
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.ComplexDerivatives ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
theorem hasDerivAt_holomorphic_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℂ f z) V) 0 := by
  have hline : HasDerivAt (fun t : ℂ => z + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add z
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • V) := by
    simpa using hf.hasFDerivAt
  have hh := (hf'.comp_hasDerivAt 0 hline).comp_ofReal
  convert hh using 1
  funext t
  congr 1
theorem complexBarDirectional_holomorphic {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    complexBarDirectional f z V = 0 := by
  unfold complexBarDirectional
  rw [(hasDerivAt_holomorphic_line f z V hf).deriv,
    (hasDerivAt_holomorphic_line f z (fun a => Complex.I * V a) hf).deriv]
  change (fderiv ℂ f z) V + Complex.I * (fderiv ℂ f z) (Complex.I • V) = 0
  rw [map_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Complex.I_mul_I]
  ring
theorem barD_holomorphic {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z : Index d → ℂ) (hf : DifferentiableAt ℂ f z) (a : Index d) :
    barD f z a = 0 := by
  have hh := complexBarDirectional_holomorphic f z (Pi.single a 1) hf
  have hI : (fun b => Complex.I * (Pi.single a 1 : Index d → ℂ) b) =
      Pi.single a Complex.I := by
    ext b
    by_cases h : b = a
    · subst b
      simp
    · simp [Pi.single_eq_of_ne h]
  simpa only [complexBarDirectional, hI, barD] using hh
theorem barD_tangentField {d : ℕ} (v : Fin d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => tangentField v w b) z a = 0 :=
  barD_holomorphic _ z (differentiableAt_tangentField_complex v z hY b) a
theorem diagonal_current_barD_divergence {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => (star (tangentField v w a) *
      (gaussianField κ κ v v w : ℂ)) * tangentField v w b) z a) = 0 := by
  have hg : DifferentiableAt ℝ (fun w => (gaussianField κ κ v v w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ v v z hY)
  simp_rw [barD_mul _ _ z
    (((differentiableAt_tangentField v z hY _).star).fun_mul hg)
    (differentiableAt_tangentField v z hY b), barD_tangentField v z hY,
    mul_zero, add_zero]
  rw [← Finset.sum_mul, weighted_tangentField_divergence κ κ v v z hY]
  have ht : ∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v z a = 0 :=
    phase_tangent _ _
  rw [ht]
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.MovingFrame ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def tangentSlope {d : ℕ} (v : Fin d → ℝ) (z h : Index d → ℂ) : Index d → ℂ
  | none => 0
  | some none => -(∑ i, ratioSlope z h i * (v i : ℂ)) / 2
  | some (some i) => ratioSlope z h i / 2
theorem hasDerivAt_tangentField_line {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    HasDerivAt (fun t : ℝ => tangentField v (imaginaryLine z h t) b)
      (tangentSlope v z h b) 0 := by
  cases b with
  | none => exact hasDerivAt_const _ _
  | some b =>
    cases b with
    | none =>
      simpa only [tangentField, tangentVector, tangentSlope, Pi.neg_apply,
        Finset.sum_apply] using ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
        (hasDerivAt_ratio_line z h hY i).mul_const (v i : ℂ))).neg).div_const 2
    | some i =>
      exact ((hasDerivAt_ratio_line z h hY i).const_add (v i : ℂ)).div_const 2
theorem tangentSlope_I {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (b : Index d) :
    tangentSlope v z (fun a => Complex.I * h a) b =
      Complex.I * tangentSlope v z h b := by
  cases b with
  | none => simp [tangentSlope]
  | some b =>
    cases b with
    | none => simp only [tangentSlope, ratioSlope_I, mul_assoc, ← Finset.mul_sum]; ring
    | some i => simp only [tangentSlope, ratioSlope_I]; ring
theorem complexBarDirectional_conjugate_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v w b)) z h =
      2 * star (tangentSlope v z h b) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_tangentField_line v z h hY b).star.deriv,
    (hasDerivAt_tangentField_line v z (fun a => Complex.I * h a) hY b).star.deriv,
    tangentSlope_I]
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp
  ring
public def movingUnit {d : ℕ} (z : Index d → ℂ) : ℂ := z none / (‖z none‖ : ℂ)
theorem differentiableAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (movingUnit (d := d)) z := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((differentiableAt_apply none z).norm ℂ hY)
  unfold movingUnit
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    (differentiableAt_apply (𝕜 := ℝ) none z).fun_mul (hy.inv hn)
theorem hasDerivAt_conjugate_movingUnit_line {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    HasDerivAt (fun t : ℝ => star (movingUnit (imaginaryLine z h t)))
      ((star (h none) * (‖z none‖ : ℂ) - star (z none) * (radiusSlope z h : ℂ)) /
        (‖z none‖ : ℂ) ^ 2) 0 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hh := ((hasDerivAt_imaginaryLine z h none).star).div
    (hasDerivAt_radius_line z h hY).ofReal_comp (by simpa using hn)
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp [movingUnit, star_div₀])).congr_deriv (by simp)
theorem complexBarDirectional_conjugate_movingUnit {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    complexBarDirectional (fun w => star (movingUnit w)) z h =
      star (h none) / (‖z none‖ : ℂ) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_conjugate_movingUnit_line z h hY).deriv,
    (hasDerivAt_conjugate_movingUnit_line z (fun a => Complex.I * h a) hY).deriv]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hp := radiusSlope_pair z h
  have hs := norm_square_eq_mul_star (z none)
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  calc
    _ = 2 * star (h none) / (‖z none‖ : ℂ) -
        star (z none) / (‖z none‖ : ℂ) ^ 2 *
          ((radiusSlope z h : ℂ) + Complex.I *
            (radiusSlope z (fun a => Complex.I * h a) : ℂ)) := by
      simp only [Complex.star_def]
      field_simp
      ring_nf
      simp
      ring
    _ = _ := by
      rw [hp]
      simp only [Complex.star_def] at hs ⊢
      field_simp
      linear_combination (starRingEnd ℂ (h none)) * hs
theorem movingUnit_mul_star {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    movingUnit z * star (movingUnit z) = 1 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs := norm_square_eq_mul_star (z none)
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp
  exact hs.symm
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Cancellation ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
theorem tangentSlope_antisymmetry {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    2 * star (tangentSlope v' z (tangentField v z) b) -
        2 * star (tangentSlope v z (tangentField v' z) b) =
      -(star (tangentField v' z b) - star (tangentField v z b)) / star (z none) := by
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  cases b with
  | none => simp [tangentSlope, tangentField, tangentVector]
  | some b =>
    cases b with
    | none =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_neg, star_sum, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      have hh : (∑ i, (v' i : ℂ) * (((v i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) -
          (∑ i, (v i : ℂ) * (((v' i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) =
          ((∑ i, (v i : ℂ) * star (ratio z i)) -
            (∑ i, (v' i : ℂ) * star (ratio z i))) / (star (z none) * 2) := by
        simp only [← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [Complex.star_def] at hh
      linear_combination -hh
    | some i =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_add, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      field_simp
      ring
theorem current_final_cancellation {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (star (tangentField v' z b) - star (tangentField v z b)) / (‖z none‖ : ℂ) +
      star (movingUnit z) *
        (complexBarDirectional (fun w => star (tangentField v' w b)) z (tangentField v z) -
          complexBarDirectional (fun w => star (tangentField v w b)) z (tangentField v' z)) = 0 := by
  rw [complexBarDirectional_conjugate_tangentField v' z _ hY,
    complexBarDirectional_conjugate_tangentField v z _ hY,
    tangentSlope_antisymmetry v v' z hY]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal] at *
  field_simp
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Operations ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
theorem barD_add {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w + g w) z a = barD f z a + barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring
theorem barD_sub {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w - g w) z a = barD f z a - barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring
theorem barD_const {d : ℕ} (c : ℂ) (z : Index d → ℂ) (a : Index d) :
    barD (fun _ => c) z a = 0 := by simp [barD]
theorem barD_mul_const {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => f w * c) z a = barD f z a * c := by
  rw [barD_mul _ _ z hf (differentiableAt_const c), barD_const]
  ring
theorem complexBarDirectional_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complexBarDirectional (fun w => f w * g w) z V =
      complexBarDirectional f z V * g z + f z * complexBarDirectional g z V := by
  rw [complexBarDirectional_eq_sum _ z V (hf.fun_mul hg),
    complexBarDirectional_eq_sum _ z V hf, complexBarDirectional_eq_sum _ z V hg]
  simp_rw [barD_mul _ _ z hf hg]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring
theorem gaussianField_swap {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) :
    gaussianField κ κ' v v' = gaussianField κ' κ v' v := by
  funext z
  unfold gaussianField gaussianPair gaussianLog
  congr 2
  ring
theorem differentiableAt_gaussianField_complex {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    (differentiableAt_gaussianField κ κ' v v' z hY)
theorem weighted_tangentField_product_divergence {d : ℕ} (κ κ' : ℝ)
    (v v' : Fin d → ℝ) (f : (Index d → ℂ) → ℂ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hf : DifferentiableAt ℝ f z) :
    (∑ a, barD (fun w => (star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) * f w) z a) =
      ((gaussianField κ κ' v v' z : ℂ) * movingUnit z * (κ' : ℂ) *
        ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) * f z +
      (gaussianField κ κ' v v' z : ℂ) * complexBarDirectional f z (tangentField v z) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have ha (a : Index d) := barD_mul
    (fun w => star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) f z
      (((differentiableAt_tangentField v z hY a).star).fun_mul hg) hf a
  simp_rw [ha]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    weighted_tangentField_divergence κ κ' v v' z hY,
    complexBarDirectional_eq_sum _ z _ hf]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Pairs ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * star (tangentField v' z b) +
    tangentField v' z a * star (tangentField v z b)) * (gaussianField κ κ' v v' z : ℂ)
public def pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (a b : Index d) : ℂ :=
  (tangentField v z a * tangentField v' z b -
    tangentField v' z a * tangentField v z b) *
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z
public def crossPhase {d : ℕ} (κ' : ℝ) (v' : Fin d → ℝ) (V : Index d → ℂ) : ℂ :=
  (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a
theorem differentiableAt_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedC κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact (((hv a).fun_mul (hv' b).star).fun_add ((hv' a).fun_mul (hv b).star)).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)
theorem differentiableAt_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedE κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact ((((hv a).fun_mul (hv' b)).fun_sub ((hv' a).fun_mul (hv b))).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)).fun_mul
      (differentiableAt_movingUnit z hY)
theorem moving_antisymmetric_derivative {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v' w b) * star (movingUnit w))
        z (tangentField v z) =
      complexBarDirectional (fun w => star (tangentField v w b) * star (movingUnit w))
        z (tangentField v' z) := by
  have he := (differentiableAt_movingUnit z hY).star
  rw [complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v' z hY b).star) he,
    complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v z hY b).star) he,
    complexBarDirectional_conjugate_movingUnit z _ hY,
    complexBarDirectional_conjugate_movingUnit z _ hY]
  have ht : tangentField v z none = 1 := rfl
  have ht' : tangentField v' z none = 1 := rfl
  rw [ht, ht', star_one]
  have hc := current_final_cancellation v v' z hY b
  linear_combination hc
theorem pairedC_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have hform (a : Index d) : (fun w => star (pairedC κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v' w b +
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v w b) := by
    funext w
    simp only [pairedC, star_mul, star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  simp_rw [hform, barD_add _ _ z (((hv _).star.fun_mul hg).fun_mul (hv' b))
    (((hv' _).star.fun_mul hg).fun_mul (hv b))]
  rw [Finset.sum_add_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => tangentField v' w b) z hY (hv' b)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => tangentField v w b) z hY (hv b)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, complexBarDirectional_holomorphic _ z _
    (differentiableAt_tangentField_complex v' z hY b),
    complexBarDirectional_holomorphic _ z _ (differentiableAt_tangentField_complex v z hY b)]
  unfold crossPhase
  ring
theorem pairedE_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have he := (differentiableAt_movingUnit z hY).star
  have hform (a : Index d) : (fun w => star (pairedE κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v' w b) * star (movingUnit w)) -
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v w b) * star (movingUnit w))) := by
    funext w
    simp only [pairedE, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hform, barD_sub _ _ z
    (((hv _).star.fun_mul hg).fun_mul ((hv' b).star.fun_mul he))
    (((hv' _).star.fun_mul hg).fun_mul ((hv b).star.fun_mul he))]
  rw [Finset.sum_sub_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => star (tangentField v' w b) * star (movingUnit w)) z hY ((hv' b).star.fun_mul he)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => star (tangentField v w b) * star (movingUnit w)) z hY ((hv b).star.fun_mul he)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, moving_antisymmetric_derivative v v' z hY b]
  have hu := movingUnit_mul_star z hY
  unfold crossPhase
  linear_combination (gaussianField κ κ' v v' z : ℂ) *
    ((κ' : ℂ) * (∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) *
      star (tangentField v' z b) - (κ : ℂ) *
        (∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v' z a) *
          star (tangentField v z b)) * hu
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Phase ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def realPhaseRow {d : ℕ} (v : Fin d → ℝ) : Index d → ℝ
  | none => -(∑ i, v i * v i) / 2
  | some none => 1
  | some (some i) => v i
theorem realPhaseRow_coe {d : ℕ} (v : Fin d → ℝ) (a : Index d) :
    (realPhaseRow v a : ℂ) = phaseRow (fun i => (v i : ℂ)) a := by
  cases a with
  | none => simp [realPhaseRow, phaseRow]
  | some a => cases a <;> simp [realPhaseRow, phaseRow]
public def phaseDifference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) (a : Index d) : ℝ :=
  κ' * realPhaseRow v' a - κ * realPhaseRow v a
theorem phaseDifference_tangent_left {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) =
      crossPhase κ' v' (tangentField v z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]
theorem phaseDifference_tangent_right {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) =
      -crossPhase κ v (tangentField v' z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v' z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]
public def phaseArgument {d : ℕ} (L x : Index d → ℝ) : ℝ := ∑ a, L a * x a
public def realLine {d : ℕ} (x : Index d → ℝ) (a : Index d) (t : ℝ) : Index d → ℝ :=
  fun b => x b + t * (Pi.single a 1 : Index d → ℝ) b
@[simp] theorem realLine_zero {d : ℕ} (x : Index d → ℝ) (a : Index d) :
    realLine x a 0 = x := by ext b; simp [realLine]
theorem hasDerivAt_phaseArgument_line {d : ℕ} (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseArgument L (realLine x a t)) (L a) 0 := by
  have h (b : Index d) : HasDerivAt (fun t : ℝ => L b * realLine x a t b)
      (L b * (Pi.single a 1 : Index d → ℝ) b) 0 := by
    simpa only [realLine, one_mul, id_eq] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single a 1 : Index d → ℝ) b)).const_add
        (x b)).const_mul (L b))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => h b)
  simpa [phaseArgument, Pi.single_apply] using hh
public def phaseF {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.cos (phaseArgument L x) - cI * Real.sin (phaseArgument L x)
public def phaseG {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℝ :=
  cR * Real.sin (phaseArgument L x) + cI * Real.cos (phaseArgument L x)
theorem hasDerivAt_phaseF_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseF cR cI L (realLine x a t))
      (-(L a) * phaseG cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  exact ((h.cos.const_mul cR).fun_sub (h.sin.const_mul cI)).congr_deriv (by
    simp only [realLine_zero, phaseF, phaseG]; ring)
theorem hasDerivAt_phaseG_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseG cR cI L (realLine x a t))
      (L a * phaseF cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  exact ((h.sin.const_mul cR).fun_add (h.cos.const_mul cI)).congr_deriv (by
    simp only [realLine_zero, phaseF, phaseG]; ring)
theorem phase_contraction_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          star (tangentField v' z b) +
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          star (tangentField v z b)) := by
      simp only [pairedC, Finset.mul_sum, Finset.sum_mul, mul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring
theorem phase_contraction_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          tangentField v' z b -
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          tangentField v z b) := by
      simp only [pairedE, Finset.mul_sum, Finset.sum_mul, mul_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.WaveDivergence ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def realD {d : ℕ} (f : (Index d → ℝ) → ℂ) (x : Index d → ℝ) (a : Index d) : ℂ :=
  deriv (fun t : ℝ => f (realLine x a t)) 0
public def wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedC κ κ' v v' z a b * (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)
public def wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : ℂ :=
  pairedE κ κ' v v' z a b * (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)
theorem realD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a =
      pairedC κ κ' v v' z a b * (-(phaseDifference κ κ' v v' a : ℂ) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedC κ κ' v v' z a b)
  simpa only [realD, wavePairedC, Complex.ofReal_mul, Complex.ofReal_neg] using hh.deriv
theorem realD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a =
      pairedE κ κ' v v' z a b * ((phaseDifference κ κ' v v' a : ℂ) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedE κ κ' v v' z a b)
  simpa only [realD, wavePairedE, Complex.ofReal_mul] using hh.deriv
theorem barD_star_mul_real {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℝ)
    (z : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w * (c : ℂ))) z a =
      barD (fun w => star (f w)) z a * (c : ℂ) := by
  have heq : (fun w => star (f w * (c : ℂ))) = (fun w => star (f w) * (c : ℂ)) := by
    funext w
    simp [star_mul, mul_comm]
  rw [heq, barD_mul_const _ _ z hf.star]
theorem barD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedC κ κ' v v' w a b)) z a *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedC κ κ' v v' z hY a b) a
theorem barD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedE κ κ' v v' w a b)) z a *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedE κ κ' v v' z hY a b) a
theorem wavePaired_divergence_first {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a +
      barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedC, pairedE_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedC, barD_wavePairedE κ κ' cR cI v v' x z hY]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedC κ κ' v v' z a b *
        (-(phaseDifference κ κ' v v' a : ℂ) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      -(∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    calc
      _ = ∑ a, -((phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hs, hc]
  ring
theorem wavePaired_divergence_second {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a -
      barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedE, pairedC_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedE, barD_wavePairedC κ κ' cR cI v v' x z hY]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedE κ κ' v v' z a b *
        ((phaseDifference κ κ' v v' a : ℂ) *
          (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hs, hc]
  ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Quaternion ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def quaternionPair (C E : ℂ) : Quaternion ℝ := complexK C + complexK E * qi
public def qj : Quaternion ℝ := OAI.QCompat.mkQ 0 0 1 0
theorem hasDerivAt_complexK {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => complexK (f s)) (complexK f') t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hh := (hr.smul_const (1 : Quaternion ℝ)).fun_add
    (hi.smul_const (complexK Complex.I))
  exact (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    ext <;> simp [complexK])).congr_deriv (by ext <;> simp [complexK])
theorem hasDerivAt_quaternionPair {C E : ℝ → ℂ} {C' E' : ℂ} {t : ℝ}
    (hC : HasDerivAt C C' t) (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s => quaternionPair (C s) (E s)) (quaternionPair C' E') t :=
  (hasDerivAt_complexK hC).fun_add ((hasDerivAt_complexK hE).mul_const qi)
theorem deriv_quaternionPair {C E : ℝ → ℂ} {t : ℝ}
    (hC : DifferentiableAt ℝ C t) (hE : DifferentiableAt ℝ E t) :
    deriv (fun s => quaternionPair (C s) (E s)) t =
      quaternionPair (deriv C t) (deriv E t) :=
  (hasDerivAt_quaternionPair hC.hasDerivAt hE.hasDerivAt).deriv
theorem quaternionPair_divergence_algebra (C0 E0 Cr Er Ci Ei : ℂ) :
    quaternionPair C0 E0 - qi * quaternionPair Cr Er - qj * quaternionPair Ci Ei =
      quaternionPair (C0 + (star Er + Complex.I * star Ei))
        (E0 - (star Cr + Complex.I * star Ci)) := by
  ext <;> simp [quaternionPair, complexK, qi, qj] <;> ring
theorem barD_star {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w)) z a =
      star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0) +
        Complex.I * star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0) := by
  have h1 := hasDerivAt_function_line f z (Pi.single a 1) hf
  have hi := hasDerivAt_function_line f z (Pi.single a Complex.I) hf
  simp only [barD, h1.star.deriv, hi.star.deriv, h1.deriv, hi.deriv]
public def quaternionRealD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) : Quaternion ℝ :=
  deriv (fun t : ℝ => F (realLine x a t) z) 0
public def quaternionImagD {d : ℕ} (F : (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a : Index d) (c : ℂ) : Quaternion ℝ :=
  deriv (fun t : ℝ => F x (imaginaryLine z (Pi.single a c) t)) 0
public def quaternionDivergence {d : ℕ}
    (F : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  ∑ a, (quaternionRealD (F a) x z a - qi * quaternionImagD (F a) x z a 1 -
    qj * quaternionImagD (F a) x z a Complex.I)
theorem quaternionDivergence_split {d : ℕ}
    (C E : Index d → (Index d → ℝ) → (Index d → ℂ) → ℂ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hCr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => C a (realLine x a t) z) 0)
    (hEr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => E a (realLine x a t) z) 0)
    (hCi : ∀ a, DifferentiableAt ℝ (C a x) z)
    (hEi : ∀ a, DifferentiableAt ℝ (E a x) z) :
    quaternionDivergence (fun a x z => quaternionPair (C a x z) (E a x z)) x z =
      quaternionPair
        (∑ a, (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a))
        (∑ a, (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a)) := by
  have ha (a : Index d) :
      quaternionRealD (fun x z => quaternionPair (C a x z) (E a x z)) x z a -
        qi * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a 1 -
        qj * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a Complex.I =
      quaternionPair (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a)
        (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a) := by
    unfold quaternionRealD quaternionImagD realD
    rw [deriv_quaternionPair (hCr a) (hEr a),
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      quaternionPair_divergence_algebra, barD_star _ z (hEi a), barD_star _ z (hCi a)]
  unfold quaternionDivergence
  simp_rw [ha]
  simp only [quaternionPair, map_sum, map_add, map_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
public def wavePairedQuaternion {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  quaternionPair (wavePairedC κ κ' cR cI v v' x z a b)
    (wavePairedE κ κ' cR cI v v' x z a b)
theorem wavePairedQuaternion_divergence {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a => fun q w => wavePairedQuaternion κ κ' cR cI v v' q w a b)
      x z = 0 := by
  have hCr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedC κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b)).differentiableAt
  have hEr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedE κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b)).differentiableAt
  have hCi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have hEi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  rw [show (fun a q w => wavePairedQuaternion κ κ' cR cI v v' q w a b) =
      (fun a q w => quaternionPair (wavePairedC κ κ' cR cI v v' q w a b)
        (wavePairedE κ κ' cR cI v v' q w a b)) from rfl,
    quaternionDivergence_split _ _ x z hCr hEr hCi hEi,
    wavePaired_divergence_first κ κ' cR cI v v' x z hY,
    wavePaired_divergence_second κ κ' cR cI v v' x z hY]
  simp [quaternionPair]
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Superposition ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
theorem quaternionDivergence_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hR : ∀ j ∈ s, ∀ a, DifferentiableAt ℝ (fun t : ℝ => F j a (realLine x a t) z) 0)
    (hI : ∀ j ∈ s, ∀ a c, DifferentiableAt ℝ
      (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0) :
    quaternionDivergence (fun a x z => ∑ j ∈ s, F j a x z) x z =
      ∑ j ∈ s, quaternionDivergence (F j) x z := by
  have hr (a : Index d) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a (realLine x a t) z) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a (realLine x a t) z) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hR j hj a).hasDerivAt)).deriv
  have hi (a : Index d) (c : ℂ) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a x (imaginaryLine z (Pi.single a c) t)) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hI j hj a c).hasDerivAt)).deriv
  unfold quaternionDivergence quaternionRealD quaternionImagD
  simp_rw [hr, hi]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm
theorem differentiableAt_wavePairedQuaternion_real {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' (realLine x a t) z a b) 0 := by
  apply (hasDerivAt_quaternionPair
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b))
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b))).differentiableAt
theorem differentiableAt_wavePairedQuaternion_imag {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (a b : Index d) (c : ℂ) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' x
        (imaginaryLine z (Pi.single a c) t) a b) 0 := by
  have hc : DifferentiableAt ℝ (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have he : DifferentiableAt ℝ (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  exact (hasDerivAt_quaternionPair
    (hasDerivAt_function_line _ z _ hc) (hasDerivAt_function_line _ z _ he)).differentiableAt
theorem wavePairedQuaternion_finset_divergence {d : ℕ} {ι : Type*} (s : Finset ι)
    (κ κ' cR cI : ι → ℝ) (v v' : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => ∑ j ∈ s,
      wavePairedQuaternion (κ j) (κ' j) (cR j) (cI j) (v j) (v' j) q w a b) x z = 0 := by
  rw [quaternionDivergence_finset_sum s _ x z
    (fun j _ a => differentiableAt_wavePairedQuaternion_real _ _ _ _ _ _ x z a b)
    (fun j _ a c => differentiableAt_wavePairedQuaternion_imag _ _ _ _ _ _ x z hY a b c)]
  apply Finset.sum_eq_zero
  intro j _
  exact wavePairedQuaternion_divergence _ _ _ _ _ _ x z hY b
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Amplitudes ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def movingEmbed (e c : ℂ) : Quaternion ℝ :=
  (c.re : Quaternion ℝ) + (complexK e * qi) * (c.im : Quaternion ℝ)
theorem movingEmbed_star (e c : ℂ) : star (movingEmbed e c) = movingEmbed e (star c) := by
  ext <;> simp [movingEmbed, complexK, qi] <;> ring
theorem movingEmbed_multiply (e : ℂ) (he : Complex.normSq e = 1) (c d : ℂ) :
    movingEmbed e c * movingEmbed e d = movingEmbed e (c * d) :=
  movingEmbedding_mul e he c d
theorem movingUnit_normSq {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    Complex.normSq (movingUnit z) = 1 := by
  have hh := congrArg Complex.re (movingUnit_mul_star z hY)
  simpa [Complex.normSq_apply, Complex.mul_re, Complex.star_def] using hh
public def modeCovector {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (a : Index d) : ℝ :=
  κ * realPhaseRow v a
public def phaseComplex {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) : ℂ :=
  ⟨phaseF cR cI L x, phaseG cR cI L x⟩
public def crossReal (cR cI dR dI : ℝ) : ℝ := cR * dR + cI * dI
public def crossImag (cR cI dR dI : ℝ) : ℝ := cR * dI - cI * dR
theorem phaseArgument_difference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) :
    phaseArgument (phaseDifference κ κ' v v') x =
      phaseArgument (modeCovector κ' v') x - phaseArgument (modeCovector κ v) x := by
  simp [phaseArgument, phaseDifference, modeCovector, sub_mul, Finset.sum_sub_distrib]
theorem phaseComplex_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) :
    star (phaseComplex cR cI (modeCovector κ v) x) *
        phaseComplex dR dI (modeCovector κ' v') x =
      phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        (phaseDifference κ κ' v v') x := by
  apply Complex.ext <;> simp only [phaseComplex, phaseF, phaseG, crossReal, crossImag,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, phaseArgument_difference, Real.cos_sub, Real.sin_sub] <;> ring
public def modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  Real.exp (-(d : ℝ) / 2 * Real.log ‖z none‖ -
    κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)
theorem modeEnvelope_product {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    modeEnvelope κ v z * modeEnvelope κ' v' z = gaussianField κ κ' v v' z := by
  unfold modeEnvelope gaussianField gaussianPair gaussianLog
  rw [← Real.exp_add]
  congr 1
  ring
public def modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  movingEmbed (movingUnit z)
    ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x)
theorem complex_amplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    star ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x) *
        ((modeEnvelope κ' v' z : ℂ) * phaseComplex dR dI (modeCovector κ' v') x) =
      (gaussianField κ κ' v v' z : ℂ) *
        phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x := by
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← modeEnvelope_product κ κ' v v' z, Complex.ofReal_mul,
    ← phaseComplex_cross κ κ' cR cI dR dI v v' x]
  simp only [Complex.star_def]
  ring
theorem modeAmplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      ((gaussianField κ κ' v v' z *
        phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) +
      ((gaussianField κ κ' v v' z *
        phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) * complexK (movingUnit z) * qi := by
  unfold modeAmplitude
  rw [movingEmbed_star, movingEmbed_multiply _ (movingUnit_normSq z hY),
    complex_amplitude_cross]
  ext <;> simp [movingEmbed, phaseComplex, complexK, qi] <;> ring
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Expansion ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def modeCurrentTerm {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) : Quaternion ℝ :=
  complexK (tangentField v z a) *
    (star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z) *
      star (complexK (tangentField v' z b))
theorem modeCurrentTerm_pair {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    modeCurrentTerm κ κ' cR cI dR dI v v' x z a b +
        modeCurrentTerm κ' κ dR dI cR cI v' v x z a b =
      wavePairedQuaternion κ κ' (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        v v' x z a b := by
  let f : ℝ := gaussianField κ κ' v v' z *
    phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  let g : ℝ := gaussianField κ κ' v v' z *
    phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  have hp : star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      (f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK (movingUnit z) * qi :=
    modeAmplitude_cross κ κ' cR cI dR dI v v' x z hY
  have hp' : star (modeAmplitude κ' dR dI v' x z) * modeAmplitude κ cR cI v x z =
      (f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK (movingUnit z) * qi := by
    have hh := congrArg star hp
    simp only [star_mul, star_star] at hh
    rw [hh]
    ext <;> simp [complexK, qi] <;> ring
  unfold modeCurrentTerm
  rw [hp, hp', paired_current_expansion]
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE, pairedC, pairedE,
    f, g, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm]
theorem phaseF_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseF (r * cR) (r * cI) L x = r * phaseF cR cI L x := by unfold phaseF; ring
theorem phaseG_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseG (r * cR) (r * cI) L x = r * phaseG cR cI L x := by unfold phaseG; ring
theorem wavePairedQuaternion_scale {d : ℕ} (r κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    wavePairedQuaternion κ κ' (r * cR) (r * cI) v v' x z a b =
      (r : Quaternion ℝ) * wavePairedQuaternion κ κ' cR cI v v' x z a b := by
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE,
    phaseF_scale, phaseG_scale, Complex.ofReal_mul]
  ext <;> simp [complexK, qi] <;> ring
public def modeCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) x z)
theorem modeCurrent_expand {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ j, ∑ k, modeCurrentTerm (κ j) (κ k) (cR j) (cI j) (cR k) (cI k)
        (v j) (v k) x z a b := by
  simp only [modeCurrent, currentMatrix, OAI.Analysis.Calculus.Quaternion.outer, currentColumn,
    star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum, modeCurrentTerm, tangentField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]
theorem modeCurrent_paired_expansion {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ p : ι × ι, wavePairedQuaternion (κ p.1) (κ p.2)
        ((1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        ((1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        (v p.1) (v p.2) x z a b := by
  simp_rw [wavePairedQuaternion_scale, ← modeCurrentTerm_pair _ _ _ _ _ _ _ _ x z hY]
  rw [Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => modeCurrentTerm (κ k) (κ j) (cR k) (cI k) (cR j) (cI j)
    (v k) (v j) x z a b)]
  rw [← modeCurrent_expand]
  rw [← add_mul]
  have hh : ((1 / 2 : ℝ) : Quaternion ℝ) + ((1 / 2 : ℝ) : Quaternion ℝ) = 1 := by
    rw [← Quaternion.coe_add, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
      Quaternion.coe_one]
  rw [hh, one_mul]
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Wave ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
open scoped Topology Matrix
theorem quaternionDivergence_congr_on_nonzero {d : ℕ}
    (F G : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (heq : ∀ a q w, w none ≠ 0 → F a q w = G a q w)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    quaternionDivergence F x z = quaternionDivergence G x z := by
  have hr (a : Index d) : quaternionRealD (F a) x z a = quaternionRealD (G a) x z a := by
    unfold quaternionRealD
    congr 1
    funext t
    exact heq a _ z hY
  have hi (a : Index d) (c : ℂ) :
      quaternionImagD (F a) x z a c = quaternionImagD (G a) x z a c := by
    unfold quaternionImagD
    apply Filter.EventuallyEq.deriv_eq
    have hn : ∀ᶠ t : ℝ in 𝓝 0, imaginaryLine z (Pi.single a c) t none ≠ 0 :=
      (hasDerivAt_imaginaryLine z (Pi.single a c) none).continuousAt.eventually_ne
        (by simpa only [imaginaryLine_zero] using hY)
    filter_upwards [hn] with t ht
    exact heq a x _ ht
  unfold quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  rw [hr, hi, hi]
theorem modeCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => modeCurrent κ cR cI v q w a b) x z = 0 := by
  rw [quaternionDivergence_congr_on_nonzero _ _
    (fun a q w hw => modeCurrent_paired_expansion κ cR cI v q w hw a b) x z hY]
  exact wavePairedQuaternion_finset_divergence Finset.univ
    (fun p : ι × ι => κ p.1) (fun p : ι × ι => κ p.2)
    (fun p : ι × ι => (1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => (1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => v p.1) (fun p : ι × ι => v p.2) x z hY b
public def frequencyNormalization (d : ℕ) (κ : ℝ) : ℝ := κ ^ ((d : ℝ) / 2)
public def normalizedModeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Quaternion ℝ :=
  modeAmplitude κ (frequencyNormalization d κ * cR) (frequencyNormalization d κ * cI) v x z
theorem phaseComplex_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseComplex (r * cR) (r * cI) L x = (r : ℂ) * phaseComplex cR cI L x := by
  apply Complex.ext <;> simp [phaseComplex, phaseF_scale, phaseG_scale]
theorem normalizedEnvelope_formula {d : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    frequencyNormalization d κ * modeEnvelope κ v z =
      (κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) := by
  have hy : 0 < ‖z none‖ := norm_pos_iff.mpr hY
  rw [Real.div_rpow hκ.le hy.le, Real.rpow_def_of_pos hy]
  unfold frequencyNormalization modeEnvelope
  rw [show -(d : ℝ) / 2 * Real.log ‖z none‖ -
      κ * ‖z none‖ / 2 * squaredDistance (ratio z) v =
      -(Real.log ‖z none‖ * ((d : ℝ) / 2)) +
        (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) by ring,
    Real.exp_add, Real.exp_neg]
  ring
theorem normalizedModeAmplitude_formula {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    normalizedModeAmplitude κ cR cI v x z =
      movingEmbed (movingUnit z)
        (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
          Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) : ℝ) *
          phaseComplex cR cI (modeCovector κ v) x) := by
  unfold normalizedModeAmplitude modeAmplitude
  rw [phaseComplex_scale, ← normalizedEnvelope_formula κ hκ v z hY]
  congr 1
  push_cast
  ring
public def waveCurrent {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  currentMatrix (ratio z) (fun j i => (v j i : ℂ))
    (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)
theorem waveCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => waveCurrent κ cR cI v q w a b) x z = 0 :=
  modeCurrent_divergence κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY b
theorem waveCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    (waveCurrent κ cR cI v x z).IsHermitian :=
  currentMatrix_isHermitian _ _ _
theorem waveCurrent_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (ξ a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a).re :=
  currentMatrix_quadratic_nonneg _ _ _ _
theorem waveCurrent_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow (ratio z) a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a = 0 :=
  currentMatrix_image_tangent _ _ _ _
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Smooth ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def realQCLM : ℝ →L[ℝ] Quaternion ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
public def complexKCLM : ℂ →L[ℝ] Quaternion ℝ :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight (complexK Complex.I)
theorem realQCLM_apply (r : ℝ) : realQCLM r = (r : Quaternion ℝ) := by
  ext <;> simp [realQCLM]
theorem complexKCLM_apply (c : ℂ) : complexKCLM c = complexK c := by
  ext <;> simp [complexKCLM, complexK]
theorem contDiff_complexK : ContDiff ℝ ⊤ (fun c : ℂ => complexK c) := by
  have heq : (fun c : ℂ => complexK c) = complexKCLM :=
    funext (fun c => (complexKCLM_apply c).symm)
  rw [heq]
  exact complexKCLM.contDiff
public def quaternionReCLM : Quaternion ℝ →L[ℝ] ℝ :=
  { QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) with cont := Quaternion.continuous_re }
theorem contDiff_starQ : ContDiff ℝ ⊤ (star : Quaternion ℝ → Quaternion ℝ) := by
  have hr : ContDiff ℝ ⊤ (fun q : Quaternion ℝ => (q.re : Quaternion ℝ)) := by
    convert realQCLM.contDiff.comp quaternionReCLM.contDiff using 1
    funext q
    exact (realQCLM_apply _).symm
  convert (hr.add hr).sub contDiff_id using 1
  funext q
  ext <;> simp
theorem contDiff_movingEmbed :
    ContDiff ℝ ⊤ (fun p : ℂ × ℂ => movingEmbed p.1 p.2) := by
  have he : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => complexK p.1) :=
    contDiff_complexK.comp contDiff_fst
  have hr : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.re : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    funext p
    exact (realQCLM_apply _).symm
  have hi : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.im : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    funext p
    exact (realQCLM_apply _).symm
  exact hr.add ((he.mul contDiff_const).mul hi)
theorem contDiffAt_ratio {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    ContDiffAt ℝ ⊤ (fun w => ratio w i) z := by
  unfold ratio
  simp only [div_eq_mul_inv]
  fun_prop (disch := assumption)
theorem contDiffAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (movingUnit (d := d)) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hC : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  change ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => w none / (‖w none‖ : ℂ)) z
  simpa only [div_eq_mul_inv] using
    (contDiffAt_apply ℝ ℂ none z).mul (hC.fun_inv hn)
theorem contDiffAt_modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (modeEnvelope κ v) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hd : ContDiffAt ℝ ⊤ (fun w => squaredDistance (ratio w) v) z := by
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_ratio z hY i).sub contDiffAt_const).norm_sq ℂ
  unfold modeEnvelope
  fun_prop (disch := assumption)
theorem contDiff_phaseComplex {d : ℕ} (cR cI : ℝ) (L : Index d → ℝ) :
    ContDiff ℝ ⊤ (phaseComplex cR cI L) := by
  have hF : ContDiff ℝ ⊤ (phaseF cR cI L) := by unfold phaseF phaseArgument; fun_prop
  have hG : ContDiff ℝ ⊤ (phaseG cR cI L) := by unfold phaseG phaseArgument; fun_prop
  have heq : phaseComplex cR cI L =
      (fun x => (phaseF cR cI L x : ℂ) + Complex.I * (phaseG cR cI L x : ℂ)) := by
    funext x
    apply Complex.ext <;> simp [phaseComplex]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hF).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hG))
theorem contDiffAt_modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeAmplitude κ cR cI v p.1 p.2)
      (x, z) := by
  have he := (contDiffAt_movingUnit z hY).comp (x, z) contDiffAt_snd
  have hn := (contDiffAt_modeEnvelope κ v z hY).comp (x, z) contDiffAt_snd
  have hp := (contDiff_phaseComplex cR cI (modeCovector κ v)).contDiffAt.comp (x, z) contDiffAt_fst
  have hnc := Complex.ofRealCLM.contDiff.contDiffAt.comp (x, z) hn
  exact contDiff_movingEmbed.contDiffAt.comp (x, z) (he.prodMk (hnc.mul hp))
theorem contDiffAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    ContDiffAt ℝ ⊤ (fun w => tangentField v w a) z := by
  have hr := contDiffAt_ratio z hY
  cases a with
  | none => exact contDiffAt_const
  | some a =>
    cases a with
    | none =>
      change ContDiffAt ℝ ⊤ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change ContDiffAt ℝ ⊤ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop
theorem contDiffAt_modeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeCurrent κ cR cI v p.1 p.2 a b)
      (x, z) := by
  have hχ (a : Index d) : ContDiffAt ℝ ⊤
      (fun p : (Index d → ℝ) × (Index d → ℂ) =>
        currentColumn (ratio p.2) (fun j i => (v j i : ℂ))
          (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) p.1 p.2) a) (x, z) := by
    apply ContDiffAt.sum
    intro j _
    have hV := (contDiffAt_tangentField (v j) z hY a).comp (x, z) contDiffAt_snd
    exact (contDiff_complexK.contDiffAt.comp (x, z) hV).mul
      (contDiff_starQ.contDiffAt.comp (x, z)
        (contDiffAt_modeAmplitude (κ j) (cR j) (cI j) (v j) x z hY))
  exact (hχ a).mul (contDiff_starQ.contDiffAt.comp (x, z) (hχ b))
theorem contDiffAt_waveCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => waveCurrent κ cR cI v p.1 p.2 a b)
      (x, z) :=
  contDiffAt_modeCurrent κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY a b
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Strong ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def threeSlotMatrixDerivative {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ)
    (p : Index d × Fin 3) : Matrix (Index d) (Index d) (Quaternion ℝ) := fun r s =>
  ![quaternionRealD (fun q w => A q w r s) x z p.1,
    quaternionImagD (fun q w => A q w r s) x z p.1 1,
    quaternionImagD (fun q w => A q w r s) x z p.1 Complex.I] p.2
theorem strongDivergence_eq_quaternionDivergence {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b =
      quaternionDivergence (fun a q w => A q w a b) x z := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  simp [threeSlotMatrixDerivative, OAI.Analysis.Calculus.Quaternion.threeSlots, Fin.sum_univ_succ, qi, qj]
  ext <;> simp <;> ring
theorem waveCurrent_strongDivergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (waveCurrent κ cR cI v) x z) b = 0 := by
  rw [strongDivergence_eq_quaternionDivergence]
  exact waveCurrent_divergence κ cR cI v x z hY b
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CurrentOperations ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
section Algebra
variable {m s : Type*} [Fintype m] [Fintype s]
theorem strongDivergence_add (e : s → Q) (dA dB : m × s → Matrix m m Q) (b : m) :
    strongDivergence e (fun p => dA p + dB p) b =
      strongDivergence e dA b + strongDivergence e dB b := by
  simp [strongDivergence, mul_add, Finset.sum_add_distrib]
theorem strongDivergence_smul (e : s → Q) (dA : m × s → Matrix m m Q)
    (c : ℝ) (b : m) :
    strongDivergence e (fun p => c • dA p) b = c • strongDivergence e dA b := by
  simp [strongDivergence, Finset.smul_sum]
theorem strongDivergence_weighted (e : s → Q) (A : Matrix m m Q)
    (dA : m × s → Matrix m m Q) (g : ℝ) (dg : m × s → ℝ) (b : m) :
    strongDivergence e (fun p => dg p • A + g • dA p) b =
      (star (gradientMap e dg) ᵥ* A) b + g • strongDivergence e dA b := by
  rw [strongDivergence_add, strongDivergence_smul]
  congr 1
  simp [strongDivergence, Matrix.vecMul, dotProduct, gradientMap, Finset.sum_mul]
end Algebra
section Differential
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s]
private theorem fderiv_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} {A : E → F} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  have hF := (hg.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_comm] using! congrArg (fun L => L v) hF
theorem fderiv_current_smul {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  exact fderiv_real_smul hg hA v
theorem strongDivergence_current_smul (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b =
      (star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x) b +
        g x • strongDivergence e (fun p => fderiv ℝ A x (d p)) b := by
  simp only [fderiv_current_smul hg hA]
  exact strongDivergence_weighted e (A x) _ (g x) _ b
theorem strongDivergence_current_smul_zero (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x)
    (hG : star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x = 0)
    (hdiv : ∀ b, strongDivergence e (fun p => fderiv ℝ A x (d p)) b = 0) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b = 0 := by
  rw [strongDivergence_current_smul e d hg hA, hG, hdiv]
  simp
end Differential
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise
public abbrev CurrentSpace (d : ℕ) := (Index d → ℝ) × (Index d → ℂ)
public def currentDirection {d : ℕ} (p : Index d × Fin 3) : CurrentSpace d :=
  ![(Pi.single p.1 1, 0), (0, Pi.single p.1 1), (0, Pi.single p.1 Complex.I)] p.2
theorem deriv_affineLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hF.comp_hasDerivAt 0 hline).deriv
theorem fderiv_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) (a b : m) :
    fderiv ℝ (fun y => A y a b) x v = (fderiv ℝ A x v) a b := by
  have h₁ := (hasFDerivAt_pi'.mp hA.hasFDerivAt) a
  have h₂ := (hasFDerivAt_pi'.mp h₁) b
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using!
    congrArg (fun L => L v) h₂.fderiv
theorem differentiableAt_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (a b : m) :
    DifferentiableAt ℝ (fun y => A y a b) x :=
  ((hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hA.hasFDerivAt) a)) b).differentiableAt
theorem fderiv_currentDirection {d : ℕ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ)}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (p : Index d × Fin 3) :
    fderiv ℝ (fun q : CurrentSpace d => A q.1 q.2) (x, z) (currentDirection p) =
      threeSlotMatrixDerivative A x z p := by
  apply Matrix.ext
  intro a b
  rw [← fderiv_matrix_entry hA]
  have he := differentiableAt_matrix_entry hA a b
  have hd := (deriv_affineLine he (currentDirection p)).symm
  obtain ⟨c, α⟩ := p
  fin_cases α
  all_goals
    convert hd using 1
    apply congrArg (fun f : ℝ → Quaternion ℝ => deriv f 0)
    funext t
    congr 1 ; ext i ;
      simp [currentDirection]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
public def fiberQuadratic {d : ℕ} (W : Fin d → ℂ) : ℂ := ∑ i, W i * W i
public def fiberDenominator {d : ℕ} (W : Fin d → ℂ) : ℂ := 1 + fiberQuadratic W / 2
public def fiberInverse {d : ℕ} (T : ℂ) (W : Fin d → ℂ) (F : ℂ) : Index d → ℂ
  | none => (T + F) / fiberDenominator W
  | some none => (T + F) / fiberDenominator W - T
  | some (some i) => W i * ((T + F) / fiberDenominator W)
theorem norm_fiberQuadratic_le {d : ℕ} (W : Fin d → ℂ) :
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i‖ ^ 2 := by
  calc
    ‖fiberQuadratic W‖ ≤ ∑ i, ‖W i * W i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, pow_two]
theorem fiberDenominator_ne_zero {d : ℕ} (W : Fin d → ℂ)
    (hW : (∑ i, ‖W i‖ ^ 2) < 2) : fiberDenominator W ≠ 0 := by
  have hb := norm_fiberQuadratic_le W
  have hsmall : ‖fiberQuadratic W / 2‖ < 1 := by
    rw [norm_div]
    norm_num
    linarith
  intro h
  have heq : fiberQuadratic W / 2 = -1 := by
    have := h
    unfold fiberDenominator at this
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using this)
  rw [heq] at hsmall
  norm_num at hsmall
theorem fiberInverse_Y_ne_zero {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    fiberInverse T W F none ≠ 0 := div_ne_zero hN hD
theorem ratio_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    ratio (fiberInverse T W F) = W := by
  funext i
  simp [ratio, fiberInverse, div_ne_zero hN hD]
theorem fiberInverse_time {d : ℕ} (T F : ℂ) (W : Fin d → ℂ) :
    fiberInverse T W F none - fiberInverse T W F (some none) = T := by
  simp [fiberInverse]
private theorem fiberInverse_phi_algebra (T F q : ℂ)
    (_ : T + F ≠ 0) (hD : 1 + q / 2 ≠ 0) :
    (T + F) / (1 + q / 2) - T +
      q * ((T + F) / (1 + q / 2)) ^ 2 / (2 * ((T + F) / (1 + q / 2))) = F := by
  have h2 : 2 + q ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h2]
  ring
theorem phi_fiberInverse {d : ℕ} (T F : ℂ) (W : Fin d → ℂ)
    (hN : T + F ≠ 0) (hD : fiberDenominator W ≠ 0) :
    phi (fiberInverse T W F) = F := by
  have hs (Y : ℂ) : (∑ i, (W i * Y) * (W i * Y)) = fiberQuadratic W * Y ^ 2 := by
    simp only [fiberQuadratic, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [phi, fiberInverse]
  rw [hs]
  exact fiberInverse_phi_algebra T F (fiberQuadratic W) hN hD
public def fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => 10 * phi z / (a : ℂ)
  | some i => ratio z i / (w : ℂ)
public def fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  (∑ i, ‖fiberMap w a z i‖ ^ 2) - 1
theorem fiberDefining_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberDefining w a z =
      (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 + 100 * ‖phi z‖ ^ 2 / a ^ 2 - 1 := by
  simp only [fiberDefining, Fintype.sum_option, fiberMap, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  norm_num
  rw [← Finset.sum_div]
  ring
theorem contDiffAt_phi_real {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
theorem contDiffAt_fiberMap {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℝ ⊤ (fun q => fiberMap w a q i) z := by
  cases i with
  | none => exact (contDiffAt_const.mul (contDiffAt_phi_real z hY)).div_const _
  | some i => exact (contDiffAt_ratio z hY i).div_const _
theorem contDiffAt_fiberDefining {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberDefining w a) z := by
  apply ContDiffAt.sub _ contDiffAt_const
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_fiberMap w a z hY i).norm_sq ℂ
theorem fiber_ratio_bound {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : 0 < w) (hr : fiberDefining w a z ≤ 0) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ w ^ 2 := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  have hb : (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 ≤ 1 := by linarith
  exact (div_le_one (sq_pos_of_pos hw)).mp hb
theorem fiberDenominator_ne_zero_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : fiberDenominator (ratio z) ≠ 0 := by
  apply fiberDenominator_ne_zero
  have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  linarith
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Kernel ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
open scoped Matrix
public def ratioRow {d : ℕ} (z : Index d → ℂ) (i : Fin d) : Index d → ℂ
  | none => -ratio z i / z none
  | some none => 0
  | some (some j) => if j = i then 1 / z none else 0
theorem ratioRow_apply {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) (i : Fin d) :
    (∑ b, ratioRow z i b * h b) = ratioSlope z h i := by
  simp [Fintype.sum_option, ratioRow, ratioSlope, ratio]
  field_simp
  ring
public def fiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) ℂ
  | none, b => (10 / (a : ℂ)) * phaseRow (ratio z) b
  | some i, b => (1 / (w : ℂ)) * ratioRow z i b
theorem hasDerivAt_ratio_complexLine {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    HasDerivAt (fun t : ℂ => ratio (fun b => z b + t * h b) i) (ratioSlope z h i) 0 := by
  have hz (b : Index d) : HasDerivAt (fun t : ℂ => z b + t * h b) (h b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h b)).const_add (z b)
  simpa [ratio, ratioSlope] using (hz (some (some i))).fun_div (hz none) (by simpa using hY)
theorem hasDerivAt_fiberMap_complexLine {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    HasDerivAt (fun t : ℂ => fiberMap w a (fun b => z b + t * h b) i)
      ((fiberJacobian w a z *ᵥ h) i) 0 := by
  cases i with
  | none =>
    exact (((hasDerivAt_phi_line z h hY).const_mul (10 : ℂ)).div_const (a : ℂ)).congr_deriv (by
      simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]; ring)
  | some i =>
    exact ((hasDerivAt_ratio_complexLine z h hY i).div_const (w : ℂ)).congr_deriv (by
      simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum]
      rw [ratioRow_apply z h hY i]; ring)
public def fiberKernelVector {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => 1
  | some none => -fiberQuadratic (ratio z) / 2
  | some (some i) => ratio z i
theorem fiberKernelVector_eq_tangent {d : ℕ} (z : Index d → ℂ) :
    fiberKernelVector z = tangentVector (ratio z) (ratio z) := by
  funext b
  cases b with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some i => simp [fiberKernelVector, tangentVector]
theorem fiberKernelVector_ne_zero {d : ℕ} (z : Index d → ℂ) : fiberKernelVector z ≠ 0 := by
  intro h
  have h0 := congrFun h none
  norm_num [fiberKernelVector] at h0
theorem fiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberJacobian w a z *ᵥ fiberKernelVector z = 0 := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      fiberKernelVector_eq_tangent, background_tangent, mul_zero, Pi.zero_apply]
  | some i =>
    simp [Matrix.mulVec, dotProduct, fiberJacobian, Fintype.sum_option, ratioRow,
      fiberKernelVector]
    ring
theorem fiberJacobian_kernel_unique {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hJ : fiberJacobian w a z *ᵥ h = 0) :
    h = fun b => fiberKernelVector z b * h none := by
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hx (i : Fin d) : h (some (some i)) = ratio z i * h none := by
    have he := congrFun hJ (some i)
    have hr : (1 / (w : ℂ)) * ratioSlope z h i = 0 := by
      simpa only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
        ratioRow_apply z h hY i, Pi.zero_apply] using he
    have hs := (mul_eq_zero.mp hr).resolve_left (div_ne_zero one_ne_zero hwC)
    unfold ratioSlope at hs
    unfold ratio
    field_simp at hs ⊢
    linear_combination hs
  have hp : (∑ b, phaseRow (ratio z) b * h b) = 0 := by
    have he := congrFun hJ none
    have hr : (10 / (a : ℂ)) * (∑ b, phaseRow (ratio z) b * h b) = 0 := by
      simpa only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
        Pi.zero_apply] using he
    exact (mul_eq_zero.mp hr).resolve_left (div_ne_zero (by norm_num) haC)
  have hs : h (some none) = (-fiberQuadratic (ratio z) / 2) * h none := by
    simp only [Fintype.sum_option, phaseRow, one_mul] at hp
    simp_rw [hx] at hp
    have hsum : (∑ i, ratio z i * (ratio z i * h none)) =
        fiberQuadratic (ratio z) * h none := by
      simp only [fiberQuadratic, Finset.sum_mul, mul_assoc]
    rw [hsum] at hp
    change _ + (_ + _) = 0 at hp
    unfold fiberQuadratic at hp ⊢
    linear_combination hp
  funext b
  cases b with
  | none => simp [fiberKernelVector]
  | some b =>
    cases b with
    | none => exact hs
    | some i => exact hx i
theorem fiberJacobian_spatial_injective {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0)
    (htime : h none = h (some none)) (hJ : fiberJacobian w a z *ᵥ h = 0) : h = 0 := by
  have hu := fiberJacobian_kernel_unique w a z h hw ha hY hJ
  have hs := congrFun hu (some none)
  change h (some none) = (-fiberQuadratic (ratio z) / 2) * h none at hs
  have hz : fiberDenominator (ratio z) * h none = 0 := by
    unfold fiberDenominator
    linear_combination htime + hs
  have h0 := (mul_eq_zero.mp hz).resolve_left hD
  rw [hu]
  simp only [h0, mul_zero]
  rfl
end
end OAI.Analysis.Calculus.Current
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m3 : Prop := Real.log 2 ≤ 1
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m3
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1.H2 :=
  fun hk h a0 a1 => h a0 a1 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1
end
