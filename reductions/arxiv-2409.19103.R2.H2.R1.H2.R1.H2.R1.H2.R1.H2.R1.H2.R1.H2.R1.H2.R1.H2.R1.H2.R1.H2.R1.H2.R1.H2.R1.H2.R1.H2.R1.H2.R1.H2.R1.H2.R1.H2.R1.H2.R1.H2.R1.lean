import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothLineOscillation ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_line_oscillation {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : c ∈ Icc a b) :
    (f c-f a)^2 ≤ (b-a)*(∫ x in a..b, deriv f x^2) := by
  have hi : IntervalIntegrable (deriv f) volume a b := hf.continuous_deriv_one.intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => deriv f x^2) volume a b := (hf.continuous_deriv_one.pow 2).intervalIntegrable a b
  have hsub : uIcc a c ⊆ uIcc a b :=
    uIcc_subset_uIcc_left (by simpa [uIcc_of_le (hc.1.trans hc.2)] using hc)
  have hiac := hi.mono_set hsub
  have hi2ac := hi2.mono_set hsub
  have hFTC : (∫ x in a..c, deriv f x) = f c-f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1
      (hf.continuous.continuousOn.mono (Icc_subset_Icc le_rfl hc.2))
      (fun x _ => (hf.differentiable_one x).hasDerivAt) hiac
  have hmono : (∫ x in a..c, deriv f x^2) ≤ ∫ x in a..b, deriv f x^2 :=
    intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2
      (Eventually.of_forall (fun x => sq_nonneg (deriv f x))) hi2
  have henergy : 0 ≤ ∫ x in a..b, deriv f x^2 :=
    intervalIntegral.integral_nonneg_of_forall (hc.1.trans hc.2) (fun x => sq_nonneg _)
  calc
    _ = (∫ x in a..c, deriv f x)^2 := by rw [hFTC]
    _ ≤ (c-a)*(∫ x in a..c, deriv f x^2) := integral_sq_le_length_mul_integral_sq hc.1 hiac hi2ac
    _ ≤ (c-a)*(∫ x in a..b, deriv f x^2) := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hc.1)
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 a) henergy
 theorem smooth_line_half_payment {f : ℝ → ℝ} {L c : ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hc : c ∈ Icc (-L) L)
    (hosc : (1:ℝ)/2 ≤ f c-f (-L)) :
    1/(8*L) ≤ ∫ x in (-L)..L, deriv f x^2 := by
  have h := smooth_line_oscillation hf hc
  have hs : (1:ℝ)/4 ≤ (f c-f (-L))^2 := by
    nlinarith only [hosc,sq_nonneg (f c-f (-L)-1/2)]
  apply (div_le_iff₀ (by positivity : 0 < 8*L)).mpr
  nlinarith only [h,hs]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPlaneLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_plane_half_payment
    {v : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hv : ∀ y, ContDiff ℝ 1 (v y))
    (hE : Integrable (fun p : ℝ × ℝ => deriv (v p.1) p.2^2) (volume.prod volume))
    {J : Set ℝ} (_hJ : MeasurableSet J) (hJf : volume J ≠ ∞)
    (hcross : ∀ᵐ y ∂volume.restrict J, ∃ c ∈ Icc (-L) L,
      (1:ℝ)/2 ≤ v y c-v y (-L)) :
    (volume J).toReal/(8*L) ≤ ∫ p : ℝ × ℝ, deriv (v p.1) p.2^2 ∂(volume.prod volume) := by
  let E := fun p : ℝ × ℝ => deriv (v p.1) p.2^2
  let μ := (volume.restrict J).prod (volume.restrict (Ioc (-L) L))
  have hEr : Integrable E μ := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact hE.restrict
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJf
  have hLL : -L ≤ L := by linarith
  have hbound : ∀ᵐ y ∂volume.restrict J,
      1/(8*L) ≤ ∫ x in Ioc (-L) L, deriv (v y) x^2 := by
    filter_upwards [hcross] with y hy
    obtain ⟨c,hc,hcjump⟩ := hy
    simpa only [intervalIntegral.integral_of_le hLL] using smooth_line_half_payment hL (hv y) hc hcjump
  calc
    _ = ∫ _y in J, (1/(8*L) : ℝ) := by
      rw [integral_const]
      simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul,div_eq_mul_inv,one_mul]
    _ ≤ ∫ y in J, ∫ x in Ioc (-L) L, deriv (v y) x^2 :=
      integral_mono_ae (integrable_const _) hEr.integral_prod_left hbound
    _ = ∫ p, E p ∂μ := (integral_prod _ hEr).symm
    _ = ∫ p in J ×ˢ Ioc (-L) L, E p ∂(volume.prod volume) := by
      dsimp only [μ]
      rw [Measure.prod_restrict]
    _ ≤ _ := setIntegral_le_integral hE (Eventually.of_forall (fun p => sq_nonneg _))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevLinePayment ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem sobolev_coordinate_line_payment
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    (W : DeGiorgi.MemW1pWitness 2 v univ)
    {L : ℝ} (hL : 0 < L) (hs : tsupport v ⊆ ball 0 L)
    (i : Fin 2) {J : Set ℝ} (hJ : MeasurableSet J) (hJL : J ⊆ Icc (-L) L)
    (hcross : ∀ y ∈ J, ∃ c ∈ Icc (-L) L, v (physicalCoordinateLine i y c) = 1) :
    (volume J).toReal/(8*L) ≤ ∫ x, ‖W.weakGrad x‖^2 := by
  have hcompact : HasCompactSupport v :=
    (isCompact_closedBall (0 : EuclideanPlane) L).of_isClosed_subset (isClosed_tsupport v)
      (hs.trans ball_subset_closedBall)
  have hvLp : MemLp v 2 volume := by simpa only [Measure.restrict_univ] using W.memLp
  have happrox := planarMollification_uniform_on_compact hvLp.aestronglyMeasurable
    (isCompact_closedBall (0 : EuclideanPlane) (2*L)) isOpen_univ (subset_univ _)
    hv.continuousOn (show (0 : ℝ) < 1/8 by norm_num)
  have hnorm (y x : ℝ) (hy : y ∈ Icc (-L) L) (hx : x ∈ Icc (-L) L) :
      physicalCoordinateLine i y x ∈ closedBall 0 (2*L) := by
    rw [mem_closedBall_zero_iff]
    exact (physicalCoordinateLine_norm_le i y x).trans (by
      have hx' : |x| ≤ L := abs_le.mpr hx
      have hy' : |y| ≤ L := abs_le.mpr hy
      linarith)
  have hzero (y : ℝ) : v (physicalCoordinateLine i y (-L)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hb := mem_ball_zero_iff.mp (hs hx)
    have ha := PiLp.norm_apply_le (physicalCoordinateLine i y (-L)) i
    rw [physicalCoordinateLine_coordinate,Real.norm_eq_abs,abs_neg,abs_of_pos hL] at ha
    exact (not_lt_of_ge ha) hb
  have hpay : ∀ᶠ n in atTop, (volume J).toReal/(8*L) ≤
      ∫ x, (fderiv ℝ (planarMollification v n) x (EuclideanSpace.single i 1))^2 := by
    filter_upwards [happrox] with n hn
    have hf := planarMollification_smooth (hvLp.locallyIntegrable (by norm_num)) n
    rw [← physicalCoordinateLine_energy_eq (hf.of_le (by simp)) i]
    apply smooth_plane_half_payment hL
      (fun y => (hf.comp (physicalCoordinateLine_contDiff i y)).of_le (by simp))
      (physicalCoordinateLine_energy_integrable (hf.of_le (by simp)) i
        (planarMollification_partial_memLp W hcompact n i).integrable_sq) hJ
      (ne_of_lt ((measure_mono hJL).trans_lt measure_Icc_lt_top))
    filter_upwards [ae_restrict_mem hJ] with y hy
    obtain ⟨c,hc,hvc⟩ := hcross y hy
    refine ⟨c,hc,?_⟩
    have hec := hn _ (hnorm y c (hJL hy) hc)
    have hea := hn _ (hnorm y (-L) (hJL hy) ⟨le_rfl,by linarith⟩)
    rw [hvc] at hec
    rw [hzero y] at hea
    change (1:ℝ)/2 ≤ planarMollification v n (physicalCoordinateLine i y c) -
      planarMollification v n (physicalCoordinateLine i y (-L))
    have hc' := (abs_lt.mp hec).1
    have ha' := (abs_lt.mp hea).2
    linarith
  have hgrad : MemLp (fun x => W.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  have hlim := integral_sq_tendsto_of_L2
    (fun n => planarMollification_partial_memLp W hcompact n i) hgrad
    (planarMollification_tendsto_gradient_L2 W i)
  refine (ge_of_tendsto hlim hpay).trans ?_
  have hn : Integrable (fun x => ‖W.weakGrad x‖^2) volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_norm_memLp.integrable_sq
  apply integral_mono_ae hgrad.integrable_sq hn
  exact Eventually.of_forall fun x => by
    have hi := PiLp.norm_apply_le (W.weakGrad x) i
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hi 2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevBarrierCollapse ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem measure_zero_of_vanishing_sobolev_barriers
    {v : ℕ → EuclideanPlane → ℝ}
    (W : ∀ n, DeGiorgi.MemW1pWitness 2 (v n) univ)
    (hv : ∀ n, Continuous (v n)) {L : ℝ} (hL : 0 < L)
    (hs : ∀ n, tsupport (v n) ⊆ ball 0 L)
    (hE : Tendsto (fun n => ∫ x, ‖(W n).weakGrad x‖^2) atTop (𝓝 0))
    (i : Fin 2) {J : Set ℝ} (hJ : MeasurableSet J) (hJL : J ⊆ Icc (-L) L)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J,
      ∃ c ∈ Icc (-L) L, v n (physicalCoordinateLine i y c) = 1) :
    volume J = 0 := by
  have hp : ∀ᶠ n in atTop, (volume J).toReal/(8*L) ≤
      ∫ x, ‖(W n).weakGrad x‖^2 := by
    filter_upwards [hcross] with n hn
    exact sobolev_coordinate_line_payment (hv n) (W n) hL (hs n) i hJ hJL hn
  have hz := ge_of_tendsto hE hp
  have hreal : (volume J).toReal = 0 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 8*L)).mp hz
    exact le_antisymm (by simpa only [zero_mul] using hmul) ENNReal.toReal_nonneg
  have hf : volume J ≠ ∞ := ne_of_lt ((measure_mono hJL).trans_lt measure_Icc_lt_top)
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PhysicalFrontierCrossings ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def planeTransverse (i : Fin 2) (z : EuclideanPlane) : ℝ :=
  if i = 0 then z 1 else z 0
 theorem continuous_planeTransverse (i : Fin 2) : Continuous (planeTransverse i) := by
  unfold planeTransverse
  split <;> fun_prop
 theorem physicalCoordinateLine_transverse (i : Fin 2) (y x : ℝ) :
    planeTransverse i (physicalCoordinateLine i y x) = y := by
  fin_cases i
  · change (euclideanPlaneCoordinates.symm (x,y)) 1 = y
    exact congrArg Prod.snd (euclideanPlaneCoordinates.apply_symm_apply (x,y))
  · change (euclideanPlaneCoordinates.symm (y,x)) 0 = y
    exact congrArg Prod.fst (euclideanPlaneCoordinates.apply_symm_apply (y,x))
 theorem physicalCoordinateLine_of_transverse (i : Fin 2) {z : EuclideanPlane} {y : ℝ}
    (hy : planeTransverse i z = y) : physicalCoordinateLine i y (z i) = z := by
  apply euclideanPlaneCoordinates.injective
  fin_cases i <;> simpa [physicalCoordinateLine,planeTransverse] using hy.symm
 theorem exists_coordinate_frontier {U : Set EuclideanPlane}
    (hU : IsOpen U) (hcompact : IsCompact (closure U)) (i : Fin 2) {y : ℝ}
    (hne : ∃ z ∈ closure U, planeTransverse i z = y) :
    ∃ x : ℝ, physicalCoordinateLine i y x ∈ frontier U := by
  let K := closure U ∩ {z : EuclideanPlane | planeTransverse i z = y}
  have hK : IsCompact K := hcompact.inter_right
    (isClosed_eq (continuous_planeTransverse i) continuous_const)
  have hKne : K.Nonempty := by
    obtain ⟨z,hz,hy⟩ := hne
    exact ⟨z,hz,hy⟩
  have hi : Continuous (fun z : EuclideanPlane => z i) := by fun_prop
  obtain ⟨x,hx⟩ := (hK.image hi).exists_isLeast (hKne.image (fun z => z i))
  obtain ⟨z,hz,hzx⟩ := hx.1
  have he : physicalCoordinateLine i y x = z := by
    rw [← hzx]
    exact physicalCoordinateLine_of_transverse i hz.2
  have hxcl : physicalCoordinateLine i y x ∈ closure U := he.symm ▸ hz.1
  have hmin : ∀ w ∈ closure U, planeTransverse i w = y → x ≤ w i := by
    intro w hw hwy
    exact hx.2 (mem_image_of_mem _ ⟨hw,hwy⟩)
  have hnot : physicalCoordinateLine i y x ∉ U := by
    intro hin
    have hn : (physicalCoordinateLine i y) ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (physicalCoordinateLine_contDiff i y).continuous).mem_nhds hin
    obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hn
    have hback : x-ε/2 ∈ ball x ε := by
      rw [mem_ball,Real.dist_eq]
      rw [show x-ε/2-x = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
      linarith
    have hm := hmin _ (subset_closure (hεU hback))
      (physicalCoordinateLine_transverse i y (x-ε/2))
    rw [physicalCoordinateLine_coordinate] at hm
    linarith
  exact ⟨x,by rw [frontier,hU.interior_eq]; exact ⟨hxcl,hnot⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompactBarrierProjection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem abs_planeTransverse_le_norm (i : Fin 2) (z : EuclideanPlane) :
    |planeTransverse i z| ≤ ‖z‖ := by
  unfold planeTransverse
  split <;> simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z _
 theorem projection_measure_zero_of_compact_barriers
    {K : Set EuclideanPlane} (hK : IsCompact K)
    {U : ℕ → Set EuclideanPlane} (hU : ∀ n, IsOpen (U n))
    (hUc : ∀ n, IsCompact (closure (U n)))
    {v : ℕ → EuclideanPlane → ℝ} (W : ∀ n, DeGiorgi.MemW1pWitness 2 (v n) univ)
    (hv : ∀ n, Continuous (v n)) {L : ℝ} (hL : 0 < L)
    (hs : ∀ n, tsupport (v n) ⊆ ball 0 L)
    (hE : Tendsto (fun n => ∫ x, ‖(W n).weakGrad x‖^2) atTop (𝓝 0))
    (htrap : ∀ᶠ n in atTop, K ⊆ closure (U n) ∧ ∀ x ∈ frontier (U n), v n x = 1)
    (i : Fin 2) : volume (planeTransverse i '' K) = 0 := by
  have hcross : ∀ᶠ n in atTop, ∀ y ∈ planeTransverse i '' K,
      ∃ c ∈ Icc (-L) L, v n (physicalCoordinateLine i y c) = 1 := by
    filter_upwards [htrap] with n hn
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨c,hc⟩ := exists_coordinate_frontier (hU n) (hUc n) i ⟨z,hn.1 hz,rfl⟩
    have hone := hn.2 _ hc
    have hsup : physicalCoordinateLine i (planeTransverse i z) c ∈ tsupport (v n) := by
      apply subset_tsupport
      change v n _ ≠ 0
      rw [hone]
      norm_num
    have hnorm := mem_ball_zero_iff.mp (hs n hsup)
    have hcoord := PiLp.norm_apply_le (physicalCoordinateLine i (planeTransverse i z) c) i
    rw [physicalCoordinateLine_coordinate,Real.norm_eq_abs] at hcoord
    exact ⟨c,abs_le.mp (hcoord.trans hnorm.le),hone⟩
  have hJL : planeTransverse i '' K ⊆ Icc (-L) L := by
    obtain ⟨n,hn⟩ := hcross.exists
    intro y hy
    obtain ⟨c,hc,hvone⟩ := hn y hy
    have hsup : physicalCoordinateLine i y c ∈ tsupport (v n) := by
      apply subset_tsupport
      change v n _ ≠ 0
      rw [hvone]
      norm_num
    have hnorm := mem_ball_zero_iff.mp (hs n hsup)
    have hcoord := abs_planeTransverse_le_norm i (physicalCoordinateLine i y c)
    rw [physicalCoordinateLine_transverse] at hcoord
    exact abs_le.mp (hcoord.trans hnorm.le)
  exact measure_zero_of_vanishing_sobolev_barriers W hv hL hs hE i
    (hK.image (continuous_planeTransverse i)).measurableSet hJL hcross
 theorem physical_subsingleton_of_zero_projection_measure
    {K : Set EuclideanPlane} (hK : IsCompact K) (hconn : IsConnected K)
    (hz : ∀ i : Fin 2, volume (planeTransverse i '' K) = 0) : K.Subsingleton := by
  have hone (i : Fin 2) : (planeTransverse i '' K).Subsingleton := by
    have hc := hconn.image _ (continuous_planeTransverse i).continuousOn
    have he := eq_Icc_of_connected_compact hc (hK.image (continuous_planeTransverse i))
    have hle := nonempty_Icc.mp (he ▸ hc.nonempty)
    have hm := hz i
    rw [he,Real.volume_Icc,ENNReal.ofReal_eq_zero] at hm
    intro a ha b hb
    rw [he] at ha hb
    linarith [ha.1,ha.2,hb.1,hb.2]
  intro x hx y hy
  ext i
  fin_cases i
  · simpa [planeTransverse] using hone 1 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  · simpa [planeTransverse] using hone 0 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RetainedCurveImage ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_retained_curve_image (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (hinf : OnePoint.infty ∈ G) {f : Sphere → Sphere}
    (hf : ContinuousOn f G) (ho : ∀ U, IsOpen U → U ⊆ G → IsOpen (f '' U))
    (hi : InjOn f G) (hfix : f OnePoint.infty = OnePoint.infty)
    (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ) (hγ : Continuous γ) (hγi : Injective γ)
    (hfront : range γ = frontier (jordanInterior H))
    (hγG : ∀ t, (γ t : Sphere) ∈ G) :
    ∃ J : ℂ ≃ₜ ℂ,
      Continuous (fun t => finiteCoord (f (γ t : Sphere))) ∧
      range (fun t => finiteCoord (f (γ t : Sphere))) = frontier (jordanInterior J) ∧
      f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) ∧
      f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
        f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J) := by
  have hfinite (t : Circle) : f (γ t : Sphere) ≠ OnePoint.infty :=
    finite_image_of_fixes_infty hi hinf hfix (hγG t)
  let δ := fun t => finiteCoord (f (γ t : Sphere))
  have hδc (t : Circle) : (δ t : Sphere) = f (γ t : Sphere) :=
    CannonMobius.coe_coordinate (hfinite t)
  have hδ : Continuous δ := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have he : ((↑) : ℂ → Sphere) ∘ δ = f ∘ ((↑) : ℂ → Sphere) ∘ γ := funext hδc
    rw [he]
    exact hf.comp_continuous (OnePoint.continuous_coe.comp hγ) hγG
  have hδi : Injective δ := by
    intro s t hst
    apply hγi
    apply OnePoint.coe_injective
    exact hi (hγG s) (hγG t)
      ((hδc s).symm.trans ((congrArg ((↑) : ℂ → Sphere) hst).trans (hδc t)))
  obtain ⟨J,hJ⟩ := hsch δ hδ hδi
  have hJfront : range δ = frontier (jordanInterior J) :=
    (frontier_jordanInterior_eq_circle_range J δ hJ).symm
  have hb : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) := by
    rw [← hfront,← hJfront,image_image,← range_comp,← range_comp]
    congr 1
    funext t
    exact (hδc t).symm
  refine ⟨J,hδ,hJfront,hb,?_⟩
  apply open_image_retained_jordan_side_eq hG hconn hinf H J ?_ hf ho hi hfix hb
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨t,rfl⟩ := hfront.symm ▸ hz
  exact hγG t
 theorem matched_end_subset_retained_side
    {G : Set Sphere} {f : Sphere → Sphere} (hi : InjOn f G)
    (H J : ℂ ≃ₜ ℂ) (Hn Jn : ℕ → ℂ ≃ₜ ℂ)
    (hnest : Antitone (fun n => closedTerminalCap (Hn n)))
    (hfrontG : ∀ n, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (Hn n)) ⊆ G)
    (hboundary : ∀ n, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (Hn n))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (Jn n)))
    (hside : f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J))
    {q : Sphere} (hend : (⋂ n, closedTerminalCap (Hn n)) = {q})
    (hq : q ∈ ((↑) : ℂ → Sphere) '' jordanInterior H) :
    (⋂ n, closedTerminalCap (Jn n)) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J := by
  obtain ⟨n,hn⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap (Hn n)).isClosed) hnest
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H))
    (by rw [hend]; exact singleton_subset_iff.mpr hq)
  exact (iInter_subset _ n).trans
    ((matched_jordan_disk_subset_iff hi H (Hn n) J (Jn n) (hfrontG n) (hboundary n) hside).mp hn)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AnchoredCurveImages ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_anchored_curve_images (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (hinf : OnePoint.infty ∈ G)
    (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ)
    (hf : ∀ n, IsConformalEquivalence (extendAtInfinity (f n)) G (extendAtInfinity (f n) '' G))
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn f F atTop {z : ℂ | (z : Sphere) ∈ G})
    (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ) (hγ : Continuous γ) (hγi : Injective γ)
    (hfront : range γ = frontier (jordanInterior H))
    (hγG : ∀ t, (γ t : Sphere) ∈ G) :
    ∃ (J : ℂ ≃ₜ ℂ) (Jn : ℕ → ℂ ≃ₜ ℂ) (q : ℂ),
      (q : Sphere) ∈ G ∧ F q ∈ jordanInterior J ∧
      Continuous (F ∘ γ) ∧ range (F ∘ γ) = frontier (jordanInterior J) ∧
      (∀ n, range (f n ∘ γ) = frontier (jordanInterior (Jn n))) ∧
      TendstoUniformly (fun n => f n ∘ γ) (F ∘ γ) atTop ∧
      Tendsto (fun n => f n q) atTop (𝓝 (F q)) ∧
      (∀ n, f n q ∈ jordanInterior (Jn n)) ∧
      extendAtInfinity F '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
        extendAtInfinity F '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J) := by
  have hinj (g : ℂ → ℂ)
      (hg : IsConformalEquivalence (extendAtInfinity g) G (extendAtInfinity g '' G)) :
      InjOn (extendAtInfinity g) G := by
    obtain ⟨_,_,gi,_,_,hl,_⟩ := hg
    intro x hx y hy he
    simpa only [hl x hx,hl y hy] using congrArg gi he
  have himg (g : ℂ → ℂ)
      (hg : IsConformalEquivalence (extendAtInfinity g) G (extendAtInfinity g '' G)) :=
    exists_retained_curve_image hsch hG hconn hinf
      (fun p hp => (hg.1 p hp).1.continuousWithinAt)
      (fun U hU hUG => hg.1.isOpen_image hG hU hUG) (hinj g hg) (by rfl)
      H γ hγ hγi hfront hγG
  obtain ⟨J,hJc,hJfront,hJbd,hJside⟩ := himg F hF
  choose Jn hJnc hJnfront hJnbd hJnside using fun n => himg (f n) (hf n)
  have hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨t,rfl⟩ := hfront.symm ▸ hz
    exact hγG t
  obtain ⟨q,hqG,hqH⟩ := exists_domain_point_inside_jordan hG H hbd
  have hinside (g : ℂ → ℂ) (K : ℂ ≃ₜ ℂ)
      (hside : extendAtInfinity g '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
        extendAtInfinity g '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior K)) :
      g q ∈ jordanInterior K := by
    have h := mem_image_of_mem (extendAtInfinity g) (show (q : Sphere) ∈
      G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H) from ⟨hqG,q,hqH,rfl⟩)
    rw [hside] at h
    simpa only [extendAtInfinity_coe,OnePoint.coe_injective.mem_set_image] using h.2
  refine ⟨J,Jn,q,hqG,hinside F J hJside,?_,?_,?_,?_,hlim.tendsto_at hqG,
    fun n => hinside (f n) (Jn n) (hJnside n),hJside⟩
  · simpa only [extendAtInfinity_coe,finiteCoord_coe,Function.comp_def] using hJc
  · simpa only [extendAtInfinity_coe,finiteCoord_coe,Function.comp_def] using hJfront
  · intro n
    simpa only [extendAtInfinity_coe,finiteCoord_coe,Function.comp_def] using hJnfront n
  · apply tendstoUniformlyOn_univ.mp
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
    exact hlim.comp γ (fun t _ => hγG t) hγ.continuousOn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CompactBarrierData ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure CompactBarrierData (K : Set EuclideanPlane) (L η : ℝ) where
  region : Set EuclideanPlane
  open_region : IsOpen region
  compact_closure : IsCompact (closure region)
  contains : K ⊆ closure region
  value : EuclideanPlane → ℝ
  witness : DeGiorgi.MemW1pWitness 2 value univ
  continuous : Continuous value
  support : tsupport value ⊆ ball 0 L
  one : ∀ x ∈ frontier region, value x = 1
  energy : (∫ x, ‖witness.weakGrad x‖^2) < η^2
 theorem compact_barrier_data_subsingleton
    {K : Set EuclideanPlane} (hK : IsCompact K) (hc : IsConnected K)
    {L : ℝ} (hL : 0 < L)
    (D : ∀ s : ℕ, CompactBarrierData K L (1/((s:ℝ)+1))) : K.Subsingleton := by
  have hE : Tendsto (fun s => ∫ x, ‖(D s).witness.weakGrad x‖^2) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at ht
    exact squeeze_zero (fun s => integral_nonneg (fun x => sq_nonneg _))
      (fun s => (D s).energy.le) ht
  apply physical_subsingleton_of_zero_projection_measure hK hc
  intro i
  exact projection_measure_zero_of_compact_barriers hK
    (fun s => (D s).open_region) (fun s => (D s).compact_closure)
    (fun s => (D s).witness) (fun s => (D s).continuous) hL
    (fun s => (D s).support) hE
    (Eventually.of_forall (fun s => ⟨(D s).contains,(D s).one⟩)) i
 theorem exists_compact_barrier_of_curve_images
    {K : Set ℂ} (hK : IsCompact K) (J : ℂ ≃ₜ ℂ) (Jn : ℕ → ℂ ≃ₜ ℂ)
    (γ : Circle → ℂ) (γn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hfront : range γ = frontier (jordanInterior J))
    (hfrontn : ∀ n, range (γn n) = frontier (jordanInterior (Jn n)))
    (hlim : TendstoUniformly γn γ atTop)
    {q : ℂ} {qn : ℕ → ℂ} (hq : q ∈ jordanInterior J)
    (hqlim : Tendsto qn atTop (𝓝 q)) (hqn : ∀ n, qn n ∈ jordanInterior (Jn n))
    (hKJ : K ⊆ jordanInterior J) {L η : ℝ}
    (hbarrier : ∀ᶠ n in atTop,
      ∃ (v : EuclideanPlane → ℝ) (W : DeGiorgi.MemW1pWitness 2 v univ),
        Continuous v ∧ tsupport v ⊆ ball 0 L ∧
        (∀ t, v (complexPlaneCoordinates.symm (γn n t)) = 1) ∧
        (∫ x, ‖W.weakGrad x‖^2) < η^2) :
    Nonempty (CompactBarrierData (complexPlaneCoordinates.symm '' K) L η) := by
  have hret := eventually_compact_subset_jordanInterior_of_anchor J Jn γ γn hγ hfront
    (Eventually.of_forall hfrontn) hlim hq hqlim (Eventually.of_forall hqn) hK hKJ
  obtain ⟨n,hn,hb⟩ := (hret.and hbarrier).exists
  obtain ⟨v,W,hv,hs,hone,hE⟩ := hb
  let U := complexPlaneCoordinates ⁻¹' jordanInterior (Jn n)
  have hUc : IsCompact (closure U) := by
    have he : closure U = complexPlaneCoordinates.symm '' closure (jordanInterior (Jn n)) := by
      calc
        closure U = complexPlaneCoordinates ⁻¹' closure (jordanInterior (Jn n)) :=
          (complexPlaneCoordinates.toHomeomorph.preimage_closure _).symm
        _ = _ := by
          ext x
          constructor
          · intro hx
            exact ⟨complexPlaneCoordinates x,hx,complexPlaneCoordinates.symm_apply_apply x⟩
          · rintro ⟨z,hz,rfl⟩
            simpa only [mem_preimage,complexPlaneCoordinates.apply_symm_apply] using hz
    rw [he]
    exact (isCompact_closure_jordanInterior (Jn n)).image complexPlaneCoordinates.symm.continuous
  refine ⟨⟨U,(jordanInterior_isOpen _).preimage complexPlaneCoordinates.continuous,hUc,
    ?_,v,W,hv,hs,?_,hE⟩⟩
  · rintro x ⟨z,hz,rfl⟩
    apply subset_closure
    change complexPlaneCoordinates (complexPlaneCoordinates.symm z) ∈ jordanInterior (Jn n)
    rw [complexPlaneCoordinates.apply_symm_apply]
    exact hn hz
  · intro x hx
    have hx' : complexPlaneCoordinates x ∈ frontier (jordanInterior (Jn n)) := by
      change x ∈ complexPlaneCoordinates ⁻¹' frontier (jordanInterior (Jn n))
      have he : complexPlaneCoordinates ⁻¹' frontier (jordanInterior (Jn n)) = frontier U :=
        complexPlaneCoordinates.toHomeomorph.preimage_frontier _
      rwa [he]
    obtain ⟨t,ht⟩ := (hfrontn n).symm ▸ hx'
    have h := hone t
    rwa [ht,complexPlaneCoordinates.symm_apply_apply] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveTestHistory ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 public def savedTolerance (n : ℕ) : ℝ :=
  (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε n).saved.tolerance
 theorem savedTolerance_pos (n : ℕ) : 0 < (savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) n :=
  (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε n).saved.tolerance_pos
 theorem history_mono {n k : ℕ} (hnk : n ≤ k) {t : ℝ}
    (ht : t ∈ ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances) : t ∈ ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).tolerances := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hnk
  induction r with
  | zero => exact ht
  | succ r ih =>
    change t ∈ _ :: ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (n+r)).tolerances
    exact List.mem_cons_of_mem _ (ih (Nat.le_add_right _ _))
 theorem savedTolerance_mem (n : ℕ) : (savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) n ∈ ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (n+1)).tolerances :=
  List.mem_cons_self
 theorem later_budget_le_saved {n k : ℕ} (hnk : n+1 ≤ k) :
    recursiveTestBudget ε k ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).tolerances ≤ (1/2 : ℝ)^(k+3)*(savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) n := by
  exact recursiveTestBudget_le_saved k
    (history_mono hsupply hsard hsch hG hinf hTD ha hBa hε T hnk
      (savedTolerance_mem hsupply hsard hsch hG hinf hTD ha hBa hε T n))
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RecursiveTailBudget ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem tail_budget_le_saved {s k : ℕ} (hsk : s+1 ≤ k) (n : ℕ) :
    (∑ j ∈ Finset.range n, recursiveTestBudget ε (k+j) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+j)).tolerances) ≤ (savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s/4 := by
  have hτ := savedTolerance_pos hsupply hsard hsch hG hinf hTD ha hBa hε T s
  have hsum : (∑ j ∈ Finset.Ico k (k+n), recursiveTestBudget ε j ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) j).tolerances) ≤ (savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s/4 := by
    calc
      _ ≤ ∑ j ∈ Finset.Ico k (k+n), (1/2 : ℝ)^(j+3)*(savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s := by
        apply Finset.sum_le_sum
        intro j hj
        exact later_budget_le_saved hsupply hsard hsch hG hinf hTD ha hBa hε T
          (hsk.trans (Finset.mem_Ico.mp hj).1)
      _ ≤ ∑' j : ℕ, (1/2 : ℝ)^(j+3)*(savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s :=
        (summable_geometric_test_budget ((savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s)).sum_le_tsum _ (fun _ _ => by positivity)
      _ = (savedTolerance hsupply hsard hsch hG hinf hTD ha hBa hε T) s/4 := tsum_geometric_test_budget _
  simpa only [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] using hsum
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TrackedTailSequence ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 public def tailIndex (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) :
    (n : ℕ) → Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).family.count
  | 0 => i
  | n+1 => (tailIndex k i n).succ.succ
 public def tailScalar (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) : EuclideanPlane → ℝ :=
  ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).family.test ((tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n)
 public def tailWitness (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) :
    DeGiorgi.MemW1pWitness 2 (tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T k i n)
      (physicalPlaneDomain G) := ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).family.witness ((tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n)
 theorem tail_step_uniform (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) (x : EuclideanPlane) :
    |(tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i (n+1) x-(tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n x| < recursiveTestBudget ε (k+n) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).tolerances := by
  exact (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε (k+n)).data.old_close ((tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n) x
 theorem tail_step_gradient (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) :
    (eLpNorm (fun x => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i (n+1)).weakGrad x-((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G))).toReal <
      recursiveTestBudget ε (k+n) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).tolerances := by
  exact (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+n)).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε (k+n)).data.old_error ((tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n)
 theorem tail_uniform_error (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) (x : EuclideanPlane) :
    |(tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n x-(tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0 x| ≤ ∑ j ∈ Finset.range n,
      recursiveTestBudget ε (k+j) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+j)).tolerances := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := abs_sub_le ((tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i (n+1) x) ((tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n x) ((tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0 x)
    have hs := (tail_step_uniform hsupply hsard hsch hG hinf hTD ha hBa hε T k i n x).le
    rw [Finset.sum_range_succ]
    linarith
 theorem tail_gradient_error (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) :
    dist (((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad_memLp.toLp (((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad))
      (((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad_memLp.toLp (((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad)) ≤
      ∑ j ∈ Finset.range n, recursiveTestBudget ε (k+j) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+j)).tolerances := by
  let F := fun n => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad_memLp.toLp (((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad)
  have hs (j : ℕ) : dist (F j) (F (j+1)) ≤
      recursiveTestBudget ε (k+j) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+j)).tolerances := by
    rw [dist_comm,Lp.dist_edist,Lp.edist_toLp_toLp]
    change (eLpNorm (fun x => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i (j+1)).weakGrad x-((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i j).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G))).toReal ≤ _
    exact (tail_step_gradient hsupply hsard hsch hG hinf hTD ha hBa hε T k i j).le
  rw [dist_comm]
  exact dist_le_range_sum_of_dist_le n (fun {j} _ => hs j)
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TrackedTailGradient ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem tail_gradient_norm_error (k : ℕ) (i : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.count) (n : ℕ) (L : ℝ) :
    (eLpNorm (fun x => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad x-((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤
      ∑ j ∈ Finset.range n, recursiveTestBudget ε (k+j) ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (k+j)).tolerances := by
  have h := tail_gradient_error hsupply hsard hsch hG hinf hTD ha hBa hε T k i n
  rw [Lp.dist_edist,Lp.edist_toLp_toLp] at h
  change (eLpNorm (fun x => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad x-((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad x) 2
    (volume.restrict (physicalPlaneDomain G))).toReal ≤ _ at h
  have hm : MemLp (fun x => ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad x-((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G)) :=
    ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i n).weakGrad_memLp.sub ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) k i 0).weakGrad_memLp
  exact (ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure _
    (Measure.restrict_mono (inter_subset_left : physicalPlaneDomain G ∩ ball 0 L ⊆ physicalPlaneDomain G) le_rfl))).trans h
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PersistentSavedBarriers ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def SavedSeparatingFamily.Holds {G : Set Sphere} {a η : ℝ}
    {p q : EuclideanPlane → ℝ}
    {Wp : DeGiorgi.MemW1pWitness 2 p (physicalPlaneDomain G)}
    {Wq : DeGiorgi.MemW1pWitness 2 q (physicalPlaneDomain G)}
    (S : SavedSeparatingFamily G a η p q Wp Wq) (p' q' : EuclideanPlane → ℝ) : Prop :=
  ∀ i,
    (∀ z ∈ S.neighborhood i, S.barrier i (planePair (p' (complexPlaneCoordinates.symm z))
      (q' (complexPlaneCoordinates.symm z))) = 1) ∧
    (∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
      S.barrier i (planePair (p' (complexPlaneCoordinates.symm z))
        (q' (complexPlaneCoordinates.symm z))) = 0) ∧
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => S.barrier i (planePair (p' x) (q' x)))
      (physicalPlaneDomain G ∩ ball 0 (65*a)),
      (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem saved_barriers_persist (s n : ℕ) :
    let step := ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s
    let ip : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count := (0 : Fin (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+1)).succ
    let iq : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count :=
      ⟨0,by change 0 < ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+2; omega⟩
    step.saved.Holds ((tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) ip n) ((tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) iq n) := by
  let step := ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s
  let ip : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count := (0 : Fin (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+1)).succ
  let iq : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count :=
      ⟨0,by change 0 < ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+2; omega⟩
  let p := (tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) ip n
  let q := (tailScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) iq n
  let τ := step.saved.tolerance
  have hτ : 0 < τ := step.saved.tolerance_pos
  have hb := tail_budget_le_saved hsupply hsard hsch hG hinf hTD ha hBa hε T
    (s := s) (k := s+1) le_rfl n
  have hpE (x : EuclideanPlane) : |p x-step.data.p x| ≤ τ/4 :=
    (tail_uniform_error hsupply hsard hsch hG hinf hTD ha hBa hε T (s+1) ip n x).trans hb
  have hqE (x : EuclideanPlane) : |q x-step.data.q x| ≤ τ/4 :=
    (tail_uniform_error hsupply hsard hsch hG hinf hTD ha hBa hε T (s+1) iq n x).trans hb
  have hopen := (isOpen_physicalPlaneDomain hG).inter (isOpen_ball (x := (0 : EuclideanPlane)) (ε := 65*a))
  let Wp := ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) ip n).restrict hopen inter_subset_left
  let Wq := ((tailWitness hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1) iq n).restrict hopen inter_subset_left
  apply step.saved.stable p q
    (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.continuous _)
    (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.continuous _) Wp Wq
  · intro x
    have he : planePair (p x) (q x)-planePair (step.data.p x) (step.data.q x) =
        planePair (p x-step.data.p x) (q x-step.data.q x) := by
      ext i
      fin_cases i <;> simp
    rw [he]
    exact (planePair_norm_le _ _).trans (by linarith [hpE x,hqE x])
  · have hg := (tail_gradient_norm_error hsupply hsard hsch hG hinf hTD ha hBa hε T
      (s+1) ip n (65*a)).trans hb
    exact hg.trans (show τ/4 ≤ τ by linarith)
  · have hg := (tail_gradient_norm_error hsupply hsard hsch hG hinf hTD ha hBa hε T
      (s+1) iq n (65*a)).trans hb
    exact hg.trans (show τ/4 ≤ τ by linarith)
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPairCutoff ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem compact_pair_cutoff_witness
    {U : Set EuclideanPlane} (hU : IsOpen U) (hUf : volume U ≠ ∞)
    {p q : EuclideanPlane → ℝ} (hp : Continuous p) (hq : Continuous q)
    (Wp : DeGiorgi.MemW1pWitness 2 p univ) (Wq : DeGiorgi.MemW1pWitness 2 q univ)
    {Φ θ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hsθ : HasCompactSupport θ)
    (hθU : tsupport θ ⊆ U) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => θ x*Φ (planePair (p x) (q x))) univ,
      (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict U,
        W.weakGrad x i = θ x*(
          fderiv ℝ Φ (planePair (p x) (q x)) (EuclideanSpace.single (0 : Fin 2) 1)*Wp.weakGrad x i+
          fderiv ℝ Φ (planePair (p x) (q x)) (EuclideanSpace.single (1 : Fin 2) 1)*Wq.weakGrad x i)+
          fderiv ℝ θ x (EuclideanSpace.single i 1)*Φ (planePair (p x) (q x))) ∧
      (∀ i : Fin 2, ∀ᵐ x ∂volume, x ∉ U → W.weakGrad x i = 0) := by
  let P := fun x => Φ (planePair (p x) (q x))
  let A := localPairChainWitness hU hUf hp hq (Wp.restrict hU (subset_univ U))
    (Wq.restrict hU (subset_univ U)) hΦ hB hC hΦb hΦd
  obtain ⟨C₀,hC₀⟩ := hθ.continuous.bounded_above_of_compact_support hsθ
  obtain ⟨C₁,hC₁⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hsθ.fderiv ℝ)
  let J := A.mul_smooth_bounded_p (by norm_num) hU hθ
    (le_max_right C₀ 0) (le_max_right C₁ 0)
    (fun x => by simpa only [Real.norm_eq_abs] using (hC₀ x).trans (le_max_left C₀ 0))
    (fun x => (hC₁ x).trans (le_max_left C₁ 0))
  obtain ⟨W⟩ := exists_global_compact_cutoff_witness hU A.memW1p hθ hsθ hθU
  have hW := (W.restrict hU (subset_univ U)).ae_eq hU J
  refine ⟨W,?_,?_⟩
  · intro i
    filter_upwards [hW] with x hx
    have hi := congrArg (fun v : EuclideanPlane => v i) hx
    simpa only [DeGiorgi.MemW1pWitness.restrict,J,DeGiorgi.MemW1pWitness.mul_smooth_bounded_p,
      A,localPairChainWitness,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hi
  · intro i
    filter_upwards [compact_weakGradient_zero_off W i] with x hx hxu
    apply hx
    exact fun ht => hxu (hθU (tsupport_mul_subset_left ht))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ModelOuterCutoff ===
section
open Set Function Filter Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exterior_decay_bound (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) {a : ℝ} (ha : 0 < a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G) :
    ∀ z : ℂ, 2*a ≤ ‖z‖ → ‖M.function z-z‖ ≤ 2*a^2/‖z‖ := by
  have hsub {z : ℂ} (hz : a < ‖z‖) : (z : Sphere) ∈ G := by
    apply hsource
    rintro ⟨w,hw,he⟩
    have hwz : w = z := OnePoint.coe_injective he
    subst w
    have := mem_ball_zero_iff.mp hw
    linarith
  have hf : DifferentiableOn ℂ M.function {z | a < ‖z‖} := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ (hsub hz))).differentiableWithinAt
  have hi : InjOn M.function {z | a < ‖z‖} := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply M.conformal.bijOn.injOn (hsub hz) (hsub hw)
    simpa only [extendAtInfinity_coe] using congrArg ((↑) : ℂ → Sphere) he
  have hn : (fun z : ℂ => M.function z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
    simpa only [extendAtInfinity_coe,finiteCoord_coe] using M.normalized.2
  exact harea.scaled_exterior_decay ha hf hi hn
 theorem exterior_half_bound (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) {a : ℝ} (ha : 0 < a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    {z : ℂ} (hz : 4*a ≤ ‖z‖) : ‖M.function z-z‖ ≤ a/2 := by
  have hn : 0 < ‖z‖ := by linarith
  apply (M.exterior_decay_bound harea ha hsource z (by linarith)).trans
  apply (div_le_iff₀ hn).mpr
  nlinarith
 theorem cutoff_preserves_inner_barrier (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G) {a : ℝ} (ha : 0 < a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    (θ : EuclideanPlane → ℝ)
    (hθone : ∀ x ∈ closedBall 0 (64*a), θ x = 1)
    (hθsupp : tsupport θ ⊆ ball 0 ((129/2:ℝ)*a))
    (v : ℂ → ℝ)
    (hv : ∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a → v z = 0) :
    (∀ z : ℂ, (z : Sphere) ∈ G → ‖z‖ < 65*a →
      θ (complexPlaneCoordinates.symm (M.function z))*v z = v z) ∧
    (∀ z : ℂ, (z : Sphere) ∈ G → 65*a ≤ ‖z‖ →
      θ (complexPlaneCoordinates.symm (M.function z))*v z = 0) := by
  have hn (z : ℂ) : ‖complexPlaneCoordinates.symm z‖ = ‖z‖ := by
    simpa only [complexPlaneCoordinates.apply_symm_apply] using
      (complexPlaneCoordinates_norm (complexPlaneCoordinates.symm z)).symm
  have hθzero (z : ℂ) (hz : (129/2:ℝ)*a ≤ ‖M.function z‖) :
      θ (complexPlaneCoordinates.symm (M.function z)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have ht := mem_ball_zero_iff.mp (hθsupp hx)
    rw [hn] at ht
    linarith
  constructor
  · intro z hz hzn
    by_cases hsmall : ‖z‖ ≤ 63*a
    · have hbound : ‖M.function z‖ ≤ 64*a := by
        by_cases h4 : ‖z‖ ≤ 4*a
        · have h := (M.uniform_omitted_and_image_bound harea hG ha hsource).2 z hz h4
          linarith
        · have h := M.exterior_half_bound harea ha hsource (le_of_not_ge h4)
          have ht := norm_le_norm_sub_add (M.function z) z
          linarith
      rw [hθone _ (by simpa only [mem_closedBall,dist_zero_right,hn] using hbound),one_mul]
    · rw [hv z hz (le_of_not_ge hsmall) hzn.le,mul_zero]
  · intro z hz hzn
    have h := M.exterior_half_bound harea ha hsource (by linarith)
    have ht := norm_le_norm_sub_add z (M.function z)
    rw [norm_sub_rev] at ht
    rw [hθzero z (by linarith),zero_mul]
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ModelPairBarrier ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public def pairBarrier (M : CompactScalarModel G u) (i j : Fin m)
    (Φ θ : EuclideanPlane → ℝ) (x : EuclideanPlane) : ℝ :=
  θ x*Φ (planePair (sphereFromPlaneFunction (u i) (M.projection (planeSphere x)))
    (sphereFromPlaneFunction (u j) (M.projection (planeSphere x))))
 theorem pairBarrier_continuous (M : CompactScalarModel G u)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (i j : Fin m) {Φ θ : EuclideanPlane → ℝ} (hΦ : Continuous Φ) (hθ : Continuous θ) :
    Continuous (M.pairBarrier i j Φ θ) :=
  hθ.mul (hΦ.comp (continuous_planePair (M.scalar_continuous hu hs i) (M.scalar_continuous hu hs j)))
 theorem pairBarrier_pullback (M : CompactScalarModel G u) (i j : Fin m)
    (Φ θ : EuclideanPlane → ℝ) {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain G) :
    planeInverseTransport (extendAtInfinity M.function) (M.pairBarrier i j Φ θ) x =
      θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x)))*
        Φ (planePair (u i x) (u j x)) := by
  rw [planeInverseTransport_extendAtInfinity]
  simp only [planeSphere,extendAtInfinity_coe,sphereFromPlaneFunction_coe]
  dsimp only [pairBarrier]
  have he : planeSphere (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) =
      extendAtInfinity M.function (planeSphere x) := by
    simp only [planeSphere,extendAtInfinity_coe,complexPlaneCoordinates.apply_symm_apply]
  rw [he,M.projection_inverse _ hx]
  simp only [planeSphere,sphereFromPlaneFunction_coe,complexPlaneCoordinates.symm_apply_apply]
 theorem pairBarrier_witness (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (i j : Fin m) {a : ℝ} (ha : 0 < a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    {Φ θ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hsΦ : HasCompactSupport Φ)
    (hΦunit : ∀ x, Φ x ∈ Icc (0 : ℝ) 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hsθ : HasCompactSupport θ)
    (hθone : ∀ x ∈ closedBall 0 (64*a), θ x = 1)
    (hθsupp : tsupport θ ⊆ ball 0 ((129/2:ℝ)*a)) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (M.pairBarrier i j Φ θ) univ,
      ∀ k : Fin 2, ∀ᵐ x ∂volume,
        x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) → W.weakGrad x k = 0 := by
  let U : Set EuclideanPlane := ball 0 (66*a)
  have hU : IsOpen U := isOpen_ball
  have hθU : tsupport θ ⊆ U := hθsupp.trans (ball_subset_ball (by linarith))
  obtain ⟨C,hC⟩ := (hsΦ.fderiv ℝ).exists_bound_of_continuous (hΦ.continuous_fderiv (by simp))
  obtain ⟨W,hW,hWzero⟩ := compact_pair_cutoff_witness hU measure_ball_lt_top.ne
    (M.scalar_continuous hu hs i) (M.scalar_continuous hu hs j) (M.witness i) (M.witness j)
    (hΦ.of_le (by simp)) (by norm_num : (0 : ℝ) ≤ 1) (le_max_right C 0)
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hΦunit x).1]; exact (hΦunit x).2)
    (fun x => (hC x).trans (le_max_left C 0)) hθ hsθ hθU
  have hθderiv (x : EuclideanPlane)
      (hx : x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G)) : fderiv ℝ θ x = 0 := by
    have hb := (M.uniform_omitted_and_image_bound harea hG ha hsource).1 (complexPlaneCoordinates x) hx
    have hxb : x ∈ ball 0 (64*a) := by
      rw [mem_ball_zero_iff]
      rw [complexPlaneCoordinates_norm] at hb
      linarith
    have heq : θ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
      exact hθone y (ball_subset_closedBall hy)
    rw [heq.fderiv_eq]
    simp
  refine ⟨W,?_⟩
  intro k
  have hWk := (ae_restrict_iff' hU.measurableSet).mp (hW k)
  filter_upwards [hWk,hWzero k,M.gradient_zero i k,M.gradient_zero j k] with x hx hz hpi hqi hxc
  by_cases hxU : x ∈ U
  · rw [hx hxU,hpi hxc,hqi hxc,hθderiv x hxc]
    simp
  · exact hz hxU
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelPairBarrierEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem pairBarrier_energy (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (i j : Fin m) {a : ℝ} (ha : 0 < a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    {Φ θ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hsΦ : HasCompactSupport Φ)
    (hΦunit : ∀ x, Φ x ∈ Icc (0 : ℝ) 1)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hsθ : HasCompactSupport θ)
    (hθone : ∀ x ∈ closedBall 0 (64*a), θ x = 1)
    (hθsupp : tsupport θ ⊆ ball 0 ((129/2:ℝ)*a))
    (H : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair (u i x) (u j x)))
      (physicalPlaneDomain G ∩ ball 0 (65*a)))
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
      Φ (planePair (u i (complexPlaneCoordinates.symm z)) (u j (complexPlaneCoordinates.symm z))) = 0) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (M.pairBarrier i j Φ θ) univ,
      (∀ k : Fin 2, ∀ᵐ x ∂volume,
        x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) → W.weakGrad x k = 0) ∧
      (∫ x, ‖W.weakGrad x‖^2) =
        ∫ x in physicalPlaneDomain G ∩ ball 0 (65*a), ‖H.weakGrad x‖^2 := by
  obtain ⟨W,hWzero⟩ := M.pairBarrier_witness harea hG hu hs i j ha hsource
    hΦ hsΦ hΦunit hθ hsθ hθone hθsupp
  have hB := M.pairBarrier_continuous hu hs i j hΦ.continuous hθ.continuous
  have hsB : HasCompactSupport (M.pairBarrier i j Φ θ) := hsθ.mul_right
  obtain ⟨hfc,hmap,fi,hfic,hfimap,hl,hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence fi (extendAtInfinity M.function)
      (extendAtInfinity M.function '' G) G :=
    ⟨fun p hp => hfic.isSmoothSphereAt M.image_open hp,hfimap,
      fun p hp => hfc.isSmoothSphereAt hG hp,hmap,hr,hl⟩
  have hfix : fi OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using hl _ hinf
  let v := planeInverseTransport (extendAtInfinity M.function) (M.pairBarrier i j Φ θ)
  obtain ⟨K,hK⟩ := sobolev_conformal_energy_identity heq M.image_open hG
    ⟨_,hinf,rfl⟩ hfix hfic hB hsB W (v := v) (fun _ _ => rfl)
    (M.compact_target_pullback_memLp hG hinf hB hsB)
  have hnormK : (∫ x in physicalPlaneDomain G, ‖K.weakGrad x‖^2) =
      ∫ x in physicalPlaneDomain (extendAtInfinity M.function '' G), ‖W.weakGrad x‖^2 := by
    simpa only [plane_norm_sq] using hK
  have hv := M.cutoff_preserves_inner_barrier harea hG ha hsource θ hθone hθsupp
    (fun z => Φ (planePair (u i (complexPlaneCoordinates.symm z)) (u j (complexPlaneCoordinates.symm z)))) hzero
  have hlocal : (∫ x in physicalPlaneDomain G, ‖K.weakGrad x‖^2) =
      ∫ x in physicalPlaneDomain G ∩ ball 0 (65*a), ‖H.weakGrad x‖^2 := by
    apply localized_weakGradient_energy (isOpen_physicalPlaneDomain hG) K H
    · intro x hx
      change planeInverseTransport _ _ x = _
      rw [M.pairBarrier_pullback i j Φ θ hx.1]
      have hh := hv.1 (complexPlaneCoordinates x) hx.1
        (by simpa only [mem_ball,dist_zero_right,complexPlaneCoordinates_norm] using hx.2)
      simpa only [complexPlaneCoordinates.symm_apply_apply] using hh
    · intro x hx hxn
      change planeInverseTransport _ _ x = 0
      rw [M.pairBarrier_pullback i j Φ θ hx]
      have hh := hv.2 (complexPlaneCoordinates x) hx
        (by simpa only [complexPlaneCoordinates_norm] using hxn.le)
      simpa only [complexPlaneCoordinates.symm_apply_apply] using hh
  have hzE : ∀ᵐ x ∂volume,
      x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) → ‖W.weakGrad x‖^2 = 0 := by
    filter_upwards [hWzero 0,hWzero 1] with x h₀ h₁ hx
    rw [plane_norm_sq,h₀ hx,h₁ hx]
    norm_num
  refine ⟨W,hWzero,?_⟩
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero hzE).symm.trans (hnormK.symm.trans hlocal)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SmallModelBarrier ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_small_pair_barrier (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (i j : Fin m) {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hsΦ : HasCompactSupport Φ)
    (hΦunit : ∀ x, Φ x ∈ Icc (0 : ℝ) 1)
    (H : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair (u i x) (u j x)))
      (physicalPlaneDomain G ∩ ball 0 (65*a)))
    (hH : (eLpNorm H.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η)
    (hzero : ∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
      Φ (planePair (u i (complexPlaneCoordinates.symm z)) (u j (complexPlaneCoordinates.symm z))) = 0)
    {C : Set ℂ} (hCG : ∀ z ∈ C, (z : Sphere) ∈ G) (hCr : C ⊆ ball 0 (65*a))
    (hCone : ∀ z ∈ C,
      Φ (planePair (u i (complexPlaneCoordinates.symm z)) (u j (complexPlaneCoordinates.symm z))) = 1) :
    ∃ (v : EuclideanPlane → ℝ) (W : DeGiorgi.MemW1pWitness 2 v univ),
      Continuous v ∧ tsupport v ⊆ ball 0 (65*a) ∧
      (∀ x, v x ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ C, v (complexPlaneCoordinates.symm (M.function z)) = 1) ∧
      (∫ x, ‖W.weakGrad x‖^2) < η^2 := by
  obtain ⟨θ,D,_hD,hθ,hsθ,hθsupp,hθunit,hθone,_hθD⟩ := exists_physical_disk_cutoff
    (show 64*a < (129/2:ℝ)*a by linarith)
  obtain ⟨W,_hWzero,hWE⟩ := M.pairBarrier_energy harea hG hinf hu hs i j ha hsource
    hΦ hsΦ hΦunit hθ hsθ hθone hθsupp H hzero
  refine ⟨M.pairBarrier i j Φ θ,W,M.pairBarrier_continuous hu hs i j hΦ.continuous hθ.continuous,
    ?_,?_,?_,?_⟩
  · exact tsupport_mul_subset_left.trans (hθsupp.trans (ball_subset_ball (by linarith)))
  · intro x
    exact ⟨mul_nonneg (hθunit x).1 (hΦunit _).1,
      (mul_le_mul (hθunit x).2 (hΦunit _).2 (hΦunit _).1 zero_le_one).trans_eq (one_mul 1)⟩
  · intro z hz
    have hv := (M.cutoff_preserves_inner_barrier harea hG ha hsource θ hθone hθsupp
      (fun z => Φ (planePair (u i (complexPlaneCoordinates.symm z)) (u j (complexPlaneCoordinates.symm z)))) hzero).1
      z (hCG z hz) (mem_ball_zero_iff.mp (hCr hz))
    rw [hCone z hz] at hv
    change θ (complexPlaneCoordinates.symm (M.function z))*Φ
      (planePair (sphereFromPlaneFunction (u i) (M.projection
        (planeSphere (complexPlaneCoordinates.symm (M.function z)))))
        (sphereFromPlaneFunction (u j) (M.projection
        (planeSphere (complexPlaneCoordinates.symm (M.function z)))))) = 1
    have hproj : M.projection (M.function z : Sphere) = (z : Sphere) := by
      simpa only [extendAtInfinity_coe] using M.projection_inverse (z : Sphere) (hCG z hz)
    simpa only [planeSphere,complexPlaneCoordinates.apply_symm_apply,hproj,
      sphereFromPlaneFunction_coe,hCone z hz] using hv
  · rw [hWE]
    have he : (∫ x in physicalPlaneDomain G ∩ ball 0 (65*a), ‖H.weakGrad x‖^2) =
        (eLpNorm H.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal^2 := by
      rw [integral_sq_eq_eLpNorm_toReal_sq H.weakGrad_norm_memLp,
        eLpNorm_norm]
    rw [he]
    exact (sq_lt_sq₀ ENNReal.toReal_nonneg hη.le).mpr hH
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SavedModelBarriers ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem saved_model_barrier (harea : ExteriorCoefficientAreaTheorem) (s n : ℕ)
    (M : CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.test) :
    let S := (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s).saved
    ∀ l : Fin S.count,
      ∃ (v : EuclideanPlane → ℝ) (W : DeGiorgi.MemW1pWitness 2 v univ),
        Continuous v ∧ tsupport v ⊆ ball 0 (65*a) ∧
        (∀ x, v x ∈ Icc (0 : ℝ) 1) ∧
        (∀ z ∈ range (S.curve l), v (complexPlaneCoordinates.symm (M.function z)) = 1) ∧
        (∫ x, ‖W.weakGrad x‖^2) < (1/((s:ℝ)+1))^2 := by
  dsimp only
  let step := ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s
  let ip : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count := (0 : Fin (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+1)).succ
  let iq : Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1)).family.count :=
    ⟨0,by change 0 < ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).family.count+2; omega⟩
  let i := tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T (s+1) ip n
  let j := tailIndex hsupply hsard hsch hG hinf hTD ha hBa hε T (s+1) iq n
  have hhold := saved_barriers_persist hsupply hsard hsch hG hinf hTD ha hBa hε T s n
  obtain ⟨b,hb⟩ := M.exists_coefficient hG hinf
  let A := M.toCompactScalarModel hinf ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.compact b hb
  have hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G := by
    intro p hp
    by_contra hpG
    cases p using OnePoint.rec with
    | infty => exact hpG hinf
    | coe z => exact hp ⟨z,hBa hpG,rfl⟩
  intro l
  obtain ⟨H,hH⟩ := (hhold l).2.2
  have hcl (z : ℂ) (hz : z ∈ range (step.saved.curve l)) :
      z ∈ closure (jordanInterior (step.saved.jordan l)) := by
    apply frontier_subset_closure
    rwa [(step.saved.regular l).2.2.1]
  apply A.exists_small_pair_barrier harea hG hinf ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.continuous
    ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (s+1+n)).family.compact i j ha (by positivity) hsource
    (step.saved.smooth l) (step.saved.compact l) (step.saved.unit l) H hH (hhold l).2.1
    (fun z hz => (step.saved.regular l).2.2.2 z hz)
  · intro z hz
    have h := step.saved.inside l (hcl z hz)
    rw [mem_ball_zero_iff] at h ⊢
    linarith
  · intro z hz
    exact (hhold l).1 z (step.saved.contains l (hcl z hz))
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AffineTracePairs ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem affine_pair_image_null {S : Set (ℝ × ℝ)} (hS : volume S = 0)
    (a b c d : ℝ) :
    volume ((fun x : ℝ × ℝ => (a * x.1 + b, c * x.2 + d)) '' S) = 0 := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : volume (L '' S) = 0 := by
    rw [Measure.addHaar_image_continuousLinearMap, hS, mul_zero]
  have he : (fun x : ℝ × ℝ => (a * x.1 + b, c * x.2 + d)) '' S =
      (fun y => y - (b, d)) ⁻¹' (L '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [L]⟩
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      have hh := congrArg (fun z : ℝ × ℝ => z + (b, d)) he
      simp only [sub_add_cancel] at hh
      change (a * x.1 + b, c * x.2 + d) = y at hh
      exact hh
  rw [he]
  simpa only [sub_eq_add_neg, measure_preimage_add_right] using hL
 theorem affine_trace_pair_null {X : Type*} (B : Set X) (u v : X → ℝ)
    (h : volume ((fun x => (u x, v x)) '' B) = 0) (a b c d : ℝ) :
    volume ((fun x => (a * u x + b, c * v x + d)) '' B) = 0 := by
  simpa only [image_image, comp_def] using affine_pair_image_null h a b c d
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SignedScalarTests ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def signedScalarEncoding (η u : EuclideanPlane → ℝ) (C : ℝ) (x : EuclideanPlane) : ℝ :=
  (η x + u x / C) / 2
 theorem signedScalarEncoding_unit
    {η u : EuclideanPlane → ℝ} {C : ℝ} (hC : 0 < C)
    (hη : ∀ x, η x ∈ Icc 0 1) (hu : ∀ x, ‖u x‖ ≤ C)
    (hone : ∀ x, u x ≠ 0 → η x = 1) (x : EuclideanPlane) :
    signedScalarEncoding η u C x ∈ Icc 0 1 := by
  have hb : -C ≤ u x ∧ u x ≤ C := abs_le.mp (by simpa only [Real.norm_eq_abs] using hu x)
  by_cases hz : u x = 0
  · unfold signedScalarEncoding
    rw [hz, zero_div, add_zero]
    constructor <;> linarith [(hη x).1, (hη x).2]
  · have hl : -1 ≤ u x / C := (le_div_iff₀ hC).mpr (by nlinarith [hb.1])
    have hh : u x / C ≤ 1 := (div_le_iff₀ hC).mpr (by nlinarith [hb.2])
    unfold signedScalarEncoding
    rw [hone x hz]
    constructor <;> linarith
 theorem signedScalarEncoding_continuous
    {η u : EuclideanPlane → ℝ} (hη : Continuous η) (hu : Continuous u) (C : ℝ) :
    Continuous (signedScalarEncoding η u C) :=
  (hη.add (hu.div_const C)).div_const 2
 theorem signedScalarEncoding_compact
    {η u : EuclideanPlane → ℝ} (hη : HasCompactSupport η) (hu : HasCompactSupport u) (C : ℝ) :
    HasCompactSupport (signedScalarEncoding η u C) := by
  change HasCompactSupport (fun x => (η x + u x / C) / 2)
  simp only [div_eq_mul_inv]
  exact (hη.add hu.mul_right).mul_right
 public def signedScalarEncoding_witness
    {U : Set EuclideanPlane} {η u : EuclideanPlane → ℝ}
    (Hη : DeGiorgi.MemW1pWitness 2 η U) (Hu : DeGiorgi.MemW1pWitness 2 u U) (C : ℝ) :
    DeGiorgi.MemW1pWitness 2 (signedScalarEncoding η u C) U :=
  ((Hη.add (Hu.smul C⁻¹)).smul (2 : ℝ)⁻¹).congr_ae (Eventually.of_forall fun x => by
    simp only [signedScalarEncoding, div_eq_mul_inv]
    ring)
 theorem signedScalarEncoding_recovery (η u : EuclideanPlane → ℝ)
    {C : ℝ} (hC : C ≠ 0) (x : EuclideanPlane) :
    (2 * C) * signedScalarEncoding η u C x - C * η x = u x := by
  unfold signedScalarEncoding
  field_simp
  ring
 public def smoothCompactPlaneWitness {η : EuclideanPlane → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hs : HasCompactSupport η) :
    DeGiorgi.MemW1pWitness 2 η univ :=
  smoothPlaneSobolevWitness isOpen_univ (hη.of_le (by simp)).contDiffOn
    ((hη.continuous.memLp_of_hasCompactSupport hs).restrict univ)
    (fun i => (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).restrict univ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactScalarCircleModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
 public def compactScalarCircleModel
    (harea : ExteriorCoefficientAreaTheorem) (hsch : PlanarSchoenflies)
    {d : PathCodeData Sphere Sphere} (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    {m : ℕ} {u : Fin m → EuclideanPlane → ℝ} (T : ∀ i, ExactTraceTest d (u i))
    (R : RetainedRealCircleModel d id (fun i => (T i).coordinate))
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i)) :
    CompactScalarCircleModel d.physicalDomain u := by
  classical
  choose H hH using fun i => R.exactTraceTest_original_witness harea hsch hG hc T hu hs i
  refine {
    function := R.limit.function
    normalized := R.limit.normalized
    conformal := R.limit.conformal
    circle := R.circle
    projection := R.limit.sourceProjection hG id
    projection_continuous := R.limit.sourceProjection_continuous hG id continuous_id hc
    projection_inverse := fun p hp => R.limit.sourceProjection_on_image hG id hp
    projection_outside := ?_
    projection_component := ?_
    witness := H
    gradient_zero := hH }
  · intro p hp
    rw [R.limit.sourceProjection_off_image hG id hp]
    exact (R.limit.chosenSourceEnd hG p hp).outside
  · intro p hp q hq
    let A := R.limit.chosenSourceEnd hG p hp
    have hq' : q ∈ connectedComponentIn
        (extendAtInfinity R.limit.function '' d.physicalDomain)ᶜ A.matching.point := by
      rwa [A.point_eq]
    calc
      R.limit.sourceProjection hG id q = A.source :=
        A.matching.sourceProjection_eq hG id hc hq'
      _ = R.limit.sourceProjection hG id p := (R.limit.sourceProjection_off_image hG id hp).symm
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SignedTestFamily ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem constant_left_trace_pair_null {X : Type*} (B : Set X) (v : X → ℝ) (c : ℝ) :
    volume ((fun x => (c, v x)) '' B) = 0 := by
  apply measure_mono_null (t := ({c} : Set ℝ) ×ˢ univ)
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨rfl, trivial⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
 theorem constant_right_trace_pair_null {X : Type*} (B : Set X) (v : X → ℝ) (c : ℝ) :
    volume ((fun x => (v x, c)) '' B) = 0 := by
  apply measure_mono_null (t := univ ×ˢ ({c} : Set ℝ))
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨trivial, rfl⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
 theorem exists_common_signed_cutoff {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hs : ∀ i, HasCompactSupport (u i)) :
    ∃ η : EuclideanPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      (∀ x, η x ∈ Icc 0 1) ∧ (∀ x ∉ physicalPlaneDomain G, η x = 1) ∧
      (∀ i x, u i x ≠ 0 → η x = 1) := by
  let K : Set EuclideanPlane := (physicalPlaneDomain G)ᶜ ∪ ⋃ i, tsupport (u i)
  have hB : IsCompact (physicalPlaneDomain G)ᶜ := by
    have hh := (isCompact_finite_preimage hG.isClosed_compl (not_not.mpr hinf)).image
      complexPlaneCoordinates.symm.continuous
    convert hh using 1
    ext x
    simp only [mem_compl_iff, physicalPlaneDomain, mem_preimage, mem_image]
    constructor
    · intro hx
      exact ⟨complexPlaneCoordinates x, hx, complexPlaneCoordinates.symm_apply_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      simpa only [planeSphere, ContinuousLinearEquiv.apply_symm_apply] using hz
  have hK : IsCompact K := hB.union (isCompact_iUnion fun i => hs i)
  obtain ⟨f, hf, hfs, _, hfr, hfo⟩ := exists_smooth_planar_cutoff
    (hK.image complexPlaneCoordinates.continuous) isOpen_univ (subset_univ _)
  refine ⟨f ∘ complexPlaneCoordinates, hf.comp complexPlaneCoordinates.contDiff,
    hfs.comp_homeomorph complexPlaneCoordinates.toHomeomorph, fun x => hfr _, ?_, ?_⟩
  · intro x hx
    exact hfo.self_of_nhdsSet _ (mem_image_of_mem _ (Or.inl hx))
  · intro i x hx
    exact hfo.self_of_nhdsSet _ (mem_image_of_mem _
      (Or.inr (mem_iUnion.mpr ⟨i, subset_tsupport _ hx⟩)))
public structure SignedTestFamily (G : Set Sphere) {m : ℕ} (u : Fin m → EuclideanPlane → ℝ) where
  test : Fin (m + 1) → EuclideanPlane → ℝ
  continuous : ∀ i, Continuous (test i)
  compact : ∀ i, HasCompactSupport (test i)
  unit : ∀ i x, test i x ∈ Icc 0 1
  witness : ∀ i, DeGiorgi.MemW1pWitness 2 (test i) (physicalPlaneDomain G)
  pair_null : ∀ i j, i ≠ j → volume
    ((fun p => (sphereFromPlaneFunction (test i) p, sphereFromPlaneFunction (test j) p)) '' Gᶜ) = 0
  scale : Fin m → ℝ
  recovery : ∀ i x, (2 * scale i) * test i.succ x - scale i * test 0 x = u i x
 theorem exists_signed_test_family {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0) :
    Nonempty (SignedTestFamily G u) := by
  classical
  obtain ⟨η, hη, hηs, hηr, hηB, hηu⟩ := exists_common_signed_cutoff hG hinf u hs
  choose C hC using fun i => (hu i).bounded_above_of_compact_support (hs i)
  let D : Fin m → ℝ := fun i => |C i| + 1
  have hD : ∀ i, 0 < D i := fun i => by dsimp [D]; positivity
  have huD : ∀ i x, ‖u i x‖ ≤ D i := fun i x => (hC i x).trans
    (by dsimp [D]; linarith [le_abs_self (C i)])
  let v : Fin (m + 1) → EuclideanPlane → ℝ :=
    Fin.cases η (fun i => signedScalarEncoding η (u i) (D i))
  let Hη := (smoothCompactPlaneWitness hη hηs).restrict
    (hG.preimage continuous_planeSphere) (subset_univ _)
  have hvpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (v i) p, sphereFromPlaneFunction (v j) p)) '' Gᶜ) = 0 := by
    have he (i : Fin m) (p : Sphere) (hp : p ∈ Gᶜ) :
        sphereFromPlaneFunction (v i.succ) p =
          (D i)⁻¹ / 2 * sphereFromPlaneFunction (u i) p + 1 / 2 := by
      have hpn : p ≠ OnePoint.infty := fun h => hp (h ▸ hinf)
      obtain ⟨x, rfl⟩ := exists_planeSphere_eq hpn
      change sphereFromPlaneFunction (signedScalarEncoding η (u i) (D i)) (planeSphere x) = _
      simp only [planeSphere, sphereFromPlaneFunction_coe, ContinuousLinearEquiv.symm_apply_apply]
      rw [signedScalarEncoding, hηB x hp]
      ring
    have he0 (p : Sphere) (hp : p ∈ Gᶜ) : sphereFromPlaneFunction (v 0) p = 1 := by
      have hpn : p ≠ OnePoint.infty := fun h => hp (h ▸ hinf)
      obtain ⟨x, rfl⟩ := exists_planeSphere_eq hpn
      change sphereFromPlaneFunction η (planeSphere x) = 1
      simpa only [planeSphere, sphereFromPlaneFunction_coe,
        ContinuousLinearEquiv.symm_apply_apply] using hηB x hp
    intro i j hij
    refine Fin.cases ?_ (fun a => ?_) i hij
    · refine Fin.cases ?_ (fun b _ => ?_) j
      · exact fun h => (h rfl).elim
      · convert constant_left_trace_pair_null Gᶜ (fun p => sphereFromPlaneFunction (v b.succ) p) 1
          using 1
        congr 1
        apply image_congr
        intro p hp
        rw [he0 p hp]
    · refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
      · convert constant_right_trace_pair_null Gᶜ (fun p => sphereFromPlaneFunction (v a.succ) p) 1
          using 1
        congr 1
        apply image_congr
        intro p hp
        rw [he0 p hp]
      · have hab' : a ≠ b := fun h => hab (congrArg Fin.succ h)
        have hh := affine_trace_pair_null Gᶜ
          (sphereFromPlaneFunction (u a)) (sphereFromPlaneFunction (u b)) (hpair a b hab')
          ((D a)⁻¹ / 2) (1 / 2) ((D b)⁻¹ / 2) (1 / 2)
        convert hh using 1
        congr 1
        apply image_congr
        intro p hp
        rw [he a p hp, he b p hp]
  refine ⟨{
    test := v
    continuous := Fin.cases hη.continuous (fun i => signedScalarEncoding_continuous hη.continuous (hu i) _)
    compact := Fin.cases hηs (fun i => signedScalarEncoding_compact hηs (hs i) _)
    unit := Fin.cases hηr (fun i => signedScalarEncoding_unit (hD i) hηr (huD i) (hηu i))
    witness := Fin.cases Hη (fun i => signedScalarEncoding_witness Hη (H i) (D i))
    pair_null := hvpair
    scale := D
    recovery := fun i x => signedScalarEncoding_recovery η (u i) (hD i).ne' x }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.ScalarPairNull ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def scalarPairModOne (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle :=
  (p.1, p.2)
 theorem volume_scalarPairModOne_image_eq_zero {A : Set (ℝ × ℝ)}
    (hA : volume A = 0) :
    ((volume : Measure UnitAddCircle).prod volume) (scalarPairModOne '' A) = 0 := by
  have hpiece (a b : ℝ) :
      ((volume : Measure UnitAddCircle).prod volume)
        (scalarPairModOne '' (A ∩ (Ioc a (a + 1) ×ˢ Ioc b (b + 1)))) = 0 := by
    let e₁ := AddCircle.measurableEquivIoc (1 : ℝ) a
    let e₂ := AddCircle.measurableEquivIoc (1 : ℝ) b
    let e := e₁.prodCongr e₂
    let g : (Ioc a (a + 1)) × (Ioc b (b + 1)) → ℝ × ℝ :=
      Prod.map Subtype.val Subtype.val
    have he₁ : MeasurePreserving e₁ volume (volume.comap Subtype.val) :=
      AddCircle.measurePreserving_equivIoc (1 : ℝ)
    have he₂ : MeasurePreserving e₂ volume (volume.comap Subtype.val) :=
      AddCircle.measurePreserving_equivIoc (1 : ℝ)
    let : SFinite (volume.comap (Subtype.val : Ioc a (a + 1) → ℝ)) := he₁.sfinite
    let : SFinite (volume.comap (Subtype.val : Ioc b (b + 1) → ℝ)) := he₂.sfinite
    have he : MeasurePreserving e (volume.prod volume)
        ((volume.comap (Subtype.val : Ioc a (a + 1) → ℝ)).prod
          (volume.comap (Subtype.val : Ioc b (b + 1) → ℝ))) := he₁.prod he₂
    have hg₁ : MeasurePreserving (Subtype.val : Ioc a (a + 1) → ℝ)
        (volume.comap Subtype.val) (volume.restrict (Ioc a (a + 1))) :=
      ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc volume⟩
    have hg₂ : MeasurePreserving (Subtype.val : Ioc b (b + 1) → ℝ)
        (volume.comap Subtype.val) (volume.restrict (Ioc b (b + 1))) :=
      ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc volume⟩
    have hg : MeasurePreserving g
        ((volume.comap (Subtype.val : Ioc a (a + 1) → ℝ)).prod
          (volume.comap (Subtype.val : Ioc b (b + 1) → ℝ)))
        ((volume.restrict (Ioc a (a + 1))).prod (volume.restrict (Ioc b (b + 1)))) :=
      hg₁.prod hg₂
    have hnull : ((volume.restrict (Ioc a (a + 1))).prod
        (volume.restrict (Ioc b (b + 1)))) A = 0 := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact le_antisymm (hA ▸ Measure.restrict_apply_le _ _) bot_le
    have hset : (g ∘ e) ⁻¹' A =
        scalarPairModOne '' (A ∩ (Ioc a (a + 1) ×ˢ Ioc b (b + 1))) := by
      ext y
      constructor
      · intro hy
        refine ⟨g (e y), ⟨hy, (e₁ y.1).property, (e₂ y.2).property⟩, ?_⟩
        exact Prod.ext AddCircle.coe_equivIoc AddCircle.coe_equivIoc
      · rintro ⟨x, ⟨hx, hx₁, hx₂⟩, rfl⟩
        change ((AddCircle.equivIoc (1 : ℝ) a (x.1 : UnitAddCircle)).val,
          (AddCircle.equivIoc (1 : ℝ) b (x.2 : UnitAddCircle)).val) ∈ A
        rw [AddCircle.equivIoc_coe_eq hx₁, AddCircle.equivIoc_coe_eq hx₂]
        exact hx
    rw [← hset]
    exact (hg.comp he).preimage_null hnull
  have hcover : scalarPairModOne '' A ⊆ ⋃ k : ℤ × ℤ,
      scalarPairModOne '' (A ∩
        (Ioc ((k.1 : ℝ) - 1) ((k.1 : ℝ) - 1 + 1) ×ˢ
          Ioc ((k.2 : ℝ) - 1) ((k.2 : ℝ) - 1 + 1))) := by
    rintro y ⟨x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨(⌈x.1⌉, ⌈x.2⌉), x, ⟨hx, ?_, ?_⟩, rfl⟩
    · constructor <;> linarith [Int.ceil_lt_add_one x.1, Int.le_ceil x.1]
    · constructor <;> linarith [Int.ceil_lt_add_one x.2, Int.le_ceil x.2]
  exact measure_mono_null hcover (measure_iUnion_null fun k => hpiece _ _)
 theorem scalar_trace_pair_null_mod_one {X : Type*} (B : Set X) (u v : X → ℝ)
    (h : volume ((fun x => (u x, v x)) '' B) = 0) :
    ((volume : Measure UnitAddCircle).prod volume)
      ((fun x => ((u x : UnitAddCircle), (v x : UnitAddCircle))) '' B) = 0 := by
  simpa only [image_image, comp_def, scalarPairModOne] using
    volume_scalarPairModOne_image_eq_zero h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarSeedCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩
 theorem circleBandGraph_value_of_continuousAt
    {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) {t : UnitAddCircle} (ht : (x, t) ∈ circleBandGraph U f) :
    (f x : UnitAddCircle) = t := by
  obtain ⟨⟨y, a⟩, ha, he⟩ := ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨b, c, s, hb, hc, _, ha⟩ := mem_intervalFiberHull_iff.mp ha
  rw [clusterGraph_fiber_eq_of_continuousAt hf hb,
    clusterGraph_fiber_eq_of_continuousAt hf hc] at ha
  have he : a = f y := by linarith
  exact congrArg (fun r : ℝ => (r : UnitAddCircle)) he.symm
 theorem scalar_pair_null_free_compatibility
    {X : Type*} [TopologicalSpace X] (U B : Set X)
    (f : X → ℝ) (hf : Continuous f) {n : ℕ} (g : Fin n → X → ℝ)
    (hg : ∀ i, Continuous (g i))
    (hpair : ∀ i, volume ((fun x => (f x, g i x)) '' B) = 0) :
    ((volume : Measure UnitAddCircle).prod
      (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure B (circleBandGraph U f)
        (fun i => circleBandGraph U (g i)) id) = 0 := by
  let E (i : Fin n) : Set (UnitAddCircle × (Fin n → UnitAddCircle)) :=
    (fun p => (p.1, p.2 i)) ⁻¹'
      ((fun x => ((f x : UnitAddCircle), (g i x : UnitAddCircle))) '' B)
  have hnull (i : Fin n) : (volume.prod (Measure.pi (fun _ : Fin n =>
      (volume : Measure UnitAddCircle)))) (E i) = 0 := by
    exact ((MeasurePreserving.id volume).prod
      (measurePreserving_eval (fun _ : Fin n => (volume : Measure UnitAddCircle)) i)).preimage_null
        (scalar_trace_pair_null_mod_one B f (g i) (hpair i))
  apply measure_mono_null (t := ⋃ i, E i) ?_ (measure_iUnion_null hnull)
  rintro p ⟨⟨x, t, θ⟩, ⟨hxB, hxf, hcomp⟩, rfl⟩
  have hxold : (x, θ) ∈ finiteLevelUnionGraph (fun i => circleBandGraph U (g i)) id := by
    by_contra hxold
    have he : connectedComponentIn
        {z | (z, θ) ∈ finiteLevelUnionGraph (fun i => circleBandGraph U (g i)) id} x = ∅ :=
      connectedComponentIn_eq_empty hxold
    change (connectedComponentIn
      {z | (z, θ) ∈ finiteLevelUnionGraph (fun i => circleBandGraph U (g i)) id} x).Nontrivial at hcomp
    exact Set.not_nontrivial_empty (he ▸ hcomp)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxold
  refine mem_iUnion.mpr ⟨i, x, hxB, ?_⟩
  exact Prod.ext (circleBandGraph_value_of_continuousAt hf.continuousAt hxf)
    (circleBandGraph_value_of_continuousAt (hg i).continuousAt hi)
 theorem scalar_seed_ordered_compatibility
    {X : Type*} [TopologicalSpace X] (U B : Set X) {m : ℕ}
    (u : Fin m → X → ℝ) (hu : ∀ i, Continuous (u i))
    (hpair : ∀ i j, i ≠ j → volume ((fun x => (u i x, u j x)) '' B) = 0)
    (j : Fin m) (n : ℕ) (labels : Fin n → Fin m) (hlt : ∀ i, labels i < j) :
    ((volume : Measure UnitAddCircle).prod
      (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure B (circleBandGraph U (u j))
        (fun i => circleBandGraph U (u i)) labels) = 0 := by
  have h := scalar_pair_null_free_compatibility U B (u j) (hu j)
    (u ∘ labels) (fun i => hu (labels i))
    (fun i => hpair j (labels i) (ne_of_gt (hlt i)))
  simpa only [freeComponentFailure, finiteLevelUnionGraph, comp_apply, id_eq] using h
 theorem scalar_family_ordered_compatibility
    {X : Type*} [TopologicalSpace X] (U B : Set X)
    (u : ℕ → X → ℝ) (hu : ∀ i, Continuous (u i))
    (hpair : ∀ i j, i ≠ j → volume ((fun x => (u i x, u j x)) '' B) = 0)
    (j n : ℕ) (labels : Fin n → ℕ) (hlt : ∀ i, labels i < j) :
    ((volume : Measure UnitAddCircle).prod
      (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure B (circleBandGraph U (u j))
        (fun i => circleBandGraph U (u i)) labels) = 0 := by
  have h := scalar_pair_null_free_compatibility U B (u j) (hu j)
    (u ∘ labels) (fun i => hu (labels i))
    (fun i => hpair j (labels i) (ne_of_gt (hlt i)))
  simpa only [freeComponentFailure, finiteLevelUnionGraph, comp_apply, id_eq] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrescribedScalarSeed ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 public def PhysicalRealCoordinate.continuousTest
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    (Q : PhysicalRealCoordinate d π) (hQ : Continuous Q.quotient)
    (hz : ∀ x ∈ EStar, Q.quotient x = 0) (hdense : Dense d.quotientDomain) :
    UngatedRealTest d π EStar where
  coordinate := Q
  region := ∅
  region_open := isOpen_empty
  zero := hz
  one := fun _ hx => hx.1.elim
  exclusions := ∅
  exclusions_countable := countable_empty
  weight := fun _ => 0
  weight_finite := by simp
  weight_support := by simp
  band_bound := by
    intro x _
    let : NeBot (𝓝[d.quotientDomain] x) := mem_closure_iff_nhdsWithin_neBot.mp (hdense x)
    have ht := hQ.continuousAt.continuousWithinAt.tendsto (s := d.quotientDomain) (x := x)
    rw [ht.limsup_eq, ht.liminf_eq, sub_self, ENNReal.ofReal_zero]
 public def finiteScalarSeedTests
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (Q : Fin m → UngatedRealTest d π EStar) : ℕ → UngatedRealTest d π EStar
  | 0 => UngatedRealTest.zeroTest d π EStar
  | n + 1 => if h : n < m then Q ⟨n, h⟩ else UngatedRealTest.zeroTest d π EStar
 omit [MeasurableSpace C(PathTime, Sphere)] in
 private theorem pair_image_zero_left {X : Type*} (B : Set X) (v : X → ℝ) :
    volume ((fun x => ((0 : ℝ), v x)) '' B) = 0 := by
  rw [Measure.volume_eq_prod]
  apply measure_mono_null (t := ({0} : Set ℝ) ×ˢ univ)
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨rfl, mem_univ _⟩
  · simp only [Measure.prod_prod, measure_singleton, zero_mul]
 omit [MeasurableSpace C(PathTime, Sphere)] in
 private theorem pair_image_zero_right {X : Type*} (B : Set X) (v : X → ℝ) :
    volume ((fun x => (v x, (0 : ℝ))) '' B) = 0 := by
  rw [Measure.volume_eq_prod]
  apply measure_mono_null (t := univ ×ˢ ({0} : Set ℝ))
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨mem_univ _, rfl⟩
  · simp only [Measure.prod_prod, measure_singleton, mul_zero]
 theorem finiteScalarSeedTests_pair_null
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {EStar : Set Sphere}
    {m : ℕ} (Q : Fin m → UngatedRealTest d π EStar)
    (hpair : ∀ i j, i ≠ j → volume
      ((fun x => ((Q i).coordinate.quotient x, (Q j).coordinate.quotient x)) '' d.dust) = 0) :
    ∀ i j, i ≠ j → volume ((fun x =>
      ((finiteScalarSeedTests Q i).coordinate.quotient x,
        (finiteScalarSeedTests Q j).coordinate.quotient x)) '' d.dust) = 0 := by
  intro i j hij
  cases i with
  | zero => exact pair_image_zero_left _ _
  | succ i =>
    cases j with
    | zero => exact pair_image_zero_right _ _
    | succ j =>
      by_cases hi : i < m
      · by_cases hj : j < m
        · simp only [finiteScalarSeedTests, dif_pos hi, dif_pos hj]
          exact hpair ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Nat.succ (congrArg Fin.val h)))
        · simp only [finiteScalarSeedTests, dif_pos hi, dif_neg hj,
            UngatedRealTest.zeroTest, PhysicalRealCoordinate.zero]
          exact pair_image_zero_right _ _
      · simp only [finiteScalarSeedTests, dif_neg hi,
          UngatedRealTest.zeroTest, PhysicalRealCoordinate.zero]
        exact pair_image_zero_left _ _
 theorem exists_prescribed_scalar_seed
    (hcoarea : WeightedPlanarScalarCoarea)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdense : Dense d.quotientDomain)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) (p : d.dust) (EStar : Set Sphere)
    (hinfty : π OnePoint.infty ∈ interior EStar)
    {m : ℕ} (Q : Fin m → PhysicalRealCoordinate d π)
    (hQ : ∀ i, Continuous (Q i).quotient)
    (hz : ∀ i x, x ∈ EStar → (Q i).quotient x = 0)
    (hpair : ∀ i j, i ≠ j → volume
      ((fun x => ((Q i).quotient x, (Q j).quotient x)) '' d.dust) = 0) :
    ∃ seed : ℕ → SelectableMaskedCoordinate d π,
      (seed 0).coordinate.graph = circleBandGraph d.quotientDomain (fun _ => 0) ∧
      (∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
        (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
          (freeComponentFailure (d.dust \ ⋃ k, (seed k).flags) (seed j).coordinate.graph
            (fun k => (seed k).coordinate.graph) labels) = 0) ∧
      ∃ P : ∀ i, RealCoordinatePresentation d π (seed i).coordinate,
        ∀ i : Fin m, (P (i.val + 1)).coordinate = Q i := by
  let T (i : Fin m) := (Q i).continuousTest (hQ i) (hz i) hdense
  let c := finiteScalarSeedTests T
  have hc : ∀ n, Continuous (c n).coordinate.quotient := by
    intro n
    cases n with
    | zero => exact continuous_const
    | succ n =>
      by_cases hn : n < m
      · simpa only [c, finiteScalarSeedTests, dif_pos hn, T,
          PhysicalRealCoordinate.continuousTest] using hQ ⟨n, hn⟩
      · simp only [c, finiteScalarSeedTests, dif_neg hn,
          UngatedRealTest.zeroTest, PhysicalRealCoordinate.zero]
        exact continuous_const
  have hpairs := finiteScalarSeedTests_pair_null T hpair
  have hcomp : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ ∅) := by
    intro j n labels hlt
    simp only [sdiff_empty, realTestLevelData.level_relation]
    exact scalar_family_ordered_compatibility d.quotientDomain d.dust
      (fun i => (c i).coordinate.quotient) hc hpairs j n labels hlt
  obtain ⟨seed, _, hzero, hcompat, P, hP⟩ := exists_presented_real_seed hcoarea d hU hG hdense
    π hπ he hB p EStar hinfty c rfl ∅ countable_empty (empty_subset _) hcomp
  refine ⟨seed, hzero, hcompat, P, ?_⟩
  intro i
  exact (hP (i.val + 1)).trans (by simp only [c, finiteScalarSeedTests, dif_pos i.isLt]; rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ScalarCircleModel ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 public def RetainedRealCircleModel.select
    {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m k : ℕ}
    {Q : Fin m → PhysicalRealCoordinate d π} (M : RetainedRealCircleModel d π Q)
    (f : Fin k → Fin m) : RetainedRealCircleModel d π (Q ∘ f) where
  marks := M.marks
  marks_countable := M.marks_countable
  coordinates := M.coordinates
  source := M.source
  model := M.model
  limit := M.limit
  circle := M.circle
  index := M.index ∘ f
  physical := fun i => M.physical (f i)
  quotient := fun i => M.quotient (f i)
theorem exists_retained_scalar_circle_model
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hconn : IsConnected d.physicalDomain) (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hdust : d.dust = d.quotientDomainᶜ) (hne : d.dust.Nonempty)
    (hinftyU : OnePoint.infty ∈ d.quotientDomain)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀ x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (hinfStar : π OnePoint.infty ∈ interior EStar)
    (B : ℝ) (hfar : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∈ EStar)
    (hBimage : d.dust = π '' d.physicalDomainᶜ)
    {g₀ : ℂ → ℝ≥0∞}
    (D : ∀ p : d.dust, ℕ → WeightedCollar d.physicalDomain π d.dust p.val g₀)
    (hnest : ∀ p n, closure (D p (n + 1)).region ⊆ (D p n).region)
    (hshrink : ∀ p : d.dust, ∀ V ∈ 𝓝 p.val, ∃ k : ℕ,
      ∀ n ≥ k, closure (D p n).region ⊆ V)
    (hED : ∀ p, Disjoint d.anchor (closure (D p 0).region))
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)] (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {m : ℕ} (Q : Fin m → PhysicalRealCoordinate d π)
    (hQ : ∀ i, Continuous (Q i).quotient)
    (hz : ∀ i x, x ∈ EStar → (Q i).quotient x = 0)
    (hpair : ∀ i j, i ≠ j → volume
      ((fun x => ((Q i).quotient x, (Q j).quotient x)) '' d.dust) = 0) :
    Nonempty (RetainedRealCircleModel d π Q) := by
  let W (i : Fin m) := (Q i).continuousTest (hQ i) (hz i) hdense
  let c := finiteScalarSeedTests W
  let T (i : Fin (m + 1)) := c i.val
  have hc (n : ℕ) : Continuous (c n).coordinate.quotient := by
    cases n with
    | zero => exact continuous_const
    | succ n =>
      by_cases hn : n < m
      · simpa only [c, finiteScalarSeedTests, dif_pos hn, W,
          PhysicalRealCoordinate.continuousTest] using hQ ⟨n, hn⟩
      · simp only [c, finiteScalarSeedTests, dif_neg hn,
          UngatedRealTest.zeroTest, PhysicalRealCoordinate.zero]
        exact continuous_const
  have hpairs := finiteScalarSeedTests_pair_null W hpair
  have hT (j : Fin (m + 1)) (n : ℕ) (labels : Fin n → Fin (m + 1))
      (hlt : ∀ i, labels i < j) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (d.dust \ ⋃ i, (T i).exclusions)
          (circleBandGraph d.quotientDomain (T j).coordinate.quotient)
          (fun i => circleBandGraph d.quotientDomain (T i).coordinate.quotient) labels) = 0 := by
    have hn := scalar_seed_ordered_compatibility d.quotientDomain d.dust
      (fun i => (T i).coordinate.quotient) (fun i => hc i.val)
      (fun i k hik => hpairs i.val k.val (fun h => hik (Fin.ext h))) j n labels hlt
    exact measure_mono_null (freeComponentFailure_mono_free sdiff_subset _ _ labels) hn
  obtain ⟨M⟩ := exists_retained_real_circle_model hcross hplane hcoarea hLusin hsard hsch
    hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    d hU hconn hG hdisj π hπ hclosed hsurj hr he hdust hne hinftyU hB hTD hBU hdense
    hinfty hbad hinf EStar hE hEU hEStar hEStarE hinfE hinfStar B hfar hBimage D
    hnest hshrink hED hfiber harcs C hC hderiv hstandard hpath ω hω hωsum hdual hlift
    T rfl hT
  have hQT : (fun i : Fin m => (T i.succ).coordinate) = Q := by
    funext i
    simp only [T, c, Fin.val_succ, finiteScalarSeedTests, dif_pos i.isLt]
    rfl
  exact ⟨hQT ▸ M.select Fin.succ⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ContinuousScalarCircleModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_scalar_circle_model
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ) (hBne : Gᶜ.Nonempty)
    {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hunit : ∀ i x, u i x ∈ Icc 0 1)
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0) :
    Nonempty (CompactScalarCircleModel G u) := by
  classical
  let d₀ := pointDustPathData G ∅
  obtain ⟨T₀, _⟩ := exists_exact_trace_family d₀ hG (fun x => rfl)
    (plane_complement_nonempty hinf hBne) u hu hs hunit H (ε := 1) (by norm_num)
  obtain ⟨E, A, hE, hA, hEA, hAG, hinE, hzeroAnchor⟩ :=
    exists_common_test_anchor hG hinf (fun i => (T₀ i).smooth) (fun i => (T₀ i).compact)
  let d := pointDustPathData G A
  choose Q hQ hQc hnorm using fun i =>
    exists_prescribed_plane_coordinate d hG (fun x => rfl) (T₀ i).smooth
      (T₀ i).continuous (T₀ i).compact (T₀ i).contDiff (T₀ i).unit (T₀ i).partial_memLp
  let T : ∀ i, ExactTraceTest d (u i) := fun i => {
    smooth := (T₀ i).smooth
    continuous := (T₀ i).continuous
    compact := (T₀ i).compact
    contDiff := (T₀ i).contDiff
    unit := (T₀ i).unit
    partial_memLp := (T₀ i).partial_memLp
    trace := (T₀ i).trace
    coordinate := Q i
    coordinate_eq := hQ i
    coordinate_continuous := hQc i
    error := (T₀ i).error }
  have hcc : ∀ q p, p ∈ connectedComponentIn Gᶜ q → p = q :=
    point_component_eq_of_totallyDisconnected hTD
  have hr : ∀ x y : Sphere, id x = id y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact (hcc x y h.2).symm
  have hdense : Dense G := by
    simpa only [compl_compl] using dense_compl_of_totallyDisconnected_sphere hTD
  have hbad : ∀ x ∈ Gᶜ, id x ∈ Gᶜ := fun _ hx => hx
  obtain ⟨D, hnest, hshrink, hED⟩ := exists_anchored_collar_family hcoarea hsard hsch
    G id continuous_id (Homeomorph.refl Sphere).isClosedMap surjective_id hr Gᶜ hG.isClosed_compl hTD hbad
    (show id OnePoint.infty ∉ Gᶜ from not_not.mpr hinf) A hA
    (disjoint_compl_right.mono_left hAG)
  obtain ⟨B, _, hfar⟩ := exists_exterior_in_quotient_neighborhood continuous_id hinE
  obtain ⟨C, hC, hderiv⟩ := finite_sphere_chart_derivative_decay
  obtain ⟨ω, hω, hωsum⟩ := exists_positive_summable_weights TupleType
  have hωsum' : (∑' i, ω i) < ∞ := lt_of_le_of_lt hωsum (by simp)
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hωsum'
  obtain ⟨R⟩ := exists_retained_scalar_circle_model hcross hplane hcoarea hLusin hsard hsch
    hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    d hG hconn hG disjoint_compl_right id continuous_id (Homeomorph.refl Sphere).isClosedMap surjective_id hr
    (fun x => rfl) rfl hBne hinf hG.isClosed_compl hTD (by simp [d, pointDustPathData]) hdense
    (show id OnePoint.infty ∉ d.dust from not_not.mpr hinf) hbad hinf
    E hA hAG hE hEA (hEA (interior_subset hinE)) hinE B hfar (by simp [d, pointDustPathData]) D
    hnest hshrink hED (fun x => by simpa only [preimage_id] using isConnected_singleton (x := x))
    harcs C hC hderiv hstandard hpath ω (fun i => (hω i).ne') hωsum' hdual hlift
    (fun i => (T i).coordinate) (fun i => (T i).coordinate_continuous)
    (fun i p hp => by rw [(T i).coordinate_eq]; exact hzeroAnchor i p hp)
    (exactTraceFamily_pair_null T (Subset.refl _) hpair)
  exact ⟨R.compactScalarCircleModel harea hsch hG hcc T hu hs⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.EmptyDustScalarModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 public def compactScalarCircleModel_identity {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) univ) :
    CompactScalarCircleModel univ u := by
  have hf : extendAtInfinity (id : ℂ → ℂ) = (id : Sphere → Sphere) := by
    funext p
    cases p using OnePoint.rec <;> rfl
  refine {
    function := id
    normalized := ?_
    conformal := ?_
    circle := ?_
    projection := id
    projection_continuous := continuous_id
    projection_inverse := ?_
    projection_outside := ?_
    projection_component := ?_
    witness := fun i => (H i).congr_ae (Eventually.of_forall fun x => ?_)
    gradient_zero := ?_ }
  · rw [hf]
    refine ⟨rfl, ?_⟩
    simpa only [id_eq, finiteCoord_coe, sub_self] using
      (Asymptotics.isBigO_zero (E' := ℂ) (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ))
  · simpa only [hf, image_id] using isConformalEquivalence_id (univ : Set Sphere)
  · simpa only [hf, image_id] using isCircleDomain_univ
  · intro p _
    rw [hf]
    rfl
  · intro p hp
    exact (hp (by rw [hf, image_id]; trivial)).elim
  · intro p hp
    exact (hp (by rw [hf, image_id]; trivial)).elim
  · simp only [id_eq, planeSphere, sphereFromPlaneFunction_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  · intro i j
    exact Eventually.of_forall fun x hx => (hx (by rw [hf, image_id]; trivial)).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ScalarModelLinearRecovery ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem sphereFromPlaneFunction_linear_difference
    (u v : EuclideanPlane → ℝ) (a b : ℝ) (p : Sphere) :
    sphereFromPlaneFunction (fun x => a * u x - b * v x) p =
      a * sphereFromPlaneFunction u p - b * sphereFromPlaneFunction v p := by
  classical
  by_cases hp : p = OnePoint.infty <;> simp [sphereFromPlaneFunction, hp]
namespace CompactScalarCircleModel
 public def linearDifference {G : Set Sphere} {n m : ℕ}
    {v : Fin n → EuclideanPlane → ℝ} (M : CompactScalarCircleModel G v)
    (left right : Fin m → Fin n) (a b : Fin m → ℝ) :
    CompactScalarCircleModel G
      (fun i x => a i * v (left i) x - b i * v (right i) x) := by
  let W (i : Fin m) := ((M.witness (left i)).smul (a i)).sub
    ((M.witness (right i)).smul (b i))
  let H (i : Fin m) : DeGiorgi.MemW1pWitness 2
      (fun x => sphereFromPlaneFunction
        (fun y => a i * v (left i) y - b i * v (right i) y) (M.projection (planeSphere x))) univ :=
    (W i).congr_ae (Eventually.of_forall fun x =>
      (sphereFromPlaneFunction_linear_difference _ _ _ _ _).symm)
  exact {
    function := M.function
    normalized := M.normalized
    conformal := M.conformal
    circle := M.circle
    projection := M.projection
    projection_continuous := M.projection_continuous
    projection_inverse := M.projection_inverse
    projection_outside := M.projection_outside
    projection_component := M.projection_component
    witness := H
    gradient_zero := by
      intro i j
      filter_upwards [M.gradient_zero (left i) j, M.gradient_zero (right i) j] with x hl hr hx
      change a i * (M.witness (left i)).weakGrad x j +
        (-1) * (b i * (M.witness (right i)).weakGrad x j) = 0
      rw [hl hx, hr hx]
      ring }
end CompactScalarCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SignedScalarCircleModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_signed_compact_scalar_circle_model
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0) :
    Nonempty (CompactScalarCircleModel G u) := by
  classical
  by_cases hBne : Gᶜ.Nonempty
  · obtain ⟨T⟩ := exists_signed_test_family hG hinf u hu hs H hpair
    obtain ⟨M⟩ := exists_compact_scalar_circle_model hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
      harcs hstandard hpath hdual hlift hG hconn hinf hTD hBne
      T.test T.continuous T.compact T.unit T.witness T.pair_null
    have he : (fun i x => (2 * T.scale i) * T.test i.succ x - T.scale i * T.test 0 x) = u := by
      funext i x
      exact T.recovery i x
    rw [← he]
    exact ⟨M.linearDifference Fin.succ (fun _ => 0) (fun i => 2 * T.scale i) T.scale⟩
  · have hGu : G = univ := by
      apply eq_univ_of_forall
      intro p
      by_contra hp
      exact hBne ⟨p, hp⟩
    subst G
    have hphys : physicalPlaneDomain (univ : Set Sphere) = univ := rfl
    exact ⟨compactScalarCircleModel_identity u (fun i => hphys ▸ H i)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PublishedAppendingPair ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_appending_pair_of_published_inputs
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0) :
    ∀ {a δ η : ℝ}, 0 < a → 0 < δ → 0 < η →
      {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a →
      {z : ℂ | (z : Sphere) ∉ G}.Nonempty →
      Nonempty (AppendingPairData G u H a δ η) := by
  intro a δ η ha hδ hη hBa hBne
  have hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G := by
    intro p hp
    by_contra hpG
    cases p using OnePoint.rec with
    | infty => exact hpG hinf
    | coe z => exact hp ⟨z,hBa hpG,rfl⟩
  have hB : IsCompact {z : ℂ | (z : Sphere) ∉ G} :=
    isCompact_finite_preimage hG.isClosed_compl (not_not.mpr hinf)
  have hmodel := exists_signed_compact_scalar_circle_model hcross hplane hcoarea hLusin
    hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    harcs hstandard hpath hdual hlift hG hconn hinf hTD u hu hs H hpair
  exact exists_appending_pair_data hsolver hprincipal hgreen harea hsard hsch hsob
    hG hconn hinf hTD hB hBne hu hs H hpair
    (nonempty_compactScalarModel_of_circle hG hinf hs hmodel) ha hδ hη hBa hsource
theorem finiteAppendingSupply_of_published_inputs
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {a : ℝ} (ha : 0 < a) (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a)
    (hBne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty) : FiniteAppendingSupply G a := by
  intro T δ η hδ hη
  exact exists_appending_pair_of_published_inputs hsolver hprincipal hsob hcross hplane hcoarea hLusin
    hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    harcs hstandard hpath hdual hlift hG hconn hinf hTD T.test T.continuous T.compact
    T.witness T.pair_null ha hδ hη hBa hBne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarModelSequenceLimit ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem scalar_models_conformal_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) {a : ℝ} (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a)
    (T : ℕ → FiniteCompactTests G)
    (M : ∀ n, CompactScalarCircleModel G (T n).test) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => (M (s n)).function) F atTop
        {z : ℂ | (z : Sphere) ∈ G} ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G) := by
  let D : Set ℂ := {z : ℂ | (z : Sphere) ∈ G}
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hext : {z : ℂ | a ≤ ‖z‖} ⊆ D := by
    intro z hz
    by_contra hn
    have hb := hBa hn
    rw [mem_ball,dist_zero_right] at hb
    exact (not_lt_of_ge hz) hb
  have hDn : D.Nonempty := by
    refine ⟨(a : ℂ), hext ?_⟩
    simp only [mem_ofPred_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,le_refl]
  have hDc : IsConnected D := ⟨hDn,
    (finite_part_connected_unbounded hconn.isPreconnected
      (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds hinf))).1⟩
  let f : ℕ → Sphere → Sphere := fun n => extendAtInfinity (M n).function
  let V : ℕ → Set Sphere := fun n => f n '' G
  have hV : ∀ n, IsOpen (V n) := fun n => (M n).circle.1
  choose fi hfi using fun n => (M n).conformal.exists_smooth_inverse hG (hV n)
  have hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G := by
    intro p hp
    cases p using OnePoint.rec with
    | infty => exact hinf
    | coe z =>
        apply hext
        change a ≤ ‖z‖
        by_contra hz
        exact hp ⟨z, by simpa only [mem_ball,dist_zero_right] using lt_of_not_ge hz, rfl⟩
  have hclosed : (((↑) : ℂ → Sphere) '' closedBall 0 a)ᶜ ⊆ G :=
    (compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans hsource
  obtain ⟨s,F,hs,hlim,hnorm,hconf⟩ := exists_conformal_limit_of_sphere_models
    harea hmontel hhurwitz hzero f fi (fun _ => G) V hfi hV
    (fun _ => hD) (fun _ => hDc) (fun _ _ _ => Subset.rfl)
    (fun _ _ hz => hz) (fun n p hp => (M n).conformal.1 p (by
      obtain ⟨z,hz,rfl⟩ := hp
      exact hz)) ha (fun _ => hsource)
    (fun n p hp => (M n).conformal.1 p (hclosed hp)) (fun n => (M n).normalized)
    (fun z hz => hext (by
      change a ≤ ‖z‖
      change 2*a ≤ ‖z‖ at hz
      linarith))
  have hfinite : (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) = G := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [hinf]
    | coe z => simp [D]
  refine ⟨s,F,hs,?_,hnorm,?_⟩
  · simpa only [iUnion_const, f, extendAtInfinity_coe, finiteCoord_coe] using hlim
  · simpa only [iUnion_const,hfinite] using hconf
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RecursiveCircleModels ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem exists_models_and_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    (hconn : IsConnected G)
    (hmodels : ∀ S : FiniteCompactTests G, Nonempty (CompactScalarCircleModel G S.test)) :
    ∃ M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test,
      ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
        TendstoLocallyUniformlyOn (fun n => (M (s n)).function) F atTop
          {z : ℂ | (z : Sphere) ∈ G} ∧
        IsPrincipalNormalized (extendAtInfinity F) ∧
        IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G) := by
  let M := fun n => Classical.choice (hmodels ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family)
  obtain ⟨s,F,hs,hlim,hnorm,hconf⟩ := scalar_models_conformal_limit
    harea hmontel hhurwitz hzero hG hconn hinf ha hBa (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family) M
  exact ⟨M,s,F,hs,hlim,hnorm,hconf⟩
end AppendingSequence
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_recursive_models_of_published_inputs
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {a : ℝ} (ha : 0 < a) (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a)
    (hBne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (T : FiniteCompactTests G) :
    ∃ hsupply : FiniteAppendingSupply G a,
      let states := appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T
      ∃ M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test,
        ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
          TendstoLocallyUniformlyOn (fun n => (M (s n)).function) F atTop
            {z : ℂ | (z : Sphere) ∈ G} ∧
          IsPrincipalNormalized (extendAtInfinity F) ∧
          IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G) := by
  let hsupply := finiteAppendingSupply_of_published_inputs hsolver hprincipal hsob hcross hplane
    hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite
    hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hG hconn hinf hTD ha hBa hBne
  refine ⟨hsupply, ?_⟩
  apply AppendingSequence.exists_models_and_limit hsupply hsard hsch hG hinf hTD
    ha hBa hε T harea hmontel hhurwitz hzero hconn
  intro S
  exact exists_signed_compact_scalar_circle_model hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    harcs hstandard hpath hdual hlift hG hconn hinf hTD S.test S.continuous S.compact
    S.witness S.pair_null
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RecursiveLimitBarriers ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem saved_model_barrier_of_le (harea : ExteriorCoefficientAreaTheorem) (s k : ℕ)
    (hk : s+1 ≤ k) (M : CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) k).family.test) :
    let S := (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s).saved
    ∀ l : Fin S.count,
      ∃ (v : EuclideanPlane → ℝ) (W : DeGiorgi.MemW1pWitness 2 v univ),
        Continuous v ∧ tsupport v ⊆ ball 0 (65*a) ∧
        (∀ x, v x ∈ Icc (0 : ℝ) 1) ∧
        (∀ z ∈ range (S.curve l), v (complexPlaneCoordinates.symm (M.function z)) = 1) ∧
        (∫ x, ‖W.weakGrad x‖^2) < (1/((s:ℝ)+1))^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact saved_model_barrier hsupply hsard hsch hG hinf hTD ha hBa hε T harea s r M
 theorem saved_barrier_around_matched_end
    (harea : ExteriorCoefficientAreaTheorem) (hconn : IsConnected G)
    (M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {F : ℂ → ℂ}
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M (σ n)).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G})
    (Hn Jn : ℕ → ℂ ≃ₜ ℂ)
    (hnest : Antitone (fun n => closedTerminalCap (Hn n)))
    (hfrontG : ∀ n, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (Hn n)) ⊆ G)
    (hboundary : ∀ n, extendAtInfinity F '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (Hn n))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (Jn n)))
    {q : Sphere} (hq : q ∈ Gᶜ) (hend : (⋂ n, closedTerminalCap (Hn n)) = {q})
    {K : Set ℂ} (hK : IsCompact K)
    (hKend : ((↑) : ℂ → Sphere) '' K ⊆ ⋂ n, closedTerminalCap (Jn n)) (s : ℕ) :
    Nonempty (CompactBarrierData (complexPlaneCoordinates.symm '' K) (65*a) (1/((s:ℝ)+1))) := by
  let S := (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) s).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε s).saved
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show q ≠ OnePoint.infty from
    fun he => hq (he ▸ hinf))
  obtain ⟨l,hl⟩ := mem_iUnion.mp (S.cover hq)
  obtain ⟨J,Jm,w,hwG,hwJ,hγ,hfront,hfrontm,hγlim,hwlim,hwm,hside⟩ :=
    exists_anchored_curve_images hsch hG hconn.isPreconnected hinf
      (fun n => (M (σ n)).function) F (fun n => (M (σ n)).conformal) hF hlim
      (S.jordan l) (S.curve l) (S.regular l).2.1.continuous (S.regular l).2.1.injective
      (S.regular l).2.2.1.symm (fun t => (S.regular l).2.2.2 _ (mem_range_self t))
  have hKJ : K ⊆ jordanInterior J := by
    have ht := matched_end_subset_retained_side hF.bijOn.injOn (S.jordan l) J Hn Jn
      hnest hfrontG hboundary hside hend (mem_image_of_mem _ hl)
    intro x hx
    exact OnePoint.coe_injective.mem_set_image.mp (ht (hKend (mem_image_of_mem _ hx)))
  apply exists_compact_barrier_of_curve_images hK J Jm (F ∘ S.curve l)
    (fun n => (M (σ n)).function ∘ S.curve l) hγ hfront hfrontm hγlim hwJ hwlim hwm hKJ
  filter_upwards [hσ.tendsto_atTop.eventually_ge_atTop (s+1)] with n hn
  obtain ⟨v,W,hv,hs,_hu,hone,hE⟩ := saved_model_barrier_of_le
    hsupply hsard hsch hG hinf hTD ha hBa hε T harea s (σ n) hn (M (σ n)) l
  exact ⟨v,W,hv,hs,(fun t => hone _ (mem_range_self t)),hE⟩
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RecursiveLimitDust ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem recursive_limit_component_singleton
    (harea : ExteriorCoefficientAreaTheorem) (hconn : IsConnected G)
    (M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {F : ℂ → ℂ}
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M (σ n)).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G})
    {p : Sphere} (hp : p ∈ (extendAtInfinity F '' G)ᶜ) :
    connectedComponentIn (extendAtInfinity F '' G)ᶜ p = {p} := by
  let f := extendAtInfinity F
  let E := connectedComponentIn (f '' G)ᶜ p
  have hV : IsOpen (f '' G) := hF.1.isOpen_image hG hG Subset.rfl
  have hEinfty : OnePoint.infty ∉ E := by
    intro h
    exact connectedComponentIn_subset _ _ h ⟨OnePoint.infty,hinf,rfl⟩
  have hEc : IsCompact E :=
    (IsComplementaryComponent.isCompact_isConnected ⟨p,hp,rfl⟩ hV).1
  have hEconn : IsConnected E := isConnected_connectedComponentIn_iff.mpr hp
  obtain ⟨hK,hKconn⟩ := planarPart_isCompact_isConnected hEc hEconn hEinfty
  let K := planarPart E
  have hphysc : IsCompact (complexPlaneCoordinates.symm '' K) :=
    hK.image complexPlaneCoordinates.symm.continuous
  have hphysconn : IsConnected (complexPlaneCoordinates.symm '' K) :=
    hKconn.image _ complexPlaneCoordinates.symm.continuous.continuousOn
  obtain ⟨C,J,hstrict,hcover,hd,he,hboundary,hside⟩ := exists_matched_jordan_exhaustion
    hsard hsch hG hconn hinf hF.1 hF.bijOn.injOn rfl
  obtain ⟨b,q,hq,hsource,htarget,hnest⟩ := corresponding_source_end_of_target hG
    hF.1 hF.bijOn.injOn C J hstrict hcover hd he hboundary hside hp
  have hsourcenest : Antitone (fun n => closedTerminalCap ((C n).disk (b n))) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (hnest n).trans (image_mono subset_closure)
  have hfrontG (n : ℕ) : ((↑) : ℂ → Sphere) ''
      frontier (jordanInterior ((C n).disk (b n))) ⊆ G :=
    (C n).boundary_subset_domain (b n)
  have hqsingle : connectedComponentIn Gᶜ q = {q} :=
    (hTD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).eq_singleton_of_mem
      (mem_connectedComponentIn hq)
  have hsource' : (⋂ n, closedTerminalCap ((C n).disk (b n))) = {q} :=
    hsource.symm.trans hqsingle
  have hKend : ((↑) : ℂ → Sphere) '' K ⊆ ⋂ n, closedTerminalCap (J n (b n)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact htarget ▸ hz
  have hdata (s : ℕ) : Nonempty (CompactBarrierData (complexPlaneCoordinates.symm '' K)
      (65*a) (1/((s:ℝ)+1))) := saved_barrier_around_matched_end
    hsupply hsard hsch hG hinf hTD ha hBa hε T harea hconn M hσ hF hlim
    (fun n => (C n).disk (b n)) (fun n => J n (b n)) hsourcenest hfrontG
    (fun n => hboundary n (b n)) hq hsource' hK hKend s
  have hsub := compact_barrier_data_subsingleton hphysc hphysconn
    (show (0:ℝ) < 65*a by positivity) (fun s => Classical.choice (hdata s))
  have hKsub : K.Subsingleton := by
    intro z hz w hw
    apply complexPlaneCoordinates.symm.injective
    exact hsub (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
  have hEsub : E.Subsingleton := by
    intro z hz w hw
    obtain ⟨z',rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun he => hEinfty (he ▸ hz))
    obtain ⟨w',rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun he => hEinfty (he ▸ hw))
    exact congrArg ((↑) : ℂ → Sphere) (hKsub hz hw)
  exact hEsub.eq_singleton_of_mem (mem_connectedComponentIn hp)
 theorem recursive_limit_complement_totallyDisconnected
    (harea : ExteriorCoefficientAreaTheorem) (hconn : IsConnected G)
    (M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {F : ℂ → ℂ}
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M (σ n)).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G}) :
    IsTotallyDisconnected (extendAtInfinity F '' G)ᶜ := by
  intro S hS hSc x hx y hy
  have hp := recursive_limit_component_singleton hsupply hsard hsch hG hinf hTD
    ha hBa hε T harea hconn M hσ hF hlim (hS hx)
  have hm := hSc.subset_connectedComponentIn hx hS hy
  exact (show y = x by simpa only [hp,mem_singleton_iff] using hm).symm
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RecursiveLimitIdentity ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem recursive_limit_eq_id
    (harea : ExteriorCoefficientAreaTheorem) (hconn : IsConnected G)
    (hrem : IsConformallyRemovable Gᶜ)
    (M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {F : ℂ → ℂ}
    (hnorm : IsPrincipalNormalized (extendAtInfinity F))
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M (σ n)).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G}) :
    ∀ z : ℂ, (z : Sphere) ∈ G → F z = z := by
  have htarget := recursive_limit_complement_totallyDisconnected
    hsupply hsard hsch hG hinf hTD ha hBa hε T harea hconn M hσ hF hlim
  obtain ⟨D⟩ := exists_matched_conformal_ends hsard hsch hG hconn hinf hF rfl
  obtain ⟨H,he⟩ := D.exists_homeomorph_extension hG hF hTD htarget
  have hid := removable_normalized_extension_eq_id hG hinf hrem hF.1 hnorm H he
  intro z hz
  have hh : extendAtInfinity F (z : Sphere) = (z : Sphere) := (he _ hz).symm.trans (hid _)
  exact OnePoint.coe_injective hh
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarModelInverseConvergence ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem CompactScalarCircleModel.projection_finite
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (M : CompactScalarCircleModel G u) (hinf : OnePoint.infty ∈ G) (z : ℂ) :
    M.projection (z : Sphere) ≠ OnePoint.infty := by
  intro h
  have he := (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hinf).mp h
  exact OnePoint.coe_ne_infty z (he.trans (extendAtInfinity_infty M.function))
 theorem scalar_model_projection_tendsto
    (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G)
    {m : ℕ → ℕ} {u : (n : ℕ) → Fin (m n) → EuclideanPlane → ℝ}
    (M : (n : ℕ) → CompactScalarCircleModel G (u n))
    {F : ℂ → ℂ} (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M n).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G})
    {z : ℂ} (hz : (z : Sphere) ∈ G) :
    Tendsto (fun n => (M n).projection (F z : Sphere)) atTop (𝓝 (z : Sphere)) := by
  have hV := hF.1.isOpen_image hG hG (Subset.refl G)
  obtain ⟨fi,hfi⟩ := hF.exists_smooth_inverse hG hV
  have hfp := hfi.finite_open_embedding hinf rfl hV
  choose gi hgi using fun n => (M n).conformal.exists_smooth_inverse hG (M n).circle.1
  have hmp (n : ℕ) := (hgi n).finite_open_embedding hinf (M n).normalized.1 (M n).circle.1
  have hi : Tendsto (fun n => finiteCoord ((M n).projection (F z : Sphere))) atTop (𝓝 z) := by
    apply inverse_tendsto_of_locally_uniform_open_embeddings hsch
      (hG.preimage OnePoint.continuous_coe)
      (by simpa only [extendAtInfinity_coe,finiteCoord_coe] using hfp.1)
      (by simpa only [extendAtInfinity_coe,finiteCoord_coe] using hfp.2.1)
      (by simpa only [extendAtInfinity_coe,finiteCoord_coe] using hfp.2.2)
      (fun _ => {z : ℂ | (z : Sphere) ∈ G})
      (fun _ => hG.preimage OnePoint.continuous_coe)
      (fun n => (M n).function) (fun n z => finiteCoord ((M n).projection (z : Sphere)))
      (fun n z hz => by
        convert (hmp n).1 z hz using 1
        · funext w; simp only [extendAtInfinity_coe,finiteCoord_coe]
        · rfl)
      (fun n S hS hSG => by
        simpa only [extendAtInfinity_coe,finiteCoord_coe] using (hmp n).2.1 S hS hSG)
      (fun n x hx y hy he => (hmp n).2.2 hx hy (by
        simpa only [extendAtInfinity_coe,finiteCoord_coe] using he))
      ?_ hlim (fun _ _ hKG => Eventually.of_forall (fun _ => hKG)) hz
    intro n x hx
    simpa only [extendAtInfinity_coe,finiteCoord_coe] using
      congrArg finiteCoord ((M n).projection_inverse (x : Sphere) hx)
  have ht := OnePoint.continuous_coe.continuousAt.tendsto.comp hi
  apply ht.congr'
  exact Eventually.of_forall (fun n => CannonMobius.coe_coordinate ((M n).projection_finite hinf (F z)))
 theorem scalar_model_continuations_tendsto
    (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G)
    {m : ℕ → ℕ} {u : (n : ℕ) → Fin (m n) → EuclideanPlane → ℝ}
    (M : (n : ℕ) → CompactScalarCircleModel G (u n))
    {F : ℂ → ℂ} (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M n).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G})
    {a : ℕ → C(Sphere,ℝ)} {b : C(Sphere,ℝ)} (hab : Tendsto a atTop (𝓝 b))
    {z : ℂ} (hz : (z : Sphere) ∈ G) :
    Tendsto (fun n => a n ((M n).projection (F z : Sphere))) atTop (𝓝 (b (z : Sphere))) := by
  have hp := scalar_model_projection_tendsto hsch hG hinf M hF hlim hz
  exact (continuous_eval.tendsto (b,(z : Sphere))).comp (hab.prodMk_nhds hp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TrackedGlobalWeakLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 theorem exists_tracked_global_weak_limit
    (hprincipal : PrincipalRealBeltrami) (harea : ExteriorCoefficientAreaTheorem)
    (hconn : IsConnected G) (hrem : IsConformallyRemovable Gᶜ)
    (M : ∀ n, CompactScalarCircleModel G ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {F : ℂ → ℂ}
    (hnorm : IsPrincipalNormalized (extendAtInfinity F))
    (hF : IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G))
    (hlim : TendstoLocallyUniformlyOn (fun n => (M (σ n)).function) F atTop
      {z : ℂ | (z : Sphere) ∈ G}) (i : Fin T.count) :
    ∃ (v : C(Sphere,ℝ)) (g : EuclideanPlane → EuclideanPlane),
      (∀ p, |v p-sphereFromPlaneFunction (T.test i) p| ≤ ε/4) ∧
      MemLp g 2 volume ∧ DeGiorgi.HasWeakGrad g (fun x => v (planeSphere x)) univ ∧
      (∫ x, ‖g x‖^2) ≤
        (‖(T.witness i).weakGrad_memLp.toLp ((T.witness i).weakGrad)‖+ε/4)^2 := by
  obtain ⟨v,hv,hclose⟩ := exists_continuous_limit hsupply hsard hsch hG hinf hTD ha hBa hε T i
  have hid := recursive_limit_eq_id hsupply hsard hsch hG hinf hTD ha hBa hε T
    harea hconn hrem M hσ hnorm hF hlim
  let A := fun n x => (sphereScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n) ((M (σ n)).projection (planeSphere x))
  let V : ∀ n, DeGiorgi.MemW1pWitness 2 (A n) univ :=
    fun n => (M (σ n)).witness ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n))
  have hAc (n : ℕ) : Continuous (A n) :=
    (((sphereScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).continuous.comp (M (σ n)).projection_continuous).comp continuous_planeSphere
  obtain ⟨C,hC⟩ := (T.continuous i).bounded_above_of_compact_support (T.compact i)
  have hC0 : 0 ≤ C := (norm_nonneg (T.test i 0)).trans (hC 0)
  have hbound (n : ℕ) (p : Sphere) : ‖(sphereScalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n p‖ ≤ C+ε/4 := by
    cases p using OnePoint.rec with
    | infty =>
      simp only [sphereScalar,ContinuousMap.coe_mk,sphereFromPlaneFunction,ite_true,norm_zero]
      positivity
    | coe z =>
      simp only [sphereScalar,ContinuousMap.coe_mk,sphereFromPlaneFunction_coe,Real.norm_eq_abs]
      have he := scalar_initial_error hsupply hsard hsch hG hinf hTD ha hBa hε T i n
        (complexPlaneCoordinates.symm z)
      have ht := norm_le_norm_sub_add ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n (complexPlaneCoordinates.symm z))
        (T.test i (complexPlaneCoordinates.symm z))
      simp only [Real.norm_eq_abs] at ht
      have hc := hC (complexPlaneCoordinates.symm z)
      rw [Real.norm_eq_abs] at hc
      linarith
  have hnull := removable_complement_volume_zero hprincipal hG hinf hrem
  have hp : ∀ᵐ x ∂volume, Tendsto (fun n => A n x) atTop (𝓝 (v (planeSphere x))) := by
    have hmem : physicalPlaneDomain G ∈ ae volume := by
      simpa only [compl_compl] using (compl_mem_ae_iff.mpr hnull)
    filter_upwards [hmem] with x hx
    have ht := scalar_model_continuations_tendsto hsch hG hinf (fun n => M (σ n)) hF hlim
      (hv.comp hσ.tendsto_atTop) (z := complexPlaneCoordinates x) hx
    rw [hid _ hx] at ht
    exact ht
  let B := ‖(T.witness i).weakGrad_memLp.toLp ((T.witness i).weakGrad)‖+ε/4
  have he (n : ℕ) : (∫ x, ‖(V n).weakGrad x‖^2) ≤ B^2 := by
    rw [(M (σ n)).scalar_energy_eq hG hinf ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (σ n)).family.continuous
      ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (σ n)).family.compact ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) (σ n)).family.witness ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n))]
    change (∫ x in physicalPlaneDomain G, ‖((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad x‖^2) ≤ B^2
    have heq : (∫ x in physicalPlaneDomain G, ‖((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad x‖^2) =
        ‖((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad_memLp.toLp (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad)‖^2 := by
      rw [Lp.norm_toLp]
      simpa only [eLpNorm_norm] using
        integral_sq_eq_eLpNorm_toReal_sq ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad_memLp.norm
    rw [heq]
    have hb := gradient_norm_bound hsupply hsard hsch hG hinf hTD ha hBa hε T i (σ n)
    have hn := norm_nonneg (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad_memLp.toLp (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (σ n)).weakGrad))
    change _ ≤ B at hb
    nlinarith
  obtain ⟨g,hg,hweak,henergy⟩ := exists_bounded_energy_weak_closure V hAc
    (fun n x => hbound (σ n) ((M (σ n)).projection (planeSphere x))) hp he
  exact ⟨v,g,hclose,hg,hweak,henergy⟩
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.DustSobolevExtension ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem dust_sobolev_extension_of_published_inputs
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {a : ℝ} (ha : 0 < a) (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a)
    (hBne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    (hrem : IsConformallyRemovable Gᶜ)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u (physicalPlaneDomain G)) :
    ∃ V : DeGiorgi.MemW1pWitness 2 u univ,
      (∫ x, ‖V.weakGrad x‖^2) ≤ (‖W.weakGrad_memLp.toLp W.weakGrad‖+1)^2 := by
  let N := ‖W.weakGrad_memLp.toLp W.weakGrad‖
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have hepos (n : ℕ) : 0 < e n := by dsimp only [e]; positivity
  have hele (n : ℕ) : e n ≤ 1 := by
    dsimp only [e]
    apply (div_le_one (by positivity)).mpr
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let T := FiniteCompactTests.singleton u hu hs W
  have hap (n : ℕ) : ∃ (v : C(Sphere,ℝ)) (g : EuclideanPlane → EuclideanPlane),
      (∀ p, |v p-sphereFromPlaneFunction u p| ≤ e n/4) ∧
      MemLp g 2 volume ∧ DeGiorgi.HasWeakGrad g (fun x => v (planeSphere x)) univ ∧
      (∫ x, ‖g x‖^2) ≤ (N+e n/4)^2 := by
    obtain ⟨hsupply,M,σ,F,hσ,hlim,hnorm,hF⟩ := exists_recursive_models_of_published_inputs
      hsolver hprincipal hsob hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect
      hgreen harea hcompact hfinite hmontel hhurwitz hzero harcs hstandard hpath hdual hlift
      hG hconn hinf hTD ha hBa hBne (hepos n) T
    exact AppendingSequence.exists_tracked_global_weak_limit hsupply hsard hsch hG hinf hTD
      ha hBa (hepos n) T hprincipal harea hconn hrem M hσ hnorm hF hlim (0 : Fin 1)
  choose v g hclose hg hw hE using hap
  have hvcont (n : ℕ) : Continuous (fun x => v n (planeSphere x)) :=
    (v n).continuous.comp continuous_planeSphere
  obtain ⟨C,hC⟩ := hu.bounded_above_of_compact_support hs
  have hbound (n : ℕ) (x : EuclideanPlane) : ‖v n (planeSphere x)‖ ≤ C+1 := by
    have hh : |v n (planeSphere x)-u x| ≤ e n/4 := by
      simpa only [planeSphere,sphereFromPlaneFunction_coe,complexPlaneCoordinates.symm_apply_apply]
        using hclose n (planeSphere x)
    calc
      _ = ‖(v n (planeSphere x)-u x)+u x‖ := by congr 1; ring
      _ ≤ ‖v n (planeSphere x)-u x‖+‖u x‖ := norm_add_le _ _
      _ ≤ e n/4+C := add_le_add (by simpa only [Real.norm_eq_abs] using hh) (hC x)
      _ ≤ C+1 := by linarith [hele n]
  have hp (x : EuclideanPlane) :
      Tendsto (fun n => v n (planeSphere x)) atTop (𝓝 (u x)) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    have ht : Tendsto (fun n => e n/4) atTop (𝓝 0) := by simpa using het.div_const 4
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    refine ⟨n,fun k hk => ?_⟩
    have hh : |v k (planeSphere x)-u x| ≤ e k/4 := by
      simpa only [planeSphere,sphereFromPlaneFunction_coe,complexPlaneCoordinates.symm_apply_apply]
        using hclose k (planeSphere x)
    simpa only [Real.dist_eq] using hh.trans_lt (hn k hk)
  have henergy (n : ℕ) : (∫ x, ‖g n x‖^2) ≤ (N+1)^2 := by
    apply (hE n).trans
    have hN : 0 ≤ N := norm_nonneg _
    have hnp : 0 ≤ N+e n/4 := by positivity
    gcongr
    linarith [hele n]
  obtain ⟨G,hGmem,hGweak,hGE⟩ := exists_bounded_energy_weak_gradient g hg hw hvcont hbound
    (Eventually.of_forall hp) henergy
  let V : DeGiorgi.MemW1pWitness 2 u univ := {
    memLp := by simpa only [Measure.restrict_univ] using hu.memLp_of_hasCompactSupport hs
    weakGrad := G
    weakGrad_component_memLp := fun i => by
      simpa only [Measure.restrict_univ] using memLp_piLp_iff.mp hGmem i
    isWeakGrad := hGweak }
  exact ⟨V,hGE⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedMaskGlobalSobolev ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRealMask.global_sobolev_of_published_inputs
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    {E : D.MatchedRoundDisks} {hG : IsOpen G} {hf : IsConformalEquivalence f G (f '' G)}
    {φ : Sphere → ℝ} {L : ℝ≥0} {m : ℕ} (M : MatchedRealMask E hG hf φ L m)
    (hinf : OnePoint.infty ∈ G)
    (hb : ContDiffOn ℝ 1 (D.realSelectedScalar hG hf φ) (realPlaneDomain G))
    (hb2 : MemLp (fderiv ℝ (D.realSelectedScalar hG hf φ)) 2 (volume.restrict (realPlaneDomain G))) :
    Nonempty (DeGiorgi.MemW1pWitness 2
      (D.realMaskValue E hG hf φ L M.cutoff ∘ euclideanPlaneCoordinates) univ) := by
  let O := maskDomain G M.neighborhood
  obtain ⟨H⟩ := M.sobolev hb hb2
  have hi : OnePoint.infty ∈ O := Or.inl hinf
  have hu : Continuous (D.realMaskValue E hG hf φ L M.cutoff ∘ euclideanPlaneCoordinates) :=
    M.continuous.comp euclideanPlaneCoordinates.continuous
  have hus : HasCompactSupport (D.realMaskValue E hG hf φ L M.cutoff ∘ euclideanPlaneCoordinates) :=
    M.compact.comp_homeomorph euclideanPlaneCoordinates.toHomeomorph
  by_cases hempty : Oᶜ = ∅
  · have he : O = univ := by
      apply Set.eq_univ_of_forall
      intro q
      by_contra hq
      have hq' : q ∈ Oᶜ := hq
      rw [hempty] at hq'
      exact hq'
    simpa only [O,he,physicalPlaneDomain,preimage_univ] using (show Nonempty
      (DeGiorgi.MemW1pWitness 2 (D.realMaskValue E hG hf φ L M.cutoff ∘ euclideanPlaneCoordinates)
        (physicalPlaneDomain O)) from ⟨H⟩)
  · have hne : {z : ℂ | (z : Sphere) ∉ O}.Nonempty := by
      obtain ⟨q,hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      cases q using OnePoint.rec with
      | infty => exact (hq hi).elim
      | coe z => exact ⟨z,hq⟩
    obtain ⟨a,ha,hbound⟩ := ((OnePoint.isOpen_iff_of_mem hi).mp M.domain_open).2.isBounded.exists_pos_norm_lt
    obtain ⟨V,_⟩ := dust_sobolev_extension_of_published_inputs hsolver hprincipal hsob hcross hplane
      hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel
      hhurwitz hzero harcs hstandard hpath hdual hlift M.domain_open M.domain_connected hi M.domain_dust
      ha (fun z hz => by simpa only [mem_ball,dist_zero_right] using hbound z hz)
      hne M.domain_removable hu hus H
    exact ⟨V⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedRealMaskConstruction ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.exists_real_mask (E : D.MatchedRoundDisks)
    (hmax : PlanarMaximalL2) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hG' : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G))
    {φ : Sphere → ℝ} (hφ : Continuous φ) {L : ℝ≥0}
    (hL : LipschitzWith L (fun z : ℂ => φ (z : Sphere)))
    (hφzero : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), φ p = 0) (m : ℕ) :
    Nonempty (MatchedRealMask E hG.1 hf φ L m) := by
  let I := E.traceInterval hG.1 hf φ L
  let a := fun n => volume.real (I n)
  obtain ⟨cut,P,hs,hu,hz,ho,hPm,hP0,hP2,hpay⟩ := exists_trace_balloon_real_system hmax
    E.traceCenter E.traceRadius a (traceEnumeration_nonneg E.source_nonneg)
    (fun _ => measureReal_nonneg)
    (traceEnumeration_ball_disjoint (fun i j h => (E.source_disjoint h).mono
      ball_subset_closedBall ball_subset_closedBall) 0)
    (traceEnumeration_summable_sq E.source_summable) (E.traceInterval_summable_sq hG.1 hf φ L) m
  let ccut := fun n z => cut n (Complex.equivRealProdCLM z)
  have hcu (n : ℕ) (z : ℂ) : ccut n z ∈ Icc (0:ℝ) 1 := hu n _
  have hcc (n : ℕ) : Continuous (ccut n) := (hs n).continuous.comp Complex.equivRealProdCLM.continuous
  have hcz (n : ℕ) (z : ℂ) (h : ‖z-E.traceCenter n‖ ≤
      traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n) : ccut n z = 0 := by
    apply hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hco (n : ℕ) (z : ℂ) (h : traceBalloonRadius E.traceRadius m n ≤ ‖z-E.traceCenter n‖) : ccut n z = 1 := by
    apply ho
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  obtain ⟨W,hW,hWK,hWz,hO,hOc,hOd,hOr⟩ := E.exists_mask_domain hG hinf hf hG' hinf' hrem
    hφ hL m hcu hcc hcz hco
  let U := fun z => infiniteTracePrimitive ccut I 0 z (φ (D.selectedTarget hG.1 hf (z : Sphere)))
  have hUc : Continuous U := E.mask_continuous hG hinf hf hG' hinf' hφ hL m hcu hcc hcz hco 0
  have hUs : HasCompactSupport U := D.mask_compactSupport hG.1 hinf hf hfix hφzero ccut I
  have hEq : D.realMaskValue E hG.1 hf φ L cut = U ∘ Complex.equivRealProdCLM.symm := by
    funext p
    simp only [realMaskValue,realSelectedScalar,U,ccut,I,comp_apply,
      infiniteTracePrimitive_comp,ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨⟨cut,hs,hu,hz,ho,P,hPm,hP0,hP2,hpay,W,hW,hWK,?_,?_,?_,hO,hOc,hOd,hOr⟩⟩
  · exact hWz
  · rw [hEq]
    exact hUc.comp Complex.equivRealProdCLM.symm.continuous
  · rw [hEq]
    exact hUs.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPullbackFiniteEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer MatchedConformalEnds
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem smooth_pullback_finite_energy
    {f fi : Sphere → Sphere} {G H : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi G H) (hG : IsOpen G) (hH : IsOpen H)
    (hinf : OnePoint.infty ∈ G) (hfix : f OnePoint.infty = OnePoint.infty)
    (hfic : IsConformalOn fi H) {Φ : EuclideanPlane → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦs : HasCompactSupport Φ) :
    ContDiffOn ℝ 1 (Φ ∘ euclideanPlaneCoordinates.symm ∘ sphereRealMap f) (realPlaneDomain G) ∧
      MemLp (fderiv ℝ (Φ ∘ euclideanPlaneCoordinates.symm ∘ sphereRealMap f)) 2
        (volume.restrict (realPlaneDomain G)) := by
  have hparts (i : Fin 2) : MemLp (fun x => fderiv ℝ Φ x (EuclideanSpace.single i 1)) 2 volume :=
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hΦs.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨hw,hD,_⟩ := smooth_plane_energy_transport heq.symm hH hG
    (heq.infty_mem_target hinf hfix) (heq.inverse_fixes_infty hinf hfix) hfic
    hΦ.contDiffOn (fun i => (hparts i).restrict _)
  let w := planeInverseTransport f Φ
  let b := Φ ∘ euclideanPlaneCoordinates.symm ∘ sphereRealMap f
  have he : b = w ∘ euclideanPlaneCoordinates.symm := by
    funext p
    simp only [b,w,planeInverseTransport,comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  have hbin : MapsTo euclideanPlaneCoordinates.symm (realPlaneDomain G) (physicalPlaneDomain G) := by
    intro p hp
    change euclideanPlaneCoordinates.symm p ∈ euclideanPlaneCoordinates ⁻¹' realPlaneDomain G
    simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hp
  have hbc : ContDiffOn ℝ 1 b (realPlaneDomain G) := by
    rw [he]
    exact hw.comp euclideanPlaneCoordinates.symm.contDiff.contDiffOn hbin
  refine ⟨hbc,?_⟩
  have hw2 : MemLp (fderiv ℝ w) 2 (volume.restrict (physicalPlaneDomain G)) := by
    apply ((hD 0).norm.add (hD 1).norm).of_le
      ((measurable_fderiv ℝ w).aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact planeCovector_norm_le _
  have hpre : euclideanPlaneCoordinates.symm ⁻¹' (physicalPlaneDomain G) = realPlaneDomain G := by
    ext p; simp only [mem_preimage, physicalPlaneDomain, realPlaneDomain, planeSphere, mem_setOf_eq, complexPlaneCoordinates, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm]; rfl
  have hmp : MeasurePreserving euclideanPlaneCoordinates.symm (volume.restrict (realPlaneDomain G))
      (volume.restrict (physicalPlaneDomain G)) := by
    rw [← hpre]
    exact euclideanPlaneCoordinates_symm_measurePreserving.restrict_preimage
      (isOpen_physicalPlaneDomain hG).measurableSet
  have hmaj := (hw2.norm.comp_measurePreserving hmp).mul_const ‖euclideanPlaneCoordinates.symm.toContinuousLinearMap‖
  apply hmaj.of_le (measurable_fderiv ℝ b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (realPlaneDomain_open hG).measurableSet] with p hp
  simp only [comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),he,
    fderiv_comp p ((hw.contDiffAt ((isOpen_physicalPlaneDomain hG).mem_nhds (hbin hp))).differentiableAt (by simp))
      euclideanPlaneCoordinates.symm.differentiableAt,euclideanPlaneCoordinates.symm.fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SmoothMatchedScalar ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer MatchedConformalEnds
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem smooth_compact_sphere_scalar {Φ : EuclideanPlane → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    Continuous (sphereFromPlaneFunction Φ) ∧
      (∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), sphereFromPlaneFunction Φ p = 0) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fun z : ℂ => sphereFromPlaneFunction Φ (z : Sphere)) := by
  refine ⟨continuous_sphereFromPlaneFunction hΦ.continuous hs,
    sphereFromPlaneFunction_zero_near_infty hs,?_⟩
  let g := Φ ∘ complexPlaneCoordinates.symm
  have hg : ContDiff ℝ ∞ g := hΦ.comp complexPlaneCoordinates.symm.contDiff
  have hgs : HasCompactSupport g := hs.comp_homeomorph complexPlaneCoordinates.symm.toHomeomorph
  obtain ⟨B,hB⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support (hgs.fderiv ℝ)
  let L : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  have hl : LipschitzWith L g := lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) (by
    intro z
    change ‖fderiv ℝ g z‖ ≤ max B 0
    exact (hB z).trans (le_max_left _ _))
  have he : (fun z : ℂ => sphereFromPlaneFunction Φ (z : Sphere)) = g :=
    funext (fun z => sphereFromPlaneFunction_coe Φ z)
  rw [he]
  exact ⟨L,hl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem smooth_selected_scalar_finite_energy
    (hG : IsOpen G) (hH : IsOpen (f '' G)) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    ContDiffOn ℝ 1 (D.realSelectedScalar hG hf (sphereFromPlaneFunction Φ)) (realPlaneDomain G) ∧
      MemLp (fderiv ℝ (D.realSelectedScalar hG hf (sphereFromPlaneFunction Φ))) 2
        (volume.restrict (realPlaneDomain G)) := by
  have hfull := hf
  obtain ⟨hfc,hmap,fi,hfic,himap,hl,hr⟩ := hf
  let heq : IsSmoothSphereEquivalence f fi G (f '' G) :=
    ⟨fun p hp => hfc.isSmoothSphereAt hG hp,hmap,
      fun p hp => hfic.isSmoothSphereAt hH hp,himap,hl,hr⟩
  obtain ⟨hb,hb2⟩ := smooth_pullback_finite_energy heq hG hH hinf hfix hfic hΦ hs
  have he : EqOn (D.realSelectedScalar hG hfull (sphereFromPlaneFunction Φ))
      (Φ ∘ euclideanPlaneCoordinates.symm ∘ sphereRealMap f) (realPlaneDomain G) := by
    intro p hp
    rw [realSelectedScalar,D.selectedTarget_on_domain hG hfull hp]
    have hfin := heq.finite_forward hinf hfix hp
    simp only [sphereFromPlaneFunction,if_neg hfin,comp_apply,sphereRealMap]
    rfl
  refine ⟨hb.congr (fun p hp => he hp),?_⟩
  apply hb2.ae_eq
  filter_upwards [ae_restrict_mem (realPlaneDomain_open hG).measurableSet] with p hp
  exact (he.eventuallyEq_of_mem ((realPlaneDomain_open hG).mem_nhds hp)).fderiv_eq.symm
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.GlobalSmoothMatchedMasks ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.exists_global_smooth_masks (E : D.MatchedRoundDisks)
    (hmax : PlanarMaximalL2)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G))
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    ∃ L : ℝ≥0, ∀ m : ℕ, ∃ M : MatchedRealMask E hG.1 hf (sphereFromPlaneFunction Φ) L m,
      Nonempty (DeGiorgi.MemW1pWitness 2
        (D.realMaskValue E hG.1 hf (sphereFromPlaneFunction Φ) L M.cutoff ∘ euclideanPlaneCoordinates) univ) := by
  obtain ⟨hφ,hφzero,L,hL⟩ := smooth_compact_sphere_scalar hΦ hs
  obtain ⟨hb,hb2⟩ := D.smooth_selected_scalar_finite_energy hG.1 hH.1 hinf hf hfix hΦ hs
  refine ⟨L,fun m => ?_⟩
  obtain ⟨M⟩ := E.exists_real_mask hmax hG hinf hf hfix hH hinf' hrem hφ hL hφzero m
  exact ⟨M,M.global_sobolev_of_published_inputs hsolver hprincipal hsob hcross hplane hcoarea hLusin
    hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    harcs hstandard hpath hdual hlift hinf hb hb2⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteBalloonAvoidance ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem traceBalloonRadius_le_first {r : ℕ → ℝ} (m j : ℕ) :
    traceBalloonRadius r m j ≤ traceBalloonRadius r 0 j := by
  by_cases hj : 0 < r j
  · have he : traceBalloonRadius r 0 j = 2*r j := by
      norm_num [traceBalloonRadius,hj]
    rw [he]
    exact traceBalloonRadius_le_double m j hj
  · simp only [traceBalloonRadius,if_neg hj,Nat.cast_zero,zero_add,div_one]
    apply div_le_self (traceExtraRadius_pos j).le
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
 theorem exists_finite_balloon_avoidance {c : ℕ → ℂ} {r : ℕ → ℝ}
    (hr : ∀ j, 0 ≤ r j) {z : ℂ} (hz : ∀ j, r j < ‖z-c j‖) (N : ℕ) :
    ∃ (m : ℕ) (V : Set ℂ), IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V, ∀ j < N, traceBalloonRadius r m j ≤ ‖w-c j‖ := by
  have he (j : ℕ) : ∀ᶠ m in atTop, traceBalloonRadius r m j < ‖z-c j‖ :=
    (traceBalloonRadius_tendsto hr j).eventually (gt_mem_nhds (hz j))
  have hall : ∀ᶠ m in atTop, ∀ j ∈ Finset.range N, traceBalloonRadius r m j < ‖z-c j‖ :=
    (Finset.eventually_all (Finset.range N)).mpr (fun j _ => he j)
  obtain ⟨m,hm⟩ := hall.exists
  let V := ⋂ j ∈ Finset.range N, {w : ℂ | traceBalloonRadius r m j < ‖w-c j‖}
  have hV : IsOpen V := isOpen_biInter_finset (fun j _ => isOpen_lt continuous_const (by fun_prop))
  refine ⟨m,V,hV,mem_iInter₂.mpr hm,?_⟩
  intro w hw j hj
  exact (mem_iInter₂.mp hw j (Finset.mem_range.mpr hj)).le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedCommonPoints ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 public def commonPointPlane : Set ℂ :=
  {z | (z : Sphere) ∈ Gᶜ ∧ ∀ j : D.IndexedMatchedPair, (z : Sphere) ∉ j.val.1}
 theorem commonPointPlane_singletons
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {z : ℂ} (hz : z ∈ D.commonPointPlane) :
    connectedComponentIn Gᶜ (z : Sphere) = {(z : Sphere)} ∧
      ∃ p, D.targetFiber (z : Sphere) = {p} :=
  D.unindexed_components_singleton hG hinf hf hH hinf' hz.1 hz.2
variable {D} [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.commonPoint_gap (E : D.MatchedRoundDisks)
    {z : ℂ} (hz : z ∈ D.commonPointPlane) (hz0 : z ≠ 0) (n : ℕ) :
    E.traceRadius n < ‖z-E.traceCenter n‖ := by
  by_cases hn : n ∈ Set.range (Encodable.encode : D.IndexedMatchedPair → ℕ)
  · obtain ⟨j,rfl⟩ := hn
    simp only [traceRadius,traceCenter,traceEnumeration_encode]
    apply lt_of_not_ge
    intro h
    exact hz.2 j (by rw [E.source_eq]; exact mem_image_of_mem _ (by simpa only [mem_closedBall,dist_eq_norm] using h))
  · simp only [traceRadius,traceCenter,traceEnumeration_missing _ _ hn,sub_zero]
    exact norm_pos_iff.mpr hz0
 theorem MatchedRoundDisks.commonPoint_prefix_avoidance (E : D.MatchedRoundDisks)
    {z : ℂ} (hz : z ∈ D.commonPointPlane) (hz0 : z ≠ 0) (N : ℕ) :
    ∃ (m : ℕ) (V : Set ℂ), IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V, ∀ j < N, traceBalloonRadius E.traceRadius m j ≤ ‖w-E.traceCenter j‖ :=
  exists_finite_balloon_avoidance (traceEnumeration_nonneg E.source_nonneg)
    (E.commonPoint_gap hz hz0) N
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalLineFubini ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem physicalCoordinatePlane_measurePreserving (i : Fin 2) :
    MeasurePreserving (fun p : ℝ × ℝ => physicalCoordinateLine i p.1 p.2)
      (volume.prod volume) volume := by
  have he : MeasurePreserving euclideanPlaneCoordinates.symm (volume.prod volume) volume := by
    simpa only [← Measure.volume_eq_prod] using euclideanPlaneCoordinates_symm_measurePreserving
  fin_cases i
  · simpa [physicalCoordinateLine,Function.comp_def,Prod.swap] using
      he.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume))
  · simpa [physicalCoordinateLine] using he
 theorem ae_ae_physicalCoordinateLine {p : EuclideanPlane → Prop}
    (hp : ∀ᵐ z ∂volume, p z) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, p (physicalCoordinateLine i y x) := by
  exact Measure.ae_ae_of_ae_prod ((physicalCoordinatePlane_measurePreserving i).quasiMeasurePreserving.ae hp)
 theorem memLp_physicalCoordinateLine_ae {P : EuclideanPlane → ℝ}
    (hP : Measurable P) (hL : MemLp P 2 volume) (i : Fin 2) :
    ∀ᵐ y ∂volume, MemLp (fun x => P (physicalCoordinateLine i y x)) 2 volume := by
  have hs := (physicalCoordinatePlane_measurePreserving i).integrable_comp_of_integrable hL.integrable_sq
  filter_upwards [hs.prod_right_ae] with y hy
  exact (memLp_two_iff_integrable_sq (hP.comp (physicalCoordinateLine_contDiff i y).continuous.measurable).aestronglyMeasurable).mpr hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RealCoordinateLines ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def realCoordinateLine (i : Fin 2) (y x : ℝ) : ℝ × ℝ :=
  if i = 0 then (x,y) else (y,x)
 theorem realCoordinateLine_contDiff (i : Fin 2) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (realCoordinateLine i y) := by
  unfold realCoordinateLine
  split <;> fun_prop
 theorem realCoordinateLine_physical (i : Fin 2) (y x : ℝ) :
    euclideanPlaneCoordinates (physicalCoordinateLine i y x) = realCoordinateLine i y x := by
  unfold physicalCoordinateLine realCoordinateLine
  split <;> exact euclideanPlaneCoordinates.apply_symm_apply _
 theorem realCoordinatePlane_measurePreserving (i : Fin 2) :
    MeasurePreserving (fun p : ℝ × ℝ => realCoordinateLine i p.1 p.2)
      (volume.prod volume) volume := by
  have h := euclideanPlaneCoordinates_measurePreserving.comp
    (physicalCoordinatePlane_measurePreserving i)
  convert h using 1
  funext p
  exact (realCoordinateLine_physical i p.1 p.2).symm
 theorem ae_ae_realCoordinateLine {p : (ℝ × ℝ) → Prop}
    (hp : ∀ᵐ z ∂volume, p z) (i : Fin 2) :
    ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, p (realCoordinateLine i y x) :=
  Measure.ae_ae_of_ae_prod ((realCoordinatePlane_measurePreserving i).quasiMeasurePreserving.ae hp)
 theorem memLp_realCoordinateLine_ae {P : (ℝ × ℝ) → ℝ}
    (hP : Measurable P) (hL : MemLp P 2 volume) (i : Fin 2) :
    ∀ᵐ y ∂volume, MemLp (fun x => P (realCoordinateLine i y x)) 2 volume := by
  have hs := (realCoordinatePlane_measurePreserving i).integrable_comp_of_integrable hL.integrable_sq
  filter_upwards [hs.prod_right_ae] with y hy
  exact (memLp_two_iff_integrable_sq (hP.comp (realCoordinateLine_contDiff i y).continuous.measurable).aestronglyMeasurable).mpr hy
 theorem realCoordinateLine_deriv {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin 2) (y x : ℝ) :
    deriv (fun t => f (realCoordinateLine i y t)) x =
      fderiv ℝ f (realCoordinateLine i y x) (if i = 0 then (1,0) else (0,1)) := by
  fin_cases i
  · simpa [realCoordinateLine,Function.comp_def] using
      ((hf.differentiable_one (x,y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  · simpa [realCoordinateLine,Function.comp_def] using
      ((hf.differentiable_one (y,x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x y).prodMk (hasDerivAt_id x))).deriv
 theorem realCoordinateLine_abs_deriv_le {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin 2) (y x : ℝ) :
    |deriv (fun t => f (realCoordinateLine i y t)) x| ≤ ‖fderiv ℝ f (realCoordinateLine i y x)‖ := by
  rw [realCoordinateLine_deriv hf,← Real.norm_eq_abs]
  apply ContinuousLinearMap.unit_le_opNorm
  split <;> simp
 public def complexCoordinateLine (i : Fin 2) (y x : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (realCoordinateLine i y x)
 public def transverseCoordinate (i : Fin 2) (z : ℂ) : ℝ :=
  if i = 0 then z.im else z.re
 theorem complexCoordinateLine_transverse_le (i : Fin 2) (y x : ℝ) (c : ℂ) :
    |y-transverseCoordinate i c| ≤ ‖complexCoordinateLine i y x-c‖ := by
  fin_cases i
  · simpa [complexCoordinateLine,realCoordinateLine,transverseCoordinate] using
      Complex.abs_im_le_norm (complexCoordinateLine 0 y x-c)
  · simpa [complexCoordinateLine,realCoordinateLine,transverseCoordinate] using
      Complex.abs_re_le_norm (complexCoordinateLine 1 y x-c)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CommonPointNullSet ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem commonPointPlane_subset_frontier
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {z : ℂ} (hz : z ∈ D.commonPointPlane) : (z : Sphere) ∈ frontier G := by
  have hs := (D.commonPointPlane_singletons hG hinf hf hH hinf' hz).1
  have hproper : Gᶜ ≠ univ := by
    intro he
    exact (show OnePoint.infty ∈ Gᶜ from he.symm ▸ mem_univ _) hinf
  obtain ⟨p,hp,hpf⟩ := component_meets_frontier hG.1.isClosed_compl hproper hz.1
  have hpz : p = (z : Sphere) := mem_singleton_iff.mp (hs ▸ hp)
  simpa only [frontier_compl,hpz] using hpf
 theorem commonPointPlane_line_null
    (hprincipal : PrincipalRealBeltrami)
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G)) (i : Fin 2) :
    ∀ᵐ y ∂volume, volume {x | complexCoordinateLine i y x ∈ D.commonPointPlane} = 0 := by
  have hn : OnePoint.infty ∈ (frontier G)ᶜ := by
    intro hx
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hG.1) hx hinf
  have hvol := removable_complement_volume_zero hprincipal isClosed_frontier.isOpen_compl hn
    (by simpa only [compl_compl] using hrem)
  have havoid : ∀ᵐ z ∂volume, planeSphere z ∉ frontier G := by
    apply ae_iff.mpr
    convert hvol using 1
    congr 1
  have hc : ∀ᵐ z ∂volume, Complex.equivRealProdCLM.symm z ∉ D.commonPointPlane := by
    have hmp := euclideanPlaneCoordinates_symm_measurePreserving
    filter_upwards [hmp.quasiMeasurePreserving.ae havoid] with z hz
    intro hcommon
    apply hz
    convert D.commonPointPlane_subset_frontier hG hinf hf hH hinf' hcommon using 1
    simp only [planeSphere,complexPlaneCoordinates,ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [ae_ae_realCoordinateLine hc i] with y hy
  simpa only [not_not,complexCoordinateLine] using (ae_iff.mp hy)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceIntervalPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem real_null_image_of_interval_payment
    (κ : Measure ℝ) [IsFiniteMeasure κ] [κ.OuterRegular]
    {C V : Set ℝ} (hV : IsOpen V) (hC : κ (C ∩ V) = 0) (v : ℝ → ℝ)
    (hpay : ∀ x ∈ C ∩ V, ∀ y ∈ C ∩ V, x ≤ y → Icc x y ⊆ V →
      |v y-v x| ≤ κ.real (Icc x y)) : volume (v '' (C ∩ V)) = 0 := by
  apply null_image_inter_open_of_connected_open_oscillation hV hC v zero_le_one
  intro U hUV _ hU x hx y hy
  have hforward (x : ℝ) (hx : x ∈ C ∩ U) (y : ℝ) (hy : y ∈ C ∩ U) (hxy : x ≤ y) :
      |v y-v x| ≤ κ.real U := by
    have hi : Icc x y ⊆ U := hU.isPreconnected.ordConnected.out hx.2 hy.2
    exact (hpay x ⟨hx.1,hUV hx.2⟩ y ⟨hy.1,hUV hy.2⟩ hxy (hi.trans hUV)).trans
      (measureReal_mono hi)
  rw [one_mul]
  rcases le_total x y with h | h
  · simpa only [abs_sub_comm] using hforward x hx y hy h
  · exact hforward y hy x hx h
 theorem null_image_of_local_null_image
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {C : Set X} {v : X → ℝ}
    (hlocal : ∀ x ∈ C, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ volume (v '' (C ∩ V)) = 0) :
    volume (v '' C) = 0 := by
  classical
  choose V hV hxV hn using (fun x : C => hlocal x x.property)
  obtain ⟨S,hSc,hS⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  let : Countable S := hSc.to_subtype
  have hc : v '' C ⊆ ⋃ x : S, v '' (C ∩ V x.val) := by
    rintro _ ⟨x,hx,rfl⟩
    have hxc : x ∈ ⋃ i ∈ S, V i := by rw [hS]; exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hxc
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,x,⟨hx,hxi⟩,rfl⟩
  exact measure_mono_null hc (measure_iUnion_null (fun x : S => hn x.val))
 theorem compression_comparison {X : Type*} (F : X → ℝ → ℝ) (b : X → ℝ)
    (H : ℝ → ℝ) (hH : Monotone H) {x y : X} {c : ℝ}
    (hinc : ∀ z s t, s ≤ t → H t-H s ≤ F z t-F z s)
    (hvar : ∀ t, |F x t-F y t| ≤ c) :
    |H (b x)-H (b y)| ≤ |F x (b x)-F y (b y)|+c := by
  rcases le_total (b x) (b y) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hH h))]
    have hi := hinc x (b x) (b y) h
    have hv := (le_abs_self (F x (b y)-F y (b y))).trans (hvar (b y))
    have hu := neg_le_abs (F x (b x)-F y (b y))
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (hH h))]
    have hi := hinc y (b y) (b x) h
    have hv := (neg_le_abs (F x (b x)-F y (b x))).trans (hvar (b x))
    have hu := le_abs_self (F x (b x)-F y (b y))
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceCompressionPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem infiniteTraceMask_eq_one {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ} {x : X} {t : ℝ}
    (h : ∀ j, t ∈ I j → cutoff j x = 1) : infiniteTraceMask cutoff I x t = 1 := by
  apply tendsto_nhds_unique (finiteTraceMask_tendsto hc I x t)
  exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
    (finiteTraceMask_eq_one (fun j _ => h j)).symm))
 theorem traceCompression_increment_le {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) {E : Set ℝ} (hE : MeasurableSet E)
    (x : X) (hactive : ∀ j t, t ∈ I j → t ∉ E → cutoff j x = 1)
    (a : ℝ) {s t : ℝ} (hst : s ≤ t) :
    traceCompression E a t-traceCompression E a s ≤
      infiniteTracePrimitive cutoff I a x t-infiniteTracePrimitive cutoff I a x s := by
  rw [traceCompression_sub hE]
  rw [infiniteTracePrimitive,infiniteTracePrimitive,
    intervalIntegral.integral_interval_sub_left
      (infiniteTraceMask_intervalIntegrable hc hI x a t)
      (infiniteTraceMask_intervalIntegrable hc hI x a s)]
  apply intervalIntegral.integral_mono_on hst
    (traceCompression_intervalIntegrable hE s t)
    (infiniteTraceMask_intervalIntegrable hc hI x s t)
  intro u _
  by_cases hu : u ∈ E
  · rw [indicator_of_notMem (show u ∉ Eᶜ from fun h => h hu) _]
    exact (infiniteTraceMask_bounds hc I x u).1
  · rw [indicator_of_mem hu _,infiniteTraceMask_eq_one hc (fun j hj => hactive j u hj hu)]
 theorem masked_trace_compression_payment {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) {E : Set ℝ} (hE : MeasurableSet E)
    {V : Set X} (hactive : ∀ z ∈ V, ∀ j t, t ∈ I j → t ∉ E → cutoff j z = 1)
    (a : ℝ) (b : X → ℝ) {x y : X} (hx : x ∈ V) (hy : y ∈ V) {p : ℝ}
    (hpay : ∀ t, |infiniteTracePrimitive cutoff I a x t-
      infiniteTracePrimitive cutoff I a y t| ≤ p) :
    |traceCompression E a (b x)-traceCompression E a (b y)| ≤
      |infiniteTracePrimitive cutoff I a x (b x)-
        infiniteTracePrimitive cutoff I a y (b y)|+p := by
  let F : V → ℝ → ℝ := fun z => infiniteTracePrimitive cutoff I a z.val
  let B : V → ℝ := fun z => b z.val
  exact compression_comparison F B (traceCompression E a) (traceCompression_monotone hE a)
    (fun z _ _ hst => traceCompression_increment_le hc hI hE z.val
      (hactive z z.property) a hst) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hpay
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceIntegralNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem real_null_image_of_integrable_payment {C V : Set ℝ}
    (hV : IsOpen V) (hC : volume C = 0) (v : ℝ → ℝ)
    {g : ℝ → ℝ} (hg : Integrable g volume) (hgn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hpay : ∀ x ∈ C ∩ V, ∀ y ∈ C ∩ V, x ≤ y → Icc x y ⊆ V →
      |v y-v x| ≤ ∫ t in Icc x y, g t) : volume (v '' (C ∩ V)) = 0 := by
  let κ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (g x))
  let : IsFiniteMeasure κ := ⟨by
    change volume.withDensity (fun x => ENNReal.ofReal (g x)) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg hgn]
    exact ENNReal.ofReal_lt_top⟩
  have hκ : κ (C ∩ V) = 0 :=
    withDensity_absolutelyContinuous volume _ (measure_mono_null inter_subset_left hC)
  apply real_null_image_of_interval_payment κ hV hκ v
  intro x hx y hy hxy hi
  apply (hpay x hx y hy hxy hi).trans_eq
  change (∫ t in Icc x y, g t) = (volume.withDensity (fun x => ENNReal.ofReal (g x)) (Icc x y)).toReal
  rw [withDensity_apply _ measurableSet_Icc]
  exact integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hgn) hg.restrict.aestronglyMeasurable
 theorem null_of_local_compressed_integral_payments {C : Set ℝ}
    (hC : volume C = 0) (b : ℝ → ℝ) {E : ℕ → Set ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (a : ℝ)
    (htail : Tendsto (fun n => volume (E n)) atTop (𝓝 0))
    (hlocal : ∀ n x, x ∈ C → ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∃ g : ℝ → ℝ, Integrable g volume ∧ (∀ᵐ t ∂volume, 0 ≤ g t) ∧
        ∀ y ∈ C ∩ V, ∀ z ∈ C ∩ V, y ≤ z → Icc y z ⊆ V →
          |traceCompression (E n) a (b z)-traceCompression (E n) a (b y)| ≤
            ∫ t in Icc y z, g t) : volume (b '' C) = 0 := by
  apply null_of_tail_compressions hE a _ htail
  intro n
  rw [image_image]
  apply null_image_of_local_null_image
  intro x hx
  obtain ⟨V,hV,hxV,g,hg,hgn,hpay⟩ := hlocal n x hx
  exact ⟨V,hV,hxV,real_null_image_of_integrable_payment hV hC
    (fun y => traceCompression (E n) a (b y)) hg hgn hpay⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceLineTails ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open scoped Classical
 theorem ae_finite_line_incidence {A : ℕ → Set ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (a : ℕ → ℝ≥0∞)
    (hsum : (∑' j, a j * volume (A j)) ≠ ∞) :
    ∀ᵐ t ∂volume, (∑' j, (A j).indicator (fun _ => a j) t) < ∞ := by
  have hm (j : ℕ) : Measurable ((A j).indicator (fun _ : ℝ => a j)) :=
    measurable_const.indicator (hA j)
  apply ae_lt_top (Measurable.tsum hm)
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  simpa only [lintegral_indicator (hA _),lintegral_const,Measure.restrict_apply_univ] using hsum
 public def lineTailIntervals (I A : ℕ → Set ℝ) (t : ℝ) (N : ℕ) : Set ℝ :=
  ⋃ k : ℕ, if t ∈ A (k+N) then I (k+N) else ∅
 theorem lineTailIntervals_measurable {I A : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (t : ℝ) (N : ℕ) :
    MeasurableSet (lineTailIntervals I A t N) := by
  apply MeasurableSet.iUnion
  intro k
  split_ifs
  · exact hI _
  · exact MeasurableSet.empty
 theorem lineTailIntervals_volume_tendsto {I A : ℕ → Set ℝ} {t : ℝ}
    (hfinite : (∑' j, (A j).indicator (fun _ => volume (I j)) t) ≠ ∞) :
    Tendsto (fun N => volume (lineTailIntervals I A t N)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hfinite) (fun _ => bot_le)
  intro N
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases ht : t ∈ A (k+N)
  · simp [ht]
  · simp [ht]
 theorem ae_lineTailIntervals_volume_tendsto {I A : ℕ → Set ℝ}
    (hA : ∀ j, MeasurableSet (A j))
    (hsum : (∑' j, volume (I j)*volume (A j)) ≠ ∞) :
    ∀ᵐ t ∂volume, Tendsto (fun N => volume (lineTailIntervals I A t N)) atTop (𝓝 0) := by
  filter_upwards [ae_finite_line_incidence hA (fun j => volume (I j)) hsum] with t ht
  exact lineTailIntervals_volume_tendsto ht.ne
 theorem ae_balloon_line_tails {I : ℕ → Set ℝ} {d : ℕ → ℝ}
    (hd : ∀ j, 0 ≤ d j) (c : ℕ → ℝ)
    (hI : ∀ j, volume (I j) ≠ ∞)
    (hIsq : Summable (fun j => volume.real (I j)^2))
    (hdsq : Summable (fun j => d j^2)) :
    ∀ᵐ t ∂volume, Tendsto (fun N => volume
      (lineTailIntervals I (fun j => Ioo (c j-d j) (c j+d j)) t N)) atTop (𝓝 0) := by
  apply ae_lineTailIntervals_volume_tendsto (fun _ => measurableSet_Ioo)
  have hs := (LengthArea.summable_mul_of_squares hIsq hdsq).mul_right 2
  have he (j : ℕ) : volume (I j)*volume (Ioo (c j-d j) (c j+d j)) =
      ENNReal.ofReal (volume.real (I j)*d j*2) := by
    simp only [measureReal_def]
    rw [Real.volume_Ioo,show c j+d j-(c j-d j) = d j*2 by ring,
      ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hd j)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hI j),
      ENNReal.ofReal_mul (hd j),mul_assoc]
  simpa only [he] using hs.tsum_ofReal_ne_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevTypicalLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_line_increment_payment_ae {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x y : ℝ}
    (hg : IntervalIntegrable g volume x y)
    (hb : ∀ᵐ t ∂volume, |deriv f t| ≤ g t) :
    |f x-f y| ≤ ∫ t in uIoc x y, g t := by
  have hi : IntervalIntegrable (deriv f) volume x y :=
    hf.continuous_deriv_one.intervalIntegrable x y
  have he := intervalIntegral.integral_deriv_eq_sub
    (fun z (_ : z ∈ uIcc y x) => hf.differentiable_one z) hi.symm
  rw [← he,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [uIoc_comm y x]
  apply integral_mono_ae hi.norm.def' hg.def'
  exact ae_restrict_of_ae hb
 theorem sobolev_typical_line_payment {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∃ P : EuclideanPlane → ℝ, Measurable P ∧ (∀ z, 0 ≤ P z) ∧ MemLp P 2 volume ∧
      ∀ᵐ y ∂volume, LocallyIntegrable (fun t => P (physicalCoordinateLine i y t)) volume ∧
        ∀ x z : ℝ, |u (physicalCoordinateLine i y x)-u (physicalCoordinateLine i y z)| ≤
          ∫ t in uIoc x z, P (physicalCoordinateLine i y t) := by
  have hg : MemLp (fun x => W.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  obtain ⟨σ,P,hσ,hP,hP0,hPL,hdom⟩ := exists_L2_dominating_subsequence
    (fun n => planarMollification_partial_memLp W hs n i) hg
    (planarMollification_tendsto_gradient_L2 W i)
  refine ⟨P,hP,hP0,hPL,?_⟩
  filter_upwards [memLp_physicalCoordinateLine_ae hP hPL i,
    ae_ae_physicalCoordinateLine hdom i] with y hy hd
  have hloc := hy.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨hloc,fun x z => ?_⟩
  have hpay (n : ℕ) :
      |planarMollification u (σ n) (physicalCoordinateLine i y x)-
       planarMollification u (σ n) (physicalCoordinateLine i y z)| ≤
        ∫ t in uIoc x z, P (physicalCoordinateLine i y t) := by
    have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using W.memLp
    have hf : ContDiff ℝ 1 (planarMollification u (σ n)) :=
      (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) (σ n)).of_le (by simp)
    apply smooth_line_increment_payment_ae (hf.comp ((physicalCoordinateLine_contDiff i y).of_le (by simp)))
      (intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc))
    filter_upwards [hd] with t ht
    simpa only [Function.comp_def,physicalCoordinateLine_deriv hf] using ht n
  exact le_of_tendsto (((planarMollification_tendsto_of_continuous hu _).comp hσ).sub
    ((planarMollification_tendsto_of_continuous hu _).comp hσ)).abs (Eventually.of_forall hpay)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedLineNullImage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem null_image_of_masked_line_payments
    {C : Set ℝ} (hC : volume C = 0) (b : ℝ → ℝ)
    {I A : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j))
    (hIf : ∀ j, volume (I j) ≠ ∞) (τ : ℝ)
    (htail : Tendsto (fun N => volume (lineTailIntervals I A τ N)) atTop (𝓝 0))
    (cut : ℕ → ℕ → ℝ → ℝ) (hc : ∀ m j, ContDiff ℝ 1 (cut m j))
    (hunit : ∀ m j x, cut m j x ∈ Icc (0:ℝ) 1)
    (P Q : ℕ → ℝ → ℝ)
    (hPloc : ∀ m, LocallyIntegrable (P m) volume)
    (hQloc : ∀ m, LocallyIntegrable (Q m) volume)
    (hP0 : ∀ m t, 0 ≤ P m t) (hQ0 : ∀ m t, 0 ≤ Q m t)
    (hdom : ∀ m, ∀ᵐ t ∂volume, ∀ n, ∑ j ∈ Finset.range n,
      volume.real (I j)*|deriv (cut m j) t| ≤ P m t)
    (hpay : ∀ m x y, |infiniteTracePrimitive (cut m) I 0 x (b x)-
      infiniteTracePrimitive (cut m) I 0 y (b y)| ≤ ∫ t in uIoc x y, Q m t)
    (houter : ∀ m j, τ ∉ A j → ∀ x, cut m j x = 1)
    (hprefix : ∀ N x, x ∈ C → ∃ m V, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ j < N, cut m j y = 1) : volume (b '' C) = 0 := by
  classical
  apply null_of_local_compressed_integral_payments hC b
    (fun N => lineTailIntervals_measurable hI τ N) 0 htail
  intro N x hx
  obtain ⟨m,V,hV,hxV,hpre⟩ := hprefix N x hx
  let J := Ioo (x-1) (x+1)
  let K := Icc (x-1) (x+1)
  let g := K.indicator (fun t => Q m t+P m t)
  have hK : MeasurableSet K := measurableSet_Icc
  have hg : Integrable g volume :=
    (integrable_indicator_iff hK).mpr (((hQloc m).add (hPloc m)).integrableOn_isCompact isCompact_Icc)
  refine ⟨V ∩ J,hV.inter isOpen_Ioo,⟨hxV,by dsimp only [J]; constructor <;> linarith⟩,
    g,hg,Eventually.of_forall (fun t => ?_),?_⟩
  · exact indicator_nonneg (fun t _ => add_nonneg (hQ0 m t) (hP0 m t)) _
  intro y hy z hz hyz _
  have hactive : ∀ w ∈ V, ∀ j t, t ∈ I j → t ∉ lineTailIntervals I A τ N → cut m j w = 1 := by
    intro w hw j t ht hnot
    by_cases hj : j < N
    · exact hpre w hw j hj
    by_cases hτ : τ ∈ A j
    · exfalso
      apply hnot
      apply mem_iUnion.mpr
      refine ⟨j-N,?_⟩
      simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt hj),if_pos hτ] using ht
    · exact houter m j hτ w
  have hPint : IntervalIntegrable (P m) volume y z :=
    intervalIntegrable_iff.mpr (((hPloc m).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hQint : IntervalIntegrable (Q m) volume y z :=
    intervalIntegrable_iff.mpr (((hQloc m).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hsp (t : ℝ) : |infiniteTracePrimitive (cut m) I 0 y t-
      infiniteTracePrimitive (cut m) I 0 z t| ≤ ∫ s in uIoc y z, P m s := by
    apply trace_primitive_line_payment_ae (hunit m) hI hIf
      (fun j => (hc m j).continuous_deriv_one.abs.intervalIntegrable y z) hPint
      (fun j a _ d _ => smooth_line_increment_payment_ae (hc m j)
        ((hc m j).continuous_deriv_one.abs.intervalIntegrable a d)
        (Eventually.of_forall (fun _ => le_rfl)))
      (fun n => ae_restrict_of_ae ((hdom m).mono (fun _ ht => ht n))) 0 t
      (left_mem_uIcc) (right_mem_uIcc)
  have hp := masked_trace_compression_payment (hunit m) hI
    (lineTailIntervals_measurable hI τ N) hactive 0 b hy.2.1 hz.2.1 hsp
  have hp' : |traceCompression (lineTailIntervals I A τ N) 0 (b z)-
      traceCompression (lineTailIntervals I A τ N) 0 (b y)| ≤
      ∫ t in Icc y z, Q m t+P m t := by
    rw [abs_sub_comm]
    apply hp.trans
    apply (add_le_add (hpay m y z) le_rfl).trans_eq
    rw [← integral_add hQint.def' hPint.def',uIoc_of_le hyz,← integral_Icc_eq_integral_Ioc]
  apply hp'.trans_eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only [g]
  rw [indicator_of_mem]
  constructor
  · exact le_trans (show x-1 ≤ y from hy.2.2.1.le) ht.1
  · exact le_trans ht.2 (show z ≤ x+1 from hz.2.2.2.le)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedMaskLineNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.commonPoint_trace_null_of_masks (E : D.MatchedRoundDisks)
    (hprincipal : PrincipalRealBeltrami)
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G)) (φ : Sphere → ℝ) (L : ℝ≥0)
    (M : ∀ m, MatchedRealMask E hG.1 hf φ L m)
    (W : ∀ m, DeGiorgi.MemW1pWitness 2
      (D.realMaskValue E hG.1 hf φ L (M m).cutoff ∘ euclideanPlaneCoordinates) univ)
    (i : Fin 2) :
    ∀ᵐ y ∂volume, volume ((fun x => D.realSelectedScalar hG.1 hf φ (realCoordinateLine i y x)) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0 := by
  let I := E.traceInterval hG.1 hf φ L
  let A := fun j => Ioo (transverseCoordinate i (E.traceCenter j)-traceBalloonRadius E.traceRadius 0 j)
    (transverseCoordinate i (E.traceCenter j)+traceBalloonRadius E.traceRadius 0 j)
  have hI (j : ℕ) : MeasurableSet (I j) := measurableSet_Ioo
  have hIf (j : ℕ) : volume (I j) ≠ ∞ := by
    dsimp only [I,MatchedRoundDisks.traceInterval]
    exact ne_of_lt measure_Ioo_lt_top
  have htail := ae_balloon_line_tails
    (fun j => (traceBalloonRadius_pos (r := E.traceRadius) 0 j).le)
    (fun j => transverseCoordinate i (E.traceCenter j)) hIf
    (E.traceInterval_summable_sq hG.1 hf φ L)
    (traceBalloonRadius_summable_sq (traceEnumeration_summable_sq E.source_summable) 0)
  have hq (m : ℕ) := sobolev_typical_line_payment
    ((M m).continuous.comp euclideanPlaneCoordinates.continuous)
    ((M m).compact.comp_homeomorph euclideanPlaneCoordinates.toHomeomorph) (W m) i
  choose Q hQ hQ0 hQL hQpay using hq
  have hp (m : ℕ) := memLp_realCoordinateLine_ae
    (M m).density_measurable (M m).density_memLp i
  have hd (m : ℕ) := ae_ae_realCoordinateLine (M m).pays i
  filter_upwards [D.commonPointPlane_line_null hprincipal hG hinf hf hH hinf' hrem i,
    htail,ae_all_iff.mpr hQpay,ae_all_iff.mpr hp,ae_all_iff.mpr hd] with y hnull ht hqline hpline hdline
  let C := {x | complexCoordinateLine i y x ∈ D.commonPointPlane ∧ complexCoordinateLine i y x ≠ 0}
  have hC : volume C = 0 := measure_mono_null (fun _ hx => hx.1) hnull
  have htrace : volume ((fun x => D.realSelectedScalar hG.1 hf φ (realCoordinateLine i y x)) '' C) = 0 := by
    apply null_image_of_masked_line_payments hC _ hI hIf y ht
      (fun m j x => (M m).cutoff j (realCoordinateLine i y x))
      (fun m j => ((M m).smooth j).comp ((realCoordinateLine_contDiff i y).of_le (by simp)))
      (fun m j x => (M m).unit j _)
      (fun m t => (M m).density (realCoordinateLine i y t))
      (fun m t => Q m (physicalCoordinateLine i y t))
      (fun m => (hpline m).locallyIntegrable (by norm_num))
      (fun m => (hqline m).1)
      (fun m t => (M m).density_nonneg _) (fun m t => hQ0 m _)
    · intro m
      filter_upwards [hdline m] with t ht
      intro n
      apply le_trans _ (ht n)
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (realCoordinateLine_abs_deriv_le ((M m).smooth j) i y t) measureReal_nonneg
    · intro m x z
      convert (hqline m).2 x z using 1
      simp only [Function.comp_apply,realCoordinateLine_physical,realMaskValue,
        infiniteTracePrimitive_comp,I]
    · intro m j hy x
      apply (M m).outer
      apply (traceBalloonRadius_le_first m j).trans
      apply le_of_not_gt
      intro hlt
      apply hy
      have h := (complexCoordinateLine_transverse_le i y x (E.traceCenter j)).trans_lt hlt
      exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    · intro N x hx
      obtain ⟨m,V,hV,hxV,hpre⟩ := E.commonPoint_prefix_avoidance hx.1 hx.2 N
      refine ⟨m,(complexCoordinateLine i y) ⁻¹' V,?_,hxV,?_⟩
      · exact hV.preimage (Complex.equivRealProdCLM.symm.continuous.comp
          (realCoordinateLine_contDiff i y).continuous)
      · intro z hz j hj
        exact (M m).outer j _ (hpre _ hz j hj)
  have hextra : volume ((fun x => D.realSelectedScalar hG.1 hf φ (realCoordinateLine i y x)) ''
      {x | complexCoordinateLine i y x = 0}) = 0 := by
    apply measure_mono_null _ (measure_singleton (D.realSelectedScalar hG.1 hf φ (0,0)))
    rintro _ ⟨x,hx,rfl⟩
    apply mem_singleton_iff.mpr
    have he : realCoordinateLine i y x = (0,0) := by
      apply Complex.equivRealProdCLM.symm.injective
      exact hx
    exact congrArg (D.realSelectedScalar hG.1 hf φ) he
  apply measure_mono_null _ (measure_union_null htrace hextra)
  rintro _ ⟨x,hx,rfl⟩
  by_cases hz : complexCoordinateLine i y x = 0
  · exact Or.inr ⟨x,hz,rfl⟩
  · exact Or.inl ⟨x,⟨hx,hz⟩,rfl⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SmoothCommonPointTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.smooth_commonPoint_trace_null_of_published_inputs (E : D.MatchedRoundDisks)
    (hmax : PlanarMaximalL2)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G))
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    ∀ i : Fin 2, ∀ᵐ y ∂volume,
      volume ((fun x => D.realSelectedScalar hG.1 hf (sphereFromPlaneFunction Φ)
        (realCoordinateLine i y x)) '' {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0 := by
  obtain ⟨L,hM⟩ := E.exists_global_smooth_masks hmax hsolver hprincipal hsob hcross hplane hcoarea hLusin
    hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero
    harcs hstandard hpath hdual hlift hG hinf hf hfix hH hinf' hrem hΦ hs
  choose M hW using hM
  let W := fun m => Classical.choice (hW m)
  exact fun i => E.commonPoint_trace_null_of_masks hprincipal hG hinf hf hH hinf' hrem
    (sphereFromPlaneFunction Φ) L M W i
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactCoordinateTest ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem exists_smooth_compact_coordinate_test {H : Set Sphere}
    (hH : IsOpen H) (hinf : OnePoint.infty ∈ H) (i : Fin 2) :
    ∃ Φ : EuclideanPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧
      ∀ z : ℂ, (z : Sphere) ∈ Hᶜ →
        sphereFromPlaneFunction Φ (z : Sphere) = (complexPlaneCoordinates.symm z) i := by
  have hK : IsCompact (physicalPlaneDomain H)ᶜ := by
    have hh := (isCompact_finite_preimage hH.isClosed_compl (not_not.mpr hinf)).image
      complexPlaneCoordinates.symm.continuous
    convert hh using 1
    ext x
    simp only [mem_compl_iff,physicalPlaneDomain,mem_preimage,mem_image]
    constructor
    · intro hx
      exact ⟨complexPlaneCoordinates x,hx,complexPlaneCoordinates.symm_apply_apply x⟩
    · rintro ⟨z,hz,rfl⟩
      simpa only [planeSphere,ContinuousLinearEquiv.apply_symm_apply] using hz
  obtain ⟨η,V,hη,hsη,_,_,_,hKV,hηV⟩ :=
    exists_smooth_compact_cutoff_one_near hK isOpen_univ (subset_univ _)
  refine ⟨(fun x => η x*x i),hη.mul (by fun_prop),hsη.mul_right,?_⟩
  intro z hz
  rw [sphereFromPlaneFunction_coe]
  have hx : complexPlaneCoordinates.symm z ∈ (physicalPlaneDomain H)ᶜ := by
    simpa only [mem_compl_iff,physicalPlaneDomain,mem_preimage,planeSphere,
      ContinuousLinearEquiv.apply_symm_apply] using hz
  rw [hηV _ (hKV hx),one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedCoordinateTest ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem selectedTarget_outside (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {q : Sphere} (hq : q ∈ Gᶜ) :
    D.selectedTarget hG hf q ∈ (f '' G)ᶜ := by
  obtain ⟨p,_,he⟩ := D.componentRelation_source_fiber hG hf hq
  have hm : D.selectedTarget hG hf q ∈ {p' | D.componentRelation q p'} :=
    D.selectedTarget_mem hG hf q
  rw [he] at hm
  exact connectedComponentIn_subset _ _ hm
 theorem exists_smooth_selected_coordinate_test
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsOpen (f '' G)) (hinf' : OnePoint.infty ∈ f '' G) (k : Fin 2) :
    ∃ Φ : EuclideanPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧
      ∀ z : ℂ, (z : Sphere) ∈ Gᶜ →
        D.realSelectedScalar hG hf (sphereFromPlaneFunction Φ) (Complex.equivRealProdCLM z) =
          (complexPlaneCoordinates.symm (finiteCoord (D.selectedTarget hG hf (z : Sphere)))) k := by
  obtain ⟨Φ,hΦ,hs,hcoord⟩ := exists_smooth_compact_coordinate_test hH hinf' k
  refine ⟨Φ,hΦ,hs,?_⟩
  intro z hz
  have hp := D.selectedTarget_outside hG hf hz
  unfold realSelectedScalar
  rw [ContinuousLinearEquiv.symm_apply_apply]
  generalize hq : D.selectedTarget hG hf (z : Sphere) = q at hp ⊢
  cases q using OnePoint.rec with
  | infty => exact (hp hinf').elim
  | coe w => simpa only [finiteCoord_coe] using hcoord w hp
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialCommonPointTrace ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 theorem MatchedRoundDisks.axial_commonPoint_trace_null_of_published_inputs (E : D.MatchedRoundDisks)
    (hmax : PlanarMaximalL2)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (hrem : IsConformallyRemovable (frontier G)) :
    ∀ i k : Fin 2, ∀ᵐ y ∂volume,
      volume ((fun x => (complexPlaneCoordinates.symm (finiteCoord
        (D.selectedTarget hG.1 hf (complexCoordinateLine i y x : Sphere)))) k) ''
        {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0 := by
  intro i k
  obtain ⟨Φ,hΦ,hs,hcoord⟩ := D.exists_smooth_selected_coordinate_test hG.1 hf hH.1 hinf' k
  have ht := E.smooth_commonPoint_trace_null_of_published_inputs hmax hsolver hprincipal hsob hcross
    hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite
    hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hG hinf hf hfix hH hinf' hrem hΦ hs i
  filter_upwards [ht] with y hy
  have he : ((fun x => (complexPlaneCoordinates.symm (finiteCoord
        (D.selectedTarget hG.1 hf (complexCoordinateLine i y x : Sphere)))) k) ''
        {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) =
      ((fun x => D.realSelectedScalar hG.1 hf (sphereFromPlaneFunction Φ)
        (realCoordinateLine i y x)) '' {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) := by
    apply image_congr
    intro x hx
    have hh := hcoord (complexCoordinateLine i y x) hx.1
    simpa only [complexCoordinateLine,ContinuousLinearEquiv.apply_symm_apply] using hh.symm
  rw [he]
  exact hy
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialTargetDiskMeasure ===
section
open Set Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem physical_coordinate_difference_le (k : Fin 2) (z c : ℂ) :
    |(complexPlaneCoordinates.symm z) k-(complexPlaneCoordinates.symm c) k| ≤ ‖z-c‖ := by
  fin_cases k
  · change |z.re-c.re| ≤ ‖z-c‖
    exact Complex.abs_re_le_norm (z-c)
  · change |z.im-c.im| ≤ ‖z-c‖
    exact Complex.abs_im_le_norm (z-c)
 theorem axial_closedBall_image_measure_le (k : Fin 2) (c : ℂ) {r : ℝ} (_hr : 0 ≤ r) :
    volume ((fun z => (complexPlaneCoordinates.symm z) k) '' closedBall c r) ≤
      ENNReal.ofReal (2*r) := by
  have hsub : ((fun z => (complexPlaneCoordinates.symm z) k) '' closedBall c r) ⊆
      Icc ((complexPlaneCoordinates.symm c) k-r) ((complexPlaneCoordinates.symm c) k+r) := by
    rintro _ ⟨z,hz,rfl⟩
    have hh := (physical_coordinate_difference_le k z c).trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  apply (measure_mono hsub).trans_eq
  rw [Real.volume_Icc]
  congr 1
  ring
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
 theorem MatchedRoundDisks.target_axial_image_measure_le (E : D.MatchedRoundDisks)
    (k : Fin 2) (j : D.IndexedMatchedPair) :
    volume ((fun p => (complexPlaneCoordinates.symm (finiteCoord p)) k) '' j.val.2) ≤
      ENNReal.ofReal (2*E.targetRadius j) := by
  rw [E.target_eq,image_image]
  simpa only [finiteCoord_coe,Function.comp_def] using
    axial_closedBall_image_measure_le k (E.targetCenter j) (E.target_nonneg j)
 theorem MatchedRoundDisks.target_scalar_image_measure_le (E : D.MatchedRoundDisks)
    (k : Fin 2) (j : D.IndexedMatchedPair) {φ : Sphere → ℝ}
    (hφ : ∀ p ∈ (f '' G)ᶜ, φ p = (complexPlaneCoordinates.symm (finiteCoord p)) k) :
    volume (φ '' j.val.2) ≤ ENNReal.ofReal (2*E.targetRadius j) := by
  have he : φ '' j.val.2 = (fun p => (complexPlaneCoordinates.symm (finiteCoord p)) k) '' j.val.2 := by
    apply image_congr
    intro p hp
    obtain ⟨q,_,hK⟩ := j.property.1.2.1
    exact hφ p (connectedComponentIn_subset _ _ (hK ▸ hp))
  rw [he]
  exact E.target_axial_image_measure_le k j
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialLineDifferentiation ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem complexCoordinateLine_contDiff (i : Fin 2) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (complexCoordinateLine i y) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (realCoordinateLine_contDiff i y)
 theorem complexCoordinateLine_hasDerivAt (i : Fin 2) (y x : ℝ) :
    HasDerivAt (complexCoordinateLine i y) (if i = 0 then 1 else Complex.I) x := by
  fin_cases i
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x y).prodMk (hasDerivAt_id x))
 theorem axial_complex_deriv (i : Fin 2) (y x : ℝ) {F : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F (complexCoordinateLine i y x)) :
    HasDerivAt (fun t => F (complexCoordinateLine i y t))
      (deriv F (complexCoordinateLine i y x)*(if i = 0 then 1 else Complex.I)) x := by
  have h := (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
    (complexCoordinateLine_hasDerivAt i y x)
  change HasDerivAt (F ∘ complexCoordinateLine i y)
    ((if i = 0 then 1 else Complex.I)*deriv F (complexCoordinateLine i y x)) x at h
  simpa only [Function.comp_def,mul_comm] using h
 theorem axial_coordinate_deriv_le (i k : Fin 2) (y x : ℝ) {F : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F (complexCoordinateLine i y x)) :
    |deriv (fun t => (complexPlaneCoordinates.symm (F (complexCoordinateLine i y t))) k) x| ≤
      ‖deriv F (complexCoordinateLine i y x)‖ := by
  have hd := axial_complex_deriv i y x hF
  have hn : ‖deriv F (complexCoordinateLine i y x)*(if i = 0 then 1 else Complex.I)‖ =
      ‖deriv F (complexCoordinateLine i y x)‖ := by
    split <;> simp
  fin_cases k
  · change |deriv (fun t => (F (complexCoordinateLine i y t)).re) x| ≤ _
    have he := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
    change deriv (fun t => (F (complexCoordinateLine i y t)).re) x = _ at he
    rw [he]
    exact (Complex.abs_re_le_norm _).trans_eq hn
  · change |deriv (fun t => (F (complexCoordinateLine i y t)).im) x| ≤ _
    have he := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
    change deriv (fun t => (F (complexCoordinateLine i y t)).im) x = _ at he
    rw [he]
    exact (Complex.abs_im_le_norm _).trans_eq hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CountableAxialDiskTolls ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complexCoordinateLine_meets_closedBall (i : Fin 2) (y : ℝ) (c : ℂ) (r : ℝ) :
    (∃ x, complexCoordinateLine i y x ∈ closedBall c r) ↔
      y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r) := by
  constructor
  · rintro ⟨x,hx⟩
    have h := (complexCoordinateLine_transverse_le i y x c).trans (by simpa only [mem_closedBall,dist_eq_norm] using hx)
    exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  · intro hy
    fin_cases i
    · simpa [complexCoordinateLine,realCoordinateLine,transverseCoordinate,Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I] using
        (horizontal_line_meets_closedBall c).mpr hy
    · refine ⟨c.im,?_⟩
      have he : dist (complexCoordinateLine 1 y c.im) c = |y-c.re| := by
        rw [dist_eq_norm,← Complex.abs_re_eq_norm.mpr (by simp [complexCoordinateLine,realCoordinateLine])]
        simp [complexCoordinateLine,realCoordinateLine]
      change dist (complexCoordinateLine 1 y c.im) c ≤ r
      rw [he]
      have hyl : c.re-r ≤ y := hy.1
      have hyu : y ≤ c.re+r := hy.2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
 public def axialDiskToll {ι : Type*} (i : Fin 2) (c : ι → ℂ) (r s : ι → ℝ) (y : ℝ) : ℝ :=
  ∑' j, (Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j)).indicator
    (fun _ => 2*s j) y
 theorem axialDiskToll_integrable {ι : Type*} [Countable ι]
    (i : Fin 2) (c : ι → ℂ) (r s : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hr2 : Summable (fun j => r j^2)) (hs2 : Summable (fun j => s j^2)) :
    Integrable (axialDiskToll i c r s) volume ∧
      (∫ y, axialDiskToll i c r s y) ≤ 4*∑' j, r j*s j := by
  have hb (j : ι) : volume (Icc (transverseCoordinate i (c j)-r j)
      (transverseCoordinate i (c j)+r j)) ≤ ENNReal.ofReal (2*r j) := by
    rw [Real.volume_Icc]
    apply le_of_eq
    congr 1
    ring
  have hr' : Summable (fun j => (2*r j)^2) := by simpa only [mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using hr2.mul_left 4
  have hs' : Summable (fun j => (2*s j)^2) := by simpa only [mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using hs2.mul_left 4
  have h := integral_weighted_band_series_le volume
    (fun j => Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j))
    (fun j => 2*s j) (fun j => 2*r j) (fun _ => measurableSet_Icc)
    (fun j => mul_nonneg (by norm_num) (hs j)) (fun j => mul_nonneg (by norm_num) (hr j)) hb hs' hr'
  refine ⟨h.1,?_⟩
  apply h.2.trans_eq
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  ring
 theorem axial_point_disk_lines_null {ι : Type*} [Countable ι]
    (i : Fin 2) (c : ι → ℂ) (r : ι → ℝ) :
    volume {y | ∃ j, r j = 0 ∧ ∃ x, complexCoordinateLine i y x ∈ closedBall (c j) (r j)} = 0 := by
  apply measure_mono_null (t := ⋃ j, {transverseCoordinate i (c j)})
  · rintro y ⟨j,hj,hx⟩
    rw [complexCoordinateLine_meets_closedBall,hj,sub_zero,add_zero,Icc_self] at hx
    exact mem_iUnion.mpr ⟨j,hx⟩
  · exact measure_iUnion_null (fun _ => measure_singleton _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TypicalAxialDiskTolls ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem axial_disk_tolls_summable_ae {ι : Type*} [Countable ι]
    (i : Fin 2) (c : ι → ℂ) (r s : ι → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hr2 : Summable (fun j => r j^2)) (hs2 : Summable (fun j => s j^2)) :
    ∀ᵐ y ∂volume, Summable (fun j =>
      (Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j)).indicator
        (fun _ => 2*s j) y) := by
  apply ae_summable_weighted_band_series volume _ (fun j => 2*s j) (fun j => 2*r j)
    (fun _ => measurableSet_Icc) (fun j => mul_nonneg (by norm_num) (hs j))
    (fun j => mul_nonneg (by norm_num) (hr j))
  · intro j
    rw [Real.volume_Icc]
    apply le_of_eq
    congr 1
    ring
  · simpa only [mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using hs2.mul_left 4
  · simpa only [mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using hr2.mul_left 4
 theorem segment_disk_tolls_summable {ι : Type*} [Countable ι]
    (i : Fin 2) (c : ι → ℂ) (r s : ι → ℝ) (hs : ∀ j, 0 ≤ s j)
    {y : ℝ} (hy : Summable (fun j =>
      (Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j)).indicator
        (fun _ => 2*s j) y)) (a b : ℝ) :
    Summable (fun j => if ∃ x ∈ Icc a b, complexCoordinateLine i y x ∈ closedBall (c j) (r j)
      then 2*s j else 0) := by
  classical
  apply hy.of_nonneg_of_le
  · intro j
    split_ifs
    · exact mul_nonneg (by norm_num) (hs j)
    · exact le_rfl
  · intro j
    split_ifs with hj
    · have hband := (complexCoordinateLine_meets_closedBall i y (c j) (r j)).mp
        ⟨hj.choose,hj.choose_spec.2⟩
      rw [indicator_of_mem hband]
    · exact indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (hs j)) _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialChordGeometry ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def axialSwap (i : Fin 2) (z : ℂ) : ℂ := if i = 0 then z else Complex.I*star z
 theorem axialSwap_dist (i : Fin 2) (z w : ℂ) : dist (axialSwap i z) (axialSwap i w) = dist z w := by
  unfold axialSwap
  split
  · rfl
  · simp only [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_I,one_mul]
    rw [← star_sub,norm_star]
 theorem axialSwap_line (i : Fin 2) (y x : ℝ) :
    axialSwap i (complexCoordinateLine i y x) = (⟨x,y⟩ : ℂ) := by
  fin_cases i <;> apply Complex.ext <;>
    simp [axialSwap,complexCoordinateLine,realCoordinateLine]
 theorem axialSwap_im (i : Fin 2) (c : ℂ) : (axialSwap i c).im = transverseCoordinate i c := by
  fin_cases i <;> simp [axialSwap,transverseCoordinate]
 public def axialChord (i : Fin 2) (c : ℂ) (r y : ℝ) : ℝ × ℝ := horizontalChord (axialSwap i c) r y
 theorem mem_closedBall_iff_mem_axialChord (i : Fin 2) (c : ℂ) {r y x : ℝ}
    (hr : 0 ≤ r) (hy : y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)) :
    complexCoordinateLine i y x ∈ closedBall c r ↔
      x ∈ Icc (axialChord i c r y).1 (axialChord i c r y).2 := by
  have hd := axialSwap_dist i (complexCoordinateLine i y x) c
  rw [axialSwap_line] at hd
  change dist (complexCoordinateLine i y x) c ≤ r ↔ _
  rw [← hd]
  exact mem_closedBall_iff_mem_horizontalChord _ hr (by simpa only [axialSwap_im] using hy)
 theorem axial_ball_preimage_ordConnected (i : Fin 2) (y : ℝ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    OrdConnected {x | complexCoordinateLine i y x ∈ closedBall c r} := by
  by_cases he : ∃ x, complexCoordinateLine i y x ∈ closedBall c r
  · have hy := (complexCoordinateLine_meets_closedBall i y c r).mp he
    have hset : {x | complexCoordinateLine i y x ∈ closedBall c r} =
        Icc (axialChord i c r y).1 (axialChord i c r y).2 := by
      ext x
      exact mem_closedBall_iff_mem_axialChord i c hr hy
    rw [hset]
    exact ordConnected_Icc
  · have hset : {x | complexCoordinateLine i y x ∈ closedBall c r} = ∅ := by
      ext x
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun hx => he ⟨x,hx⟩
    rw [hset]
    exact ordConnected_empty
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialSwapDisks ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 theorem axialSwap_involutive (i : Fin 2) : Involutive (axialSwap i) := by
  intro z
  fin_cases i <;> apply Complex.ext <;> simp [axialSwap]
 theorem axialSwap_mem_closedBall_iff (i : Fin 2) (z c : ℂ) (r : ℝ) :
    axialSwap i z ∈ closedBall (axialSwap i c) r ↔ z ∈ closedBall c r := by
  simp only [mem_closedBall,axialSwap_dist]
 theorem axialSwap_pairwise_disjoint {κ : Type*} (i : Fin 2) (c : κ → ℂ) (r : κ → ℝ)
    (hd : Pairwise (Disjoint on fun j => closedBall (c j) (r j))) :
    Pairwise (Disjoint on fun j => closedBall (axialSwap i (c j)) (r j)) := by
  intro j k hjk
  apply disjoint_left.mpr
  intro z hz hz'
  have hj : axialSwap i z ∈ closedBall (c j) (r j) := by
    simpa only [axialSwap_involutive i (c j)] using
      (axialSwap_mem_closedBall_iff i z (axialSwap i (c j)) (r j)).mpr hz
  have hk : axialSwap i z ∈ closedBall (c k) (r k) := by
    simpa only [axialSwap_involutive i (c k)] using
      (axialSwap_mem_closedBall_iff i z (axialSwap i (c k)) (r k)).mpr hz'
  exact disjoint_left.mp (hd hjk) hj hk
 theorem horizontal_mem_swapped_disk (i : Fin 2) (x y : ℝ) (c : ℂ) (r : ℝ) :
    (⟨x,y⟩ : ℂ) ∈ closedBall (axialSwap i c) r ↔
      complexCoordinateLine i y x ∈ closedBall c r := by
  rw [← axialSwap_line i y x]
  exact axialSwap_mem_closedBall_iff i _ _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.EnclosedCircleChords ===
section
open Set Function Metric
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem horizontalChord_strict (c : ℂ) {r y : ℝ}
    (hy : y ∈ Ioo (c.im-r) (c.im+r)) :
    (horizontalChord c r y).1 < (horizontalChord c r y).2 := by
  have hp : 0 < r^2-(y-c.im)^2 := by
    nlinarith [mul_pos (show 0 < r-(y-c.im) by linarith [hy.2])
      (show 0 < r+(y-c.im) by linarith [hy.1])]
  have hs := Real.sqrt_pos.mpr hp
  dsimp only [horizontalChord]
  linarith
 theorem horizontalChord_endpoint_dist (c : ℂ) {r y : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ Icc (c.im-r) (c.im+r)) (right : Bool) :
    dist (⟨if right then (horizontalChord c r y).2 else (horizontalChord c r y).1,y⟩ : ℂ) c = r := by
  have hs := Real.sq_sqrt (horizontalChord_nonneg c hr hy)
  rw [dist_eq_norm]
  have hn := Complex.sq_norm ((⟨if right then (horizontalChord c r y).2 else (horizontalChord c r y).1,y⟩ : ℂ)-c)
  cases right <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,horizontalChord,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im] at hn ⊢ <;>
    nlinarith [norm_nonneg ((⟨c.re-Real.sqrt (r^2-(y-c.im)^2),y⟩ : ℂ)-c),
      norm_nonneg ((⟨c.re+Real.sqrt (r^2-(y-c.im)^2),y⟩ : ℂ)-c)]
 theorem axialChord_endpoint_dist (i : Fin 2) (c : ℂ) {r y : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)) (right : Bool) :
    dist (complexCoordinateLine i y
      (if right then (axialChord i c r y).2 else (axialChord i c r y).1)) c = r := by
  rw [← axialSwap_dist i,axialSwap_line]
  exact horizontalChord_endpoint_dist _ hr (by simpa only [axialSwap_im] using hy) right
 theorem enclosed_crossing_iff {κ : Type*} [Fintype κ]
    (i : Fin 2) (c : κ → ℂ) (r : κ → ℝ) {R y : ℝ} (hR : 0 ≤ R)
    (hy : y ∈ Icc (-R) R)
    (hin : ∀ j, closedBall (c j) (r j) ⊆ closedBall 0 R) (j : κ) :
    j ∈ crossingDisks (fun j => axialSwap i (c j)) r y
      (axialChord i 0 R y).1 (axialChord i 0 R y).2 ↔
      y ∈ Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j) := by
  constructor
  · intro hj
    simpa only [axialSwap_im] using crossingDisk_line_hit hj
  · intro hj
    obtain ⟨x,hx⟩ := (complexCoordinateLine_meets_closedBall i y (c j) (r j)).mpr hj
    apply mem_crossingDisks.mpr
    refine ⟨x,?_,(horizontal_mem_swapped_disk i x y (c j) (r j)).mpr hx⟩
    exact (mem_closedBall_iff_mem_axialChord i 0 hR (by
      simpa [transverseCoordinate] using hy)).mp (hin j hx)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialClosedDiskIntegral ===
section
open Set Function Filter MeasureTheory Metric
noncomputable section
namespace CircleDomainRigidity
 theorem axial_closed_disk_integral (i : Fin 2) (y : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : y ∈ Icc (-R) R) {U : Set ℂ} (hU : MeasurableSet U) (q : ℂ → ℝ) :
    (∫ x in Icc (axialChord i 0 R y).1 (axialChord i 0 R y).2 ∩
        {x | complexCoordinateLine i y x ∈ U}, q (complexCoordinateLine i y x)) =
      ∫ x, (U ∩ closedBall 0 R).indicator q (complexCoordinateLine i y x) := by
  classical
  have hmem (x : ℝ) : complexCoordinateLine i y x ∈ closedBall 0 R ↔
      x ∈ Icc (axialChord i 0 R y).1 (axialChord i 0 R y).2 :=
    mem_closedBall_iff_mem_axialChord i 0 hR (by simpa [transverseCoordinate] using hy)
  have hset : MeasurableSet (Icc (axialChord i 0 R y).1 (axialChord i 0 R y).2 ∩
      {x | complexCoordinateLine i y x ∈ U}) :=
    measurableSet_Icc.inter (hU.preimage (complexCoordinateLine_contDiff i y).continuous.measurable)
  rw [← integral_indicator hset]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hu : complexCoordinateLine i y x ∈ U <;>
    by_cases hx : x ∈ Icc (axialChord i 0 R y).1 (axialChord i 0 R y).2 <;>
    simp [hu,hx,hmem]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableConstantPieces ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem measurable_of_countable_constant_pieces
    {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [Countable ι]
    (K : ι → Set X) (hK : ∀ j, IsClosed (K j)) (b : X → Y)
    (v : ι → Y) (hv : ∀ j x, x ∈ K j → b x = v j)
    (hc : ContinuousOn b (⋃ j, K j)ᶜ) : Measurable b := by
  classical
  let S := ⋃ j, K j
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun j => (hK j).measurableSet)
  have hbc : Measurable (Sᶜ.domRestrict b) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  intro U hU
  have hleft : MeasurableSet (b ⁻¹' U ∩ Sᶜ) := by
    convert hS.compl.subtype_image (hbc hU) using 1
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_image,domRestrict_apply]
    exact ⟨fun h => ⟨⟨x,h.2⟩,h.1,rfl⟩,fun ⟨p,hp,hpx⟩ => hpx ▸ ⟨hp,p.property⟩⟩
  have he : b ⁻¹' U = (b ⁻¹' U ∩ Sᶜ) ∪ ⋃ j, if v j ∈ U then K j else ∅ := by
    ext x
    constructor
    · intro hx
      by_cases hs : x ∈ S
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
        have hu : v j ∈ U := by rw [← hv j x hj]; exact hx
        exact Or.inr (mem_iUnion.mpr ⟨j,by rw [if_pos hu]; exact hj⟩)
      · exact Or.inl ⟨hx,hs⟩
    · rintro (hx | hx)
      · exact hx.1
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        split_ifs at hj with hu
        · change b x ∈ U
          rwa [hv j x hj]
        · exact hj.elim
  rw [he]
  apply hleft.union
  apply MeasurableSet.iUnion
  intro j
  split_ifs
  · exact (hK j).measurableSet
  · exact MeasurableSet.empty
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.FiniteMatchedField ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem planeRelation_ne_infty (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {z : ℂ} {p : Sphere} (hp : D.planeRelation z p) : p ≠ OnePoint.infty := by
  by_cases hz : (z : Sphere) ∈ G
  · intro he
    have hze : f (z : Sphere) = f OnePoint.infty :=
      (D.componentRelation_on_domain hz hp).symm.trans (he.trans hfix.symm)
    exact OnePoint.coe_ne_infty z (hf.bijOn.injOn hz hinf hze)
  · obtain ⟨q,_,hqe⟩ := D.componentRelation_source_fiber hG hf hz
    have hq : p ∈ connectedComponentIn (f '' G)ᶜ q := hqe ▸ hp
    intro he
    exact (connectedComponentIn_subset _ _ hq) (he.symm ▸ (hfix ▸ mem_image_of_mem f hinf))
 theorem selectedTarget_finite (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (z : ℂ) : D.selectedTarget hG hf (z : Sphere) ≠ OnePoint.infty :=
  D.planeRelation_ne_infty hG hinf hf hfix (D.selectedTarget_mem hG hf _)
 public def selectedPlane (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G)) (z : ℂ) : ℂ :=
    finiteCoord (D.selectedTarget hG hf (z : Sphere))
 theorem selectedPlane_measurable [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G) :
    Measurable (D.selectedPlane hG.1 hf) := by
  apply measurable_of_countable_constant_pieces
    (fun j => closedBall (E.sourceCenter j) (E.sourceRadius j))
    (fun _ => isClosed_closedBall) (D.selectedPlane hG.1 hf)
    (fun j => D.selectedPlane hG.1 hf (E.sourceCenter j))
  · intro j z hz
    have hc : (E.sourceCenter j : Sphere) ∈ j.val.1 := by
      rw [E.source_eq]
      exact mem_image_of_mem _ (mem_closedBall_self (E.source_nonneg j))
    have hz' : (z : Sphere) ∈ j.val.1 := by rw [E.source_eq]; exact mem_image_of_mem _ hz
    have hcg : (E.sourceCenter j : Sphere) ∈ Gᶜ := by
      rw [j.property.1.1.eq_component_of_mem hc] at hc
      exact connectedComponentIn_subset _ _ hc
    have he := D.selectedTarget_eq_on_component hG.1 hf hcg
      (show (z : Sphere) ∈ connectedComponentIn Gᶜ (E.sourceCenter j : Sphere) by
        rw [← j.property.1.1.eq_component_of_mem hc]; exact hz')
    exact congrArg finiteCoord he.symm
  · intro z hz
    have hsingle := (D.plane_fiber_singleton_or_indexed hG hinf hf hH hinf' z).resolve_right (by
      rintro ⟨j,hj⟩
      rw [E.source_eq] at hj
      obtain ⟨w,hw,hew⟩ := hj
      have hwz : w = z := OnePoint.coe_injective hew
      subst w
      exact hz (mem_iUnion.mpr ⟨j,hw⟩))
    have hs : ContinuousAt (fun z : ℂ => D.selectedTarget hG.1 hf (z : Sphere)) z :=
      (closed_relation_selection_continuousAt (D.planeRelation_closed hf)
        _ (fun z => D.selectedTarget_mem hG.1 hf (z : Sphere)) hsingle)
    have hc : ContinuousAt finiteCoord (D.selectedTarget hG.1 hf (z : Sphere)) :=
      (continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ)
      (by simp)).continuousAt (isOpen_compl_singleton.mem_nhds
        (D.selectedTarget_finite hG.1 hinf hf hfix z))
    exact (hc.comp_of_eq hs rfl).continuousWithinAt
 theorem compact_relation_finite_image (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {w : ℂ | ∃ z ∈ K, ∃ p, D.planeRelation z p ∧ finiteCoord p = w} := by
  let S := (K ×ˢ (univ : Set Sphere)) ∩ {p : ℂ × Sphere | D.planeRelation p.1 p.2}
  have hS : IsCompact S := (hK.prod isCompact_univ).inter_right (D.planeRelation_closed hf)
  have hT := hS.image continuous_snd
  have havoid : OnePoint.infty ∉ Prod.snd '' S := by
    rintro ⟨⟨z,p⟩,hp,he⟩
    exact D.planeRelation_ne_infty hG hinf hf hfix hp.2 he
  have hcont := continuousOn_finiteCoord_of_avoids_infty havoid
  convert hT.image_of_continuousOn hcont using 1
  ext w
  simp only [S,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,Prod.exists]
  constructor
  · rintro ⟨z,hz,p,hr,rfl⟩
    exact ⟨p,⟨z,p,⟨hz,hr⟩,rfl⟩,rfl⟩
  · rintro ⟨p,⟨z,q,⟨hz,hr⟩,rfl⟩,rfl⟩
    exact ⟨z,hz,q,hr,rfl⟩
 theorem selectedPlane_bounded_on_compact (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ‖D.selectedPlane hG hf z‖ < B := by
  obtain ⟨B,hB,hbound⟩ := (D.compact_relation_finite_image hG hinf hf hfix hK).isBounded.exists_pos_norm_lt
  exact ⟨B,hB,fun z hz => hbound _ ⟨z,hz,_,D.selectedTarget_mem hG hf _,rfl⟩⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedDiskNeighborhood ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem selectedPlane_near_indexed_disk
    (E : D.MatchedRoundDisks) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G))
    (j : D.IndexedMatchedPair) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ closedBall (E.sourceCenter j) (E.sourceRadius j+δ),
      ‖D.selectedPlane hG hf z-E.targetCenter j‖ < E.targetRadius j+ε := by
  let U : Set Sphere := ((↑) : ℂ → Sphere) '' ball (E.targetCenter j) (E.targetRadius j+ε)
  have hU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨V,hV,hKV,hrel⟩ := closed_relation_neighborhood (D.componentRelation_closed hf)
    (K := j.val.1) hU (by
      intro q hq p hp
      have hpt : p ∈ j.val.2 := by
        rw [← j.property.1.2.2 q hq]
        exact hp
      rw [E.target_eq] at hpt
      obtain ⟨w,hw,rfl⟩ := hpt
      exact mem_image_of_mem _ (show w ∈ ball (E.targetCenter j) (E.targetRadius j+ε) from
        lt_of_le_of_lt hw (lt_add_of_pos_right _ hε)))
  have hVp : IsOpen (((↑) : ℂ → Sphere) ⁻¹' V) := hV.preimage OnePoint.continuous_coe
  have hsub : closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ ((↑) : ℂ → Sphere) ⁻¹' V := by
    intro z hz
    apply hKV
    rw [E.source_eq]
    exact mem_image_of_mem _ hz
  obtain ⟨δ,hδ,hd⟩ := (isCompact_closedBall (E.sourceCenter j) (E.sourceRadius j)).exists_cthickening_subset_open
    hVp hsub
  have hδsub : closedBall (E.sourceCenter j) (E.sourceRadius j+δ) ⊆
      ((↑) : ℂ → Sphere) ⁻¹' V := by
    simpa only [cthickening_closedBall hδ.le (E.source_nonneg j),add_comm δ] using hd
  refine ⟨δ,hδ,?_⟩
  intro z hz
  have hp := hrel (z : Sphere) (hδsub hz) _ (D.selectedTarget_mem hG hf _)
  obtain ⟨w,hw,he⟩ := hp
  unfold selectedPlane
  rw [← he,finiteCoord_coe]
  simpa only [mem_ball,dist_eq_norm] using hw
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.QuadrantFlux ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def quadrantSign (s : Bool) : ℝ := if s then 1 else -1
 public def quadrantNormal (s t : Bool) (θ : ℝ) : ℂ :=
    ⟨quadrantSign s*Real.cos θ,quadrantSign t*Real.sin θ⟩
 public def quadrantPoint (c : ℂ) (r : ℝ) (s t : Bool) (θ : ℝ) : ℂ := c+r*quadrantNormal s t θ
 public def quadrantFlux (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
    ∫ θ in (0 : ℝ)..(Real.pi/2),
      r*∑ s : Bool, ∑ t : Bool, (F (quadrantPoint c r s t θ)*star (quadrantNormal s t θ)).re
 theorem quadrantNormal_norm (s t : Bool) (θ : ℝ) : ‖quadrantNormal s t θ‖ = 1 := by
  have hn : ‖quadrantNormal s t θ‖^2 = 1 := by
    rw [Complex.sq_norm]
    have hc := Real.cos_sq_add_sin_sq θ
    cases s <;> cases t <;>
      norm_num [quadrantNormal,quadrantSign,Complex.normSq_apply] <;> nlinarith
  nlinarith [norm_nonneg (quadrantNormal s t θ)]
 theorem quadrantFlux_sub_const (F : ℂ → ℂ) (b c : ℂ) (r : ℝ) :
    quadrantFlux (fun z => F z-b) c r = quadrantFlux F c r := by
  unfold quadrantFlux
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [sub_mul,Complex.sub_re,Finset.sum_sub_distrib]
  have hz : (∑ s : Bool, ∑ t : Bool, (b*star (quadrantNormal s t θ)).re) = 0 := by
    simp [quadrantNormal,quadrantSign,Complex.mul_re]
    ring
  rw [hz,sub_zero]
 theorem quadrantFlux_abs_le {F : ℂ → ℂ} {c : ℂ} {r ε : ℝ}
    (hr : 0 ≤ r) (_hε : 0 ≤ ε)
    (hb : ∀ s t θ, θ ∈ Icc (0 : ℝ) (Real.pi/2) → ‖F (quadrantPoint c r s t θ)‖ ≤ ε) :
    |quadrantFlux F c r| ≤ 2*Real.pi*r*ε := by
  have hπ : 0 ≤ Real.pi/2 := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => r*∑ s : Bool, ∑ t : Bool, (F (quadrantPoint c r s t θ)*star (quadrantNormal s t θ)).re)
    (a := (0 : ℝ)) (b := Real.pi/2) (C := r*(4*ε)) (fun θ hθ => by
      rw [uIoc_of_le hπ] at hθ
      have hθ' : θ ∈ Icc (0 : ℝ) (Real.pi/2) := ⟨hθ.1.le,hθ.2⟩
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
      apply mul_le_mul_of_nonneg_left _ hr
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ s : Bool, ∑ t : Bool, ε := by
          apply Finset.sum_le_sum
          intro s _
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro t _
          exact (Complex.abs_re_le_norm _).trans ((by
            rw [norm_mul,norm_star,quadrantNormal_norm,mul_one]
            exact hb s t θ hθ') : ‖F (quadrantPoint c r s t θ)*star (quadrantNormal s t θ)‖ ≤ ε)
        _ = 4*ε := by simp; ring)
  change ‖quadrantFlux F c r‖ ≤ _ at h
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hπ] at h
  exact h.trans_eq (by ring)
 theorem quadrantFlux_near_const {F : ℂ → ℂ} {b c : ℂ} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hb : ∀ s t θ, θ ∈ Icc (0 : ℝ) (Real.pi/2) → ‖F (quadrantPoint c r s t θ)-b‖ ≤ ε) :
    |quadrantFlux F c r| ≤ 2*Real.pi*r*ε := by
  rw [← quadrantFlux_sub_const F b]
  exact quadrantFlux_abs_le hr hε hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedInnerCircleFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem quadrantPoint_dist (c : ℂ) (r : ℝ) (s t : Bool) (θ : ℝ) :
    dist (quadrantPoint c r s t θ) c = |r| := by
  simp only [quadrantPoint,dist_eq_norm,add_sub_cancel_left,norm_mul,
    quadrantNormal_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem indexed_quadrantFlux_bound (E : D.MatchedRoundDisks) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (j : D.IndexedMatchedPair)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioc (0 : ℝ) δ,
      |quadrantFlux (D.selectedPlane hG hf) (E.sourceCenter j) (E.sourceRadius j+ρ)| ≤
        2*Real.pi*(E.sourceRadius j+ρ)*(E.targetRadius j+ε) := by
  obtain ⟨δ,hδ,hnear⟩ := D.selectedPlane_near_indexed_disk E hG hf j hε
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ
  have hr : 0 ≤ E.sourceRadius j+ρ := add_nonneg (E.source_nonneg j) hρ.1.le
  apply quadrantFlux_near_const (b := E.targetCenter j) hr
    (add_nonneg (E.target_nonneg j) hε.le)
  intro s t θ _
  apply (hnear _ ?_).le
  rw [mem_closedBall,quadrantPoint_dist,abs_of_nonneg hr]
  exact add_le_add le_rfl hρ.2
 theorem indexed_quadrantFlux_limiting_bound (E : D.MatchedRoundDisks) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (j : D.IndexedMatchedPair)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioc (0 : ℝ) δ,
      quadrantFlux (D.selectedPlane hG hf) (E.sourceCenter j) (E.sourceRadius j+ρ) ≤
        2*Real.pi*E.sourceRadius j*E.targetRadius j+ε := by
  have hc : ContinuousAt (fun t : ℝ => 2*Real.pi*(E.sourceRadius j+t)*(E.targetRadius j+t)) 0 := by fun_prop
  obtain ⟨ζ,hζ,hζbound⟩ := Metric.continuousAt_iff.mp hc ε hε
  let η := min (ζ/2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hηζ : η < ζ := (min_le_left (ζ/2) 1).trans_lt (by linarith)
  have hlimit := hζbound (show dist η 0 < ζ by simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_pos hη] using hηζ)
  obtain ⟨δ,hδ,hbound⟩ := D.indexed_quadrantFlux_bound E hG hf j hη
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro ρ hρ
  have hb := hbound ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hρη : ρ ≤ η := hρ.2.trans (min_le_right _ _)
  have hm : 2*Real.pi*(E.sourceRadius j+ρ)*(E.targetRadius j+η) ≤
      2*Real.pi*(E.sourceRadius j+η)*(E.targetRadius j+η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρη)
      (mul_nonneg (by norm_num) Real.pi_pos.le)) (add_nonneg (E.target_nonneg j) hη.le)
  have hlim : 2*Real.pi*(E.sourceRadius j+η)*(E.targetRadius j+η) <
      2*Real.pi*E.sourceRadius j*E.targetRadius j+ε := by
    rw [dist_eq_norm,Real.norm_eq_abs] at hlimit
    simp only [add_zero] at hlimit
    linarith [(abs_lt.mp hlimit).2]
  exact (le_abs_self _).trans (hb.trans (hm.trans hlim.le))
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedIntervalIntegral ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem intervalIntegrable_of_measurable_bound {g : ℝ → ℝ}
    (hg : Measurable g) {a b C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ x ∈ uIcc a b, |g x| ≤ C) : IntervalIntegrable g volume a b := by
  apply (intervalIntegrable_iff' (by finiteness)).mpr
  have hi : IntegrableOn (fun _ : ℝ => C) (uIcc a b) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  apply hi.mono' hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialChordInterior ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 theorem mem_ball_iff_mem_horizontalChord (c : ℂ) {r y x : ℝ}
    (hr : 0 ≤ r) (hy : y ∈ Icc (c.im-r) (c.im+r)) :
    (⟨x,y⟩ : ℂ) ∈ ball c r ↔
      x ∈ Ioo (horizontalChord c r y).1 (horizontalChord c r y).2 := by
  have hsq := Real.sq_sqrt (horizontalChord_nonneg c hr hy)
  have hsqrt := Real.sqrt_nonneg (r^2-(y-c.im)^2)
  have hn := Complex.sq_norm ((⟨x,y⟩ : ℂ)-c)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hn
  dsimp only [horizontalChord,Prod.fst,Prod.snd]
  rw [mem_ball,dist_eq_norm]
  constructor
  · intro h
    have hbound : (x-c.re)^2 < r^2-(y-c.im)^2 := by nlinarith [norm_nonneg ((⟨x,y⟩ : ℂ)-c)]
    constructor <;> nlinarith [sq_nonneg (x-c.re-Real.sqrt (r^2-(y-c.im)^2)),
      sq_nonneg (x-c.re+Real.sqrt (r^2-(y-c.im)^2))]
  · rintro ⟨hx,hx'⟩
    have hbound : (x-c.re)^2 < r^2-(y-c.im)^2 := by
      nlinarith [mul_pos (show 0 < x-c.re+Real.sqrt (r^2-(y-c.im)^2) by linarith)
        (show 0 < Real.sqrt (r^2-(y-c.im)^2)-(x-c.re) by linarith)]
    nlinarith [norm_nonneg ((⟨x,y⟩ : ℂ)-c)]
 theorem mem_ball_iff_mem_axialChord (i : Fin 2) (c : ℂ) {r y x : ℝ}
    (hr : 0 ≤ r) (hy : y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)) :
    complexCoordinateLine i y x ∈ ball c r ↔
      x ∈ Ioo (axialChord i c r y).1 (axialChord i c r y).2 := by
  have hd := axialSwap_dist i (complexCoordinateLine i y x) c
  rw [axialSwap_line] at hd
  change dist (complexCoordinateLine i y x) c < r ↔ _
  rw [← hd]
  exact mem_ball_iff_mem_horizontalChord _ hr (by simpa only [axialSwap_im] using hy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuarterCircleSubstitution ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_quarter_sin (g : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ θ in (0 : ℝ)..(Real.pi/2), g (c+r*Real.sin θ)*(r*Real.cos θ)) =
      ∫ y in c..(c+r), g y := by
  have hπ : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hd (θ : ℝ) : HasDerivAt (fun t => c+r*Real.sin t) (r*Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r |>.const_add c
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun θ => c+r*Real.sin θ) (f' := fun θ => r*Real.cos θ) (g := g)
    (by fun_prop) (fun θ _ => hd θ) (by
      intro θ hθ
      rw [min_eq_left hπ,max_eq_right hπ] at hθ
      exact mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hθ.2.le⟩))
  simpa only [Function.comp_def,Real.sin_zero,mul_zero,add_zero,Real.sin_pi_div_two,mul_one] using h
 theorem integral_quarter_cos (g : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ θ in (0 : ℝ)..(Real.pi/2), g (c+r*Real.cos θ)*(r*Real.sin θ)) =
      ∫ x in c..(c+r), g x := by
  have hπ : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hd (θ : ℝ) : HasDerivAt (fun t => c+r*Real.cos t) (-(r*Real.sin θ)) θ := by
    simpa only [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r |>.const_add c
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := fun θ => c+r*Real.cos θ) (f' := fun θ => -(r*Real.sin θ)) (g := g)
    (by fun_prop) (fun θ _ => hd θ) (by
      intro θ hθ
      rw [min_eq_left hπ,max_eq_right hπ] at hθ
      exact neg_nonpos.mpr (mul_nonneg hr (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le,by linarith [hθ.2,Real.pi_pos]⟩)))
  simp only [Function.comp_def,Real.cos_zero,mul_one,Real.cos_pi_div_two,mul_zero,add_zero,
    mul_neg,intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm c (c+r)] at h
  exact neg_injective h
 theorem quarter_sin_sqrt {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Real.sqrt (r^2-(r*Real.sin θ)^2) = r*Real.cos θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  have he : r^2-(r*Real.sin θ)^2 = (r*Real.cos θ)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he,Real.sqrt_sq (mul_nonneg hr hc)]
 theorem quarter_cos_sqrt {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Real.sqrt (r^2-(r*Real.cos θ)^2) = r*Real.sin θ := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
  have he : r^2-(r*Real.cos θ)^2 = (r*Real.sin θ)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he,Real.sqrt_sq (mul_nonneg hr hs)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuarterCircleSignedSubstitution ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_quarter_sin_sub (g : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ θ in (0 : ℝ)..(Real.pi/2), g (c-r*Real.sin θ)*(r*Real.cos θ)) =
      ∫ y in (c-r)..c, g y := by
  have hπ : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hd (θ : ℝ) : HasDerivAt (fun t => c-r*Real.sin t) (-(r*Real.cos θ)) θ := by
    simpa only [neg_mul] using ((Real.hasDerivAt_sin θ).const_mul r).const_sub c
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := fun θ => c-r*Real.sin θ) (f' := fun θ => -(r*Real.cos θ)) (g := g)
    (by fun_prop) (fun θ _ => hd θ) (by
      intro θ hθ
      rw [min_eq_left hπ,max_eq_right hπ] at hθ
      exact neg_nonpos.mpr (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hθ.1,Real.pi_pos],hθ.2.le⟩)))
  simp only [Function.comp_def,Real.sin_zero,mul_zero,sub_zero,Real.sin_pi_div_two,mul_one,
    mul_neg,intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (c-r) c] at h
  exact neg_injective h
 theorem integral_quarter_cos_sub (g : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ θ in (0 : ℝ)..(Real.pi/2), g (c-r*Real.cos θ)*(r*Real.sin θ)) =
      ∫ x in (c-r)..c, g x := by
  have hπ : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have hd (θ : ℝ) : HasDerivAt (fun t => c-r*Real.cos t) (r*Real.sin θ) θ := by
    simpa only [mul_neg,neg_neg] using ((Real.hasDerivAt_cos θ).const_mul r).const_sub c
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun θ => c-r*Real.cos θ) (f' := fun θ => r*Real.sin θ) (g := g)
    (by fun_prop) (fun θ _ => hd θ) (by
      intro θ hθ
      rw [min_eq_left hπ,max_eq_right hπ] at hθ
      exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le,by linarith [hθ.2,Real.pi_pos]⟩))
  simpa only [Function.comp_def,Real.cos_zero,mul_one,Real.cos_pi_div_two,mul_zero,sub_zero] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleProjectionEndpoints ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def horizontalCirclePoint (right : Bool) (c : ℂ) (r y : ℝ) : ℂ :=
    ⟨c.re+quadrantSign right*Real.sqrt (r^2-(y-c.im)^2),y⟩
 public def verticalCirclePoint (top : Bool) (c : ℂ) (r x : ℝ) : ℂ :=
    ⟨x,c.im+quadrantSign top*Real.sqrt (r^2-(x-c.re)^2)⟩
 theorem horizontalCirclePoint_quarter (c : ℂ) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2)) (s t : Bool) :
    horizontalCirclePoint s c r (c.im+quadrantSign t*r*Real.sin θ) = quadrantPoint c r s t θ := by
  have he : (c.im+quadrantSign t*r*Real.sin θ-c.im)^2 = (r*Real.sin θ)^2 := by
    cases t <;> simp [quadrantSign]
  apply Complex.ext
  · simp only [horizontalCirclePoint,he,quarter_sin_sqrt hr hθ,quadrantPoint,quadrantNormal,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  · simp only [horizontalCirclePoint,quadrantPoint,quadrantNormal,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
 theorem verticalCirclePoint_quarter (c : ℂ) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2)) (s t : Bool) :
    verticalCirclePoint t c r (c.re+quadrantSign s*r*Real.cos θ) = quadrantPoint c r s t θ := by
  have he : (c.re+quadrantSign s*r*Real.cos θ-c.re)^2 = (r*Real.cos θ)^2 := by
    cases s <;> simp [quadrantSign]
  apply Complex.ext
  · simp only [verticalCirclePoint,quadrantPoint,quadrantNormal,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  · simp only [verticalCirclePoint,he,quarter_cos_sqrt hr hθ,quadrantPoint,quadrantNormal,
      Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleProjectionIntegrable ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem horizontalCirclePoint_mem (c : ℂ) {r y : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ Icc (c.im-r) (c.im+r)) (s : Bool) : horizontalCirclePoint s c r y ∈ closedBall c r := by
  cases s
  · have h := (mem_closedBall_iff_mem_horizontalChord c hr hy).mpr
      (left_mem_Icc.mpr (horizontalChord_valid c r y))
    simpa [horizontalCirclePoint,horizontalChord,quadrantSign,sub_eq_add_neg] using h
  · have h := (mem_closedBall_iff_mem_horizontalChord c hr hy).mpr
      (right_mem_Icc.mpr (horizontalChord_valid c r y))
    simpa [horizontalCirclePoint,horizontalChord,quadrantSign,sub_eq_add_neg] using h
 theorem verticalCirclePoint_mem (c : ℂ) {r x : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ Icc (c.re-r) (c.re+r)) (t : Bool) : verticalCirclePoint t c r x ∈ closedBall c r := by
  have hhy : x ∈ Icc (transverseCoordinate 1 c-r) (transverseCoordinate 1 c+r) := hx
  have hvalid : (axialChord 1 c r x).1 ≤ (axialChord 1 c r x).2 := horizontalChord_valid _ _ _
  cases t
  · have h := (mem_closedBall_iff_mem_axialChord 1 c hr hhy).mpr (left_mem_Icc.mpr hvalid)
    simpa [verticalCirclePoint,axialChord,horizontalChord,axialSwap,quadrantSign,
      complexCoordinateLine,realCoordinateLine,Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I,sub_eq_add_neg] using h
  · have h := (mem_closedBall_iff_mem_axialChord 1 c hr hhy).mpr (right_mem_Icc.mpr hvalid)
    simpa [verticalCirclePoint,axialChord,horizontalChord,axialSwap,quadrantSign,
      complexCoordinateLine,realCoordinateLine,Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I,sub_eq_add_neg] using h
 theorem continuous_horizontalCirclePoint (s : Bool) (c : ℂ) (r : ℝ) :
    Continuous (horizontalCirclePoint s c r) := by
  change Continuous (fun y => Complex.equivRealProdCLM.symm
    (c.re+quadrantSign s*Real.sqrt (r^2-(y-c.im)^2),y))
  fun_prop
 theorem continuous_verticalCirclePoint (t : Bool) (c : ℂ) (r : ℝ) :
    Continuous (verticalCirclePoint t c r) := by
  change Continuous (fun x => Complex.equivRealProdCLM.symm
    (x,c.im+quadrantSign t*Real.sqrt (r^2-(x-c.re)^2)))
  fun_prop
 theorem circle_projection_integrable {F : ℂ → ℂ} (hF : Measurable F) (c : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : ∀ z ∈ closedBall c r, ‖F z‖ ≤ B) :
    IntervalIntegrable (fun y => (F (horizontalCirclePoint true c r y)).re-
      (F (horizontalCirclePoint false c r y)).re) volume (c.im-r) (c.im+r) ∧
    IntervalIntegrable (fun x => (F (verticalCirclePoint true c r x)).im-
      (F (verticalCirclePoint false c r x)).im) volume (c.re-r) (c.re+r) := by
  constructor
  · apply intervalIntegrable_of_measurable_bound (C := 2*B)
      ((Complex.measurable_re.comp (hF.comp (continuous_horizontalCirclePoint true c r).measurable)).sub
        (Complex.measurable_re.comp (hF.comp (continuous_horizontalCirclePoint false c r).measurable)))
      (mul_nonneg (by norm_num) hB)
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    have hright := (Complex.abs_re_le_norm _).trans (hb _ (horizontalCirclePoint_mem c hr hy true))
    have hleft := (Complex.abs_re_le_norm _).trans (hb _ (horizontalCirclePoint_mem c hr hy false))
    exact (abs_sub _ _).trans (by dsimp only [Function.comp_apply]; linarith)
  · apply intervalIntegrable_of_measurable_bound (C := 2*B)
      ((Complex.measurable_im.comp (hF.comp (continuous_verticalCirclePoint true c r).measurable)).sub
        (Complex.measurable_im.comp (hF.comp (continuous_verticalCirclePoint false c r).measurable)))
      (mul_nonneg (by norm_num) hB)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have htop := (Complex.abs_im_le_norm _).trans (hb _ (verticalCirclePoint_mem c hr hx true))
    have hbottom := (Complex.abs_im_le_norm _).trans (hb _ (verticalCirclePoint_mem c hr hx false))
    exact (abs_sub _ _).trans (by dsimp only [Function.comp_apply]; linarith)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.QuarterFluxIntegrability ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem quadrant_components_integrable {F : ℂ → ℂ} (hF : Measurable F) (c : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : ∀ z ∈ closedBall c r, ‖F z‖ ≤ B) (s t : Bool) :
    IntervalIntegrable (fun θ => (F (quadrantPoint c r s t θ)).re) volume 0 (Real.pi/2) ∧
    IntervalIntegrable (fun θ => (F (quadrantPoint c r s t θ)).im) volume 0 (Real.pi/2) := by
  have hq : Continuous (quadrantPoint c r s t) := by
    change Continuous (fun θ => c + (r : ℂ) * Complex.equivRealProdCLM.symm
      (quadrantSign s * Real.cos θ, quadrantSign t * Real.sin θ))
    fun_prop
  have hbound (θ : ℝ) : ‖F (quadrantPoint c r s t θ)‖ ≤ B :=
    hb _ (by rw [mem_closedBall,quadrantPoint_dist,abs_of_nonneg hr])
  constructor
  · exact intervalIntegrable_of_measurable_bound
      (Complex.measurable_re.comp (hF.comp hq.measurable)) hB
      (fun θ _ => (Complex.abs_re_le_norm _).trans (hbound θ))
  · exact intervalIntegrable_of_measurable_bound
      (Complex.measurable_im.comp (hF.comp hq.measurable)) hB
      (fun θ _ => (Complex.abs_im_le_norm _).trans (hbound θ))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CircleProjectionFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def horizontalCircleIncrement (F : ℂ → ℂ) (c : ℂ) (r y : ℝ) : ℝ :=
    (F (horizontalCirclePoint true c r y)).re-(F (horizontalCirclePoint false c r y)).re
 public def verticalCircleIncrement (F : ℂ → ℂ) (c : ℂ) (r x : ℝ) : ℝ :=
    (F (verticalCirclePoint true c r x)).im-(F (verticalCirclePoint false c r x)).im
 public def horizontalCircleFlux (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
    ∫ y in (c.im-r)..(c.im+r), horizontalCircleIncrement F c r y
 public def verticalCircleFlux (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
    ∫ x in (c.re-r)..(c.re+r), verticalCircleIncrement F c r x
 theorem circle_projection_flux {F : ℂ → ℂ} (hF : Measurable F) (c : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : ∀ z ∈ closedBall c r, ‖F z‖ ≤ B) :
    horizontalCircleFlux F c r+verticalCircleFlux F c r = quadrantFlux F c r := by
  let q := fun s t θ => F (quadrantPoint c r s t θ)
  let p1 := fun θ => ((q true true θ).re-(q false true θ).re)*(r*Real.cos θ)
  let p2 := fun θ => ((q true false θ).re-(q false false θ).re)*(r*Real.cos θ)
  let p3 := fun θ => ((q true true θ).im-(q true false θ).im)*(r*Real.sin θ)
  let p4 := fun θ => ((q false true θ).im-(q false false θ).im)*(r*Real.sin θ)
  have hq := quadrant_components_integrable hF c hr hB hb
  have hp1 : IntervalIntegrable p1 volume 0 (Real.pi/2) :=
    ((hq true true).1.sub (hq false true).1).mul_continuousOn (by fun_prop)
  have hp2 : IntervalIntegrable p2 volume 0 (Real.pi/2) :=
    ((hq true false).1.sub (hq false false).1).mul_continuousOn (by fun_prop)
  have hp3 : IntervalIntegrable p3 volume 0 (Real.pi/2) :=
    ((hq true true).2.sub (hq true false).2).mul_continuousOn (by fun_prop)
  have hp4 : IntervalIntegrable p4 volume 0 (Real.pi/2) :=
    ((hq false true).2.sub (hq false false).2).mul_continuousOn (by fun_prop)
  have hπ : (0 : ℝ) ≤ Real.pi/2 := by positivity
  have ehp (θ : ℝ) (hθ : θ ∈ Icc 0 (Real.pi/2)) :
      horizontalCircleIncrement F c r (c.im+r*Real.sin θ) =
        (q true true θ).re-(q false true θ).re := by
    change (F _).re-(F _).re = _
    rw [show c.im+r*Real.sin θ = c.im+quadrantSign true*r*Real.sin θ by simp [quadrantSign]]
    rw [horizontalCirclePoint_quarter c hr hθ, horizontalCirclePoint_quarter c hr hθ]
  have ehm (θ : ℝ) (hθ : θ ∈ Icc 0 (Real.pi/2)) :
      horizontalCircleIncrement F c r (c.im-r*Real.sin θ) =
        (q true false θ).re-(q false false θ).re := by
    change (F _).re-(F _).re = _
    rw [show c.im-r*Real.sin θ = c.im+quadrantSign false*r*Real.sin θ by simp [quadrantSign,sub_eq_add_neg]]
    rw [horizontalCirclePoint_quarter c hr hθ, horizontalCirclePoint_quarter c hr hθ]
  have evp (θ : ℝ) (hθ : θ ∈ Icc 0 (Real.pi/2)) :
      verticalCircleIncrement F c r (c.re+r*Real.cos θ) =
        (q true true θ).im-(q true false θ).im := by
    change (F _).im-(F _).im = _
    rw [show c.re+r*Real.cos θ = c.re+quadrantSign true*r*Real.cos θ by simp [quadrantSign]]
    rw [verticalCirclePoint_quarter c hr hθ, verticalCirclePoint_quarter c hr hθ]
  have evm (θ : ℝ) (hθ : θ ∈ Icc 0 (Real.pi/2)) :
      verticalCircleIncrement F c r (c.re-r*Real.cos θ) =
        (q false true θ).im-(q false false θ).im := by
    change (F _).im-(F _).im = _
    rw [show c.re-r*Real.cos θ = c.re+quadrantSign false*r*Real.cos θ by simp [quadrantSign,sub_eq_add_neg]]
    rw [verticalCirclePoint_quarter c hr hθ, verticalCirclePoint_quarter c hr hθ]
  have e1 : (∫ θ in (0 : ℝ)..(Real.pi/2), p1 θ) =
      ∫ y in c.im..(c.im+r), horizontalCircleIncrement F c r y := by
    rw [← integral_quarter_sin (horizontalCircleIncrement F c r) c.im hr]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hπ] at hθ
    dsimp only [p1]
    rw [ehp θ hθ]
  have e2 : (∫ θ in (0 : ℝ)..(Real.pi/2), p2 θ) =
      ∫ y in (c.im-r)..c.im, horizontalCircleIncrement F c r y := by
    rw [← integral_quarter_sin_sub (horizontalCircleIncrement F c r) c.im hr]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hπ] at hθ
    dsimp only [p2]
    rw [ehm θ hθ]
  have e3 : (∫ θ in (0 : ℝ)..(Real.pi/2), p3 θ) =
      ∫ x in c.re..(c.re+r), verticalCircleIncrement F c r x := by
    rw [← integral_quarter_cos (verticalCircleIncrement F c r) c.re hr]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hπ] at hθ
    dsimp only [p3]
    rw [evp θ hθ]
  have e4 : (∫ θ in (0 : ℝ)..(Real.pi/2), p4 θ) =
      ∫ x in (c.re-r)..c.re, verticalCircleIncrement F c r x := by
    rw [← integral_quarter_cos_sub (verticalCircleIncrement F c r) c.re hr]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hπ] at hθ
    dsimp only [p4]
    rw [evm θ hθ]
  obtain ⟨hh,hv⟩ := circle_projection_integrable hF c hr hB hb
  obtain ⟨hhl,hhr⟩ := (IntervalIntegrable.trans_iff (show c.im ∈ uIcc (c.im-r) (c.im+r) by
    rw [uIcc_of_le (by linarith)]; constructor <;> linarith)).mp hh
  obtain ⟨hvl,hvr⟩ := (IntervalIntegrable.trans_iff (show c.re ∈ uIcc (c.re-r) (c.re+r) by
    rw [uIcc_of_le (by linarith)]; constructor <;> linarith)).mp hv
  have edensity (θ : ℝ) : r*(∑ s : Bool, ∑ t : Bool,
      (F (quadrantPoint c r s t θ)*star (quadrantNormal s t θ)).re) =
      p1 θ+p2 θ+p3 θ+p4 θ := by
    simp [quadrantNormal,quadrantSign,p1,p2,p3,p4,q,Complex.mul_re]
    ring
  symm
  change (∫ θ in (0 : ℝ)..(Real.pi/2), _) = _
  simp_rw [edensity]
  rw [intervalIntegral.integral_add ((hp1.add hp2).add hp3) hp4,
    intervalIntegral.integral_add (hp1.add hp2) hp3,intervalIntegral.integral_add hp1 hp2,
    e1,e2,e3,e4]
  have eh := intervalIntegral.integral_add_adjacent_intervals hhl hhr
  have ev := intervalIntegral.integral_add_adjacent_intervals hvl hvr
  unfold horizontalCircleFlux verticalCircleFlux
  dsimp only [horizontalCircleIncrement,verticalCircleIncrement]
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialCircleFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def axialCircleIncrement (i : Fin 2) (F : ℂ → ℂ) (c : ℂ) (r y : ℝ) : ℝ :=
    (complexPlaneCoordinates.symm (F (complexCoordinateLine i y (axialChord i c r y).2))) i-
      (complexPlaneCoordinates.symm (F (complexCoordinateLine i y (axialChord i c r y).1))) i
 public def axialCircleFlux (i : Fin 2) (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
    ∫ y in (transverseCoordinate i c-r)..(transverseCoordinate i c+r), axialCircleIncrement i F c r y
 theorem axialCircleIncrement_zero (F : ℂ → ℂ) (c : ℂ) (r y : ℝ) :
    axialCircleIncrement 0 F c r y = horizontalCircleIncrement F c r y := by
  change (F (complexCoordinateLine 0 y (axialChord 0 c r y).2)).re-
    (F (complexCoordinateLine 0 y (axialChord 0 c r y).1)).re = _
  simp [horizontalCircleIncrement,axialChord,axialSwap,horizontalChord,
    complexCoordinateLine,realCoordinateLine,horizontalCirclePoint,quadrantSign,
    Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I,sub_eq_add_neg]
 theorem axialCircleIncrement_one (F : ℂ → ℂ) (c : ℂ) (r y : ℝ) :
    axialCircleIncrement 1 F c r y = verticalCircleIncrement F c r y := by
  change (F (complexCoordinateLine 1 y (axialChord 1 c r y).2)).im-
    (F (complexCoordinateLine 1 y (axialChord 1 c r y).1)).im = _
  simp [verticalCircleIncrement,axialChord,axialSwap,horizontalChord,
    complexCoordinateLine,realCoordinateLine,verticalCirclePoint,quadrantSign,
    Complex.equivRealProdCLM_symm_apply,Complex.mk_eq_add_mul_I,sub_eq_add_neg]
 theorem axialCircleFlux_add {F : ℂ → ℂ} (hF : Measurable F) (c : ℂ) {r B : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hb : ∀ z ∈ closedBall c r, ‖F z‖ ≤ B) :
    axialCircleFlux 0 F c r+axialCircleFlux 1 F c r = quadrantFlux F c r := by
  simpa only [axialCircleFlux,transverseCoordinate,ite_true,Fin.zero_eta,Fin.isValue,
    show ¬ (1 : Fin 2) = 0 by decide,ite_false,axialCircleIncrement_zero,axialCircleIncrement_one,
    horizontalCircleFlux,verticalCircleFlux] using circle_projection_flux hF c hr hB hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialBandFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def axialBandIncrement (i : Fin 2) (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ → ℝ :=
    (Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)).indicator
      (axialCircleIncrement i F c r)
 theorem axialCircleIncrement_measurable {F : ℂ → ℂ} (hF : Measurable F)
    (i : Fin 2) (c : ℂ) (r : ℝ) : Measurable (axialCircleIncrement i F c r) := by
  fin_cases i
  · change Measurable (fun y => axialCircleIncrement 0 F c r y)
    simp_rw [axialCircleIncrement_zero]
    exact (Complex.measurable_re.comp (hF.comp (continuous_horizontalCirclePoint true c r).measurable)).sub
      (Complex.measurable_re.comp (hF.comp (continuous_horizontalCirclePoint false c r).measurable))
  · change Measurable (fun y => axialCircleIncrement 1 F c r y)
    simp_rw [axialCircleIncrement_one]
    exact (Complex.measurable_im.comp (hF.comp (continuous_verticalCirclePoint true c r).measurable)).sub
      (Complex.measurable_im.comp (hF.comp (continuous_verticalCirclePoint false c r).measurable))
 theorem axialBandIncrement_integrable {F : ℂ → ℂ} (hF : Measurable F)
    (i : Fin 2) (c : ℂ) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hb : ∀ z ∈ closedBall c r, ‖F z‖ ≤ B) : Integrable (axialBandIncrement i F c r) volume := by
  have hi : IntervalIntegrable (axialCircleIncrement i F c r) volume
      (transverseCoordinate i c-r) (transverseCoordinate i c+r) := by
    obtain ⟨hh,hv⟩ := circle_projection_integrable hF c hr hB hb
    fin_cases i
    · change IntervalIntegrable (fun y => axialCircleIncrement 0 F c r y) volume (c.im-r) (c.im+r)
      simpa only [axialCircleIncrement_zero,horizontalCircleIncrement] using hh
    · change IntervalIntegrable (fun y => axialCircleIncrement 1 F c r y) volume (c.re-r) (c.re+r)
      simpa only [axialCircleIncrement_one,verticalCircleIncrement] using hv
  rw [axialBandIncrement,integrable_indicator_iff measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith) (by finiteness)).mp hi
 theorem integral_axialBandIncrement (i : Fin 2) (F : ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ y, axialBandIncrement i F c r y) = axialCircleFlux i F c r := by
  rw [axialBandIncrement,integral_indicator measurableSet_Icc,axialCircleFlux,
    intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.EnclosedCrossingSum ===
section
open Set Function Metric
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem enclosed_crossing_sum {κ : Type*} [Fintype κ]
    (i : Fin 2) (F : ℂ → ℂ) (c : κ → ℂ) (r : κ → ℝ) {R y : ℝ} (hR : 0 ≤ R)
    (hy : y ∈ Icc (-R) R)
    (hin : ∀ j, closedBall (c j) (r j) ⊆ closedBall 0 R) :
    (∑ j ∈ crossingDisks (fun j => axialSwap i (c j)) r y
      (axialChord i 0 R y).1 (axialChord i 0 R y).2, axialCircleIncrement i F (c j) (r j) y) =
      ∑ j, axialBandIncrement i F (c j) (r j) y := by
  classical
  simp only [crossingDisks,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∃ x ∈ Icc (axialChord i 0 R y).1 (axialChord i 0 R y).2,
      (⟨x,y⟩ : ℂ) ∈ closedBall (axialSwap i (c j)) (r j)) ↔
      y ∈ Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j) := by
    simpa only [mem_crossingDisks] using enclosed_crossing_iff i c r hR hy hin j
  rw [he]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.GapFluxTelescoping ===
section
open Set
open scoped BigOperators
namespace CircleDomainRigidity
 theorem sum_gap_increments {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ) (v : ℝ → ℝ) :
    (∑ i, (v (gapsAfterHoles a b H i).2-v (gapsAfterHoles a b H i).1)) =
      v b-v a-∑ i, (v (H i).2-v (H i).1) := by
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have hleft : (∑ i, v (gapsAfterHoles a b H i).1) = v a+∑ i, v (H i).2 := by
    rw [Fin.sum_univ_succ]
    simp only [gapsAfterHoles_zero_fst,gapsAfterHoles_succ_fst]
  have hright : (∑ i, v (gapsAfterHoles a b H i).2) = (∑ i, v (H i).1)+v b := by
    rw [Fin.sum_univ_castSucc]
    simp only [gapsAfterHoles_last_snd,gapsAfterHoles_castSucc_snd]
  rw [hleft,hright]
  ring
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteGapMultiplicity ===
section
open Set Function
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem interval_meets_hole_between_gaps {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 ≤ (H i).2) (hfirst : Monotone (fun i => (H i).1))
    {J : Set ℝ} (hJ : OrdConnected J) (i : Fin n) (v : Fin (n+1)) (hiv : i.castSucc < v)
    (hi : (J ∩ Icc (gapsAfterHoles a b H i.castSucc).1
      (gapsAfterHoles a b H i.castSucc).2).Nonempty)
    (hv : (J ∩ Icc (gapsAfterHoles a b H v).1 (gapsAfterHoles a b H v).2).Nonempty) :
    (J ∩ Icc (H i).1 (H i).2).Nonempty := by
  obtain ⟨x,hx,hxi⟩ := hi
  obtain ⟨z,hz,hzv⟩ := hv
  obtain ⟨v',rfl⟩ := Fin.eq_succ_of_ne_zero (show v ≠ 0 by
    intro he; subst v; exact (not_lt_of_ge (Fin.zero_le _)) hiv)
  have hiv' : i ≤ v' := by
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at hiv
    exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hiv)
  have hxl : x ≤ (H i).1 := by simpa only [gapsAfterHoles_castSucc_snd] using hxi.2
  have hlz : (H i).1 ≤ z := (hfirst hiv').trans ((hvalid v').trans (by
    simpa only [gapsAfterHoles_succ_fst] using hzv.1))
  exact ⟨(H i).1,hJ.out hx hz ⟨hxl,hlz⟩,le_rfl,hvalid i⟩
 theorem at_most_two_gaps_of_at_most_one_hole {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 ≤ (H i).2) (hfirst : Monotone (fun i => (H i).1))
    {J : Set ℝ} (hJ : OrdConnected J)
    (hone : ∀ i j, (J ∩ Icc (H i).1 (H i).2).Nonempty →
      (J ∩ Icc (H j).1 (H j).2).Nonempty → i = j) :
    (Finset.univ.filter (fun i => (J ∩ Icc (gapsAfterHoles a b H i).1
      (gapsAfterHoles a b H i).2).Nonempty)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun i => (J ∩ Icc (gapsAfterHoles a b H i).1
      (gapsAfterHoles a b H i).2).Nonempty)
  change S.card ≤ 2
  by_contra h
  have hcard : 2 < S.card := lt_of_not_ge h
  let e := S.orderEmbOfFin rfl
  let x : Fin S.card := ⟨0,by omega⟩
  let y : Fin S.card := ⟨1,by omega⟩
  let z : Fin S.card := ⟨2,by omega⟩
  have hxy : e x < e y := e.strictMono (by change 0 < 1; omega)
  have hyz : e y < e z := e.strictMono (by change 1 < 2; omega)
  have hmem (v : Fin S.card) : (J ∩ Icc (gapsAfterHoles a b H (e v)).1
      (gapsAfterHoles a b H (e v)).2).Nonempty :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl v)).2
  obtain ⟨i,hi⟩ := Fin.eq_castSucc_of_ne_last (show e x ≠ Fin.last n by
    intro he; rw [he] at hxy; exact (not_lt_of_ge (Fin.le_last _)) hxy)
  obtain ⟨j,hj⟩ := Fin.eq_castSucc_of_ne_last (show e y ≠ Fin.last n by
    intro he; rw [he] at hyz; exact (not_lt_of_ge (Fin.le_last _)) hyz)
  have hholei := interval_meets_hole_between_gaps a b H hvalid hfirst hJ i (e z)
    (by rw [hi]; exact hxy.trans hyz) (by rw [hi]; exact hmem x) (hmem z)
  have hholej := interval_meets_hole_between_gaps a b H hvalid hfirst hJ j (e z)
    (by rw [hj]; exact hyz) (by rw [hj]; exact hmem y) (hmem z)
  have heij := hone i j hholei hholej
  have he : e x = e y := by rw [← hi,← hj,heij]
  exact (ne_of_lt hxy) he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteGapTollSum ===
section
open Set Function Filter MeasureTheory
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem finite_gap_toll_sum_le {ι κ : Type*} [Fintype ι] [Countable κ]
    (A : ι → Set ℝ) (J : κ → Set ℝ) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable (fun j => if (J j).Nonempty then w j else 0))
    (hmult : ∀ j, (Finset.univ.filter (fun i => (J j ∩ A i).Nonempty)).card ≤ 2) :
    (∑ i, ∑' j, if (J j ∩ A i).Nonempty then w j else 0) ≤
      2*∑' j, if (J j).Nonempty then w j else 0 := by
  classical
  let t := fun i j => if (J j ∩ A i).Nonempty then w j else 0
  let b := fun j => if (J j).Nonempty then w j else 0
  have ht (i : ι) : Summable (t i) := by
    apply hs.of_nonneg_of_le
    · intro j
      dsimp only [t]
      split_ifs <;> [exact hw j; exact le_rfl]
    · intro j
      dsimp only [t,b]
      split_ifs with h h'
      · exact le_rfl
      · exact (h' (h.mono inter_subset_left)).elim
      · exact hw j
      · exact le_rfl
  have hcol (j : κ) : (∑ i, t i j) ≤ 2*b j := by
    by_cases hj : (J j).Nonempty
    · have he : (∑ i, t i j) =
          ((Finset.univ.filter (fun i => (J j ∩ A i).Nonempty)).card : ℝ)*w j := by
        simp only [t,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rw [he]
      dsimp only [b]
      rw [if_pos hj]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult j) (hw j)
    · have he (i : ι) : t i j = 0 := by
        apply if_neg
        exact fun h => hj (h.mono inter_subset_left)
      simp only [he,Finset.sum_const_zero,b,if_neg hj,mul_zero,le_refl]
  calc
    _ = ∑' j, ∑ i, t i j := (Summable.tsum_finsetSum (fun i _ => ht i)).symm
    _ ≤ ∑' j, 2*b j := Summable.tsum_le_tsum hcol
      (summable_sum (fun i _ => ht i)) (hs.mul_left 2)
    _ = _ := tsum_mul_left
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ClosedGapIntegrals ===
section
open Set Function Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem closed_gaps_disjoint {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 < (H i).2) (hfirst : Monotone (fun i => (H i).1)) :
    Pairwise (Disjoint on fun i => Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (show i ≠ Fin.last n by
    intro he; subst i; exact (not_lt_of_ge (Fin.le_last j)) hlt)
  obtain ⟨l,rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 by
    intro he; subst j; exact (not_lt_of_ge (Fin.zero_le _)) hlt)
  have hkl : k ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
  apply disjoint_left.mpr
  intro x hx hy
  dsimp only at hx hy
  rw [gapsAfterHoles_castSucc_snd] at hx
  rw [gapsAfterHoles_succ_fst] at hy
  exact (not_lt_of_ge hx.2) (((hfirst hkl).trans_lt (hvalid l)).trans_le hy.1)
 theorem closed_gap_integrals_le {ι : Type*} [Fintype ι]
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (Disjoint on A)) {B : Set ℝ} (hB : MeasurableSet B) (hsub : ∀ i, A i ⊆ B)
    {ρ : ℝ → ℝ} (hi : IntegrableOn ρ B volume) (hρ : ∀ x ∈ B, 0 ≤ ρ x) :
    (∑ i, ∫ x in A i, ρ x) ≤ ∫ x in B, ρ x := by
  rw [← integral_iUnion_fintype hA hdis (fun i => hi.mono_set (hsub i))]
  apply setIntegral_mono_set hi
  · exact (ae_restrict_mem hB).mono (fun x hx => hρ x hx)
  · exact (iUnion_subset hsub).eventuallyLE
 theorem closed_gap_integrals_le_of_nonstrict {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 ≤ (H i).2) (hfirst : Monotone (fun i => (H i).1))
    {B V : Set ℝ} (hB : MeasurableSet B) (hV : MeasurableSet V)
    {ρ : ℝ → ℝ} (hi : IntegrableOn ρ B volume) (hρ : ∀ x ∈ B, 0 ≤ ρ x)
    (hsub : ∀ i, Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V ⊆ B) :
    (∑ i, ∫ x in Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V, ρ x) ≤
      ∫ x in B, ρ x := by
  have he (i : Fin (n+1)) :
      (∫ x in Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V, ρ x) =
      ∫ x in Ioo (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V, ρ x := by
    apply setIntegral_congr_set
    filter_upwards [Ioo_ae_eq_Icc (μ := volume)
      (a := (gapsAfterHoles a b H i).1) (b := (gapsAfterHoles a b H i).2)] with x hx
    exact propext (and_congr_left (fun _ => (Eq.to_iff hx).symm))
  simp_rw [he]
  apply closed_gap_integrals_le _ (fun _ => measurableSet_Ioo.inter hV)
    (fun i j hij => (gapsAfterHoles_disjoint a b H hvalid hfirst hij).mono
      inter_subset_left inter_subset_left) hB _ hi hρ
  intro i x hx
  exact hsub i ⟨Ioo_subset_Icc_self hx.1,hx.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteHoleSliceAssembly ===
section
open Set Function Filter MeasureTheory
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem finite_hole_slice_payment {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 ≤ (H i).2) (hfirst : Monotone (fun i => (H i).1))
    {κ : Type*} [Countable κ] (J : κ → Set ℝ) (w : κ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j => if (J j).Nonempty then w j else 0))
    (hJ : ∀ j, OrdConnected (J j))
    (hone : ∀ j i k, (J j ∩ Icc (H i).1 (H i).2).Nonempty →
      (J j ∩ Icc (H k).1 (H k).2).Nonempty → i = k)
    (v : ℝ → ℝ) (ρ : ℝ → ℝ) {B V : Set ℝ} (hB : MeasurableSet B) (hV : MeasurableSet V)
    (hi : IntegrableOn ρ B volume) (hρ : ∀ x ∈ B, 0 ≤ ρ x)
    (hsub : ∀ i, Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V ⊆ B)
    (hpay : ∀ i,
      v (gapsAfterHoles a b H i).2-v (gapsAfterHoles a b H i).1 ≤
        (∫ x in Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ∩ V, ρ x) +
        ∑' j, if (J j ∩ Icc (gapsAfterHoles a b H i).1
          (gapsAfterHoles a b H i).2).Nonempty then w j else 0) :
    v b-v a-∑ i, (v (H i).2-v (H i).1) ≤
      (∫ x in B, ρ x)+2*∑' j, if (J j).Nonempty then w j else 0 := by
  rw [← sum_gap_increments a b H v]
  calc
    _ ≤ ∑ i, ((∫ x in Icc (gapsAfterHoles a b H i).1
        (gapsAfterHoles a b H i).2 ∩ V, ρ x) +
        ∑' j, if (J j ∩ Icc (gapsAfterHoles a b H i).1
          (gapsAfterHoles a b H i).2).Nonempty then w j else 0) :=
      Finset.sum_le_sum (fun i _ => hpay i)
    _ = (∑ i, ∫ x in Icc (gapsAfterHoles a b H i).1
        (gapsAfterHoles a b H i).2 ∩ V, ρ x) +
        ∑ i, ∑' j, if (J j ∩ Icc (gapsAfterHoles a b H i).1
          (gapsAfterHoles a b H i).2).Nonempty then w j else 0 := Finset.sum_add_distrib
    _ ≤ _ := add_le_add
      (closed_gap_integrals_le_of_nonstrict a b H hvalid hfirst hB hV hi hρ hsub)
      (finite_gap_toll_sum_le _ J w hw hs (fun j =>
        at_most_two_gaps_of_at_most_one_hole a b H hvalid hfirst (hJ j) (hone j)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SortedCrossingChords ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 theorem horizontalChord_injective_on_crossing {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i))) {y a b : ℝ}
    {i j : I} (hi : i ∈ crossingDisks c r y a b) (hj : j ∈ crossingDisks c r y a b)
    (he : horizontalChord (c i) (r i) y = horizontalChord (c j) (r j) y) : i = j := by
  by_contra hij
  have hmem : (horizontalChord (c i) (r i) y).1 ∈
      Icc (horizontalChord (c i) (r i) y).1 (horizontalChord (c i) (r i) y).2 :=
    left_mem_Icc.mpr (horizontalChord_valid _ _ _)
  have hm1 := (mem_closedBall_iff_mem_horizontalChord _ (hr i) (crossingDisk_line_hit hi)).mpr hmem
  have hm2 := (mem_closedBall_iff_mem_horizontalChord _ (hr j) (crossingDisk_line_hit hj)).mpr (he ▸ hmem)
  exact disjoint_left.mp (hd hij) hm1 (by simpa only [← he] using hm2)
 public structure SortedCrossingChords {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (y a b : ℝ) where
  count : ℕ
  hole : Fin count → ℝ × ℝ
  owner : Fin count → I
  owner_mem : ∀ i, owner i ∈ crossingDisks c r y a b
  owner_injective : Injective owner
  owner_surjective : ∀ j ∈ crossingDisks c r y a b, ∃ i, owner i = j
  hole_eq : ∀ i, hole i = horizontalChord (c (owner i)) (r (owner i)) y
  inside : ∀ i, a < (hole i).1 ∧ (hole i).1 ≤ (hole i).2 ∧ (hole i).2 < b
  separated : ∀ i j, i < j → (hole i).2 < (hole j).1
 theorem exists_sorted_crossing_chords {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise (Disjoint on fun i => closedBall (c i) (r i))) {y a b : ℝ}
    (ha : ∀ i, (⟨a,y⟩ : ℂ) ∉ closedBall (c i) (r i))
    (hb : ∀ i, (⟨b,y⟩ : ℂ) ∉ closedBall (c i) (r i)) :
    Nonempty (SortedCrossingChords c r y a b) := by
  classical
  let K := crossingChords c r y a b
  let H := K.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl
  have hmem (i : Fin K.card) : H i ∈ K := K.orderEmbOfFin_mem (α := ℝ ×ₗ ℝ) rfl i
  have honto (z : ℝ × ℝ) (hz : z ∈ K) : ∃ i, H i = z := by
    let z' : (K : Finset (ℝ ×ₗ ℝ)) := ⟨z,hz⟩
    exact ⟨(K.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).symm z',
      congrArg Subtype.val ((K.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).apply_symm_apply z')⟩
  have howner (i : Fin K.card) : ∃ j ∈ crossingDisks c r y a b,
      horizontalChord (c j) (r j) y = H i := Finset.mem_image.mp (hmem i)
  choose owner howner heq using howner
  have hi := crossingChords_inside c r hr ha hb
  refine ⟨⟨K.card,H,owner,howner,?_,?_,(fun i => (heq i).symm),
    (fun i => hi _ (hmem i)),?_⟩⟩
  · intro i j hij
    apply H.injective
    rw [← heq i,← heq j,hij]
  · intro j hj
    obtain ⟨i,hi⟩ := honto _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    exact ⟨i,horizontalChord_injective_on_crossing c r hr hd (howner i) hj ((heq i).trans hi)⟩
  · exact sorted_holes_separated K (fun z hz => (hi z hz).2.1) (crossingChords_disjoint c r hr hd)
 namespace SortedCrossingChords
 variable {I : Type*} [Fintype I] {c : I → ℂ} {r : I → ℝ} {y a b : ℝ}
 theorem sum_hole_increments (S : SortedCrossingChords c r y a b) (v : ℝ → ℝ) :
    (∑ i, (v (S.hole i).2-v (S.hole i).1)) =
      ∑ j ∈ crossingDisks c r y a b,
        (v (horizontalChord (c j) (r j) y).2-v (horizontalChord (c j) (r j) y).1) := by
  classical
  apply Finset.sum_bij (fun i _ => S.owner i)
  · exact fun i _ => S.owner_mem i
  · exact fun i _ j _ h => S.owner_injective h
  · intro j hj
    obtain ⟨i,hi⟩ := S.owner_surjective j hj
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _
    rw [S.hole_eq]
 theorem monotone_first (S : SortedCrossingChords c r y a b) : Monotone (fun i => (S.hole i).1) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S.inside i).2.1.trans (S.separated i j h).le
 theorem monotone_last (S : SortedCrossingChords c r y a b) : Monotone (fun i => (S.hole i).2) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S.separated i j h).le.trans (S.inside j).2.1
 end SortedCrossingChords
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedGapAvoidance ===
section
open Set Function
namespace CircleDomainRigidity
 theorem closed_gaps_avoid_hole_interiors {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hfirst : Monotone (fun i => (H i).1)) (hlast : Monotone (fun i => (H i).2))
    (i : Fin (n+1)) {x : ℝ} (hx : x ∈ Icc
      (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2) :
    ∀ j, x ∉ Ioo (H j).1 (H j).2 := by
  intro j hj
  by_cases hji : j.val < i.val
  · obtain ⟨k,rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 by
      intro he; simp [he] at hji)
    rw [gapsAfterHoles_succ_fst] at hx
    have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hji)
    exact (not_lt_of_ge ((hlast hjk).trans hx.1)) hj.2
  · obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (show i ≠ Fin.last n by
      intro he; subst i; exact hji j.isLt)
    rw [gapsAfterHoles_castSucc_snd] at hx
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hji)
    exact (not_lt_of_ge (hx.2.trans (hfirst hkj))) hj.1
 theorem closed_gaps_inside {n : ℕ} {a b : ℝ} (H : Fin n → ℝ × ℝ)
    (hinside : ∀ i, a ≤ (H i).1 ∧ (H i).1 ≤ (H i).2 ∧ (H i).2 ≤ b)
    (i : Fin (n+1)) : Icc (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2 ⊆ Icc a b := by
  have hl : a ≤ (gapsAfterHoles a b H i).1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [gapsAfterHoles_zero_fst,le_refl]
    · rw [gapsAfterHoles_succ_fst]
      exact (hinside j).1.trans (hinside j).2.1
  have hr : (gapsAfterHoles a b H i).2 ≤ b := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [gapsAfterHoles_last_snd,le_refl]
    · rw [gapsAfterHoles_castSucc_snd]
      exact (hinside j).2.1.trans (hinside j).2.2
  exact fun _ hx => ⟨hl.trans hx.1,hx.2.trans hr⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SortedChordGapAvoidance ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
namespace SortedCrossingChords
variable {I : Type*} [Fintype I] {c : I → ℂ} {r : I → ℝ} {y a b : ℝ}
 theorem closed_gap_avoids_original (S : SortedCrossingChords c r y a b)
    (hr : ∀ j, 0 ≤ r j) (r₀ : I → ℝ) (hlt : ∀ j, r₀ j < r j)
    (i : Fin (S.count+1)) {x : ℝ}
    (hx : x ∈ Icc (gapsAfterHoles a b S.hole i).1 (gapsAfterHoles a b S.hole i).2) :
    ∀ j, (⟨x,y⟩ : ℂ) ∉ closedBall (c j) (r₀ j) := by
  intro j hxj
  have hout : (⟨x,y⟩ : ℂ) ∈ ball (c j) (r j) := (closedBall_subset_ball (hlt j)) hxj
  have hxab : x ∈ Icc a b := closed_gaps_inside S.hole
    (fun k => ⟨(S.inside k).1.le,(S.inside k).2.1,(S.inside k).2.2.le⟩) i hx
  have hj : j ∈ crossingDisks c r y a b := mem_crossingDisks.mpr ⟨x,hxab,ball_subset_closedBall hout⟩
  obtain ⟨k,hk⟩ := S.owner_surjective j hj
  have hxi := (mem_ball_iff_mem_horizontalChord _ (hr j) (crossingDisk_line_hit hj)).mp hout
  apply closed_gaps_avoid_hole_interiors a b S.hole S.monotone_first S.monotone_last i hx k
  simpa only [S.hole_eq,hk] using hxi
 theorem at_most_one_hole_for_disk (S : SortedCrossingChords c r y a b)
    (hr : ∀ j, 0 ≤ r j) (d : ℂ) (s : ℝ)
    (hone : ∀ i j, (closedBall d s ∩ closedBall (c i) (r i)).Nonempty →
      (closedBall d s ∩ closedBall (c j) (r j)).Nonempty → i = j) :
    ∀ i j, ({x | (⟨x,y⟩ : ℂ) ∈ closedBall d s} ∩ Icc (S.hole i).1 (S.hole i).2).Nonempty →
      ({x | (⟨x,y⟩ : ℂ) ∈ closedBall d s} ∩ Icc (S.hole j).1 (S.hole j).2).Nonempty → i = j := by
  intro i j hi hj
  obtain ⟨x,hxd,hxi⟩ := hi
  obtain ⟨z,hzd,hzj⟩ := hj
  apply S.owner_injective
  apply hone
  · refine ⟨(⟨x,y⟩ : ℂ),hxd,?_⟩
    apply (mem_closedBall_iff_mem_horizontalChord _ (hr _) (crossingDisk_line_hit (S.owner_mem i))).mpr
    simpa only [← S.hole_eq] using hxi
  · refine ⟨(⟨z,y⟩ : ℂ),hzd,?_⟩
    apply (mem_closedBall_iff_mem_horizontalChord _ (hr _) (crossingDisk_line_hit (S.owner_mem j))).mpr
    simpa only [← S.hole_eq] using hzj
end SortedCrossingChords
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteDiskSlicePayment ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
 theorem axial_disk_toll_eq_hit (i : Fin 2) (c : ℂ) (r s y : ℝ) :
    (Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)).indicator
      (fun _ => 2*s) y =
      if {x | complexCoordinateLine i y x ∈ closedBall c r}.Nonempty then 2*s else 0 := by
  have he : {x | complexCoordinateLine i y x ∈ closedBall c r}.Nonempty ↔
      y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r) :=
    complexCoordinateLine_meets_closedBall i y c r
  by_cases h : y ∈ Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r)
  · rw [indicator_of_mem h,if_pos (he.mpr h)]
  · rw [indicator_of_notMem h,if_neg (fun h' => h (he.mp h'))]
 theorem finite_disk_slice_payment {κ : Type*} [Countable κ]
    (i : Fin 2) (c : κ → ℂ) (r s : κ → ℝ)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (F : Finset κ) {η : ℝ} (hη : 0 < η)
    (hd : Pairwise (Disjoint on fun j : F => closedBall (c j) (r j+η)))
    (hone : ∀ k ∉ F, ∀ j ∈ F, ∀ l ∈ F,
      (closedBall (c k) (r k) ∩ closedBall (c j) (r j+η)).Nonempty →
      (closedBall (c k) (r k) ∩ closedBall (c l) (r l+η)).Nonempty → j = l)
    {y a b : ℝ} (hab : a < b)
    (ha : ∀ j ∈ F, complexCoordinateLine i y a ∉ closedBall (c j) (r j+η))
    (hb : ∀ j ∈ F, complexCoordinateLine i y b ∉ closedBall (c j) (r j+η))
    (htoll : Summable (fun j : {j : κ // j ∉ F} =>
      (Icc (transverseCoordinate i (c j)-r j) (transverseCoordinate i (c j)+r j)).indicator
        (fun _ => 2*s j) y))
    (v ρ : ℝ → ℝ) {V : Set ℝ} (hV : MeasurableSet V)
    (hi : IntegrableOn ρ (Icc a b ∩ V) volume) (hρ : ∀ x ∈ Icc a b ∩ V, 0 ≤ ρ x)
    (hpay : ∀ u w : ℝ, u ≤ w → Icc u w ⊆ Icc a b →
      (∀ x ∈ Icc u w, ∀ j ∈ F, complexCoordinateLine i y x ∉ closedBall (c j) (r j)) →
      |v w-v u| ≤ (∫ x in Icc u w ∩ V, ρ x) +
        ∑' j : {j : κ // j ∉ F},
          if ∃ x ∈ Icc u w, complexCoordinateLine i y x ∈ closedBall (c j) (r j)
          then 2*s j else 0) :
    v b-v a-
      (∑ j ∈ crossingDisks (fun j : F => axialSwap i (c j)) (fun j => r j+η) y a b,
        (v (axialChord i (c j) (r j+η) y).2-v (axialChord i (c j) (r j+η) y).1)) ≤
      (∫ x in Icc a b ∩ V, ρ x)+
        2*axialDiskToll i (fun j : {j : κ // j ∉ F} => c j) (fun j => r j) (fun j => s j) y := by
  let c' : F → ℂ := fun j => axialSwap i (c j)
  let r' : F → ℝ := fun j => r j+η
  have hr' (j : F) : 0 ≤ r' j := add_nonneg (hr j) hη.le
  obtain ⟨S⟩ := exists_sorted_crossing_chords c' r' hr'
    (axialSwap_pairwise_disjoint i _ _ hd)
    (fun j hj => ha j j.property ((horizontal_mem_swapped_disk i a y (c j) (r j+η)).mp hj))
    (fun j hj => hb j j.property ((horizontal_mem_swapped_disk i b y (c j) (r j+η)).mp hj))
  let J : {j : κ // j ∉ F} → Set ℝ := fun j => {x | complexCoordinateLine i y x ∈ closedBall (c j) (r j)}
  have ht : Summable (fun j => if (J j).Nonempty then 2*s j else 0) := by
    simpa only [axial_disk_toll_eq_hit] using htoll
  have hgap (k : Fin (S.count+1)) :
      Icc (gapsAfterHoles a b S.hole k).1 (gapsAfterHoles a b S.hole k).2 ⊆ Icc a b :=
    closed_gaps_inside S.hole (fun j => ⟨(S.inside j).1.le,(S.inside j).2.1,(S.inside j).2.2.le⟩) k
  have hp (k : Fin (S.count+1)) := hpay _ _
    (gapsAfterHoles_strict hab S.hole S.inside S.separated k).le (hgap k) (by
      intro x hx j hj hxj
      have havoid := S.closed_gap_avoids_original hr' (fun j : F => r j)
        (fun j => by dsimp [r']; linarith) k hx ⟨j,hj⟩
      exact havoid ((horizontal_mem_swapped_disk i x y (c j) (r j)).mpr hxj))
  have hbound := finite_hole_slice_payment a b S.hole (fun j => (S.inside j).2.1)
    S.monotone_first J (fun j => 2*s j) (fun j => mul_nonneg (by norm_num) (hs j)) ht
    (fun j => axial_ball_preimage_ordConnected i y (c j) (hr j)) (by
      intro k j l hj hl
      apply S.owner_injective
      apply Subtype.ext
      apply hone k k.property (S.owner j) (S.owner j).property (S.owner l) (S.owner l).property
      · obtain ⟨x,hx,hxj⟩ := hj
        refine ⟨complexCoordinateLine i y x,hx,?_⟩
        apply (horizontal_mem_swapped_disk i x y _ _).mp
        apply (mem_closedBall_iff_mem_horizontalChord _ (hr' _) (crossingDisk_line_hit (S.owner_mem j))).mpr
        simpa only [S.hole_eq] using hxj
      · obtain ⟨x,hx,hxl⟩ := hl
        refine ⟨complexCoordinateLine i y x,hx,?_⟩
        apply (horizontal_mem_swapped_disk i x y _ _).mp
        apply (mem_closedBall_iff_mem_horizontalChord _ (hr' _) (crossingDisk_line_hit (S.owner_mem l))).mpr
        simpa only [S.hole_eq] using hxl)
    v ρ (measurableSet_Icc.inter hV) hV hi hρ
    (fun k x hx => ⟨hgap k hx.1,hx.2⟩) (by
      intro k
      exact (le_abs_self _).trans (by simpa only [J,Set.nonempty_def,mem_inter_iff,mem_ofPred_eq,and_comm] using hp k))
  rw [S.sum_hole_increments] at hbound
  simpa only [c',r',axialChord,axialDiskToll,axial_disk_toll_eq_hit] using hbound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CompactScalarAxialDerivative ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem compact_scalar_axial_deriv_le {W : Set ℂ} (hW : IsOpen W)
    {b : ℂ → ℝ} {F : ℂ → ℂ} (i k : Fin 2) (y x : ℝ)
    (hx : complexCoordinateLine i y x ∈ W)
    (hF : DifferentiableAt ℂ F (complexCoordinateLine i y x))
    (hb : ∀ z ∈ W, b z = (complexPlaneCoordinates.symm (F z)) k) :
    |deriv (fun t => b (complexCoordinateLine i y t)) x| ≤
      ‖deriv F (complexCoordinateLine i y x)‖ := by
  have he : (fun t => b (complexCoordinateLine i y t)) =ᶠ[𝓝 x]
      (fun t => (complexPlaneCoordinates.symm (F (complexCoordinateLine i y t))) k) := by
    filter_upwards [((complexCoordinateLine_contDiff i y).continuous.continuousAt.preimage_mem_nhds
      (hW.mem_nhds hx))] with t ht
    exact hb _ ht
  rw [he.deriv_eq]
  exact axial_coordinate_deriv_le i k y x hF
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.IntervalCoverMeasure ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem interval_length_le_image_and_tolls {ι : Type*} [Countable ι]
    {a b : ℝ} {E N : Set ℝ} {I : ι → Set ℝ} (hN : volume N = 0)
    (hcover : uIcc a b ⊆ E ∪ N ∪ ⋃ j, I j) :
    ENNReal.ofReal |b-a| ≤ volume E + ∑' j, volume (I j) := by
  calc
    _ = volume (uIcc a b) := by
      rw [← Icc_min_max,Real.volume_Icc,max_sub_min_eq_abs,abs_sub_comm]
    _ ≤ volume (E ∪ N ∪ ⋃ j, I j) := measure_mono hcover
    _ ≤ volume (E ∪ N) + volume (⋃ j, I j) := measure_union_le _ _
    _ ≤ (volume E + volume N) + ∑' j, volume (I j) :=
      add_le_add (measure_union_le _ _) (measure_iUnion_le _)
    _ = _ := by rw [hN,add_zero]
 theorem interval_length_le_integral_and_tolls {ι : Type*} [Countable ι]
    {a b C : ℝ} {s : ι → ℝ} {E N : Set ℝ} {I : ι → Set ℝ}
    (hC : 0 ≤ C) (hs : ∀ j, 0 ≤ s j) (hsum : Summable s)
    (hN : volume N = 0) (hE : volume E ≤ ENNReal.ofReal C)
    (hI : ∀ j, volume (I j) ≤ ENNReal.ofReal (s j))
    (hcover : uIcc a b ⊆ E ∪ N ∪ ⋃ j, I j) : |b-a| ≤ C+∑' j, s j := by
  have h := interval_length_le_image_and_tolls hN hcover
  have hb : ENNReal.ofReal |b-a| ≤ ENNReal.ofReal (C+∑' j, s j) := by
    apply h.trans
    calc
      volume E + ∑' j, volume (I j) ≤ ENNReal.ofReal C + ∑' j, ENNReal.ofReal (s j) :=
        add_le_add hE (ENNReal.tsum_le_tsum hI)
      _ = ENNReal.ofReal C + ENNReal.ofReal (∑' j, s j) := by rw [ENNReal.ofReal_tsum_of_nonneg hs hsum]
      _ = _ := (ENNReal.ofReal_add hC (tsum_nonneg hs)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hC (tsum_nonneg hs))).mp hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedRelationIntermediateValue ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem closed_relation_intermediate_value
    {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {R : X → Y → Prop} (hR : IsClosed {p : X × Y | R p.1 p.2})
    (hne : ∀ x, ∃ y, R x y)
    (hfiber : ∀ x, IsPreconnected {y | R x y})
    {φ : Y → ℝ} (hφ : Continuous φ)
    {x₀ x₁ : X} {y₀ y₁ : Y} (h₀ : R x₀ y₀) (h₁ : R x₁ y₁)
    {t : ℝ} (ht₀ : φ y₀ ≤ t) (ht₁ : t ≤ φ y₁) :
    ∃ x y, R x y ∧ φ y = t := by
  by_contra hnot
  have hne_t (x : X) (y : Y) (hy : R x y) : φ y ≠ t :=
    fun he => hnot ⟨x,y,hy,he⟩
  let A := {x | ∀ y, R x y → φ y < t}
  let B := {x | ∀ y, R x y → t < φ y}
  have hopen (U : Set ℝ) (hU : IsOpen U) :
      IsOpen {x | ∀ y, R x y → φ y ∈ U} := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V,hV,hxV,hmap⟩ := closed_relation_neighborhood (K := {x}) hR (hU.preimage hφ) (by
      intro z hz y hzy
      have he := mem_singleton_iff.mp hz
      subst z
      exact hx y hzy)
    exact ⟨V,fun z hz y hzy => hmap z hz y hzy,hV,hxV (mem_singleton x)⟩
  have hA : IsOpen A := hopen (Iio t) isOpen_Iio
  have hB : IsOpen B := hopen (Ioi t) isOpen_Ioi
  have hcover : (univ : Set X) ⊆ A ∪ B := by
    intro x _
    obtain ⟨p,hp⟩ := hne x
    have hc := ((hfiber x).image φ hφ.continuousOn).ordConnected
    rcases lt_or_gt_of_ne (hne_t x p hp) with hpt | htp
    · left
      intro q hq
      apply lt_of_not_ge
      intro htq
      obtain ⟨z,hz,hzt⟩ := hc.out (mem_image_of_mem φ hp) (mem_image_of_mem φ hq) ⟨hpt.le,htq⟩
      exact hne_t x z hz hzt
    · right
      intro q hq
      apply lt_of_not_ge
      intro hqt
      obtain ⟨z,hz,hzt⟩ := hc.out (mem_image_of_mem φ hq) (mem_image_of_mem φ hp) ⟨hqt,htp.le⟩
      exact hne_t x z hz hzt
  have hdisj : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨y,hy⟩ := hne x
    exact (not_lt_of_ge (hxA y hy).le) (hxB y hy)
  rcases isPreconnected_univ.subset_or_subset hA hB hdisj hcover with ha | hb
  · exact (not_lt_of_ge ht₁) (ha (mem_univ x₁) y₁ h₁)
  · exact (not_lt_of_ge ht₀) (hb (mem_univ x₀) y₀ h₀)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedIntervalCoverage ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem targetFiber_isPreconnected (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (q : Sphere) :
    IsPreconnected (D.targetFiber q) := by
  by_cases hq : q ∈ G
  · have he : D.targetFiber q = {f q} := by
      ext p
      exact ⟨fun hp => D.componentRelation_on_domain hq hp,
        fun hp => (mem_singleton_iff.mp hp) ▸ D.componentRelation_graph hf hq⟩
    rw [he]
    exact isPreconnected_singleton
  · obtain ⟨p,_,he⟩ := D.componentRelation_source_fiber hG hf hq
    change IsPreconnected {p' | D.componentRelation q p'}
    rw [he]
    exact isPreconnected_connectedComponentIn
 theorem interval_fiber_scalar_coverage (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {γ : ℝ → Sphere} (hγ : Continuous γ)
    {φ : Sphere → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
    {pa pb : Sphere} (hpa : D.componentRelation (γ a) pa)
    (hpb : D.componentRelation (γ b) pb)
    {t : ℝ} (ht : t ∈ uIcc (φ pa) (φ pb)) :
    ∃ x ∈ Icc a b, ∃ p, D.componentRelation (γ x) p ∧ φ p = t := by
  let X := Icc a b
  let : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  let R : X → Sphere → Prop := fun x p => D.componentRelation (γ x) p
  have hR : IsClosed {p : X × Sphere | R p.1 p.2} :=
    (D.componentRelation_closed hf).preimage
      ((hγ.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hne (x : X) : ∃ p, R x p := D.targetFiber_nonempty hG hf (γ x)
  have hc (x : X) : IsPreconnected {p | R x p} := D.targetFiber_isPreconnected hG hf (γ x)
  have ha : a ∈ X := left_mem_Icc.mpr hab
  have hb : b ∈ X := right_mem_Icc.mpr hab
  have hqa : R ⟨a,ha⟩ pa := hpa
  have hqb : R ⟨b,hb⟩ pb := hpb
  rcases le_total (φ pa) (φ pb) with h | h
  · rw [uIcc_of_le h] at ht
    obtain ⟨x,p,hxp,hpt⟩ := closed_relation_intermediate_value hR hne hc hφ hqa hqb ht.1 ht.2
    exact ⟨x,x.property,p,hxp,hpt⟩
  · rw [uIcc_of_ge h] at ht
    obtain ⟨x,p,hxp,hpt⟩ := closed_relation_intermediate_value hR hne hc hφ hqb hqa ht.1 ht.2
    exact ⟨x,x.property,p,hxp,hpt⟩
 theorem interval_scalar_coverage (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {γ : ℝ → Sphere} (hγ : Continuous γ)
    {φ : Sphere → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ uIcc (φ (D.selectedTarget hG hf (γ a)))
      (φ (D.selectedTarget hG hf (γ b)))) :
    ∃ x ∈ Icc a b, ∃ p, D.componentRelation (γ x) p ∧ φ p = t :=
  D.interval_fiber_scalar_coverage hG hf hγ hφ hab
    (D.selectedTarget_mem hG hf (γ a)) (D.selectedTarget_mem hG hf (γ b)) ht
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedSliceCover ===
section
open Set Function Filter
open scoped Topology
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem scalar_slice_cover
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {φ : Sphere → ℝ} (hφ : Continuous φ)
    {a b : ℝ} (hab : a ≤ b) (F : Finset D.IndexedMatchedPair)
    (havoid : ∀ x ∈ Icc a b, ∀ j ∈ F, (γ x : Sphere) ∉ j.val.1) :
    uIcc (φ (D.selectedTarget hG.1 hf (γ a : Sphere)))
      (φ (D.selectedTarget hG.1 hf (γ b : Sphere))) ⊆
      (fun x => φ (f (γ x : Sphere))) '' {x ∈ Icc a b | (γ x : Sphere) ∈ G} ∪
      (fun x => φ (D.selectedTarget hG.1 hf (γ x : Sphere))) ''
        {x ∈ Icc a b | γ x ∈ D.commonPointPlane} ∪
      ⋃ j : {j : D.IndexedMatchedPair // j ∉ F},
        if (∃ x ∈ Icc a b, (γ x : Sphere) ∈ j.val.val.1) then φ '' j.val.val.2 else ∅ := by
  classical
  intro t ht
  obtain ⟨x,hx,p,hp,rfl⟩ := D.interval_scalar_coverage hG.1 hf
    (OnePoint.continuous_coe.comp hγ) hφ hab ht
  by_cases hxG : (γ x : Sphere) ∈ G
  · apply Or.inl
    apply Or.inl
    refine ⟨x,⟨hx,hxG⟩,?_⟩
    rw [D.componentRelation_on_domain hxG hp]
  by_cases hj : ∃ j : D.IndexedMatchedPair, (γ x : Sphere) ∈ j.val.1
  · obtain ⟨j,hxj⟩ := hj
    have hjF : j ∉ F := fun h => havoid x hx j h hxj
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨⟨j,hjF⟩,?_⟩
    rw [if_pos (show ∃ z ∈ Icc a b, (γ z : Sphere) ∈ j.val.1 from ⟨x,hx,hxj⟩)]
    refine ⟨p,?_,rfl⟩
    rw [← j.property.1.2.2 (γ x : Sphere) hxj]
    exact hp
  · apply Or.inl
    apply Or.inr
    have hxC : γ x ∈ D.commonPointPlane := ⟨hxG,fun j hj' => hj ⟨j,hj'⟩⟩
    have hsingle := (D.plane_fiber_singleton_or_indexed hG hinf hf hH hinf' (γ x)).resolve_right hj
    exact ⟨x,⟨hx,hxC⟩,congrArg φ (hsingle p hp).symm⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.OpenLineImageMeasure ===
section
open Set Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem open_line_image_measure_le (κ : Measure ℝ) [IsFiniteMeasure κ]
    {U : Set ℝ} (hU : IsOpen U) (v : ℝ → ℝ)
    (hpay : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → Icc x y ⊆ U →
      |v y-v x| ≤ κ.real (Icc x y)) : volume (v '' U) ≤ κ U := by
  classical
  let C : Set (Set ℝ) := {V | ∃ x ∈ U, V = connectedComponentIn U x}
  have hC (V : Set ℝ) (hV : V ∈ C) : IsOpen V ∧ IsConnected V ∧ V ⊆ U := by
    obtain ⟨x,hx,rfl⟩ := hV
    exact ⟨hU.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx,
      connectedComponentIn_subset U x⟩
  have hd : C.PairwiseDisjoint id := by
    rintro V ⟨x,hx,rfl⟩ W ⟨y,hy,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have hcount : C.Countable := hd.countable_of_nonempty_interior (fun V hV => by
    change (interior V).Nonempty
    rw [(hC V hV).1.interior_eq]
    exact (hC V hV).2.1.nonempty)
  let : Countable C := hcount.to_subtype
  have hpiece (V : C) : volume (v '' V.val) ≤ κ V.val := by
    apply (Real.volume_le_diam _).trans
    rw [← ofReal_measureReal]
    apply Metric.ediam_le
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [edist_dist,Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have hfwd (a b : ℝ) (ha : a ∈ V.val) (hb : b ∈ V.val) (hab : a ≤ b) :
        |v b-v a| ≤ κ.real V.val := by
      have hI : Icc a b ⊆ V.val := (hC _ V.property).2.1.isPreconnected.ordConnected.out ha hb
      exact (hpay a ((hC _ V.property).2.2 ha) b ((hC _ V.property).2.2 hb)
        hab (hI.trans (hC _ V.property).2.2)).trans (measureReal_mono hI)
    rcases le_total x y with h | h
    · simpa only [abs_sub_comm] using hfwd x y hx hy h
    · exact hfwd y x hy hx h
  have hunion : (⋃ V : C, V.val) = U := by
    apply Subset.antisymm
    · exact iUnion_subset (fun V => (hC _ V.property).2.2)
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨connectedComponentIn U x,x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  have hdp : Pairwise (Disjoint on fun V : C => V.val) := by
    intro V W hne
    exact hd V.property W.property (fun he => hne (Subtype.ext he))
  calc
    volume (v '' U) = volume (⋃ V : C, v '' V.val) := by rw [← image_iUnion,hunion]
    _ ≤ ∑' V : C, volume (v '' V.val) := measure_iUnion_le _
    _ ≤ ∑' V : C, κ V.val := ENNReal.tsum_le_tsum hpiece
    _ = κ U := by rw [← measure_iUnion hdp (fun V => (hC _ V.property).1.measurableSet),hunion]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothOpenImageMeasure ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_open_image_measure_le {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hi : IntegrableOn (fun x => |deriv f x|) U volume) :
    volume (f '' U) ≤ ENNReal.ofReal (∫ x in U, |deriv f x|) := by
  let g := U.indicator (fun x => |deriv f x|)
  have hg : Integrable g volume := (integrable_indicator_iff hU.measurableSet).mpr hi
  have hg0 (x : ℝ) : 0 ≤ g x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  let κ := volume.withDensity (fun x => ENNReal.ofReal (g x))
  let : IsFiniteMeasure κ := ⟨by
    change volume.withDensity (fun x => ENNReal.ofReal (g x)) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0)]
    exact ENNReal.ofReal_lt_top⟩
  have hκ {S : Set ℝ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
      κ S = ENNReal.ofReal (∫ x in S, |deriv f x|) := by
    rw [withDensity_apply _ hS,← ofReal_integral_eq_lintegral_ofReal hg.restrict
      (ae_restrict_of_ae (Eventually.of_forall hg0))]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact indicator_of_mem (hSU hx) _
  rw [← hκ hU.measurableSet Subset.rfl]
  apply open_line_image_measure_le κ hU f
  intro x hx y hy hxy hI
  have hd : ContinuousOn (deriv f) U := by
    have h := (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply (continuousOn_const (c := (1 : ℝ)))
    simpa only [fderiv_apply_one_eq_deriv] using h
  have hint : IntervalIntegrable (deriv f) volume x y :=
    (hd.mono (by simpa only [uIcc_of_le hxy] using hI)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ((hf.contDiffAt (hU.mem_nhds (hI (by simpa only [uIcc_of_le hxy] using ht)))).differentiableAt
      (by norm_num)).hasDerivAt) hint
  calc
    |f y-f x| = ‖∫ t in x..y, deriv f t‖ := by rw [he,Real.norm_eq_abs]
    _ ≤ ∫ t in x..y, ‖deriv f t‖ := intervalIntegral.norm_integral_le_integral_norm hxy
    _ = ∫ t in Icc x y, |deriv f t| := by
      rw [intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc]
      simp only [Real.norm_eq_abs]
    _ = κ.real (Icc x y) := by
      rw [measureReal_def,hκ measurableSet_Icc hI,ENNReal.toReal_ofReal]
      exact integral_nonneg (fun _ => abs_nonneg _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothClosedSliceImage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_closed_slice_image_measure_le {V : Set ℝ} (hV : IsOpen V)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f V) {a b : ℝ}
    (hi : IntegrableOn (fun x => |deriv f x|) (Icc a b ∩ V) volume) :
    volume (f '' (Icc a b ∩ V)) ≤
      ENNReal.ofReal (∫ x in Icc a b ∩ V, |deriv f x|) := by
  let U := Ioo a b ∩ V
  have hU : IsOpen U := isOpen_Ioo.inter hV
  have hUV : U ⊆ Icc a b ∩ V := inter_subset_inter Ioo_subset_Icc_self Subset.rfl
  have hsub : f '' (Icc a b ∩ V) ⊆ f '' U ∪ {f a, f b} := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases ha : x = a
    · subst x; exact Or.inr (by simp)
    by_cases hb : x = b
    · subst x; exact Or.inr (by simp)
    exact Or.inl ⟨x,⟨⟨lt_of_le_of_ne hx.1.1 (Ne.symm ha),
      lt_of_le_of_ne hx.1.2 hb⟩,hx.2⟩,rfl⟩
  have hnull : volume ({f a, f b} : Set ℝ) = 0 := ((finite_singleton (f b)).insert (f a)).measure_zero volume
  calc
    _ ≤ volume (f '' U ∪ {f a,f b}) := measure_mono hsub
    _ ≤ volume (f '' U) + volume ({f a,f b} : Set ℝ) := measure_union_le _ _
    _ = volume (f '' U) := by rw [hnull,add_zero]
    _ ≤ ENNReal.ofReal (∫ x in U, |deriv f x|) :=
      smooth_open_image_measure_le hU (hf.mono inter_subset_right) (hi.mono_set hUV)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (setIntegral_mono_set hi
      (Eventually.of_forall (fun _ => abs_nonneg _)) hUV.eventuallyLE)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedSliceEstimate ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem scalar_slice_estimate [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {φ : Sphere → ℝ} (hφ : Continuous φ)
    (k : Fin 2) (hcoord : ∀ p ∈ (f '' G)ᶜ,
      φ p = (complexPlaneCoordinates.symm (finiteCoord p)) k)
    {a b : ℝ} (hab : a ≤ b) (F : Finset D.IndexedMatchedPair)
    (havoid : ∀ x ∈ Icc a b, ∀ j ∈ F, (γ x : Sphere) ∉ j.val.1)
    (hnull : volume ((fun x => φ (D.selectedTarget hG.1 hf (γ x : Sphere))) ''
      {x | γ x ∈ D.commonPointPlane}) = 0)
    (hsmooth : ContDiffOn ℝ 1 (fun x => φ (f (γ x : Sphere)))
      {x | (γ x : Sphere) ∈ G})
    (hi : IntegrableOn (fun x => |deriv (fun t => φ (f (γ t : Sphere))) x|)
      (Icc a b ∩ {x | (γ x : Sphere) ∈ G}) volume)
    (hsum : Summable (fun j : {j : D.IndexedMatchedPair // j ∉ F} =>
      if ∃ x ∈ Icc a b, (γ x : Sphere) ∈ j.val.val.1 then 2*E.targetRadius j else 0)) :
    |φ (D.selectedTarget hG.1 hf (γ b : Sphere))-
        φ (D.selectedTarget hG.1 hf (γ a : Sphere))| ≤
      (∫ x in Icc a b ∩ {x | (γ x : Sphere) ∈ G},
        |deriv (fun t => φ (f (γ t : Sphere))) x|) +
      ∑' j : {j : D.IndexedMatchedPair // j ∉ F},
        if ∃ x ∈ Icc a b, (γ x : Sphere) ∈ j.val.val.1 then 2*E.targetRadius j else 0 := by
  classical
  have hV : IsOpen {x | (γ x : Sphere) ∈ G} :=
    hG.1.preimage (OnePoint.continuous_coe.comp hγ)
  apply interval_length_le_integral_and_tolls
    (I := fun j : {j : D.IndexedMatchedPair // j ∉ F} =>
      if ∃ x ∈ Icc a b, (γ x : Sphere) ∈ j.val.val.1 then φ '' j.val.val.2 else ∅)
    (integral_nonneg (fun _ => abs_nonneg _))
    (fun j => by split_ifs <;> [exact mul_nonneg (by norm_num) (E.target_nonneg j); exact le_rfl]) hsum
  · apply measure_mono_null (image_mono (inter_subset_right (s := Icc a b))) hnull
  · exact smooth_closed_slice_image_measure_le hV hsmooth hi
  · intro j
    by_cases hj : ∃ x ∈ Icc a b, (γ x : Sphere) ∈ j.val.val.1
    · simp only [if_pos hj]
      exact E.target_scalar_image_measure_le k j hcoord
    · simp only [if_neg hj,measure_empty,ENNReal.ofReal_zero,le_refl]
  · exact D.scalar_slice_cover hG hinf hf hH hinf' hγ hφ hab F havoid
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SphereScalarLineSmooth ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
include D
 theorem finite_part_contDiffOn (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty) :
    ContDiffOn ℝ ∞ (fun z : ℂ => finiteCoord (f (z : Sphere))) {z | (z : Sphere) ∈ G} := by
  apply DifferentiableOn.contDiffOn _ (hG.preimage OnePoint.continuous_coe) |>.restrict_scalars ℝ
  intro z hz
  exact (analyticAt_finite_map_of_conformal hG hf.1 hz
    (D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hz))).differentiableAt.differentiableWithinAt
 theorem sphere_scalar_line_contDiffOn
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (i : Fin 2) (y : ℝ) :
    ContDiffOn ℝ 1 (fun x => sphereFromPlaneFunction Φ (f (complexCoordinateLine i y x : Sphere)))
      {x | (complexCoordinateLine i y x : Sphere) ∈ G} := by
  have hF := D.finite_part_contDiffOn hG hinf hf hfix
  have hb := hΦ.comp_contDiffOn (complexPlaneCoordinates.symm.contDiff.comp_contDiffOn hF)
  have hl := hb.comp (complexCoordinateLine_contDiff i y).contDiffOn
    (show MapsTo (complexCoordinateLine i y) {x | (complexCoordinateLine i y x : Sphere) ∈ G}
      {z | (z : Sphere) ∈ G} from fun _ hx => hx)
  apply (hl.of_le (by simp)).congr
  intro x hx
  have hne := D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hx)
  simp only [sphereFromPlaneFunction,if_neg hne,Function.comp_apply]
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualAxialSlice ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
open scoped Classical
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_axial_slice_estimate [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hsΦ : HasCompactSupport Φ)
    {W : Set ℂ} (hW : IsOpen W) (k : Fin 2)
    (hcoord : ∀ p ∈ (f '' G)ᶜ, sphereFromPlaneFunction Φ p =
      (complexPlaneCoordinates.symm (finiteCoord p)) k)
    (hrel : ∀ z ∈ W, ∀ p, D.planeRelation z p → sphereFromPlaneFunction Φ p =
      (complexPlaneCoordinates.symm (finiteCoord p)) k)
    (i : Fin 2) (y : ℝ)
    (htrace : volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) k) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (htoll : Summable (fun j : D.IndexedMatchedPair =>
      (Icc (transverseCoordinate i (E.sourceCenter j)-E.sourceRadius j)
        (transverseCoordinate i (E.sourceCenter j)+E.sourceRadius j)).indicator
          (fun _ => 2*E.targetRadius j) y))
    {a b : ℝ} (hab : a ≤ b) (F : Finset D.IndexedMatchedPair)
    (hsegment : ∀ x ∈ Icc a b, complexCoordinateLine i y x ∈ W)
    (havoid : ∀ x ∈ Icc a b, ∀ j ∈ F, (complexCoordinateLine i y x : Sphere) ∉ j.val.1)
    (hρ : IntegrableOn (fun x => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (complexCoordinateLine i y x)‖)
      (Icc a b ∩ {x | (complexCoordinateLine i y x : Sphere) ∈ G}) volume) :
    |(complexPlaneCoordinates.symm (D.selectedPlane hG.1 hf (complexCoordinateLine i y b))) k-
      (complexPlaneCoordinates.symm (D.selectedPlane hG.1 hf (complexCoordinateLine i y a))) k| ≤
      (∫ x in Icc a b ∩ {x | (complexCoordinateLine i y x : Sphere) ∈ G},
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) (complexCoordinateLine i y x)‖) +
      ∑' j : {j : D.IndexedMatchedPair // j ∉ F},
        if ∃ x ∈ Icc a b, (complexCoordinateLine i y x : Sphere) ∈ j.val.val.1
          then 2*E.targetRadius j else 0 := by
  let φ := sphereFromPlaneFunction Φ
  let bφ := fun z : ℂ => φ (f (z : Sphere))
  let U := {x | (complexCoordinateLine i y x : Sphere) ∈ G}
  let V := Icc a b ∩ U
  have hline := (complexCoordinateLine_contDiff i y).continuous
  have hU : IsOpen U := hG.1.preimage (OnePoint.continuous_coe.comp hline)
  have hV : MeasurableSet V := measurableSet_Icc.inter hU.measurableSet
  have hsm := D.sphere_scalar_line_contDiffOn hG.1 hinf hf hfix hΦ i y
  have hmajor (x : ℝ) (hx : x ∈ V) :
      |deriv (fun t => bφ (complexCoordinateLine i y t)) x| ≤
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) (complexCoordinateLine i y x)‖ := by
    apply compact_scalar_axial_deriv_le
      (hW.inter (hG.1.preimage OnePoint.continuous_coe)) i k y x
      ⟨hsegment x hx.1,hx.2⟩
      ((analyticAt_finite_map_of_conformal hG.1 hf.1 hx.2
        (D.planeRelation_ne_infty hG.1 hinf hf hfix (D.componentRelation_graph hf hx.2))).differentiableAt)
    intro z hz
    exact hrel z hz.1 _ (D.componentRelation_graph hf hz.2)
  have hdermeas : AEStronglyMeasurable (fun x =>
      |deriv (fun t => bφ (complexCoordinateLine i y t)) x|) (volume.restrict V) :=
    ((hsm.continuousOn_deriv_of_isOpen hU le_rfl).abs.mono inter_subset_right).aestronglyMeasurable hV
  have hi : IntegrableOn (fun x => |deriv (fun t => bφ (complexCoordinateLine i y t)) x|) V volume :=
    hρ.mono' hdermeas (by
      filter_upwards [ae_restrict_mem hV] with x hx
      simpa only [Real.norm_eq_abs,abs_abs] using hmajor x hx)
  have hnull : volume ((fun x => φ (D.selectedTarget hG.1 hf (complexCoordinateLine i y x : Sphere))) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0 := by
    convert htrace using 1
    congr 1
    apply image_congr
    intro x hx
    exact hcoord _ (D.selectedTarget_outside hG.1 hf hx.1)
  have hsum : Summable (fun j : {j : D.IndexedMatchedPair // j ∉ F} =>
      if ∃ x ∈ Icc a b, (complexCoordinateLine i y x : Sphere) ∈ j.val.val.1
        then 2*E.targetRadius j else 0) := by
    have h := (segment_disk_tolls_summable i E.sourceCenter E.sourceRadius E.targetRadius
      E.target_nonneg htoll a b).subtype (fun j => j ∉ F)
    have heq : (fun j : {j : D.IndexedMatchedPair // j ∉ F} =>
        if ∃ x ∈ Icc a b, (complexCoordinateLine i y x : Sphere) ∈ j.val.val.1
          then 2*E.targetRadius j else 0) =
      ((fun j =>
        if ∃ x ∈ Icc a b, complexCoordinateLine i y x ∈ Metric.closedBall (E.sourceCenter j) (E.sourceRadius j)
          then 2*E.targetRadius j else 0) ∘ Subtype.val) := by
      funext j
      simp only [Function.comp_apply, E.source_eq, mem_image, OnePoint.coe_injective.eq_iff, exists_eq_right]
    rw [heq]; exact h
  have hslice := D.scalar_slice_estimate E hG hinf hf hH hinf' hline
    (smooth_compact_sphere_scalar hΦ hsΦ).1 k hcoord hab F havoid hnull hsm hi hsum
  have ha := hrel _ (hsegment a (left_mem_Icc.mpr hab)) _ (D.selectedTarget_mem hG.1 hf _)
  have hb := hrel _ (hsegment b (right_mem_Icc.mpr hab)) _ (D.selectedTarget_mem hG.1 hf _)
  rw [ha,hb] at hslice
  exact hslice.trans (add_le_add (setIntegral_mono_on hi hρ hV hmajor) le_rfl)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactRelationCoordinateTest ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem compact_relation_image (hf : IsConformalEquivalence f G (f '' G))
    {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {p : Sphere | ∃ z ∈ K, D.planeRelation z p} := by
  have h := ((hK.prod (isCompact_univ : IsCompact (univ : Set Sphere))).inter_right
    (D.planeRelation_closed hf)).image continuous_snd
  convert h using 1
  ext p
  simp only [mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,Prod.exists]
  constructor
  · rintro ⟨z,hz,hr⟩
    exact ⟨z,p,⟨hz,hr⟩,rfl⟩
  · rintro ⟨z,q,⟨hz,hr⟩,rfl⟩
    exact ⟨z,hz,hr⟩
 theorem exists_compact_relation_coordinate_test
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsOpen (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {K : Set ℂ} (hK : IsCompact K) (k : Fin 2) :
    ∃ Φ : EuclideanPlane → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      (∀ p ∈ (f '' G)ᶜ, sphereFromPlaneFunction Φ p =
        (complexPlaneCoordinates.symm (finiteCoord p)) k) ∧
      ∀ z ∈ K, ∀ p, D.planeRelation z p → sphereFromPlaneFunction Φ p =
        (complexPlaneCoordinates.symm (finiteCoord p)) k := by
  let L : Set Sphere := {p | ∃ z ∈ K, D.planeRelation z p} ∪ (f '' G)ᶜ
  have hL : IsClosed L := (D.compact_relation_image hf hK).isClosed.union hH.isClosed_compl
  have hLinf : OnePoint.infty ∉ L := by
    rintro (⟨z,_,hz⟩ | hz)
    · exact D.planeRelation_ne_infty hG hinf hf hfix hz rfl
    · exact hz hinf'
  obtain ⟨Φ,hΦ,hs,hcoord⟩ := exists_smooth_compact_coordinate_test hL.isOpen_compl hLinf k
  have hc (p : Sphere) (hp : p ∈ L) : sphereFromPlaneFunction Φ p =
      (complexPlaneCoordinates.symm (finiteCoord p)) k := by
    cases p using OnePoint.rec with
    | infty => exact (hLinf hp).elim
    | coe z => simpa only [finiteCoord_coe] using hcoord z (not_not.mpr hp)
  exact ⟨Φ,hΦ,hs,fun p hp => hc p (Or.inr hp),fun z hz p hr => hc p (Or.inl ⟨z,hz,hr⟩)⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialSlicesFromTrace ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
open scoped Classical
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem axial_slices_of_trace [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (R : ℝ) (i k : Fin 2) (y : ℝ)
    (htrace : volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) k) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (htoll : Summable (fun j : D.IndexedMatchedPair =>
      (Icc (transverseCoordinate i (E.sourceCenter j)-E.sourceRadius j)
        (transverseCoordinate i (E.sourceCenter j)+E.sourceRadius j)).indicator
          (fun _ => 2*E.targetRadius j) y))
    (hρ : IntegrableOn (fun x => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (complexCoordinateLine i y x)‖)
      {x | (complexCoordinateLine i y x : Sphere) ∈ G ∧ complexCoordinateLine i y x ∈ ball 0 R} volume) :
    ∀ a b : ℝ, a ≤ b → ∀ F : Finset D.IndexedMatchedPair,
      (∀ x ∈ Icc a b, complexCoordinateLine i y x ∈ ball 0 R) →
      (∀ x ∈ Icc a b, ∀ j ∈ F, (complexCoordinateLine i y x : Sphere) ∉ j.val.1) →
      |(complexPlaneCoordinates.symm (D.selectedPlane hG.1 hf (complexCoordinateLine i y b))) k-
        (complexPlaneCoordinates.symm (D.selectedPlane hG.1 hf (complexCoordinateLine i y a))) k| ≤
        (∫ x in Icc a b ∩ {x | (complexCoordinateLine i y x : Sphere) ∈ G},
          ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) (complexCoordinateLine i y x)‖) +
        ∑' j : {j : D.IndexedMatchedPair // j ∉ F},
          if ∃ x ∈ Icc a b, (complexCoordinateLine i y x : Sphere) ∈ j.val.val.1
            then 2*E.targetRadius j else 0 := by
  obtain ⟨Φ,hΦ,hsΦ,hcoord,hrel⟩ := D.exists_compact_relation_coordinate_test hG.1 hinf hf hfix
    hH.1 hinf' (isCompact_closedBall (0 : ℂ) R) k
  intro a b hab F hseg havoid
  exact D.actual_axial_slice_estimate E hG hinf hf hfix hH hinf' hΦ hsΦ isOpen_ball k
    hcoord (fun z hz => hrel z (ball_subset_closedBall hz)) i y htrace htoll hab F hseg havoid
    (hρ.mono_set (fun x hx => ⟨hx.2,hseg x hx.1⟩))
end MatchedConformalEnds
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Topology.ActualFiniteDiskSlice ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_finite_disk_slice [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    (R : ℝ) (i k : Fin 2) (y : ℝ)
    (htrace : volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) k) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (htoll : Summable (fun j : D.IndexedMatchedPair =>
      (Icc (transverseCoordinate i (E.sourceCenter j)-E.sourceRadius j)
        (transverseCoordinate i (E.sourceCenter j)+E.sourceRadius j)).indicator
          (fun _ => 2*E.targetRadius j) y))
    (hρ : IntegrableOn (fun x => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (complexCoordinateLine i y x)‖)
      {x | (complexCoordinateLine i y x : Sphere) ∈ G ∧ complexCoordinateLine i y x ∈ ball 0 R} volume)
    (F : Finset D.IndexedMatchedPair) {η : ℝ} (hη : 0 < η)
    (hd : Pairwise (Disjoint on fun j : F => closedBall (E.sourceCenter j) (E.sourceRadius j+η)))
    (hone : ∀ l ∉ F, ∀ j ∈ F, ∀ m ∈ F,
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter j) (E.sourceRadius j+η)).Nonempty →
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter m) (E.sourceRadius m+η)).Nonempty → j = m)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ x ∈ Icc a b, complexCoordinateLine i y x ∈ ball 0 R)
    (ha : ∀ j ∈ F, complexCoordinateLine i y a ∉ closedBall (E.sourceCenter j) (E.sourceRadius j+η))
    (hb : ∀ j ∈ F, complexCoordinateLine i y b ∉ closedBall (E.sourceCenter j) (E.sourceRadius j+η)) :
    let v := fun x => (complexPlaneCoordinates.symm (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) k
    v b-v a-
      (∑ j ∈ crossingDisks (fun j : F => axialSwap i (E.sourceCenter j))
          (fun j => E.sourceRadius j+η) y a b,
        (v (axialChord i (E.sourceCenter j) (E.sourceRadius j+η) y).2-
          v (axialChord i (E.sourceCenter j) (E.sourceRadius j+η) y).1)) ≤
      (∫ x in Icc a b ∩ {x | (complexCoordinateLine i y x : Sphere) ∈ G},
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) (complexCoordinateLine i y x)‖)+
        2*axialDiskToll i (fun j : {j : D.IndexedMatchedPair // j ∉ F} => E.sourceCenter j)
          (fun j => E.sourceRadius j) (fun j => E.targetRadius j) y := by
  dsimp only
  have hmem (j : D.IndexedMatchedPair) (z : ℂ) :
      (z : Sphere) ∈ j.val.1 ↔ z ∈ closedBall (E.sourceCenter j) (E.sourceRadius j) := by
    rw [E.source_eq j]
    constructor
    · rintro ⟨w,hw,he⟩
      exact OnePoint.coe_injective he ▸ hw
    · exact mem_image_of_mem _
  apply finite_disk_slice_payment i E.sourceCenter E.sourceRadius E.targetRadius
    E.source_nonneg E.target_nonneg F hη hd hone hab ha hb
  · exact htoll.comp_injective Subtype.val_injective
  · exact hG.1.measurableSet.preimage (OnePoint.continuous_coe.comp (complexCoordinateLine_contDiff i y).continuous).measurable
  · exact hρ.mono_set (fun x hx => ⟨hx.2,hseg x hx.1⟩)
  · exact fun _ _ => norm_nonneg _
  · intro u w huw hsub havoid
    have hp := D.axial_slices_of_trace E hG hinf hf hfix hH hinf' R i k y htrace htoll hρ u w huw F
      (fun x hx => hseg x (hsub hx)) (by
        intro x hx j hj hxj
        exact havoid x hx j hj ((hmem j _).mp hxj))
    simpa only [hmem] using hp
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualEnclosedCircleSlice ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_enclosed_circle_slice [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {R W : ℝ} (hR : 0 < R) (hRW : R < W) (i : Fin 2) (y : ℝ) (hy : y ∈ Ioo (-R) R)
    (htrace : volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) i) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (htoll : Summable (fun j : D.IndexedMatchedPair =>
      (Icc (transverseCoordinate i (E.sourceCenter j)-E.sourceRadius j)
        (transverseCoordinate i (E.sourceCenter j)+E.sourceRadius j)).indicator
          (fun _ => 2*E.targetRadius j) y))
    (hρ : IntegrableOn (fun x => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere)))
        (complexCoordinateLine i y x)‖)
      {x | (complexCoordinateLine i y x : Sphere) ∈ G ∧ complexCoordinateLine i y x ∈ ball 0 W} volume)
    (F : Finset D.IndexedMatchedPair) {η : ℝ} (hη : 0 < η)
    (hd : Pairwise (Disjoint on fun j : F => closedBall (E.sourceCenter j) (E.sourceRadius j+η)))
    (hin : ∀ j ∈ F, closedBall (E.sourceCenter j) (E.sourceRadius j+η) ⊆ ball 0 R)
    (hone : ∀ l ∉ F, ∀ j ∈ F, ∀ m ∈ F,
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter j) (E.sourceRadius j+η)).Nonempty →
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter m) (E.sourceRadius m+η)).Nonempty → j = m) :
    axialBandIncrement i (D.selectedPlane hG.1 hf) 0 R y-
      (∑ j : F, axialBandIncrement i (D.selectedPlane hG.1 hf)
        (E.sourceCenter j) (E.sourceRadius j+η) y) ≤
      (∫ x, ({z : ℂ | (z : Sphere) ∈ G} ∩ closedBall 0 R).indicator
        (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖) (complexCoordinateLine i y x))+
        2*axialDiskToll i (fun j : {j : D.IndexedMatchedPair // j ∉ F} => E.sourceCenter j)
          (fun j => E.sourceRadius j) (fun j => E.targetRadius j) y := by
  let a := (axialChord i 0 R y).1
  let b := (axialChord i 0 R y).2
  have hy' : y ∈ Icc (-R) R := Ioo_subset_Icc_self hy
  have hab : a < b := horizontalChord_strict _ (by simpa [axialSwap] using hy)
  have houter (x : ℝ) (hx : x ∈ Icc a b) : complexCoordinateLine i y x ∈ closedBall 0 R :=
    (mem_closedBall_iff_mem_axialChord i 0 hR.le (by simpa [transverseCoordinate] using hy')).mpr hx
  have hend (right : Bool) : dist (complexCoordinateLine i y (if right then b else a)) 0 = R :=
    axialChord_endpoint_dist i 0 hR.le (by simpa [transverseCoordinate] using hy') right
  have ha : ∀ j ∈ F, complexCoordinateLine i y a ∉ closedBall (E.sourceCenter j) (E.sourceRadius j+η) := by
    intro j hj hx
    have hn := hin j hj hx
    have he := hend false
    simp only [Bool.false_eq_true,ite_false] at he
    exact (not_lt_of_ge he.ge) hn
  have hb : ∀ j ∈ F, complexCoordinateLine i y b ∉ closedBall (E.sourceCenter j) (E.sourceRadius j+η) := by
    intro j hj hx
    have hn := hin j hj hx
    have he := hend true
    simp only [ite_true] at he
    exact (not_lt_of_ge he.ge) hn
  have h := D.actual_finite_disk_slice E hG hinf hf hfix hH hinf' W i i y htrace htoll hρ F hη hd hone hab
    (fun x hx => (closedBall_subset_ball hRW) (houter x hx)) ha hb
  change axialCircleIncrement i (D.selectedPlane hG.1 hf) 0 R y-
    (∑ j ∈ crossingDisks (fun j : F => axialSwap i (E.sourceCenter j)) (fun j => E.sourceRadius j+η) y a b,
      axialCircleIncrement i (D.selectedPlane hG.1 hf) (E.sourceCenter j) (E.sourceRadius j+η) y) ≤ _ at h
  rw [enclosed_crossing_sum (κ := F) i (D.selectedPlane hG.1 hf)
    (fun j => E.sourceCenter j) (fun j => E.sourceRadius j+η) hR.le hy'
    (fun j => (hin j j.property).trans ball_subset_closedBall)] at h
  have he := axial_closed_disk_integral i y hR.le hy'
    (U := {z : ℂ | (z : Sphere) ∈ G})
    (hG.1.preimage OnePoint.continuous_coe).measurableSet
    (fun z : ℂ => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
  change (∫ x in Icc a b ∩ {x | (complexCoordinateLine i y x : Sphere) ∈ G},
    ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) (complexCoordinateLine i y x)‖) = _ at he
  rw [he] at h
  have hout : axialBandIncrement i (D.selectedPlane hG.1 hf) 0 R y =
      axialCircleIncrement i (D.selectedPlane hG.1 hf) 0 R y := by
    apply indicator_of_mem
    simpa [transverseCoordinate] using hy'
  rwa [← hout] at h
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.AxialLineIntegral ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def axialPlaneHomeomorph (i : Fin 2) : (ℝ × ℝ) ≃ₜ ℂ :=
    if i = 0 then (Homeomorph.prodComm ℝ ℝ).trans Complex.equivRealProdCLM.symm.toHomeomorph
    else Complex.equivRealProdCLM.symm.toHomeomorph
 theorem axialPlaneHomeomorph_apply (i : Fin 2) (p : ℝ × ℝ) :
    axialPlaneHomeomorph i p = complexCoordinateLine i p.1 p.2 := by
  unfold axialPlaneHomeomorph complexCoordinateLine realCoordinateLine
  split <;> rfl
 theorem complexCoordinatePlane_measurePreserving (i : Fin 2) :
    MeasurePreserving (axialPlaneHomeomorph i) (volume.prod volume) volume := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
    (realCoordinatePlane_measurePreserving i)
  have heq : (axialPlaneHomeomorph i : ℝ × ℝ → ℂ) =
      Complex.measurableEquivRealProd.symm ∘ (fun p : ℝ × ℝ => realCoordinateLine i p.1 p.2) :=
    funext (axialPlaneHomeomorph_apply i)
  rw [heq]; exact h
 theorem integral_axial_slices {ρ : ℂ → ℝ} (hρ : Integrable ρ) (i : Fin 2) :
    (∀ᵐ y ∂volume, Integrable (fun x => ρ (complexCoordinateLine i y x)) volume) ∧
    Integrable (fun y => ∫ x, ρ (complexCoordinateLine i y x)) volume ∧
    (∫ y, ∫ x, ρ (complexCoordinateLine i y x)) = ∫ z, ρ z := by
  have hp : Integrable (fun p : ℝ × ℝ => ρ (axialPlaneHomeomorph i p)) (volume.prod volume) :=
    (complexCoordinatePlane_measurePreserving i).integrable_comp_of_integrable hρ
  simp_rw [axialPlaneHomeomorph_apply] at hp
  refine ⟨hp.prod_right_ae,hp.integral_prod_left,?_⟩
  calc
    _ = ∫ p : ℝ × ℝ, ρ (axialPlaneHomeomorph i p) ∂volume.prod volume := by
      simpa only [axialPlaneHomeomorph_apply] using (integral_prod _ hp).symm
    _ = _ := (complexCoordinatePlane_measurePreserving i).integral_comp
      (axialPlaneHomeomorph i).toMeasurableEquiv.measurableEmbedding ρ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.EnclosedFluxIntegration ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem enclosed_band_subset (i : Fin 2) (c : ℂ) (r R : ℝ)
    (hin : closedBall c r ⊆ ball 0 R) :
    Icc (transverseCoordinate i c-r) (transverseCoordinate i c+r) ⊆ Ioo (-R) R := by
  intro y hy
  obtain ⟨x,hx⟩ := (complexCoordinateLine_meets_closedBall i y c r).mpr hy
  have hb : ‖complexCoordinateLine i y x‖ < R := by
    simpa only [mem_ball,dist_zero_right] using hin hx
  have ht : |y| ≤ ‖complexCoordinateLine i y x‖ := by
    simpa [transverseCoordinate] using complexCoordinateLine_transverse_le i y x 0
  exact abs_lt.mp (ht.trans_lt hb)
 theorem enclosed_flux_integration {κ : Type*} [Fintype κ]
    (i : Fin 2) {F : ℂ → ℂ} (hF : Measurable F) (c : κ → ℂ) (r : κ → ℝ)
    {R B : ℝ} (hR : 0 ≤ R) (hr : ∀ j, 0 ≤ r j) (hB : 0 ≤ B)
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖F z‖ ≤ B)
    (hin : ∀ j, closedBall (c j) (r j) ⊆ ball 0 R)
    {q : ℂ → ℝ} (hq : Integrable q volume) (hq0 : ∀ z, 0 ≤ q z)
    {T : ℝ → ℝ} {C : ℝ} (hT : Integrable T volume) (hT0 : ∀ y, 0 ≤ T y)
    (hTC : (∫ y, T y) ≤ C)
    (hslice : ∀ᵐ y ∂volume, y ∈ Ioo (-R) R →
      axialBandIncrement i F 0 R y-(∑ j, axialBandIncrement i F (c j) (r j) y) ≤
        (∫ x, q (complexCoordinateLine i y x))+2*T y) :
    axialCircleFlux i F 0 R-(∑ j, axialCircleFlux i F (c j) (r j)) ≤ (∫ z, q z)+2*C := by
  have ho := axialBandIncrement_integrable hF i 0 hR hB hb
  have hi (j : κ) := axialBandIncrement_integrable hF i (c j) (hr j) hB
    (fun z hz => hb z (ball_subset_closedBall (hin j hz)))
  have hs : Integrable (fun y => ∑ j, axialBandIncrement i F (c j) (r j) y) volume :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hq' := integral_axial_slices hq i
  have ha : ∀ᵐ y ∂volume,
      axialBandIncrement i F 0 R y-(∑ j, axialBandIncrement i F (c j) (r j) y) ≤
        (∫ x, q (complexCoordinateLine i y x))+2*T y := by
    filter_upwards [hslice,volume.ae_ne (-R),volume.ae_ne R] with y hy hm hp
    by_cases h : y ∈ Ioo (-R) R
    · exact hy h
    · have hn : y ∉ Icc (-R) R := by
        rintro ⟨hl,hu⟩
        exact h ⟨lt_of_le_of_ne hl (Ne.symm hm),lt_of_le_of_ne hu hp⟩
      have hz : axialBandIncrement i F 0 R y = 0 := by
        apply indicator_of_notMem
        simpa [transverseCoordinate] using hn
      have hzj (j : κ) : axialBandIncrement i F (c j) (r j) y = 0 := by
        apply indicator_of_notMem
        exact fun hj => h (enclosed_band_subset i (c j) (r j) R (hin j) hj)
      simp only [hz,hzj,Finset.sum_const_zero,sub_zero]
      exact add_nonneg (integral_nonneg (fun x => hq0 _)) (mul_nonneg (by norm_num) (hT0 y))
  have h := integral_mono_ae (ho.sub hs) (hq'.2.1.add (hT.const_mul 2)) ha
  dsimp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub ho hs,integral_finsetSum _ (fun j _ => hi j),
    integral_add hq'.2.1 (hT.const_mul 2),integral_const_mul,hq'.2.2,
    integral_axialBandIncrement i F 0 hR] at h
  simp_rw [integral_axialBandIncrement i F _ (hr _)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTC (by norm_num : (0 : ℝ) ≤ 2)))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.IntegrableAxialRestriction ===
section
open Set Function Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem integrable_axial_restriction_ae {U : Set ℂ} (hU : MeasurableSet U)
    {q : ℂ → ℝ} (hq : IntegrableOn q U volume) (i : Fin 2) :
    ∀ᵐ y ∂volume, IntegrableOn (fun x => q (complexCoordinateLine i y x))
      {x | complexCoordinateLine i y x ∈ U} volume := by
  have hi : Integrable (U.indicator q) volume := (integrable_indicator_iff hU).mpr hq
  filter_upwards [(integral_axial_slices hi i).1] with y hy
  apply (integrable_indicator_iff
    (hU.preimage (complexCoordinateLine_contDiff i y).continuous.measurable)).mp
  have heq : (complexCoordinateLine i y ⁻¹' U).indicator (fun x => q (complexCoordinateLine i y x)) =
      fun x => U.indicator q (complexCoordinateLine i y x) := by
    funext x; by_cases h : complexCoordinateLine i y x ∈ U <;> simp [h]
  rw [heq]; exact hy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualAxialCircleFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
open scoped Classical
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_axial_circle_flux [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {R W : ℝ} (hR : 0 < R) (hRW : R < W) (i : Fin 2)
    (htrace : ∀ᵐ y ∂volume, volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) i) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (hρ : IntegrableOn (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
      ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 W) volume)
    (F : Finset D.IndexedMatchedPair) {η : ℝ} (hη : 0 < η)
    (hd : Pairwise (Disjoint on fun j : F => closedBall (E.sourceCenter j) (E.sourceRadius j+η)))
    (hin : ∀ j ∈ F, closedBall (E.sourceCenter j) (E.sourceRadius j+η) ⊆ ball 0 R)
    (hone : ∀ l ∉ F, ∀ j ∈ F, ∀ m ∈ F,
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter j) (E.sourceRadius j+η)).Nonempty →
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter m) (E.sourceRadius m+η)).Nonempty → j = m) :
    axialCircleFlux i (D.selectedPlane hG.1 hf) 0 R-
      (∑ j : F, axialCircleFlux i (D.selectedPlane hG.1 hf)
        (E.sourceCenter j) (E.sourceRadius j+η)) ≤
      (∫ z in {z : ℂ | (z : Sphere) ∈ G} ∩ closedBall 0 R,
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)+
        8*∑' j : {j : D.IndexedMatchedPair // j ∉ F}, E.sourceRadius j*E.targetRadius j := by
  let U : Set ℂ := {z | (z : Sphere) ∈ G}
  let q := (U ∩ closedBall 0 R).indicator
    (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
  have hU : MeasurableSet U := (hG.1.preimage OnePoint.continuous_coe).measurableSet
  have hq : Integrable q volume := (integrable_indicator_iff (hU.inter measurableSet_closedBall)).mpr
    (hρ.mono_set (inter_subset_inter_right U (closedBall_subset_ball hRW)))
  obtain ⟨B,hB,hbound⟩ := D.selectedPlane_bounded_on_compact hG.1 hinf hf hfix
    (isCompact_closedBall (0 : ℂ) R)
  have ht := axialDiskToll_integrable i
    (fun j : {j : D.IndexedMatchedPair // j ∉ F} => E.sourceCenter j)
    (fun j => E.sourceRadius j) (fun j => E.targetRadius j)
    (fun j => E.source_nonneg j) (fun j => E.target_nonneg j)
    (E.source_summable.comp_injective Subtype.val_injective)
    (E.target_summable.comp_injective Subtype.val_injective)
  have h := enclosed_flux_integration i
    (D.selectedPlane_measurable E hG hinf hf hfix hH hinf')
    (fun j : F => E.sourceCenter j) (fun j => E.sourceRadius j+η)
    hR.le (fun j => add_nonneg (E.source_nonneg j) hη.le) hB.le
    (fun z hz => (hbound z hz).le) (fun j => hin j j.property) hq
    (fun z => indicator_nonneg (fun z _ => norm_nonneg _) z) ht.1
    (fun y => tsum_nonneg (fun j => indicator_nonneg
      (fun _ _ => mul_nonneg (by norm_num) (E.target_nonneg j)) y)) ht.2 (by
      filter_upwards [htrace,
        axial_disk_tolls_summable_ae i E.sourceCenter E.sourceRadius E.targetRadius
          E.source_nonneg E.target_nonneg E.source_summable E.target_summable,
        integrable_axial_restriction_ae (hU.inter measurableSet_ball) hρ i] with y htrace htoll hline
      intro hy
      exact D.actual_enclosed_circle_slice E hG hinf hf hfix hH hinf' hR hRW i y hy
        htrace htoll hline F hη hd hin hone)
  dsimp only [q] at h
  rw [integral_indicator (hU.inter measurableSet_closedBall)] at h
  convert h using 1
  ring
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualFiniteCircleFlux ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_finite_circle_flux [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {R W : ℝ} (hR : 0 < R) (hRW : R < W)
    (htrace : ∀ i : Fin 2, ∀ᵐ y ∂volume, volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) i) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (hρ : IntegrableOn (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
      ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 W) volume)
    (F : Finset D.IndexedMatchedPair) {η : ℝ} (hη : 0 < η)
    (hd : Pairwise (Disjoint on fun j : F => closedBall (E.sourceCenter j) (E.sourceRadius j+η)))
    (hin : ∀ j ∈ F, closedBall (E.sourceCenter j) (E.sourceRadius j+η) ⊆ ball 0 R)
    (hone : ∀ l ∉ F, ∀ j ∈ F, ∀ m ∈ F,
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter j) (E.sourceRadius j+η)).Nonempty →
      (closedBall (E.sourceCenter l) (E.sourceRadius l) ∩
        closedBall (E.sourceCenter m) (E.sourceRadius m+η)).Nonempty → j = m) :
    quadrantFlux (D.selectedPlane hG.1 hf) 0 R ≤
      2*(∫ z in {z : ℂ | (z : Sphere) ∈ G} ∩ closedBall 0 R,
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)+
      (∑ j : F, quadrantFlux (D.selectedPlane hG.1 hf) (E.sourceCenter j) (E.sourceRadius j+η))+
      16*∑' j : {j : D.IndexedMatchedPair // j ∉ F}, E.sourceRadius j*E.targetRadius j := by
  have h0 := D.actual_axial_circle_flux E hG hinf hf hfix hH hinf' hR hRW 0 (htrace 0) hρ F hη hd hin hone
  have h1 := D.actual_axial_circle_flux E hG hinf hf hfix hH hinf' hR hRW 1 (htrace 1) hρ F hη hd hin hone
  have hm := D.selectedPlane_measurable E hG hinf hf hfix hH hinf'
  obtain ⟨B,hB,hbound⟩ := D.selectedPlane_bounded_on_compact hG.1 hinf hf hfix
    (isCompact_closedBall (0 : ℂ) R)
  have hout := axialCircleFlux_add hm 0 hR.le hB.le (fun z hz => (hbound z hz).le)
  have hinflux (j : F) := axialCircleFlux_add hm (E.sourceCenter j)
    (add_nonneg (E.source_nonneg j) hη.le) hB.le
    (fun z hz => (hbound z (ball_subset_closedBall (hin j j.property hz))).le)
  have hsum : (∑ j : F, axialCircleFlux 0 (D.selectedPlane hG.1 hf) (E.sourceCenter j) (E.sourceRadius j+η))+
      (∑ j : F, axialCircleFlux 1 (D.selectedPlane hG.1 hf) (E.sourceCenter j) (E.sourceRadius j+η)) =
      ∑ j : F, quadrantFlux (D.selectedPlane hG.1 hf) (E.sourceCenter j) (E.sourceRadius j+η) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hinflux j)
  linarith
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FinitePositiveMinimum ===
section
noncomputable section
namespace CircleDomainRigidity
 theorem finite_positive_lower_bound {ι : Type*} [Fintype ι]
    (δ : ι → ℝ) (hδ : ∀ j, 0 < δ j) : ∃ ε > 0, ∀ j, ε ≤ δ j := by
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨S.min' hS,?_,?_⟩
  · have hm := Finset.min'_mem S hS
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨j,_,he⟩ := Finset.mem_image.mp he
      rw [← he]
      exact hδ j
  · intro j
    exact Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.FiniteInnerFluxLimit ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem finite_inner_quadrantFlux_limiting_bound (E : D.MatchedRoundDisks) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (F : Finset D.IndexedMatchedPair)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ ∈ Ioc (0 : ℝ) δ,
      (∑ j : F, quadrantFlux (D.selectedPlane hG hf) (E.sourceCenter j) (E.sourceRadius j+ρ)) ≤
        2*Real.pi*(∑ j ∈ F, E.sourceRadius j*E.targetRadius j)+ε := by
  classical
  have he : 0 < ε/((F.card : ℝ)+1) := div_pos hε (by positivity)
  have hj (j : F) := D.indexed_quadrantFlux_limiting_bound E hG hf j he
  choose δ hδ hbound using hj
  obtain ⟨η,hη,hηδ⟩ := finite_positive_lower_bound δ hδ
  refine ⟨η,hη,?_⟩
  intro ρ hρ
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound j ρ ⟨hρ.1,hρ.2.trans (hηδ j)⟩)
  have hbase : (∑ j : F, 2*Real.pi*E.sourceRadius j*E.targetRadius j) =
      2*Real.pi*(∑ j ∈ F, E.sourceRadius j*E.targetRadius j) := by
    have heq : (∑ j : F, E.sourceRadius j*E.targetRadius j) =
        ∑ j ∈ F, E.sourceRadius j*E.targetRadius j :=
      (Finset.sum_subtype F (by simp) (fun j => E.sourceRadius j*E.targetRadius j)).symm
    simp only [mul_assoc,← Finset.mul_sum,heq]
  have herr : (F.card : ℝ)*(ε/((F.card : ℝ)+1)) ≤ ε := by
    have hd : 0 < (F.card : ℝ)+1 := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    nlinarith
  rw [Finset.sum_add_distrib,hbase] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hs
  exact hs.trans (add_le_add le_rfl herr)
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ClosedDiskIntegral ===
section
open Set Function Filter MeasureTheory Metric
noncomputable section
namespace CircleDomainRigidity
 theorem integral_inter_closedBall_eq_ball (U : Set ℂ) (c : ℂ) (r : ℝ) (q : ℂ → ℝ) :
    (∫ z in U ∩ closedBall c r, q z) = ∫ z in U ∩ ball c r, q z := by
  apply setIntegral_congr_set
  filter_upwards [(measure_eq_zero_iff_ae_notMem).mp (Measure.addHaar_sphere volume c r)] with z hz
  apply propext
  have hne : dist z c ≠ r := hz
  exact and_congr_right (fun _ => ⟨fun h => lt_of_le_of_ne (mem_closedBall.mp h) hne, fun h => mem_closedBall.mpr (mem_ball.mp h).le⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteTailDiskSeparation ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem finite_large_square_summable_radii {ι : Type*} {r : ι → ℝ}
    (hr : ∀ j, 0 ≤ r j) (hs : Summable (fun j => r j^2)) {ε : ℝ} (hε : 0 < ε) :
    {j | ε ≤ r j}.Finite := by
  have he : ∀ᶠ j in cofinite, r j^2 < ε^2 :=
    hs.tendsto_cofinite_zero (Iio_mem_nhds (sq_pos_of_pos hε))
  have hf := mem_cofinite.mp he
  apply hf.subset
  intro j hj
  change ¬ r j^2 < ε^2
  exact not_lt.mpr ((sq_le_sq₀ hε.le (hr j)).mpr hj)
 theorem dist_centers_le_of_closedBall_inter {c d : ℂ} {r s : ℝ}
    (h : (closedBall c r ∩ closedBall d s).Nonempty) : dist c d ≤ r+s := by
  obtain ⟨x,hx,hx'⟩ := h
  exact (dist_triangle c x d).trans (add_le_add (by simpa only [dist_comm,mem_closedBall] using hx) hx')
 theorem exists_finite_tail_disk_separation {ι : Type*}
    (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hd : Pairwise (Disjoint on fun j => closedBall (c j) (r j)))
    (hs : Summable (fun j => r j^2)) (F : Finset ι) :
    ∃ ε > 0, ∀ ρ ∈ Ioc (0 : ℝ) ε,
      Pairwise (Disjoint on fun j : F => closedBall (c j) (r j+ρ)) ∧
      ∀ k ∉ F, ∀ i ∈ F, ∀ j ∈ F,
        (closedBall (c k) (r k) ∩ closedBall (c i) (r i+ρ)).Nonempty →
        (closedBall (c k) (r k) ∩ closedBall (c j) (r j+ρ)).Nonempty → i = j := by
  classical
  obtain ⟨δ,hδ,hδprop⟩ := exists_common_round_hole_offset
    (fun j : F => c j) (fun j : F => r j) (fun j => hr j)
    (fun i j hij => hd (fun he => hij (Subtype.ext he))) isOpen_univ
    (fun _ => subset_univ _)
  let B := (finite_large_square_summable_radii hr hs (show 0 < δ/4 by positivity)).toFinset
  let T := F ∪ B
  obtain ⟨η,hη,hηprop⟩ := exists_common_round_hole_offset
    (fun j : T => c j) (fun j : T => r j) (fun j => hr j)
    (fun i j hij => hd (fun he => hij (Subtype.ext he))) isOpen_univ
    (fun _ => subset_univ _)
  refine ⟨min (δ/4) η,lt_min (by positivity) hη,?_⟩
  intro ρ hρ
  have hρδ : ρ ≤ δ/4 := hρ.2.trans (min_le_left _ _)
  have hρη : ρ ≤ η := hρ.2.trans (min_le_right _ _)
  have hpair := (hδprop δ ⟨hδ,le_rfl⟩).2
  refine ⟨?_,?_⟩
  · intro i j hij
    exact (hpair hij).mono
      (closedBall_subset_closedBall (by linarith))
      (closedBall_subset_closedBall (by linarith))
  · intro k hk i hi j hj hki hkj
    by_contra hij
    by_cases hkB : k ∈ B
    · have hkT : k ∈ T := Finset.mem_union_right F hkB
      have hiT : i ∈ T := Finset.mem_union_left B hi
      have hki' : (⟨k,hkT⟩ : T) ≠ ⟨i,hiT⟩ := by
        intro he
        have hki : k = i := congrArg Subtype.val he
        exact hk (hki.symm ▸ hi)
      have hdis : Disjoint (closedBall (c k) (r k)) (closedBall (c i) (r i+ρ)) :=
        ((hηprop ρ ⟨hρ.1,hρη⟩).2 hki').mono_left
          (closedBall_subset_closedBall (le_add_of_nonneg_right hρ.1.le))
      exact Set.disjoint_left.mp hdis hki.choose_spec.1 hki.choose_spec.2
    · have hsmall : r k < δ/4 := by
        have hn : ¬ δ/4 ≤ r k := by simpa only [B,Set.Finite.mem_toFinset,mem_ofPred_eq] using hkB
        exact lt_of_not_ge hn
      have hdij := (disjoint_closedBall_closedBall_iff
        (add_nonneg (hr i) hδ.le) (add_nonneg (hr j) hδ.le)).mp
        (hpair (show (⟨i,hi⟩ : F) ≠ ⟨j,hj⟩ from fun he => hij (congrArg Subtype.val he)))
      have hdi := dist_centers_le_of_closedBall_inter hki
      have hdj := dist_centers_le_of_closedBall_inter hkj
      have htri := dist_triangle (c i) (c k) (c j)
      rw [dist_comm (c i) (c k)] at htri
      linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ActualFiniteFluxLimit ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem actual_finite_flux_of_trace [Countable D.IndexedMatchedPair]
    (E : D.MatchedRoundDisks) (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (hH : IsCircleDomain (f '' G)) (hinf' : OnePoint.infty ∈ f '' G)
    {R W : ℝ} (hR : 0 < R) (hRW : R < W)
    (htrace : ∀ i : Fin 2, ∀ᵐ y ∂volume, volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) i) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0)
    (hρ : IntegrableOn (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
      ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 W) volume)
    (hcontain : ∀ j, closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ ball 0 R)
    (F : Finset D.IndexedMatchedPair) :
    quadrantFlux (D.selectedPlane hG.1 hf) 0 R ≤
      2*(∫ z in {z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R,
        ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)+
      2*Real.pi*(∑ j ∈ F, E.sourceRadius j*E.targetRadius j)+
      16*∑' j : {j : D.IndexedMatchedPair // j ∉ F}, E.sourceRadius j*E.targetRadius j := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ₁,hδ₁,hsep⟩ := exists_finite_tail_disk_separation E.sourceCenter E.sourceRadius
    E.source_nonneg E.source_disjoint E.source_summable F
  obtain ⟨δ₂,hδ₂,hbox⟩ := exists_common_round_hole_offset
    (fun j : F => E.sourceCenter j) (fun j => E.sourceRadius j) (fun j => E.source_nonneg j)
    (fun j k hjk => E.source_disjoint (fun he => hjk (Subtype.ext he))) isOpen_ball
    (fun j => hcontain j)
  obtain ⟨δ₃,hδ₃,hinner⟩ := D.finite_inner_quadrantFlux_limiting_bound E hG.1 hf F hε
  let η := min δ₁ (min δ₂ δ₃)
  have hη : 0 < η := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hη₁ : η ≤ δ₁ := min_le_left _ _
  have hη₂ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hd,hone⟩ := hsep η ⟨hη,hη₁⟩
  have hin (j : D.IndexedMatchedPair) (hj : j ∈ F) := (hbox η ⟨hη,hη₂⟩).1 ⟨j,hj⟩
  have h := D.actual_finite_circle_flux E hG hinf hf hfix hH hinf' hR hRW htrace hρ F hη hd hin hone
  rw [integral_inter_closedBall_eq_ball] at h
  have hi := hinner η ⟨hη,hη₃⟩
  linarith
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.FluxLimit ===
section
open Filter
open scoped Topology
namespace CircleDomainRigidity
theorem tendsto_mixed_radius_tail {ι : Type*} {r s : ι → ℝ}
    (hr : Summable (fun j => r j ^ 2)) (hs : Summable (fun j => s j ^ 2)) :
    Tendsto (fun F : Finset ι => ∑' j : {j // j ∉ F}, r j * s j)
      atTop (𝓝 0) := by
  have hsum := LengthArea.summable_mul_of_squares hr hs
  have hpartial : Tendsto (fun F : Finset ι => ∑ j ∈ F, r j * s j)
      atTop (𝓝 (∑' j, r j * s j)) := hsum.hasSum
  have htail : Tendsto
      (fun F : Finset ι => (∑' j, r j * s j) - ∑ j ∈ F, r j * s j)
      atTop (𝓝 ((∑' j, r j * s j) - ∑' j, r j * s j)) :=
    tendsto_const_nhds.sub hpartial
  convert htail using 1
  · funext F
    have hsplit := hsum.sum_add_tsum_subtype_compl F
    linarith
  · simp
theorem limiting_flux_of_finite_hole_estimates {ι : Type*} {r s : ι → ℝ}
    {A I : ℝ} (hr : Summable (fun j => r j ^ 2))
    (hs : Summable (fun j => s j ^ 2))
    (hfinite : ∀ F : Finset ι, 2 * A ≤ 2 * I +
      2 * Real.pi * (∑ j ∈ F, r j * s j) +
      16 * (∑' j : {j // j ∉ F}, r j * s j)) :
    2 * A ≤ 2 * I + 2 * Real.pi * (∑' j, r j * s j) := by
  have hsum := LengthArea.summable_mul_of_squares hr hs
  have hpartial : Tendsto (fun F : Finset ι => ∑ j ∈ F, r j * s j)
      atTop (𝓝 (∑' j, r j * s j)) := hsum.hasSum
  have htail := tendsto_mixed_radius_tail hr hs
  have hlimit : Tendsto
      (fun F : Finset ι => 2 * I + 2 * Real.pi * (∑ j ∈ F, r j * s j) +
        16 * (∑' j : {j // j ∉ F}, r j * s j)) atTop
      (𝓝 (2 * I + 2 * Real.pi * (∑' j, r j * s j) + 16 * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hpartial)).add
      (tendsto_const_nhds.mul htail)
  have hle := ge_of_tendsto hlimit (Filter.Eventually.of_forall hfinite)
  simpa using hle
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.GeometricRigidity ===
section
open MeasureTheory Set Metric Filter Bornology Function
open scoped Topology
namespace CircleDomainRigidity
theorem identity_of_disk_geometry_and_target_flux {ι : Type*} [Countable ι]
    {f : ℂ → ℂ} {D : Set ℂ} (centers : ι → ℂ) (r s : ι → ℝ) (R : ℝ)
    (hD : IsOpen D) (hconn : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hDinf : IsBounded Dᶜ)
    (hnorm : Tendsto (fun z : ℂ => f z - z) (cobounded ℂ) (𝓝 0))
    (hR : 0 ≤ R) (hr : ∀ j, 0 ≤ r j)
    (hWne : (D ∩ ball 0 R).Nonempty)
    (hpair : Pairwise (Disjoint on fun j => ball (centers j) (r j)))
    (hdisj : ∀ j, Disjoint D (ball (centers j) (r j)))
    (hcontain : ∀ j, ball (centers j) (r j) ⊆ ball 0 R)
    (hi : Integrable (fun z => ‖deriv f z‖) (volume.restrict (D ∩ ball 0 R)))
    (hi2 : Integrable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict (D ∩ ball 0 R)))
    (hs : Summable (fun j => s j ^ 2))
    (htarget : (∫ z in D ∩ ball 0 R, ‖deriv f z‖ ^ 2) +
      Real.pi * (∑' j, s j ^ 2) ≤ Real.pi * R ^ 2)
    (hflux : 2 * (Real.pi * R ^ 2) ≤
      2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∀ z ∈ D, f z = z) ∧ (∀ j, r j = s j) := by
  have hrSum : Summable (fun j => r j ^ 2) :=
    summable_radii_sq centers r R hr hpair hcontain
  have hsourceReal : (volume (D ∩ ball 0 R)).toReal +
      Real.pi * (∑' j, r j ^ 2) ≤ Real.pi * R ^ 2 :=
    sourceArea_real_le centers r R hr hR hpair
      (fun j => (hdisj j).mono_left inter_subset_left)
      inter_subset_right hcontain
  have hsource : (∫ _ in D ∩ ball 0 R, (1 : ℝ)) +
      Real.pi * (∑' j, r j ^ 2) ≤ Real.pi * R ^ 2 := by
    simpa [measureReal_def] using hsourceReal
  exact LengthArea.identity_of_length_area_estimates hD hconn hf hDinf hnorm
    (hD.inter isOpen_ball) hWne (isBounded_ball.subset inter_subset_right)
    inter_subset_left hi hi2 hrSum hs hsource htarget hflux
theorem identity_of_disk_geometry_exterior_area_and_flux
    {ι : Type*} [Countable ι] {f : ℂ → ℂ} {D : Set ℂ}
    (sourceCenters targetCenters : ι → ℂ) (r s : ι → ℝ) (R : ℝ)
    (hD : IsOpen D) (hconn : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hinj : InjOn f D)
    (hExterior : (closedBall (0 : ℂ) R)ᶜ ⊆ D)
    (hnorm : Tendsto (fun z : ℂ => f z - z) (cobounded ℂ) (𝓝 0))
    (hR : 0 ≤ R) (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hWne : (D ∩ ball 0 R).Nonempty)
    (hSourcePair : Pairwise (Disjoint on fun j => ball (sourceCenters j) (r j)))
    (hSourceDisj : ∀ j, Disjoint D (ball (sourceCenters j) (r j)))
    (hSourceContain : ∀ j, ball (sourceCenters j) (r j) ⊆ ball 0 R)
    (hTargetPair : Pairwise (Disjoint on fun j => ball (targetCenters j) (s j)))
    (hTargetDisj : ∀ j, Disjoint (f '' D) (ball (targetCenters j) (s j)))
    (harea : ExteriorOmittedAreaBound f R)
    (hflux : 2 * (Real.pi * R ^ 2) ≤
      2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑' j, r j * s j)) :
    (∀ z ∈ D, f z = z) ∧ (∀ j, r j = s j) := by
  obtain ⟨hsSum, hi2, htarget⟩ := targetArea_of_exterior_area_bound
    targetCenters s R hD hf hinj hExterior hs hTargetPair hTargetDisj harea
  have hbounded : IsBounded (D ∩ ball (0 : ℂ) R) :=
    isBounded_ball.subset inter_subset_right
  have hi := integrable_norm_deriv_of_sq hD hf
    (hD.inter isOpen_ball).measurableSet hbounded inter_subset_left hi2
  have hDinf : IsBounded Dᶜ :=
    isBounded_closedBall.subset (compl_subset_comm.mp hExterior)
  exact identity_of_disk_geometry_and_target_flux sourceCenters r s R hD hconn hf
    hDinf hnorm hR hr hWne hSourcePair hSourceDisj hSourceContain
    hi hi2 hsSum htarget hflux
theorem identity_of_disk_geometry_exterior_area_and_finite_flux
    {ι : Type*} [Countable ι] {f : ℂ → ℂ} {D : Set ℂ}
    (sourceCenters targetCenters : ι → ℂ) (r s : ι → ℝ) (R : ℝ)
    (hD : IsOpen D) (hconn : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hinj : InjOn f D)
    (hExterior : (closedBall (0 : ℂ) R)ᶜ ⊆ D)
    (hnorm : Tendsto (fun z : ℂ => f z - z) (cobounded ℂ) (𝓝 0))
    (hR : 0 ≤ R) (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hWne : (D ∩ ball 0 R).Nonempty)
    (hSourcePair : Pairwise (Disjoint on fun j => ball (sourceCenters j) (r j)))
    (hSourceDisj : ∀ j, Disjoint D (ball (sourceCenters j) (r j)))
    (hSourceContain : ∀ j, ball (sourceCenters j) (r j) ⊆ ball 0 R)
    (hTargetPair : Pairwise (Disjoint on fun j => ball (targetCenters j) (s j)))
    (hTargetDisj : ∀ j, Disjoint (f '' D) (ball (targetCenters j) (s j)))
    (harea : ExteriorOmittedAreaBound f R)
    (hfinite : ∀ F : Finset ι, 2 * (Real.pi * R ^ 2) ≤
      2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
      2 * Real.pi * (∑ j ∈ F, r j * s j) +
      16 * (∑' j : {j // j ∉ F}, r j * s j)) :
    (∀ z ∈ D, f z = z) ∧ (∀ j, r j = s j) := by
  have hrSum := summable_radii_sq sourceCenters r R hr hSourcePair hSourceContain
  have hsSum := (targetArea_of_exterior_area_bound
    targetCenters s R hD hf hinj hExterior hs hTargetPair hTargetDisj harea).1
  have hflux := limiting_flux_of_finite_hole_estimates hrSum hsSum hfinite
  exact identity_of_disk_geometry_exterior_area_and_flux
    sourceCenters targetCenters r s R hD hconn hf hinj hExterior hnorm hR hr hs
    hWne hSourcePair hSourceDisj hSourceContain hTargetPair hTargetDisj harea hflux
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ActualLocalIntegrability ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
include D
 theorem finite_part_differentiableOn (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty) :
    DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f (z : Sphere))) {z | (z : Sphere) ∈ G} := by
  intro z hz
  exact (analyticAt_finite_map_of_conformal hG hf.1 hz
    (D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hz))).differentiableAt.differentiableWithinAt
 theorem selectedPlane_eq_finite_part (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) {z : ℂ} (hz : (z : Sphere) ∈ G) :
    D.selectedPlane hG hf z = finiteCoord (f (z : Sphere)) :=
  congrArg finiteCoord (D.componentRelation_on_domain hz (D.selectedTarget_mem hG hf _))
 theorem finite_part_injOn (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty) :
    InjOn (fun z : ℂ => finiteCoord (f (z : Sphere))) {z | (z : Sphere) ∈ G} := by
  intro x hx y hy hxy
  have hfx := D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hx)
  have hfy := D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hy)
  apply OnePoint.coe_injective
  apply hf.bijOn.injOn hx hy
  exact (CannonMobius.coe_coordinate hfx).symm.trans
    ((congrArg ((↑) : ℂ → Sphere) hxy).trans (CannonMobius.coe_coordinate hfy))
 theorem actual_local_derivative_integrable (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty) (R : ℝ) :
    IntegrableOn (fun z => ‖deriv (fun z : ℂ => finiteCoord (f (z : Sphere))) z‖)
      ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R) volume := by
  let U : Set ℂ := {z | (z : Sphere) ∈ G}
  have hU : IsOpen U := hG.preimage OnePoint.continuous_coe
  have hd := D.finite_part_differentiableOn hG hinf hf hfix
  obtain ⟨B,hB,hbound⟩ := D.selectedPlane_bounded_on_compact hG hinf hf hfix
    (isCompact_closedBall (0 : ℂ) R)
  have himage : (fun z : ℂ => finiteCoord (f (z : Sphere))) '' (U ∩ ball 0 R) ⊆ ball 0 B := by
    rintro w ⟨z,hz,rfl⟩
    rw [mem_ball,dist_zero_right]
    dsimp only
    rw [← D.selectedPlane_eq_finite_part hG hf hz.1]
    exact hbound z (ball_subset_closedBall hz.2)
  have hsq := integrable_norm_deriv_sq_of_image_area_finite (hU.inter isOpen_ball).measurableSet
    (fun z hz => (hd z hz.1).differentiableAt (hU.mem_nhds hz.1))
    ((D.finite_part_injOn hG hinf hf hfix).mono inter_subset_left)
    (ne_of_lt ((measure_mono himage).trans_lt measure_ball_lt_top))
  exact integrable_norm_deriv_of_sq hU hd (hU.inter isOpen_ball).measurableSet
    (isBounded_ball.subset inter_subset_right) inter_subset_left hsq
 theorem exists_source_containment_radius (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) :
    ∃ R > 0, ∀ j, closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ ball 0 R := by
  obtain ⟨R,hR,hbound⟩ := ((OnePoint.isOpen_iff_of_mem hinf).mp hG).2.isBounded.exists_pos_norm_lt
  refine ⟨R,hR,?_⟩
  intro j z hz
  rw [mem_ball,dist_zero_right]
  apply hbound
  change (z : Sphere) ∈ Gᶜ
  have hm : (z : Sphere) ∈ j.val.1 := by
    rw [E.source_eq j]
    exact mem_image_of_mem _ hz
  rw [j.property.1.1.eq_component_of_mem hm] at hm
  exact connectedComponentIn_subset _ _ hm
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedDiskDomainGeometry ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem MatchedRoundDisks.source_disjoint_domain (E : D.MatchedRoundDisks) (j : D.IndexedMatchedPair) :
    Disjoint {z : ℂ | (z : Sphere) ∈ G} (ball (E.sourceCenter j) (E.sourceRadius j)) := by
  apply disjoint_left.mpr
  intro z hz hzb
  have hm : (z : Sphere) ∈ j.val.1 := by rw [E.source_eq j]; exact mem_image_of_mem _ (ball_subset_closedBall hzb)
  rw [j.property.1.1.eq_component_of_mem hm] at hm
  exact (connectedComponentIn_subset _ _ hm) hz
 theorem MatchedRoundDisks.target_disjoint_image (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hfix : f OnePoint.infty = OnePoint.infty)
    (j : D.IndexedMatchedPair) :
    Disjoint ((fun z : ℂ => finiteCoord (f (z : Sphere))) '' {z : ℂ | (z : Sphere) ∈ G})
      (ball (E.targetCenter j) (E.targetRadius j)) := by
  apply disjoint_left.mpr
  rintro w ⟨z,hz,rfl⟩ hw
  have hfinite := D.planeRelation_ne_infty hG hinf hf hfix (D.componentRelation_graph hf hz)
  have hm : (finiteCoord (f (z : Sphere)) : Sphere) ∈ j.val.2 := by
    rw [E.target_eq j]
    exact mem_image_of_mem _ (ball_subset_closedBall hw)
  have he : (finiteCoord (f (z : Sphere)) : Sphere) = f (z : Sphere) :=
    CannonMobius.coe_coordinate hfinite
  rw [he] at hm
  rw [j.property.1.2.1.eq_component_of_mem hm] at hm
  exact (connectedComponentIn_subset _ _ hm) (mem_image_of_mem f hz)
 theorem finite_domain_exterior_radius (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) :
    ∃ R > 0, ∀ z : ℂ, (z : Sphere) ∉ G → ‖z‖ < R := by
  exact ((OnePoint.isOpen_iff_of_mem hinf).mp hG).2.isBounded.exists_pos_norm_lt
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuarterCircleAverage ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem quadrantPoint_true_true (r θ : ℝ) :
    quadrantPoint 0 r true true θ = circleMap 0 r θ := by
  apply Complex.ext <;> simp [quadrantPoint,quadrantNormal,quadrantSign,circleMap_zero_re,circleMap_zero_im]
 theorem quadrantPoint_false_true (r θ : ℝ) :
    quadrantPoint 0 r false true θ = circleMap 0 r (Real.pi-θ) := by
  apply Complex.ext <;> simp [quadrantPoint,quadrantNormal,quadrantSign,circleMap_zero_re,circleMap_zero_im]
 theorem quadrantPoint_false_false (r θ : ℝ) :
    quadrantPoint 0 r false false θ = circleMap 0 r (Real.pi+θ) := by
  apply Complex.ext <;> simp [quadrantPoint,quadrantNormal,quadrantSign,circleMap_zero_re,circleMap_zero_im,
    Real.cos_add,Real.sin_add]
 theorem quadrantPoint_true_false (r θ : ℝ) :
    quadrantPoint 0 r true false θ = circleMap 0 r (2*Real.pi-θ) := by
  apply Complex.ext <;> simp [quadrantPoint,quadrantNormal,quadrantSign,circleMap_zero_re,circleMap_zero_im,
    Real.cos_two_pi_sub,Real.sin_two_pi_sub]
 theorem integral_four_quadrants {H : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hH : ContinuousOn H (closedBall 0 r)) :
    (∫ θ in (0 : ℝ)..(Real.pi/2), ∑ s : Bool, ∑ t : Bool, H (quadrantPoint 0 r s t θ)) =
      ∫ θ in (0 : ℝ)..(2*Real.pi), H (circleMap 0 r θ) := by
  let f := fun θ => H (circleMap 0 r θ)
  have hf : Continuous f := hH.comp_continuous (continuous_circleMap 0 r) (by
    intro θ
    simp only [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hr,le_refl])
  have e (θ : ℝ) : (∑ s : Bool, ∑ t : Bool, H (quadrantPoint 0 r s t θ)) =
      f θ+f (Real.pi-θ)+f (Real.pi+θ)+f (2*Real.pi-θ) := by
    simp only [Fintype.sum_bool,quadrantPoint_false_false,quadrantPoint_false_true,
      quadrantPoint_true_false,quadrantPoint_true_true]
    dsimp only [f]
    abel
  have h1 : IntervalIntegrable f volume 0 (Real.pi/2) := hf.intervalIntegrable (0 : ℝ) (Real.pi/2)
  have h2 : IntervalIntegrable (fun θ => f (Real.pi-θ)) volume 0 (Real.pi/2) := (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable (0 : ℝ) (Real.pi/2)
  have h3 : IntervalIntegrable (fun θ => f (Real.pi+θ)) volume 0 (Real.pi/2) := (hf.comp (continuous_const.add continuous_id)).intervalIntegrable (0 : ℝ) (Real.pi/2)
  have h4 : IntervalIntegrable (fun θ => f (2*Real.pi-θ)) volume 0 (Real.pi/2) := (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable (0 : ℝ) (Real.pi/2)
  have e2 : (∫ θ in (0 : ℝ)..(Real.pi/2), f (Real.pi-θ)) =
      ∫ θ in (Real.pi/2)..Real.pi, f θ := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have e3 : (∫ θ in (0 : ℝ)..(Real.pi/2), f (Real.pi+θ)) =
      ∫ θ in Real.pi..(3*Real.pi/2), f θ := by
    rw [intervalIntegral.integral_comp_add_left]
    congr 1 <;> ring
  have e4 : (∫ θ in (0 : ℝ)..(Real.pi/2), f (2*Real.pi-θ)) =
      ∫ θ in (3*Real.pi/2)..(2*Real.pi), f θ := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2,e2,e3,e4,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalQuadrantGeometry ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem star_quadrantNormal (s t : Bool) (θ : ℝ) :
    star (quadrantNormal s t θ) = quadrantNormal s (!t) θ := by
  cases t <;> apply Complex.ext <;> simp [quadrantNormal,quadrantSign]
 theorem inverse_quadrantPoint (r : ℝ) (s t : Bool) (θ : ℝ) :
    (quadrantPoint 0 r s t θ)⁻¹ = quadrantPoint 0 r⁻¹ s (!t) θ := by
  simp only [quadrantPoint,zero_add,mul_inv_rev,Complex.inv_eq_conj (quadrantNormal_norm s t θ),
    ← Complex.ofReal_inv]
  rw [show starRingEnd ℂ (quadrantNormal s t θ) = star (quadrantNormal s t θ) from rfl,
    star_quadrantNormal,mul_comm]
 theorem principal_quadrant_density {F H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (he : ∀ z : ℂ, z ≠ 0 → H z⁻¹ = z⁻¹*F z) (θ : ℝ) :
    r*(∑ s : Bool, ∑ t : Bool,
      (F (quadrantPoint 0 r s t θ)*star (quadrantNormal s t θ)).re) =
      r^2*(∑ s : Bool, ∑ t : Bool, H (quadrantPoint 0 r⁻¹ s t θ)).re := by
  have hpoint (s t : Bool) :
      F (quadrantPoint 0 r s t θ)*star (quadrantNormal s t θ) =
        (r : ℂ)*H (quadrantPoint 0 r⁻¹ s (!t) θ) := by
    have hn : quadrantPoint 0 r s t θ ≠ 0 := by
      intro h
      have hh := quadrantPoint_dist 0 r s t θ
      rw [h,dist_self,abs_of_pos hr] at hh
      exact hr.ne' hh.symm
    rw [← inverse_quadrantPoint,he _ hn]
    simp only [quadrantPoint,zero_add,mul_inv_rev,
      Complex.inv_eq_conj (quadrantNormal_norm s t θ)]
    rw [← Complex.ofReal_inv]
    change F ((r : ℂ)*quadrantNormal s t θ)*star (quadrantNormal s t θ) =
      (r : ℂ)*(star (quadrantNormal s t θ)*(r⁻¹ : ℝ)*F ((r : ℂ)*quadrantNormal s t θ))
    rw [Complex.ofReal_inv]
    field_simp [show (r : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hr.ne']
  simp_rw [hpoint]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ← Finset.mul_sum]
  simp only [Fintype.sum_bool,Bool.not_false,Bool.not_true,Complex.add_re]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalQuadrantMean ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principal_quadrantFlux_of_inverse_mean {F H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : ContinuousOn H (closedBall 0 r⁻¹))
    (hmean : Real.circleAverage H 0 r⁻¹ = 1)
    (he : ∀ z : ℂ, z ≠ 0 → H z⁻¹ = z⁻¹*F z) :
    quadrantFlux F 0 r = 2*Real.pi*r^2 := by
  have hQ (s t : Bool) : Continuous (fun θ => H (quadrantPoint 0 r⁻¹ s t θ)) := by
    apply hH.comp_continuous
    · change Continuous (fun θ => (0 : ℂ)+(r⁻¹ : ℝ)*Complex.equivRealProdCLM.symm
        (quadrantSign s*Real.cos θ,quadrantSign t*Real.sin θ))
      fun_prop
    · intro θ
      rw [mem_closedBall,quadrantPoint_dist,abs_of_pos (inv_pos.mpr hr)]
  have hi : IntervalIntegrable (fun θ => ∑ s : Bool, ∑ t : Bool,
      H (quadrantPoint 0 r⁻¹ s t θ)) volume 0 (Real.pi/2) :=
    (continuous_finsetSum _ (fun s _ => continuous_finsetSum _ (fun t _ => hQ s t))).intervalIntegrable _ _
  have hRe := Complex.reCLM.intervalIntegral_comp_comm hi
  have hmeanR := congrArg Complex.re hmean
  simp only [Real.circleAverage_def,Complex.smul_re,smul_eq_mul,Complex.one_re] at hmeanR
  have hπ : (2 : ℝ)*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hval : (∫ θ in (0 : ℝ)..(2*Real.pi), H (circleMap 0 r⁻¹ θ)).re = 2*Real.pi := by
    apply mul_left_cancel₀ (inv_ne_zero hπ)
    simpa only [inv_mul_cancel₀ hπ] using hmeanR
  calc
    quadrantFlux F 0 r = r^2*(∫ θ in (0 : ℝ)..(Real.pi/2),
        (∑ s : Bool, ∑ t : Bool, H (quadrantPoint 0 r⁻¹ s t θ)).re) := by
      unfold quadrantFlux
      simp_rw [principal_quadrant_density hr he]
      rw [intervalIntegral.integral_const_mul]
    _ = r^2*(∫ θ in (0 : ℝ)..(Real.pi/2),
        ∑ s : Bool, ∑ t : Bool, H (quadrantPoint 0 r⁻¹ s t θ)).re := by
      exact congrArg (fun x : ℝ => r^2*x) hRe
    _ = r^2*(∫ θ in (0 : ℝ)..(2*Real.pi), H (circleMap 0 r⁻¹ θ)).re := by
      rw [integral_four_quadrants (inv_nonneg.mpr hr.le) hH]
    _ = 2*Real.pi*r^2 := by rw [hval]; ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalOuterFlux ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def principalInverseMean (F : ℂ → ℂ) (w : ℂ) : ℂ :=
    1+w*invertedPrincipalRemainder F w
 theorem principalInverseMean_eq {F : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    principalInverseMean F z⁻¹ = z⁻¹*F z := by
  simp only [principalInverseMean,invertedPrincipalRemainder,
    Function.update_of_ne (inv_ne_zero hz),inv_inv]
  field_simp
  ring
 theorem eventually_principal_quadrantFlux {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (hnorm : Tendsto (fun z => F z-z) (cobounded ℂ) (𝓝 0)) :
    ∃ R₀ > 0, ∀ R ≥ R₀, quadrantFlux F 0 R = 2*Real.pi*R^2 := by
  have hH : AnalyticAt ℂ (principalInverseMean F) 0 :=
    analyticAt_const.add (analyticAt_id.mul (invertedPrincipalRemainder_analytic hF hnorm))
  obtain ⟨δ,hδ,hδH⟩ := hH.exists_ball_analyticOnNhd
  refine ⟨max 1 (δ⁻¹+1),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro R hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hRδ : δ⁻¹ < R := by have := (le_max_right 1 (δ⁻¹+1)).trans hR; linarith
  have hinv : R⁻¹ < δ := (inv_lt_comm₀ hRp hδ).mpr hRδ
  have hA : AnalyticOnNhd ℂ (principalInverseMean F) (closedBall 0 R⁻¹) :=
    hδH.mono (closedBall_subset_ball hinv)
  have hc := hA.continuousOn
  have hd : DiffContOnCl ℂ (principalInverseMean F) (ball 0 |R⁻¹|) := by
    rw [abs_of_pos (inv_pos.mpr hRp)]
    exact DiffContOnCl.mk_ball (hA.differentiableOn.mono ball_subset_closedBall) hc
  have hm : Real.circleAverage (principalInverseMean F) 0 R⁻¹ = 1 := by
    simpa only [principalInverseMean,zero_mul,add_zero] using hd.circleAverage
  exact principal_quadrantFlux_of_inverse_mean hRp hc hm (fun _ hz => principalInverseMean_eq hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedPrincipalFlux ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem selected_principal_quadrantFlux (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hnorm : IsPrincipalNormalized f) :
    ∃ R₀ > 0, ∀ R ≥ R₀, quadrantFlux (D.selectedPlane hG hf) 0 R = 2*Real.pi*R^2 := by
  obtain ⟨A,hA,hbound⟩ := finite_domain_exterior_radius hG hinf
  have hmem : ∀ᶠ (z : ℂ) in cobounded ℂ, (z : Sphere) ∈ G := by
    have hm := OnePoint.tendsto_coe_infty (hG.mem_nhds hinf)
    change {z : ℂ | (z : Sphere) ∈ G} ∈ cobounded ℂ
    rw [Metric.cobounded_eq_cocompact]
    rw [coclosedCompact_eq_cocompact] at hm
    exact hm
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ (fun z : ℂ => finiteCoord (f (z : Sphere))) z := by
    filter_upwards [hmem] with z hz
    exact (analyticAt_finite_map_of_conformal hG hf.1 hz
      (D.planeRelation_ne_infty hG hinf hf hnorm.1 (D.componentRelation_graph hf hz))).differentiableAt
  obtain ⟨B,hB,hflux⟩ := eventually_principal_quadrantFlux hd (principal_remainder_tendsto_zero hnorm.2)
  refine ⟨max B (A+1),lt_of_lt_of_le hB (le_max_left _ _),?_⟩
  intro R hR
  have hRA : A < R := by have := (le_max_right B (A+1)).trans hR; linarith
  have hRp : 0 < R := hA.trans hRA
  have hepoint (s t : Bool) (θ : ℝ) :
      D.selectedPlane hG hf (quadrantPoint 0 R s t θ) =
        finiteCoord (f (quadrantPoint 0 R s t θ : Sphere)) := by
    apply D.selectedPlane_eq_finite_part hG hf
    by_contra hz
    have hn := quadrantPoint_dist 0 R s t θ
    rw [dist_zero_right,abs_of_pos hRp] at hn
    have hb := hbound _ hz
    rw [hn] at hb
    exact (not_lt_of_ge hRA.le) hb
  have he : quadrantFlux (D.selectedPlane hG hf) 0 R =
      quadrantFlux (fun z : ℂ => finiteCoord (f (z : Sphere))) 0 R := by
    unfold quadrantFlux
    simp_rw [hepoint]
  exact he.trans (hflux R ((le_max_left _ _).trans hR))
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ExteriorOmittedAreaInput ===
section
open Set Filter Function Metric Bornology Asymptotics
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def ExteriorOmittedAreaTheorem : Prop :=
    ∀ (F : ℂ → ℂ) (R : ℝ), 0 < R →
      DifferentiableOn ℂ F (closedBall (0 : ℂ) R)ᶜ →
      InjOn F (closedBall (0 : ℂ) R)ᶜ →
      (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹) → ExteriorOmittedAreaBound F R
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.NormalizedRigidityFromTrace ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem normalized_identity_of_trace [Countable D.IndexedMatchedPair]
    (harea : ExteriorOmittedAreaTheorem) (E : D.MatchedRoundDisks)
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hnorm : IsPrincipalNormalized f)
    (hH : IsCircleDomain (f '' G))
    (htrace : ∀ i : Fin 2, ∀ᵐ y ∂volume, volume ((fun x => (complexPlaneCoordinates.symm
      (D.selectedPlane hG.1 hf (complexCoordinateLine i y x))) i) ''
      {x | complexCoordinateLine i y x ∈ D.commonPointPlane}) = 0) :
    ∀ p ∈ G, f p = p := by
  classical
  let U : Set ℂ := {z | (z : Sphere) ∈ G}
  let F : ℂ → ℂ := fun z => finiteCoord (f (z : Sphere))
  have hU : IsOpen U := hG.1.preimage OnePoint.continuous_coe
  obtain ⟨hUc,hUb⟩ := finite_part_connected_unbounded hG.2.1.isPreconnected
    (mem_interior_iff_mem_nhds.mpr (hG.1.mem_nhds hinf))
  have hUne : U.Nonempty := by
    by_contra h
    have he : U = ∅ := not_nonempty_iff_eq_empty.mp h
    apply hUb
    change IsBounded U
    rw [he]
    exact isBounded_empty
  obtain ⟨z₀,hz₀⟩ := hUne
  obtain ⟨A,hA,hAbound⟩ := finite_domain_exterior_radius hG.1 hinf
  obtain ⟨B,_,hBflux⟩ := D.selected_principal_quadrantFlux hG.1 hinf hf hnorm
  let R := max A (max B (‖z₀‖+1))
  have hAR : A ≤ R := le_max_left _ _
  have hBR : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hzR : ‖z₀‖ < R := by
    have h := (le_max_right B (‖z₀‖+1)).trans (le_max_right A (max B (‖z₀‖+1)))
    linarith
  have hR : 0 < R := hA.trans_le hAR
  have hExt : (closedBall (0 : ℂ) R)ᶜ ⊆ U := by
    intro z hz
    by_contra hg
    have hb := hAbound z hg
    have hz' : R < ‖z‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hz
    linarith
  have hcontain (j : D.IndexedMatchedPair) : closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ ball 0 R := by
    intro z hz
    have hm : (z : Sphere) ∈ j.val.1 := by rw [E.source_eq j]; exact mem_image_of_mem _ hz
    rw [j.property.1.1.eq_component_of_mem hm] at hm
    have hb := hAbound z (connectedComponentIn_subset _ _ hm)
    rw [mem_ball,dist_zero_right]
    exact hb.trans_le hAR
  have hd := D.finite_part_differentiableOn hG.1 hinf hf hnorm.1
  have hi := D.finite_part_injOn hG.1 hinf hf hnorm.1
  have hareaR := harea F R hR (hd.mono hExt) (hi.mono hExt) hnorm.2
  have hinf' : OnePoint.infty ∈ f '' G := hnorm.1 ▸ mem_image_of_mem f hinf
  obtain ⟨hid,_⟩ := identity_of_disk_geometry_exterior_area_and_finite_flux
    E.sourceCenter E.targetCenter E.sourceRadius E.targetRadius R hU hUc hd hi hExt
    (principal_remainder_tendsto_zero hnorm.2) hR.le E.source_nonneg E.target_nonneg
    ⟨z₀,hz₀,by simpa only [mem_ball,dist_zero_right] using hzR⟩
    (fun j k hjk => (E.source_disjoint hjk).mono ball_subset_closedBall ball_subset_closedBall)
    (fun j => MatchedRoundDisks.source_disjoint_domain D E j)
    (fun j => ball_subset_closedBall.trans (hcontain j))
    (fun j k hjk => (E.target_disjoint hjk).mono ball_subset_closedBall ball_subset_closedBall)
    (fun j => MatchedRoundDisks.target_disjoint_image D E hG.1 hinf hf hnorm.1 j) hareaR (by
      intro S
      have h := D.actual_finite_flux_of_trace E hG hinf hf hnorm.1 hH hinf' hR
        (show R < R+1 by linarith) htrace
        (D.actual_local_derivative_integrable hG.1 hinf hf hnorm.1 (R+1)) hcontain S
      rw [hBflux R hBR] at h
      nlinarith only [h])
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact hnorm.1
  | coe z =>
    have hfinite := D.planeRelation_ne_infty hG.1 hinf hf hnorm.1 (D.componentRelation_graph hf hp)
    exact (CannonMobius.coe_coordinate hfinite).symm.trans
      (congrArg ((↑) : ℂ → Sphere) (hid z hp))
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConditionalNormalizedRigidity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem normalized_identity_of_published_inputs
    (hmax : PlanarMaximalL2)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hareaBound : ExteriorOmittedAreaTheorem)
    {G : Set Sphere} {f : Sphere → Sphere}
    (hG : IsCircleDomain G) (hinf : OnePoint.infty ∈ G)
    (hf : IsConformalEquivalence f G (f '' G)) (hnorm : IsPrincipalNormalized f)
    (hH : IsCircleDomain (f '' G)) (hrem : IsConformallyRemovable (frontier G)) :
    ∀ p ∈ G, f p = p := by
  classical
  obtain ⟨D⟩ := exists_matched_conformal_ends hsard hsch hG.1 hG.2.1 hinf hf hnorm.1
  let : Countable D.IndexedMatchedPair := D.indexedMatchedPair_countable hG.1 hf
  let : Encodable D.IndexedMatchedPair := Encodable.ofCountable _
  have hinf' : OnePoint.infty ∈ f '' G := hnorm.1 ▸ mem_image_of_mem f hinf
  obtain ⟨E⟩ := D.exists_matched_round_disks hG hinf hf hH hinf'
  have ht := E.axial_commonPoint_trace_null_of_published_inputs hmax hsolver hprincipal hsob hcross
    hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite
    hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hG hinf hf hnorm.1 hH hinf' hrem
  exact D.normalized_identity_of_trace hareaBound E hG hinf hf hnorm hH (fun i => ht i i)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RemovabilityMobiusTransport ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem orientationPreserving_conjugate (e H : Sphere ≃ₜ Sphere)
    (hH : OrientationPreserving H) : OrientationPreserving ((e.trans H).trans e.symm) := by
  have hh := (ContinuousMap.Homotopic.refl (⟨e.symm,e.symm.continuous⟩ : C(Sphere,Sphere))).comp
    (hH.comp (ContinuousMap.Homotopic.refl (⟨e,e.continuous⟩ : C(Sphere,Sphere))))
  have hi : (⟨e.symm,e.symm.continuous⟩ : C(Sphere,Sphere)).comp
      ((ContinuousMap.id Sphere).comp (⟨e,e.continuous⟩ : C(Sphere,Sphere))) =
        ContinuousMap.id Sphere := by
    ext p
    exact e.symm_apply_apply p
  rw [hi] at hh
  exact hh
 theorem IsConformallyRemovable.image_mobius {E : Set Sphere}
    (hE : IsConformallyRemovable E) (M : Mobius) (e : Sphere ≃ₜ Sphere)
    (hM : ∀ p, e p = M • p)
    (he : ∀ p, IsConformalAt e p) (hi : ∀ p, IsConformalAt e.symm p) :
    IsConformallyRemovable (e '' E) := by
  refine ⟨hE.1.image e.continuous,?_⟩
  intro H hor hconf
  let K := (e.trans H).trans e.symm
  have hKconf : IsConformalOn K Eᶜ := by
    intro p hp
    have hpe : e p ∈ (e '' E)ᶜ := by
      rintro ⟨q,hq,heq⟩
      exact hp ((e.injective heq) ▸ hq)
    have hinner : IsConformalAt (H ∘ e) p := (hconf (e p) hpe).comp (he p)
    exact IsConformalAt.comp (f := H ∘ e) (g := e.symm) (hi (H (e p))) hinner
  obtain ⟨N,hN⟩ := hE.2 K (orientationPreserving_conjugate e H hor) hKconf
  refine ⟨M*N*M⁻¹,?_⟩
  intro q
  have h := congrArg e (hN (e.symm q))
  change e (e.symm (H (e (e.symm q)))) = e (N • e.symm q) at h
  simp only [e.apply_symm_apply] at h
  have hinv : e.symm q = M⁻¹ • q := by
    apply e.injective
    rw [e.apply_symm_apply,hM]
    simp
  rw [hM,hinv] at h
  simpa only [mul_smul] using h
 theorem IsConformallyRemovable.frontier_pointToInfinity {G : Set Sphere}
    (hG : IsConformallyRemovable (frontier G)) (p : Sphere) :
    IsConformallyRemovable (frontier (pointToInfinity p '' G)) := by
  rw [← (pointToInfinity p).image_frontier]
  exact hG.image_mobius (pointToInfinityMobius p) (pointToInfinity p)
    (pointToInfinity_eq_smul p) (isConformalAt_pointToInfinity p)
    (isConformalAt_pointToInfinity_symm p)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RigidityNormalizationReduction ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem circleDomainRemovabilityRigidity_of_principal_identity
    (hidentity : ∀ {G : Set Sphere} {f : Sphere → Sphere}, IsCircleDomain G →
      OnePoint.infty ∈ G → IsConformalEquivalence f G (f '' G) →
      IsPrincipalNormalized f → IsCircleDomain (f '' G) →
      IsConformallyRemovable (frontier G) → ∀ p ∈ G, f p = p) :
    CircleDomainRemovabilityRigidity := by
  intro U V f hU hV hrem hf
  obtain ⟨p,hp⟩ := hU.2.1.nonempty
  let A := pointToInfinity p
  let B := pointToInfinity (f p)
  let U' := A '' U
  have hA : IsConformalEquivalence A.symm U' U := by
    refine ⟨fun q _ => isConformalAt_pointToInfinity_symm p q,?_,A,
      fun q _ => isConformalAt_pointToInfinity p q,?_,?_,?_⟩
    · rintro q ⟨x,hx,rfl⟩
      simpa only [A.symm_apply_apply] using hx
    · exact mapsTo_image _ _
    · exact fun q _ => A.apply_symm_apply q
    · exact fun q _ => A.symm_apply_apply q
  let f₀ := B ∘ f ∘ A.symm
  have hf₀ : IsConformalEquivalence f₀ U' (B '' V) :=
    hA.trans (hf.trans (isConformalEquivalence_pointToInfinity (f p) V))
  have hU' : IsCircleDomain U' := pointToInfinity_preserves_circleDomain p hU
  have hinf : OnePoint.infty ∈ U' := by
    rw [← pointToInfinity_apply_self p]
    exact mem_image_of_mem A hp
  have hAi : A.symm OnePoint.infty = p := by
    rw [← pointToInfinity_apply_self p]
    exact A.symm_apply_apply p
  have hfix : f₀ OnePoint.infty = OnePoint.infty := by
    dsimp only [f₀,Function.comp_apply]
    rw [hAi]
    exact pointToInfinity_apply_self (f p)
  obtain ⟨a,b,ha,hnorm⟩ := principal_normalize_at_infty hU'.1 hf₀.1 hf₀.bijOn.injOn hinf hfix
  let C := affineSphere a b ha
  let f₁ := C ∘ f₀
  have hC : IsConformalEquivalence C (B '' V) (C '' (B '' V)) :=
    isConformalEquivalence_of_homeomorph C _ (fun q _ => isConformalAt_affineSphere a b ha q)
      (fun q _ => isConformalAt_affineSphere_symm a b ha q)
  have hf₁ : IsConformalEquivalence f₁ U' (C '' (B '' V)) := hf₀.trans hC
  have hc : IsCircleDomain (C '' (B '' V)) :=
    isCircleDomain_image_mobius (pointToInfinity_preserves_circleDomain (f p) hV)
      (affineMobius a b ha) C (affineSphere_eq_smul a b ha)
  have hrem' : IsConformallyRemovable (frontier U') := hrem.frontier_pointToInfinity p
  have he := hf₁.bijOn.image_eq
  have hid := hidentity hU' hinf (he.symm ▸ hf₁) hnorm (he.symm ▸ hc) hrem'
  refine ⟨(affineMobius a b ha * pointToInfinityMobius (f p))⁻¹ * pointToInfinityMobius p,?_⟩
  intro q hq
  have hh := hid (A q) (mem_image_of_mem A hq)
  change C (B (f (A.symm (A q)))) = A q at hh
  rw [A.symm_apply_apply] at hh
  change affineSphere a b ha (pointToInfinity (f p) (f q)) = pointToInfinity p q at hh
  have hh' : (affineMobius a b ha * pointToInfinityMobius (f p)) • f q =
      pointToInfinityMobius p • q := by
    simpa only [affineSphere_eq_smul,pointToInfinity_eq_smul,mul_smul] using hh
  have hh'' := congrArg (fun x : Sphere =>
    (affineMobius a b ha * pointToInfinityMobius (f p))⁻¹ • x) hh'
  rw [inv_smul_smul] at hh''
  simpa only [mul_smul] using hh''
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConditionalRigidity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem circleDomainRemovabilityRigidity_of_scalar_solver
    (hmax : PlanarMaximalL2)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hareaBound : ExteriorOmittedAreaTheorem)
    : CircleDomainRemovabilityRigidity := by
  apply circleDomainRemovabilityRigidity_of_principal_identity
  intro G f hG hinf hf hnorm hH hrem
  exact normalized_identity_of_published_inputs hmax hsolver hprincipal hsob hcross
    hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite
    hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hareaBound hG hinf hf hnorm hH hrem
 theorem circleDomainRemovabilityRigidity_of_constructed_contours
    (hmax : PlanarMaximalL2)
    (hqc : PlaneQuasiconformalCalculus) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hareaBound : ExteriorOmittedAreaTheorem)
    : CircleDomainRemovabilityRigidity := by
  exact circleDomainRemovabilityRigidity_of_scalar_solver hmax
    (principalConductivityScalarSolver_of_published_inputs hqc hprincipal) hprincipal
    hsob hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea
    hcompact hfinite hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hareaBound
theorem circleDomainRemovabilityRigidity_of_published_inputs
    (hmax : PlanarMaximalL2)
    (hqc : PlaneQuasiconformalCalculus) (hprincipal : PrincipalRealBeltrami)
    (hsob : PlanarSobolevCoarea)
    (hcross : UnitDiskAlternatingContinua)
    (hplane : PlanarLipschitzFiberCoarea)
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hclass : CompactOneManifoldClassification)
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcollar : SmoothRegularJordanCollars) (hselect : BorelPathRelationSelection)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteCircleUniformization)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hareaBound : ExteriorOmittedAreaTheorem)
    : CircleDomainRemovabilityRigidity := by
  have _compatibilityInput : CompactOneManifoldClassification := hclass
  clear hclass _compatibilityInput
  exact circleDomainRemovabilityRigidity_of_constructed_contours hmax hqc hprincipal hsob hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact (finiteCircleUniformization_jordanModels hfinite) hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hareaBound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexWeakDirectionalTransport ===
section
open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma weakPartial_of_complex_directional_identity
    {f V : ℂ → ℂ} (hf : LocallyIntegrable f volume)
    (hV : LocallyIntegrable V volume) (i : Fin 2) (v : ℂ)
    (hv : complexPlaneCoordinates (EuclideanSpace.single i 1) = v)
    (hweak : ∀ ψ : SchwartzMap ℂ ℂ, HasCompactSupport (ψ : ℂ → ℂ) →
      (∫ z, ψ z * V z) = -(∫ z, fderiv ℝ (ψ : ℂ → ℂ) z v * f z))
    (L : ℂ →L[ℝ] ℝ) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => L (V (complexPlaneCoordinates x)))
      (fun x => L (f (complexPlaneCoordinates x))) univ := by
  intro φ hφ hs _
  let e := complexPlaneCoordinates
  let ψ : ℂ → ℂ := fun z => ((φ (e.symm z) : ℝ) : ℂ)
  have hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp e.symm.contDiff)
  have hsψ : HasCompactSupport ψ :=
    (hs.comp_homeomorph e.symm.toHomeomorph).comp_left Complex.ofReal_zero
  let Φ : SchwartzMap ℂ ℂ := hsψ.toSchwartzMap hψ
  have hd (z : ℂ) : fderiv ℝ ψ z v =
      ((fderiv ℝ φ (e.symm z) (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    rw [show ψ = Complex.ofRealCLM ∘ (φ ∘ e.symm) from rfl,
      fderiv_comp z Complex.ofRealCLM.differentiableAt
        ((hφ.differentiable (by simp)).comp e.symm.differentiable).differentiableAt,
      Complex.ofRealCLM.fderiv,
      fderiv_comp z (hφ.differentiable (by simp)).differentiableAt
        e.symm.differentiableAt, e.symm.fderiv]
    change ((fderiv ℝ φ (e.symm z) (e.symm v) : ℝ) : ℂ) = _
    rw [← hv, ContinuousLinearEquiv.symm_apply_apply]
  have hderiv : Continuous (fun z => fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsderiv : HasCompactSupport (fun z => fderiv ℝ ψ z v) :=
    hsψ.fderiv_apply ℝ v
  have hintV : Integrable (fun z => ψ z * V z) volume := by
    simpa only [smul_eq_mul] using
      hV.integrable_smul_left_of_hasCompactSupport hψ.continuous hsψ
  have hintf : Integrable (fun z => fderiv ℝ ψ z v * f z) volume := by
    simpa only [smul_eq_mul] using
      hf.integrable_smul_left_of_hasCompactSupport hderiv hsderiv
  have hw := congrArg L (hweak Φ hsψ)
  change L (∫ z, ψ z * V z) = L (-(∫ z, fderiv ℝ ψ z v * f z)) at hw
  rw [map_neg, ← L.integral_comp_comm hintV, ← L.integral_comp_comm hintf] at hw
  have ht (g : ℂ → ℝ) : (∫ x, g (e x)) = ∫ z, g z :=
    complexPlaneCoordinates_measurePreserving.integral_comp
      e.toHomeomorph.measurableEmbedding g
  have hVtransport : (∫ z, L (ψ z * V z)) =
      ∫ x, L (V (e x)) * φ x := by
    rw [← ht]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [ψ, ContinuousLinearEquiv.symm_apply_apply]
    rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  have hftransport : (∫ z, L (fderiv ℝ ψ z v * f z)) =
      ∫ x, L (f (e x)) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [← ht]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hd, ContinuousLinearEquiv.symm_apply_apply, ← Complex.real_smul,
      map_smul, smul_eq_mul, mul_comm]
  rw [hVtransport, hftransport] at hw
  simp only [Measure.restrict_univ]
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexLocalSobolevTransport ===
section
open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma complex_memLp_physical_ball {g : ℂ → ℂ} {R : ℝ}
    (hg : MemLp g 2 (volume.restrict (Metric.ball 0 R))) :
    MemLp (g ∘ complexPlaneCoordinates) 2
      (volume.restrict (Metric.ball 0 R)) := by
  have hmp := complexPlaneCoordinates_measurePreserving.restrict_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding (Metric.ball 0 R)
  simpa only [complexPlaneCoordinates_preimage_ball] using hg.comp_measurePreserving hmp
public def localWeakComplexOfDirectionalFields (f : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ)
    (hf : LocallyIntegrable f volume) (hV : ∀ i, LocallyIntegrable (V i) volume)
    (hweak : ∀ i (ψ : SchwartzMap ℂ ℂ), HasCompactSupport (ψ : ℂ → ℂ) →
      (∫ z, ψ z * V i z) = -(∫ z, fderiv ℝ (ψ : ℂ → ℂ) z
        (complexPlaneCoordinates (EuclideanSpace.single i 1)) * f z))
    (hL : ∀ R i, MemLp (V i) 2 (volume.restrict (Metric.ball 0 R))) :
    PlaneLocalWeakComplex (fun x => f (complexPlaneCoordinates x)) where
  realGradient := fun x => WithLp.toLp 2 (fun i => (V i (complexPlaneCoordinates x)).re)
  imagGradient := fun x => WithLp.toLp 2 (fun i => (V i (complexPlaneCoordinates x)).im)
  real_weak := fun i => weakPartial_of_complex_directional_identity hf (hV i) i _ rfl
    (hweak i) Complex.reCLM
  imag_weak := fun i => weakPartial_of_complex_directional_identity hf (hV i) i _ rfl
    (hweak i) Complex.imCLM
  real_memLp := fun R i => Complex.reCLM.comp_memLp' (complex_memLp_physical_ball (hL R i))
  imag_memLp := fun R i => Complex.imCLM.comp_memLp' (complex_memLp_physical_ball (hL R i))
lemma planarDz_of_complex_directions (a b : ℂ) :
    planarDz a.re b.re a.im b.im = (a - Complex.I * b) / 2 := by
  apply Complex.ext <;> simp [planarDz]
lemma planarDbar_of_complex_directions (a b : ℂ) :
    planarDbar a.re b.re a.im b.im = (a + Complex.I * b) / 2 := by
  apply Complex.ext <;> simp [planarDbar, add_comm, sub_eq_add_neg]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Geometry.Cannon.Beltrami.MultiplyLp ===
section
section
section
section
section
section
section
section
section
section
section
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CannonBeltrami
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
lemma memLp_multiply (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    MemLp (fun x => m x*f x) 2 ν := by
  apply (Lp.memLp f).of_le_mul (c:=k) (hm.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖m x*f x‖ ≤ k*‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
public def multiplyLp (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (memLp_multiply m hm hb f).toLp
lemma multiplyLp_ae (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    multiplyLp m hm hb f =ᵐ[ν] fun x => m x*f x :=
  MemLp.coeFn_toLp _
lemma multiplyLp_add (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f g : Lp ℂ 2 ν) :
    multiplyLp m hm hb (f+g)=multiplyLp m hm hb f+multiplyLp m hm hb g := by
  apply Lp.ext
  filter_upwards [multiplyLp_ae m hm hb (f+g),multiplyLp_ae m hm hb f,
    multiplyLp_ae m hm hb g,Lp.coeFn_add f g,
    Lp.coeFn_add (multiplyLp m hm hb f) (multiplyLp m hm hb g)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1,h5,h2,h3,h4,mul_add]
lemma multiplyLp_smul (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (c : ℂ) (f : Lp ℂ 2 ν) :
    multiplyLp m hm hb (c • f)=c • multiplyLp m hm hb f := by
  apply Lp.ext
  filter_upwards [multiplyLp_ae m hm hb (c • f),multiplyLp_ae m hm hb f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (multiplyLp m hm hb f)] with x h1 h2 h3 h4
  simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
  rw [h1,h4,h2,h3]
  exact mul_left_comm _ _ _
lemma norm_multiplyLp_le (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (_hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    ‖multiplyLp m hm hb f‖ ≤ k*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplyLp_ae m hm hb f,hb] with x hx hx'
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
public def multiplier (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := multiplyLp m hm hb
      map_add' := multiplyLp_add m hm hb
      map_smul' := multiplyLp_smul m hm hb }
    k (norm_multiplyLp_le m hm hk hb)
lemma multiplier_ae (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) (f : Lp ℂ 2 ν) :
    multiplier m hm hk hb f =ᵐ[ν] fun x => m x*f x := multiplyLp_ae m hm hb f
lemma norm_multiplier_le (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ x ∂ν, ‖m x‖ ≤ k) :
    ‖multiplier m hm hk hb‖ ≤ k := LinearMap.mkContinuous_norm_le _ hk _
lemma norm_multiplier_eq (m : X → ℂ) (hm : AEStronglyMeasurable m ν)
    (hunit : ∀ᵐ x ∂ν, ‖m x‖=1) (f : Lp ℂ 2 ν) :
    ‖multiplier m hm zero_le_one (hunit.mono (fun _ h => h.le)) f‖=‖f‖ := by
  let g := multiplier m hm zero_le_one (hunit.mono (fun _ h => h.le)) f
  have he : ∀ᵐ x ∂ν, ‖g x‖=‖f x‖ := by
    filter_upwards [multiplier_ae m hm zero_le_one (hunit.mono (fun _ h => h.le)) f,hunit] with x hx hx'
    dsimp [g]
    rw [hx,norm_mul,hx',one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.ge)))
public abbrev PlaneL2 := Lp (α:=ℂ) ℂ 2 volume
public def beurlingSymbol (z : ℂ) : ℂ := if z=0 then 1 else star z/z
lemma measurable_beurlingSymbol : Measurable beurlingSymbol := by
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (continuous_star.measurable.div measurable_id)
lemma norm_beurlingSymbol (z : ℂ) : ‖beurlingSymbol z‖=1 := by
  by_cases hz : z=0
  · simp [beurlingSymbol,hz]
  · simp [beurlingSymbol,hz,norm_ne_zero_iff.mpr hz]
public def symbolMultiplier : PlaneL2 →L[ℂ] PlaneL2 :=
  multiplier beurlingSymbol measurable_beurlingSymbol.aestronglyMeasurable zero_le_one
    (.of_forall (fun z => (norm_beurlingSymbol z).le))
public def planeFourier : PlaneL2 ≃ₗᵢ[ℂ] PlaneL2 := Lp.fourierTransformₗᵢ ℂ ℂ
public def beurling : PlaneL2 →L[ℂ] PlaneL2 :=
  planeFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (symbolMultiplier.comp planeFourier.toContinuousLinearEquiv.toContinuousLinearMap)
lemma norm_symbolMultiplier (f : PlaneL2) : ‖symbolMultiplier f‖=‖f‖ :=
  norm_multiplier_eq beurlingSymbol measurable_beurlingSymbol.aestronglyMeasurable
    (.of_forall norm_beurlingSymbol) f
lemma norm_beurling (f : PlaneL2) : ‖beurling f‖=‖f‖ := by
  change ‖planeFourier.symm (symbolMultiplier (planeFourier f))‖=‖f‖
  rw [planeFourier.symm.norm_map,norm_symbolMultiplier,planeFourier.norm_map]
lemma fourier_beurling_ae (f : PlaneL2) :
    planeFourier (beurling f) =ᵐ[volume] fun z => beurlingSymbol z*planeFourier f z := by
  have he : planeFourier (beurling f)=symbolMultiplier (planeFourier f) :=
    planeFourier.apply_symm_apply _
  rw [he]
  exact multiplier_ae _ _ _ _ _
theorem solve_beltrami_l2 (μ : ℂ → ℂ) (hm : AEStronglyMeasurable μ volume)
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (b : PlaneL2) :
    ∃ h : PlaneL2, h-multiplier μ hm hk hb (beurling h)=b ∧
      ‖h‖ ≤ ‖b‖/(1-k) ∧
      ∀ h' : PlaneL2, h'-multiplier μ hm hk hb (beurling h')=b → h'=h := by
  let T : PlaneL2 →L[ℂ] PlaneL2 := (multiplier μ hm hk hb).comp beurling
  have hT (h : PlaneL2) : ‖T h‖ ≤ k*‖h‖ := by
    change ‖multiplyLp μ hm hb (beurling h)‖ ≤ k*‖h‖
    exact (norm_multiplyLp_le μ hm hk hb (beurling h)).trans_eq (by rw [norm_beurling])
  let f : PlaneL2 → PlaneL2 := fun h => T h+b
  have hf : ContractingWith ⟨k,hk⟩ f := by
    refine ⟨hk1, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x+b) (T y+b) ≤ k*dist x y
    rw [dist_add_right,dist_eq_norm,← map_sub,dist_eq_norm]
    exact hT (x-y)
  let h := hf.fixedPoint f
  have hfix : f h=h := hf.fixedPoint_isFixedPt
  have heq : h-T h=b := by dsimp [f] at hfix; exact sub_eq_iff_eq_add.mpr (hfix.symm.trans (add_comm _ _))
  refine ⟨h,heq,?_,?_⟩
  · apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
    have hn : ‖h‖ ≤ k*‖h‖+‖b‖ := by
      calc
        ‖h‖ = ‖T h+b‖ := congrArg norm hfix.symm
        _ ≤ ‖T h‖+‖b‖ := norm_add_le _ _
        _ ≤ k*‖h‖+‖b‖ := add_le_add (hT h) le_rfl
    nlinarith
  · intro h' hh'
    apply hf.fixedPoint_unique
    change T h'+b=h'
    change h'-T h'=b at hh'
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh').symm
open FourierTransform
public def translateL2 (a : ℂ) : PlaneL2 →ₗᵢ[ℂ] PlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z : ℂ => z+a) (measurePreserving_add_right volume a)
lemma translateL2_ae (a : ℂ) (f : PlaneL2) :
    translateL2 a f =ᵐ[volume] fun z => f (z+a) :=
  Lp.coeFn_compMeasurePreserving _ _
lemma translate_schwartz (a : ℂ) (f : SchwartzMap ℂ ℂ) :
    translateL2 a (f.toLp 2)=(f.compSubConstCLM ℂ (-a)).toLp 2 := by
  change Lp.compMeasurePreserving _ _ ((f.memLp 2 volume).toLp f)=_
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp ((f.memLp 2 volume).comp_measurePreserving
    (measurePreserving_add_right volume a)),(f.compSubConstCLM ℂ (-a)).coeFn_toLp 2 volume] with z h1 h2
  rw [h1,h2]
  simp
public def translationPhase (a z : ℂ) : ℂ := Real.fourierChar (inner ℝ a z)
lemma continuous_translationPhase (a : ℂ) : Continuous (translationPhase a) := by
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))
lemma norm_translationPhase (a z : ℂ) : ‖translationPhase a z‖=1 := Circle.norm_coe _
public def phaseMultiplier (a : ℂ) : PlaneL2 →L[ℂ] PlaneL2 :=
  multiplier (translationPhase a) (continuous_translationPhase a).aestronglyMeasurable
    zero_le_one (.of_forall fun z => (norm_translationPhase a z).le)
lemma fourier_translate_schwartz (a : ℂ) (f : SchwartzMap ℂ ℂ) :
    planeFourier (translateL2 a (f.toLp 2))=phaseMultiplier a (planeFourier (f.toLp 2)) := by
  rw [translate_schwartz]
  change 𝓕 ((f.compSubConstCLM ℂ (-a)).toLp 2)=phaseMultiplier a (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (f.compSubConstCLM ℂ (-a))).coeFn_toLp 2 volume,
    multiplier_ae (translationPhase a) (continuous_translationPhase a).aestronglyMeasurable
      zero_le_one (.of_forall fun z => (norm_translationPhase a z).le) ((𝓕 f).toLp 2),
    (𝓕 f).coeFn_toLp 2 volume] with z h1 h2 h3
  dsimp only [phaseMultiplier]
  rw [h1,h2,h3]
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℂ) (f : ℂ → ℂ) a) z
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
    (fun z => f (z- -a)) z = translationPhase a z*
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (f : ℂ → ℂ) z
  simpa only [Function.comp_def,translationPhase,innerₗ_apply_apply,
    sub_neg_eq_add,Circle.smul_def,smul_eq_mul] using he
lemma fourier_translateL2 (a : ℂ) (f : PlaneL2) :
    planeFourier (translateL2 a f)=phaseMultiplier a (planeFourier f) := by
  have he := (SchwartzMap.denseRange_toLpCLM (E:=ℂ) (F:=ℂ) (μ:=volume)
    (p:=2) (by norm_num)).equalizer
      (planeFourier.continuous.comp (translateL2 a).continuous)
      ((phaseMultiplier a).continuous.comp planeFourier.continuous)
      (funext (fun s => fourier_translate_schwartz a s))
  exact congrFun he f
lemma multipliers_commute (m n : ℂ → ℂ)
    (hm : AEStronglyMeasurable m volume) (hn : AEStronglyMeasurable n volume)
    {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hb : ∀ᵐ z ∂volume, ‖m z‖ ≤ k) (hc : ∀ᵐ z ∂volume, ‖n z‖ ≤ l) (f : PlaneL2) :
    multiplier m hm hk hb (multiplier n hn hl hc f)=
      multiplier n hn hl hc (multiplier m hm hk hb f) := by
  apply Lp.ext
  filter_upwards [multiplier_ae m hm hk hb (multiplier n hn hl hc f),
    multiplier_ae n hn hl hc (multiplier m hm hk hb f),
    multiplier_ae m hm hk hb f,multiplier_ae n hn hl hc f] with z h1 h2 h3 h4
  rw [h1,h2,h3,h4,mul_left_comm]
lemma translate_beurling (a : ℂ) (f : PlaneL2) :
    translateL2 a (beurling f)=beurling (translateL2 a f) := by
  apply planeFourier.injective
  have hf (g : PlaneL2) : planeFourier (beurling g)=symbolMultiplier (planeFourier g) :=
    planeFourier.apply_symm_apply _
  rw [fourier_translateL2,hf,hf,fourier_translateL2]
  exact multipliers_commute _ _ _ _ _ _ _ _ _
public def directionSymbol (v z : ℂ) : ℂ := 2*Real.pi*Complex.I*(inner ℝ v z : ℝ)
lemma continuous_directionSymbol (v : ℂ) : Continuous (directionSymbol v) := by
  unfold directionSymbol
  fun_prop
lemma translationPhase_derivative (v z : ℂ) :
    HasDerivAt (fun t : ℝ => translationPhase (t • v) z) (directionSymbol v z) 0 := by
  have h := (Real.hasDerivAt_fourierChar (0*(inner ℝ v z))).scomp 0
    ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ v z))
  simpa [translationPhase,directionSymbol,inner_smul_left,Complex.real_smul,
    Function.comp_def,mul_comm,mul_left_comm,mul_assoc,mul_add] using h
lemma translationPhase_slope (v z : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (translationPhase (t • v) z-1))
      (𝓝[≠] 0) (𝓝 (directionSymbol v z)) := by
  simpa [translationPhase] using (translationPhase_derivative v z).tendsto_slope_zero
theorem memLp_directionSymbol_of_translation_bound (f : PlaneL2)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a : ℂ, ‖translateL2 a f-f‖ ≤ C*‖a‖) (v : ℂ) :
    MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume ∧
      eLpNorm (fun z => directionSymbol v z*planeFourier f z) 2 volume ≤
        ENNReal.ofReal (C*‖v‖) := by
  let q (t : ℝ) : PlaneL2 := t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f)
  let F (t : ℝ) (z : ℂ) := (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z
  have hnorm (t : ℝ) : ‖q t‖ ≤ C*‖v‖ := by
    by_cases ht : t=0
    · simp [q,ht,mul_nonneg hC (norm_nonneg v)]
    · calc
        ‖q t‖ = |t|⁻¹*‖translateL2 (t • v) f-f‖ := by
          simp only [q,norm_smul,Real.norm_eq_abs,abs_inv,← map_sub,planeFourier.norm_map]
        _ ≤ |t|⁻¹*(C*‖t • v‖) :=
          mul_le_mul_of_nonneg_left (hb (t • v)) (inv_nonneg.mpr (abs_nonneg _))
        _ = C*‖v‖ := by
          rw [norm_smul,Real.norm_eq_abs]
          field_simp
  have hae (t : ℝ) : q t =ᵐ[volume] F t := by
    have ht := fourier_translateL2 (t • v) f
    filter_upwards [Lp.coeFn_smul (t⁻¹) (planeFourier (translateL2 (t • v) f)-planeFourier f),
      Lp.coeFn_sub (planeFourier (translateL2 (t • v) f)) (planeFourier f),
      multiplier_ae (translationPhase (t • v)) _ zero_le_one
        (.of_forall fun z => (norm_translationPhase (t • v) z).le) (planeFourier f)] with z h1 h2 h3
    dsimp only [q,F]
    simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
    rw [h1,h2,ht]
    change t⁻¹ • (phaseMultiplier (t • v) (planeFourier f) z-planeFourier f z)=_
    dsimp only [phaseMultiplier]
    rw [h3]
    simp only [smul_mul_assoc,sub_mul,one_mul]
  have hFm (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((Lp.memLp (q t)).aestronglyMeasurable.congr (hae t))
  have hbound : ∀ t, eLpNorm (F t) 2 volume ≤ ENNReal.ofReal (C*‖v‖) := by
    intro t
    rw [← eLpNorm_congr_ae (hae t),← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm t)
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => F t z) (𝓝[≠] 0)
      (𝓝 (directionSymbol v z*planeFourier f z)) := by
    exact .of_forall fun z => (translationPhase_slope v z).mul_const (planeFourier f z)
  have hmeas := (continuous_directionSymbol v).aestronglyMeasurable.mul
    (Lp.memLp (planeFourier f)).aestronglyMeasurable
  have he := Lp.eLpNorm_le_of_ae_tendsto (.of_forall hbound) hFm hlim
  exact ⟨⟨hmeas, he.trans_lt ENNReal.ofReal_lt_top⟩, he⟩
open scoped ENNReal
lemma dominated_toLp_zero_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ℂ} (hf : ∀ n, MemLp (f n) 2 ν)
    {g : X → ℂ} (hg : MemLp g 2 ν)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖f n x‖ ≤ ‖g x‖)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) l (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) l (𝓝 0) := by
  have hb' : ∀ n, (fun x => ‖f n x‖ₑ ^ (2:ℝ)) ≤ᵐ[ν] (fun x => ‖g x‖ₑ ^ (2:ℝ)) := by
    intro n
    filter_upwards [hb n] with x hx
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr hx) (by norm_num)
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂ν) ≠ ⊤ := by
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num) hg.eLpNorm_lt_top).ne
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => ‖f n x‖ₑ ^ (2:ℝ)) l (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hl] with x hx
    have hc : Continuous (fun t : ℝ≥0∞ => t^(2:ℝ)) := ENNReal.continuous_rpow_const
    simpa only [Function.comp_def,enorm, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)] using
      hc.continuousAt.tendsto.comp (ENNReal.tendsto_coe.mpr hx.nnnorm)
  have hi := tendsto_lintegral_filter_of_dominated_convergence' _
    (.of_forall fun n => (hf n).aestronglyMeasurable.enorm.pow_const (2:ℝ))
    (.of_forall hb') hfin hlim
  have heLp : Tendsto (fun n => eLpNorm (f n) 2 ν) l (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
    have hc : Continuous (fun t : ℝ≥0∞ => t^(1/2:ℝ)) := ENNReal.continuous_rpow_const
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hi
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf (0 : X → ℂ) (MemLp.zero : MemLp (0 : X → ℂ) 2 ν)).mpr
    (by simpa using heLp)
  simpa using h
lemma phase_slope_norm_le (v z : ℂ) (t : ℝ) :
    ‖t⁻¹ • (translationPhase (t • v) z-1)‖ ≤ ‖directionSymbol v z‖ := by
  by_cases ht : t=0
  · simp [ht]
  have he : translationPhase (t • v) z=
      Complex.exp (Complex.I*((2*Real.pi*(t*(inner ℝ v z)):ℝ):ℂ)) := by
    simp [translationPhase,Real.fourierChar_apply,
      mul_comm,mul_left_comm,mul_assoc,mul_add,add_mul]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(t*(inner ℝ v z)))
  rw [← he] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  calc
    |t|⁻¹*‖translationPhase (t • v) z-1‖ ≤
        |t|⁻¹*‖2*Real.pi*(t*(inner ℝ v z))‖ :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
    _ = ‖directionSymbol v z‖ := by
      simp only [directionSymbol,norm_mul,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
      norm_num
      field_simp
lemma fourier_difference_quotient_ae (f : PlaneL2) (v : ℂ) (t : ℝ) :
    (t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f) : PlaneL2) =ᵐ[volume]
      fun z => (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z := by
  have ht := fourier_translateL2 (t • v) f
  filter_upwards [Lp.coeFn_smul (t⁻¹) (planeFourier (translateL2 (t • v) f)-planeFourier f),
    Lp.coeFn_sub (planeFourier (translateL2 (t • v) f)) (planeFourier f),
    multiplier_ae (translationPhase (t • v)) _ zero_le_one
      (.of_forall fun z => (norm_translationPhase (t • v) z).le) (planeFourier f)] with z h1 h2 h3
  simp only [Pi.smul_apply,Pi.sub_apply] at h1 h2
  rw [h1,h2,ht]
  dsimp only [phaseMultiplier]
  rw [h3]
  simp only [smul_mul_assoc,sub_mul,one_mul]
lemma translateL2_zero (f : PlaneL2) : translateL2 0 f=f := by
  apply Lp.ext
  simpa using translateL2_ae 0 f
theorem hasDerivAt_translateL2 (f : PlaneL2) (v : ℂ)
    (hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) f)
      (planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z))) 0 := by
  let g (z : ℂ) := directionSymbol v z*planeFourier f z
  let F (t : ℝ) (z : ℂ) := (t⁻¹ • (translationPhase (t • v) z-1))*planeFourier f z
  let q (t : ℝ) : PlaneL2 := t⁻¹ • (planeFourier (translateL2 (t • v) f)-planeFourier f)
  have hae (t : ℝ) : q t =ᵐ[volume] F t := fourier_difference_quotient_ae f v t
  have hF (t : ℝ) : MemLp (F t) 2 volume := MemLp.ae_eq (hae t) (Lp.memLp (q t))
  have hE (t : ℝ) : (hF t).toLp (F t)=q t := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hF t)).trans (hae t).symm
  have hdom (t : ℝ) : ∀ᵐ z ∂volume, ‖(F t-g) z‖ ≤ ‖(2:ℂ)*g z‖ := by
    apply Filter.Eventually.of_forall
    intro z
    change ‖F t z-g z‖ ≤ ‖(2:ℂ)*g z‖
    calc
      ‖F t z-g z‖ ≤ ‖F t z‖+‖g z‖ := norm_sub_le _ _
      _ ≤ ‖directionSymbol v z‖*‖planeFourier f z‖+‖g z‖ := by
        gcongr
        exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
          (phase_slope_norm_le v z t) (norm_nonneg _))
      _ = ‖(2:ℂ)*g z‖ := by simp [g]; ring
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => (F t-g) z) (𝓝[≠] 0) (𝓝 0) := by
    exact .of_forall fun z => by
      simpa only [F,g,Pi.sub_apply,sub_self] using
        ((translationPhase_slope v z).mul_const (planeFourier f z)).sub_const (g z)
  have hzero := dominated_toLp_zero_filter (fun t => (hF t).sub hd)
    (hd.const_mul (2:ℂ)) hdom hlim
  change Tendsto (fun t => (hF t).toLp (F t)-hd.toLp g) (𝓝[≠] 0) (𝓝 0) at hzero
  simp only [hE] at hzero
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 (hd.toLp g)) := by
    simpa using hzero.add_const (hd.toLp g)
  have hi := planeFourier.symm.continuous.continuousAt.tendsto.comp ht
  have hsmul (t : ℝ) (x : PlaneL2) : planeFourier.symm (t • x)=t • planeFourier.symm x :=
    planeFourier.symm.toLinearEquiv.toLinearMap.map_smul_of_tower t x
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def,q,zero_add,zero_smul,translateL2_zero,
    hsmul,map_sub,planeFourier.symm_apply_apply] using hi
lemma translate_toLp_ae {F : ℂ → ℂ} (hF : MemLp F 2 volume) (w : ℂ) :
    translateL2 w (hF.toLp F) =ᵐ[volume] fun x => F (x+w) := by
  exact (translateL2_ae w (hF.toLp F)).trans
    ((measurePreserving_add_right volume w).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hF))
theorem translation_bound_of_increment_bound {F : ℂ → ℂ} (hF : MemLp F 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => F (x+w)-F x) 2 volume ≤ ENNReal.ofReal (C*‖w‖)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, ‖translateL2 w (hF.toLp F)-hF.toLp F‖ ≤ D*‖w‖ := by
  let f := hF.toLp F
  refine ⟨max C (2*‖f‖),hC.trans (le_max_left _ _),fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · have hae : translateL2 w f-f =ᵐ[volume] fun x => F (x+w)-F x :=
      (Lp.coeFn_sub _ _).trans ((translate_toLp_ae hF w).sub (MemLp.coeFn_toLp hF))
    have he : eLpNorm (fun x => (translateL2 w f-f) x) 2 volume ≤ ENNReal.ofReal (C*‖w‖) := by
      rw [eLpNorm_congr_ae hae]
      exact hb w hw
    have hn : ‖translateL2 w f-f‖ ≤ C*‖w‖ := by
      rw [Lp.norm_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _)))
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · calc
      _ ≤ ‖translateL2 w f‖+‖f‖ := norm_sub_le _ _
      _ = 2*‖f‖ := by rw [(translateL2 w).norm_map]; ring
      _ ≤ (2*‖f‖)*‖w‖ := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
theorem translation_derivative_eq_ae {F : ℂ → ℂ} (hF : MemLp F 2 volume)
    (hFd : ∀ᵐ x ∂volume, DifferentiableAt ℝ F x) (v : ℂ) (g : PlaneL2)
    (hg : HasDerivAt (fun t : ℝ => translateL2 (t • v) (hF.toLp F)) g 0) :
    g =ᵐ[volume] fun x => fderiv ℝ F x v := by
  let q (t : ℝ) : PlaneL2 := t⁻¹ • (translateL2 (t • v) (hF.toLp F)-hF.toLp F)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 g) := by
    simpa only [q,zero_add,zero_smul,translateL2_zero] using hg.tendsto_slope_zero
  obtain ⟨t,ht,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae'
  have he (n : ℕ) : q (t n) =ᵐ[volume] fun x => (t n)⁻¹ • (F (x+(t n) • v)-F x) := by
    filter_upwards [Lp.coeFn_smul ((t n)⁻¹) (translateL2 ((t n) • v) (hF.toLp F)-hF.toLp F),
      Lp.coeFn_sub (translateL2 ((t n) • v) (hF.toLp F)) (hF.toLp F),
      translate_toLp_ae hF ((t n) • v),MemLp.coeFn_toLp hF] with x h1 h2 h3 h4
    dsimp only [q]
    rw [h1]
    dsimp only [Pi.smul_apply]
    rw [h2]
    dsimp only [Pi.sub_apply]
    rw [h3,h4]
  filter_upwards [hFd,ha,ae_all_iff.mpr he] with x hdx hax hex
  have hv : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun s : ℝ => F (x+s • v)) (fderiv ℝ F x v) 0 := by
    have hx' : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • v) := by simpa using hdx.hasFDerivAt
    exact hx'.comp_hasDerivAt 0 hv
  have hp : Tendsto (fun s : ℝ => s⁻¹ • (F (x+s • v)-F x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ F x v)) := by
    simpa only [zero_add,zero_smul,add_zero] using hd.tendsto_slope_zero
  apply tendsto_nhds_unique hax
  exact (hp.comp ht).congr (fun n => (hex n).symm)
theorem memLp_fderiv_of_increment_bound {F : ℂ → ℂ} (hF : MemLp F 2 volume)
    (hFd : ∀ᵐ x ∂volume, DifferentiableAt ℝ F x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => F (x+w)-F x) 2 volume ≤ ENNReal.ofReal (C*‖w‖)) (v : ℂ) :
    MemLp (fun x => fderiv ℝ F x v) 2 volume ∧
    ∃ g : PlaneL2, g =ᵐ[volume] (fun x => fderiv ℝ F x v) ∧
      HasDerivAt (fun t : ℝ => translateL2 (t • v) (hF.toLp F)) g 0 := by
  obtain ⟨D,hD,hd⟩ := translation_bound_of_increment_bound hF hC hb
  have hm := (memLp_directionSymbol_of_translation_bound (hF.toLp F) hD hd v).1
  let g : PlaneL2 := planeFourier.symm (hm.toLp _)
  have hg := hasDerivAt_translateL2 (hF.toLp F) v hm
  have he : g =ᵐ[volume] fun x => fderiv ℝ F x v := translation_derivative_eq_ae hF hFd v g hg
  exact ⟨(Lp.memLp g).ae_eq he, g,he,hg⟩
end CannonBeltrami
namespace CannonBeltrami
open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap
lemma fourier_derivative_distribution (f : PlaneL2) (v : ℂ)
    (hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume) :
    ∂_{v} (f : 𝓢'(ℂ,ℂ)) =
      (planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z)) : PlaneL2) := by
  apply (fourierCLE ℂ 𝓢'(ℂ,ℂ)).injective
  simp only [fourierCLE_apply]
  rw [TemperedDistribution.fourier_lineDerivOp_eq,Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq]
  have he : 𝓕 (planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z)))=
      hd.toLp (fun z => directionSymbol v z*planeFourier f z) := planeFourier.apply_symm_apply _
  rw [he]
  ext φ
  have ht : (fun z : ℂ => ((inner ℝ z v):ℂ)).HasTemperateGrowth := by fun_prop
  simp only [smul_apply,TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hd] with z hz
  rw [hz]
  dsimp only [directionSymbol]
  simp only [SchwartzMap.smulLeftCLM_apply ht,smul_eq_mul]
  rw [real_inner_comm v z]
  change (2*Real.pi*Complex.I)*((inner ℝ v z:ℝ)*φ z*planeFourier f z)=
    φ z*(2*Real.pi*Complex.I*(inner ℝ v z:ℝ)*planeFourier f z)
  ring
lemma fourier_derivative_weak (f : PlaneL2) (v : ℂ)
    (hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume)
    (φ : SchwartzMap ℂ ℂ) :
    (∫ z, φ z*(planeFourier.symm (hd.toLp _) : PlaneL2) z)=
      -(∫ z, (fderiv ℝ (φ : ℂ → ℂ) z v)*f z) := by
  have h := congrArg (fun T : 𝓢'(ℂ,ℂ) => T φ) (fourier_derivative_distribution f v hd)
  simpa only [TemperedDistribution.lineDerivOp_apply_apply,Lp.toTemperedDistribution_apply,
    neg_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_eq_mul,neg_mul,integral_neg] using h.symm
theorem weak_fderiv_of_increment_bound {F : ℂ → ℂ} (hF : MemLp F 2 volume)
    (hFd : ∀ᵐ x ∂volume, DifferentiableAt ℝ F x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w : ℂ, ‖w‖ ≤ 1 →
      eLpNorm (fun x => F (x+w)-F x) 2 volume ≤ ENNReal.ofReal (C*‖w‖)) (v : ℂ) :
    MemLp (fun x => fderiv ℝ F x v) 2 volume ∧
      ∀ φ : SchwartzMap ℂ ℂ, (∫ z, φ z*fderiv ℝ F z v)=
        -(∫ z, (fderiv ℝ (φ : ℂ → ℂ) z v)*F z) := by
  obtain ⟨D,hD,hd⟩ := translation_bound_of_increment_bound hF hC hb
  have hm := (memLp_directionSymbol_of_translation_bound (hF.toLp F) hD hd v).1
  let g : PlaneL2 := planeFourier.symm (hm.toLp _)
  have hg := hasDerivAt_translateL2 (hF.toLp F) v hm
  have he : g =ᵐ[volume] fun x => fderiv ℝ F x v := translation_derivative_eq_ae hF hFd v g hg
  refine ⟨(Lp.memLp g).ae_eq he,fun φ => ?_⟩
  have hh := fourier_derivative_weak (hF.toLp F) v hm φ
  calc
    _ = ∫ z, φ z*g z := integral_congr_ae (he.symm.mono (fun z hz => by simpa only using congrArg (fun u => φ z*u) hz))
    _ = -(∫ z, fderiv ℝ (φ : ℂ → ℂ) z v*(hF.toLp F) z) := hh
    _ = _ := by
      congr 1
      exact integral_congr_ae ((MemLp.coeFn_toLp hF).mono (fun z hz => by simpa only using congrArg (fun u => fderiv ℝ (φ : ℂ → ℂ) z v*u) hz))
end CannonBeltrami
end
end
end
end
end
end
end
end
end
end
end
end
end
end


-- === MOD: OAI.Geometry.Cannon.Beltrami.Axis ===
section
section
section
section
section
section
section
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CannonBeltrami
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
open FourierTransform
open scoped ENNReal
lemma multiplier_strong_convergence_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ℂ → ℂ) (ν : ℂ → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) volume) (hn : AEStronglyMeasurable ν volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ z ∂volume, ‖μ n z‖ ≤ k)
    (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => μ n z) l (𝓝 (ν z))) (f : PlaneL2) :
    Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) f) l
      (𝓝 (multiplier ν hn hk hc f)) := by
  let Q (n : ι) := multiplier (μ n) (hm n) hk (hb n) f-multiplier ν hn hk hc f
  let F (n : ι) (z : ℂ) := (μ n z-ν z)*f z
  have he (n : ι) : Q n =ᵐ[volume] F n := by
    filter_upwards [Lp.coeFn_sub (multiplier (μ n) (hm n) hk (hb n) f)
      (multiplier ν hn hk hc f),multiplier_ae (μ n) (hm n) hk (hb n) f,
      multiplier_ae ν hn hk hc f] with z h1 h2 h3
    dsimp only [Q,F]
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3,sub_mul]
  have hF (n : ι) : MemLp (F n) 2 volume := MemLp.ae_eq (he n) (Lp.memLp (Q n))
  have hdom (n : ι) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ ‖((2*k:ℝ):ℂ)*f z‖ := by
    filter_upwards [hb n,hc] with z h2 h3
    dsimp only [F]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) hk)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) l (𝓝 0) := by
    filter_upwards [ht] with z h2
    simpa only [F,sub_self,zero_mul] using (h2.sub_const (ν z)).mul_const (f z)
  have H := dominated_toLp_zero_filter hF
    ((Lp.memLp f).const_mul ((2*k:ℝ):ℂ)) hdom hlim
  have hE (n : ι) : (hF n).toLp (F n)=Q n := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hF n)).trans (he n).symm
  simp only [hE] at H
  exact (tendsto_sub_nhds_zero_iff).mp H
lemma multiplier_variable_convergence {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ℂ → ℂ) (ν : ℂ → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (μ n) volume) (hn : AEStronglyMeasurable ν volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ n, ∀ᵐ z ∂volume, ‖μ n z‖ ≤ k)
    (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => μ n z) l (𝓝 (ν z)))
    (f : ι → PlaneL2) (g : PlaneL2) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) (f n)) l
      (𝓝 (multiplier ν hn hk hc g)) := by
  have hzero : Tendsto (fun n => multiplier (μ n) (hm n) hk (hb n) (f n-g)) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => norm_multiplyLp_le (μ n) (hm n) hk (hb n) (f n-g))
    simpa using (hf.sub_const g).norm.const_mul k
  have hconst := multiplier_strong_convergence_filter μ ν hm hn hk hb hc ht g
  simpa only [map_sub,sub_add_cancel,zero_add] using hzero.add hconst
lemma multiplier_coefficient_slope (a : ℝ → ℂ → ℂ)
    (hm : ∀ t, AEStronglyMeasurable (a t) volume)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hb : ∀ t, ∀ᵐ z ∂volume, ‖a t z‖ ≤ k)
    (hq : ∀ t, ∀ᵐ z ∂volume, ‖t⁻¹ • (a t z-a 0 z)‖ ≤ C)
    (t : ℝ) (f : PlaneL2) :
    multiplier (fun z => t⁻¹ • (a t z-a 0 z))
      (((hm t).sub (hm 0)).const_smul t⁻¹) hC (hq t) f=
      t⁻¹ • (multiplier (a t) (hm t) hk (hb t) f-
        multiplier (a 0) (hm 0) hk (hb 0) f) := by
  apply Lp.ext
  filter_upwards [multiplier_ae (fun z => t⁻¹ • (a t z-a 0 z)) _ hC (hq t) f,
    Lp.coeFn_smul t⁻¹ (multiplier (a t) (hm t) hk (hb t) f-
      multiplier (a 0) (hm 0) hk (hb 0) f),
    Lp.coeFn_sub (multiplier (a t) (hm t) hk (hb t) f)
      (multiplier (a 0) (hm 0) hk (hb 0) f),
    multiplier_ae (a t) (hm t) hk (hb t) f,
    multiplier_ae (a 0) (hm 0) hk (hb 0) f] with z h1 h2 h3 h4 h5
  simp only [Pi.smul_apply,Pi.sub_apply] at h2 h3
  rw [h1,h2,h3,h4,h5,smul_mul_assoc,sub_mul]
theorem hasDerivAt_multiplier_product (a : ℝ → ℂ → ℂ) (d : ℂ → ℂ)
    (hm : ∀ t, AEStronglyMeasurable (a t) volume) (hdm : AEStronglyMeasurable d volume)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hb : ∀ t, ∀ᵐ z ∂volume, ‖a t z‖ ≤ k)
    (hq : ∀ t, ∀ᵐ z ∂volume, ‖t⁻¹ • (a t z-a 0 z)‖ ≤ C)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ C)
    (hd : ∀ᵐ z ∂volume, HasDerivAt (fun t => a t z) (d z) 0)
    (f : ℝ → PlaneL2) (f' : PlaneL2) (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => multiplier (a t) (hm t) hk (hb t) (f t))
      (multiplier (a 0) (hm 0) hk (hb 0) f'+multiplier d hdm hC hdb (f 0)) 0 := by
  let am : ∀ t, AEStronglyMeasurable (fun z => t⁻¹ • (a t z-a 0 z)) volume :=
    fun t => ((hm t).sub (hm 0)).const_smul t⁻¹
  have ht : ∀ᵐ z ∂volume, Tendsto (fun t : ℝ => a t z) (𝓝[≠] 0) (𝓝 (a 0 z)) :=
    hd.mono fun z hz => hz.continuousAt.tendsto.mono_left inf_le_left
  have hqt : ∀ᵐ z ∂volume,
      Tendsto (fun t : ℝ => t⁻¹ • (a t z-a 0 z)) (𝓝[≠] 0) (𝓝 (d z)) := by
    filter_upwards [hd] with z hz
    simpa only [zero_add] using hz.tendsto_slope_zero
  have hfirst := multiplier_variable_convergence a (a 0) hm (hm 0) hk hb (hb 0) ht
    (fun t : ℝ => t⁻¹ • (f t-f 0)) f' (by simpa using hf.tendsto_slope_zero)
  have hsecond := multiplier_strong_convergence_filter
    (fun t z => t⁻¹ • (a t z-a 0 z)) d am hdm hC hq hdb hqt (f 0)
  have he (t : ℝ) :
      multiplier (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))+
      multiplier (fun z => t⁻¹ • (a t z-a 0 z)) (am t) hC (hq t) (f 0)=
      t⁻¹ • (multiplier (a t) (hm t) hk (hb t) (f t)-
        multiplier (a 0) (hm 0) hk (hb 0) (f 0)) := by
    rw [multiplier_coefficient_slope a hm hk hC hb hq]
    have hsmul : multiplier (a t) (hm t) hk (hb t) (t⁻¹ • (f t-f 0))=
        t⁻¹ • multiplier (a t) (hm t) hk (hb t) (f t-f 0) :=
      (multiplier (a t) (hm t) hk (hb t)).toLinearMap.map_smul_of_tower _ _
    rw [hsmul]
    simp only [map_sub,smul_sub]
    abel
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add,he] using hfirst.add hsecond
lemma translate_multiplier (a : ℂ) (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (f : PlaneL2) :
    translateL2 a (multiplier μ hm hk hb f)=
      multiplier (fun z => μ (z+a))
        (hm.comp_quasiMeasurePreserving (measurePreserving_add_right volume a).quasiMeasurePreserving)
        hk ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb)
        (translateL2 a f) := by
  apply Lp.ext
  filter_upwards [translateL2_ae a (multiplier μ hm hk hb f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (multiplier_ae μ hm hk hb f),
    multiplier_ae (fun z => μ (z+a)) _ hk _ (translateL2 a f),translateL2_ae a f]
      with z h1 h2 h3 h4
  simp only [Function.comp_def] at h2
  rw [h1,h2,h3,h4]
lemma lipschitz_coefficient_quotient (μ : ℂ → ℂ) {L : NNReal}
    (hL : LipschitzWith L μ) (v z : ℂ) (t : ℝ) :
    ‖t⁻¹ • (μ (z+t • v)-μ z)‖ ≤ L*‖v‖ := by
  by_cases ht : t=0
  · simp only [ht,inv_zero,zero_smul,norm_zero]
    positivity
  have hh := hL.dist_le_mul (z+t • v) z
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  calc
    |t|⁻¹*‖μ (z+t • v)-μ z‖ ≤ |t|⁻¹*(L*(|t| *‖v‖)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (abs_nonneg _))
    _ = L*‖v‖ := by field_simp
theorem hasDerivAt_translate_multiplier (μ d : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) (hdm : AEStronglyMeasurable d volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    {L : NNReal} (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖)
    (f f' : PlaneL2) (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (multiplier μ hm hk hb f))
      (multiplier μ hm hk hb f'+
        multiplier d hdm (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdb f) 0 := by
  let am (t : ℝ) := hm.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving
  let ab (t : ℝ) := (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hb
  have hq (t : ℝ) : ∀ᵐ z ∂volume,
      ‖t⁻¹ • (μ (z+t • v)-μ (z+(0:ℝ) • v))‖ ≤ L*‖v‖ := by
    exact .of_forall fun z => by simpa using lipschitz_coefficient_quotient μ hL v z t
  have ht := hasDerivAt_multiplier_product (fun t z => μ (z+t • v)) d am hdm hk
    (mul_nonneg L.coe_nonneg (norm_nonneg v)) ab hq hdb (.of_forall hd)
    (fun t : ℝ => translateL2 (t • v) f) f' hf
  have he : (fun t : ℝ => multiplier (fun z => μ (z+t • v)) (am t) hk (ab t)
      (translateL2 (t • v) f))=
      (fun t : ℝ => translateL2 (t • v) (multiplier μ hm hk hb f)) := by
    funext t
    exact (translate_multiplier (t • v) μ hm hk hb f).symm
  rw [he] at ht
  simpa only [zero_smul,add_zero,translateL2_zero] using ht
theorem differentiated_beltrami (μ d : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) (hdm : AEStronglyMeasurable d volume)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    {L : NNReal} (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0)
    (hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖)
    (h b h' b' : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (hh : HasDerivAt (fun t : ℝ => translateL2 (t • v) h) h' 0)
    (hb' : HasDerivAt (fun t : ℝ => translateL2 (t • v) b) b' 0) :
    h'-multiplier μ hm hk hb (beurling h')=
      b'+multiplier d hdm (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdb (beurling h) := by
  have hs : HasDerivAt (fun t : ℝ => translateL2 (t • v) (beurling h)) (beurling h') 0 := by
    have ht := (beurling.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
    change HasDerivAt (fun t : ℝ => beurling (translateL2 (t • v) h)) (beurling h') 0 at ht
    simpa only [translate_beurling] using ht
  have hp := hasDerivAt_translate_multiplier μ d hm hdm hk hb hL v hd hdb (beurling h) (beurling h') hs
  have ht := hh.sub hp
  have hf : (fun t : ℝ => translateL2 (t • v) h-
      translateL2 (t • v) (multiplier μ hm hk hb (beurling h)))=
      (fun t : ℝ => translateL2 (t • v) b) := by
    funext t
    rw [← map_sub,he]
  change HasDerivAt (fun t : ℝ => translateL2 (t • v) h-
      translateL2 (t • v) (multiplier μ hm hk hb (beurling h))) _ 0 at ht
  rw [hf] at ht
  have hu := ht.unique hb'
  rw [← hu]
  abel
lemma translateL2_comp (a b : ℂ) (f : PlaneL2) :
    translateL2 a (translateL2 b f)=translateL2 (a+b) f := by
  apply Lp.ext
  filter_upwards [translateL2_ae a (translateL2 b f),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp (translateL2_ae b f),
    translateL2_ae (a+b) f] with z h1 h2 h3
  simp only [Function.comp_def] at h2
  rw [h1,h2,h3,add_assoc]
lemma hasDerivAt_translateL2_at (f f' : PlaneL2) (v : ℂ)
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translateL2 (s • v) f) (translateL2 (t • v) f') t := by
  have ht : Tendsto (fun s : ℝ => s⁻¹ • (translateL2 (s • v) f-f))
      (𝓝[≠] 0) (𝓝 f') := by
    simpa only [zero_add,zero_smul,translateL2_zero] using hf.tendsto_slope_zero
  have hmap := (translateL2 (t • v)).continuous.continuousAt.tendsto.comp ht
  have he (s : ℝ) : translateL2 (t • v) (s⁻¹ • (translateL2 (s • v) f-f))=
      s⁻¹ • (translateL2 ((t+s) • v) f-translateL2 (t • v) f) := by
    have hsmul : translateL2 (t • v) (s⁻¹ • (translateL2 (s • v) f-f))=
        s⁻¹ • translateL2 (t • v) (translateL2 (s • v) f-f) :=
      (translateL2 (t • v)).toLinearMap.map_smul_of_tower _ _
    rw [hsmul,map_sub,translateL2_comp,← add_smul]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [Function.comp_def,he] using hmap
lemma translation_line_bound (f f' : PlaneL2) (v : ℂ)
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) f' 0) (t : ℝ) :
    ‖translateL2 (t • v) f-f‖ ≤ ‖f'‖*|t| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (hasDerivAt_translateL2_at f f' v hf s).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (translateL2 (s • v)).norm_map f' |>.le)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
  simpa only [zero_smul,translateL2_zero,sub_zero,Real.norm_eq_abs] using hh
theorem translation_bound_of_coordinate_derivatives (f fx fy : PlaneL2)
    (hx : HasDerivAt (fun t : ℝ => translateL2 (t • (1:ℂ)) f) fx 0)
    (hy : HasDerivAt (fun t : ℝ => translateL2 (t • Complex.I) f) fy 0) (a : ℂ) :
    ‖translateL2 a f-f‖ ≤ (‖fx‖+‖fy‖)*‖a‖ := by
  have ha : a=(a.re : ℝ) • (1:ℂ)+(a.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have he : ‖translateL2 a f-translateL2 (a.re • (1:ℂ)) f‖=
      ‖translateL2 (a.im • Complex.I) f-f‖ := by
    rw [show translateL2 a f = translateL2 (a.re • 1) (translateL2 (a.im • Complex.I) f) by
      rw [translateL2_comp, ← ha], ← map_sub]
    exact (translateL2 (a.re • (1:ℂ))).norm_map _
  calc
    ‖translateL2 a f-f‖ ≤ ‖translateL2 a f-translateL2 (a.re • (1:ℂ)) f‖+
        ‖translateL2 (a.re • (1:ℂ)) f-f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖translateL2 (a.im • Complex.I) f-f‖+‖translateL2 (a.re • (1:ℂ)) f-f‖ := by rw [he]
    _ ≤ ‖fy‖*|a.im|+‖fx‖*|a.re| :=
      add_le_add (translation_line_bound f fy Complex.I hy a.im)
        (translation_line_bound f fx 1 hx a.re)
    _ ≤ (‖fx‖+‖fy‖)*‖a‖ := by
      nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm a) (norm_nonneg fy),
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm a) (norm_nonneg fx)]
theorem beltrami_solution_difference
    (μ ν : ℂ → ℂ) (hm : AEStronglyMeasurable μ volume)
    (hn : AEStronglyMeasurable ν volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (hc : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (h h' b b' : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (he' : h'-multiplier ν hn hk hc (beurling h')=b') :
    ‖h'-h‖ ≤ (‖b'-b‖+
      ‖multiplier ν hn hk hc (beurling h)-multiplier μ hm hk hb (beurling h)‖)/(1-k) := by
  let M := multiplier μ hm hk hb
  let N := multiplier ν hn hk hc
  have hid : h'-h = N (beurling (h'-h))+(b'-b)+(N (beurling h)-M (beurling h)) := by
    rw [map_sub,map_sub]
    change h-M (beurling h)=b at he
    change h'-N (beurling h')=b' at he'
    rw [← he,← he']
    abel
  have hnorm : ‖h'-h‖ ≤ k*‖h'-h‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ := by
    calc
      ‖h'-h‖ = ‖N (beurling (h'-h))+(b'-b)+(N (beurling h)-M (beurling h))‖ := congrArg norm hid
      _ ≤ ‖N (beurling (h'-h))‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ k*‖h'-h‖+‖b'-b‖+‖N (beurling h)-M (beurling h)‖ := by
        gcongr
        exact (norm_multiplyLp_le ν hn hk hc (beurling (h'-h))).trans_eq
          (by rw [norm_beurling])
  apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
  nlinarith
theorem beltrami_translation_estimate (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    (a : ℂ) {c : ℝ} (hc : ∀ᵐ z ∂volume, ‖μ (z+a)-μ z‖ ≤ c) :
    ‖translateL2 a h-h‖ ≤ (‖translateL2 a b-b‖+c*‖h‖)/(1-k) := by
  let hm' := hm.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume a).quasiMeasurePreserving
  let hb' := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hb
  have he' : translateL2 a h-
      multiplier (fun z => μ (z+a)) hm' hk hb' (beurling (translateL2 a h))=
      translateL2 a b := by
    have ht := congrArg (translateL2 a) he
    rw [map_sub,translate_multiplier,translate_beurling] at ht
    exact ht
  have hd := beltrami_solution_difference μ (fun z => μ (z+a)) hm hm' hk hk1 hb hb'
    h (translateL2 a h) b (translateL2 a b) he he'
  refine hd.trans (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (sub_pos.mpr hk1).le)
  rw [← norm_beurling h]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub
    (multiplier (fun z => μ (z+a)) hm' hk hb' (beurling h))
    (multiplier μ hm hk hb (beurling h)),
    multiplier_ae (fun z => μ (z+a)) hm' hk hb' (beurling h),
    multiplier_ae μ hm hk hb (beurling h),hc] with z h1 h2 h3 h4
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
theorem beltrami_difference_quotient_bound (μ : ℂ → ℂ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b)
    {L : NNReal} (hL : LipschitzWith L μ) {B : ℝ}
    (hB : ∀ a : ℂ, ‖translateL2 a b-b‖ ≤ B*‖a‖) (a : ℂ) :
    ‖translateL2 a h-h‖ ≤ ((B+L*‖h‖)/(1-k))*‖a‖ := by
  have hc : ∀ᵐ z ∂volume, ‖μ (z+a)-μ z‖ ≤ L*‖a‖ := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [dist_eq_norm,add_sub_cancel_left] using hL.dist_le_mul (z+a) z
  have hh := beltrami_translation_estimate μ hm hk hk1 hb h b he a hc
  calc
    ‖translateL2 a h-h‖ ≤ (‖translateL2 a b-b‖+(L*‖a‖)*‖h‖)/(1-k) := hh
    _ ≤ (B*‖a‖+(L*‖a‖)*‖h‖)/(1-k) :=
      div_le_div_of_nonneg_right (add_le_add (hB a) le_rfl) (sub_pos.mpr hk1).le
    _ = _ := by ring
public def axis (b : Bool) : ℂ := if b then Complex.I else 1
public def Sobolev : ℕ → PlaneL2 → Prop
  | 0, _ => True
  | n+1, f => Sobolev n f ∧ ∀ b : Bool, ∃ df : PlaneL2,
      HasDerivAt (fun t : ℝ => translateL2 (t • axis b) f) df 0 ∧ Sobolev n df
public def BoundedSmooth : ℕ → (ℂ → ℂ) → Prop
  | 0, μ => AEStronglyMeasurable μ volume ∧ ∃ K : NNReal, ∀ z, ‖μ z‖ ≤ K
  | n+1, μ => BoundedSmooth n μ ∧ ∃ L : NNReal, LipschitzWith L μ ∧
      ∀ b : Bool, ∃ d : ℂ → ℂ, BoundedSmooth n d ∧
        ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • axis b)) (d z) 0
lemma BoundedSmooth.zero {n : ℕ} {μ : ℂ → ℂ} (h : BoundedSmooth n μ) :
    BoundedSmooth 0 μ := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1
lemma Sobolev.add {n : ℕ} {f g : PlaneL2} (hf : Sobolev n f) (hg : Sobolev n g) :
    Sobolev n (f+g) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1 hg.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    obtain ⟨dg, hdg, hrg⟩ := hg.2 b
    refine ⟨df+dg, ?_, ih hrf hrg⟩
    have heq : (fun t : ℝ => translateL2 (t • axis b) (f + g)) =
        (fun t => translateL2 (t • axis b) f) + (fun t => translateL2 (t • axis b) g) :=
      funext fun t => map_add (translateL2 (t • axis b)) f g
    rw [heq]; exact hdf.add hdg
lemma hasDerivAt_translate_beurling {f df : PlaneL2} {v : ℂ}
    (hf : HasDerivAt (fun t : ℝ => translateL2 (t • v) f) df 0) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (beurling f)) (beurling df) 0 := by
  have ht := (beurling.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  change HasDerivAt (fun t : ℝ => beurling (translateL2 (t • v) f)) (beurling df) 0 at ht
  simpa only [translate_beurling] using ht
lemma Sobolev.beurling {n : ℕ} {f : PlaneL2} (hf : Sobolev n f) :
    Sobolev n (beurling f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    exact ⟨CannonBeltrami.beurling df, hasDerivAt_translate_beurling hdf, ih hrf⟩
lemma coefficient_derivative_bound (μ d : ℂ → ℂ) {L : NNReal}
    (hL : LipschitzWith L μ) (v : ℂ)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => μ (z+t • v)) (d z) 0) (z : ℂ) :
    ‖d z‖ ≤ L*‖v‖ := by
  have ht : Tendsto (fun t : ℝ => ‖t⁻¹ • (μ (z+t • v)-μ z)‖)
      (𝓝[≠] 0) (𝓝 ‖d z‖) := by
    simpa only [zero_add,zero_smul,add_zero] using (hd z).tendsto_slope_zero.norm
  exact le_of_tendsto ht (.of_forall fun t => lipschitz_coefficient_quotient μ hL v z t)
lemma Sobolev.multiplier {n : ℕ} {f : PlaneL2} (hf : Sobolev n f)
    (μ : ℂ → ℂ) (hμ : BoundedSmooth n μ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) :
    Sobolev n (multiplier μ hm hk hb f) := by
  induction n generalizing f μ k with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1 μ hμ.1 hm hk hb, fun b => ?_⟩
    obtain ⟨L,hL,hds⟩ := hμ.2
    obtain ⟨d,hd,he⟩ := hds b
    obtain ⟨df,hdf,hrf⟩ := hf.2 b
    have hdb : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖axis b‖ :=
      Filter.Eventually.of_forall (coefficient_derivative_bound μ d hL (axis b) he)
    let M := CannonBeltrami.multiplier d hd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg (axis b))) hdb
    refine ⟨CannonBeltrami.multiplier μ hm hk hb df + M f, ?_, ?_⟩
    · exact hasDerivAt_translate_multiplier μ d hm hd.zero.1 hk hb hL (axis b) he hdb f df hdf
    · exact (ih hrf μ hμ.1 hm hk hb).add
        (ih hf.1 d hd hd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg (axis b))) hdb)
lemma Sobolev.translation_bound {n : ℕ} {f : PlaneL2} (hf : Sobolev (n+1) f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℂ, ‖translateL2 a f-f‖ ≤ B*‖a‖ := by
  obtain ⟨fx,hx,_⟩ := hf.2 false
  obtain ⟨fy,hy,_⟩ := hf.2 true
  refine ⟨‖fx‖+‖fy‖, add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  exact translation_bound_of_coordinate_derivatives f fx fy hx hy
theorem beltrami_sobolev {n : ℕ} (μ : ℂ → ℂ) (hμ : BoundedSmooth n μ)
    (hm : AEStronglyMeasurable μ volume) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h b : PlaneL2)
    (he : h-multiplier μ hm hk hb (beurling h)=b) (hrb : Sobolev n b) :
    Sobolev n h := by
  induction n generalizing h b with
  | zero => trivial
  | succ n ih =>
    have hrh : Sobolev n h := ih hμ.1 h b he hrb.1
    obtain ⟨L,hL,hds⟩ := hμ.2
    obtain ⟨B,hB,hBt⟩ := hrb.translation_bound
    let C : ℝ := (B+L*‖h‖)/(1-k)
    have hC : 0 ≤ C := div_nonneg (add_nonneg hB (mul_nonneg L.coe_nonneg (norm_nonneg _)))
      (sub_pos.mpr hk1).le
    have hCt (a : ℂ) : ‖translateL2 a h-h‖ ≤ C*‖a‖ :=
      beltrami_difference_quotient_bound μ hm hk hk1 hb h b he hL hBt a
    refine ⟨hrh, fun j => ?_⟩
    let v := axis j
    let hd := (memLp_directionSymbol_of_translation_bound h hC hCt v).1
    let dh := planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier h z))
    have hdh : HasDerivAt (fun t : ℝ => translateL2 (t • v) h) dh 0 :=
      hasDerivAt_translateL2 h v hd
    obtain ⟨d,hrd,hder⟩ := hds j
    obtain ⟨db,hdb,hrdb⟩ := hrb.2 j
    have hdbound : ∀ᵐ z ∂volume, ‖d z‖ ≤ L*‖v‖ :=
      Filter.Eventually.of_forall (coefficient_derivative_bound μ d hL v hder)
    let M := multiplier d hrd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdbound
    have hde : dh-multiplier μ hm hk hb (beurling dh)=db+M (beurling h) :=
      differentiated_beltrami μ d hm hrd.zero.1 hk hb hL v hder hdbound h b dh db he hdh hdb
    have hrs : Sobolev n (db+M (beurling h)) := hrdb.add
      (hrh.beurling.multiplier d hrd hrd.zero.1 (mul_nonneg L.coe_nonneg (norm_nonneg v)) hdbound)
    exact ⟨dh, hdh, ih hμ.1 dh (db+M (beurling h)) hde hrs⟩
open scoped SchwartzMap LineDeriv FourierTransform
lemma schwartz_lipschitz (f : SchwartzMap ℂ ℂ) : ∃ L : NNReal, LipschitzWith L f := by
  let d := SchwartzMap.fderivCLM ℝ ℂ ℂ f
  let K : NNReal := ⟨SchwartzMap.seminorm ℝ 0 0 d, apply_nonneg _ _⟩
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le f.differentiable ?_⟩
  intro z
  change ‖fderiv ℝ f z‖₊ ≤ K
  exact_mod_cast d.norm_le_seminorm ℝ z
lemma schwartz_line_derivative (f : SchwartzMap ℂ ℂ) (v z : ℂ) :
    HasDerivAt (fun t : ℝ => f (z+t • v)) (∂_{v} f z) 0 := by
  have ht := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hf := (f.hasFDerivAt (z+(0:ℝ) • v)).comp_hasDerivAt 0 ht
  have h1 : (fun t : ℝ => f (z + t • v)) = f ∘ (fun t : ℝ => z + t • v) := rfl
  have h2 : (∂_{v} f) z = (fderiv ℝ f (z + (0 : ℝ) • v)) ((1 : ℝ) • v) := by
    simp only [zero_smul, add_zero, one_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [h1, h2]; exact hf
lemma schwartz_boundedSmooth (n : ℕ) (f : SchwartzMap ℂ ℂ) : BoundedSmooth n f := by
  induction n generalizing f with
  | zero =>
    exact ⟨f.continuous.aestronglyMeasurable,
      ⟨⟨SchwartzMap.seminorm ℝ 0 0 f, apply_nonneg _ _⟩, f.norm_le_seminorm ℝ⟩⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := schwartz_lipschitz f
    exact ⟨ih f, L,hL,fun b => ⟨(∂_{axis b} f : SchwartzMap ℂ ℂ), ih _, schwartz_line_derivative f (axis b)⟩⟩
lemma fourier_schwartz_derivative_ae (f : SchwartzMap ℂ ℂ) (v : ℂ) :
    planeFourier ((∂_{v} f).toLp 2) =ᵐ[volume]
      fun z => directionSymbol v z*planeFourier (f.toLp 2) z := by
  have hd : planeFourier ((∂_{v} f).toLp 2)=(𝓕 (∂_{v} f)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have hf : planeFourier (f.toLp 2)=(𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq _
  rw [hd,hf]
  filter_upwards [(𝓕 (∂_{v} f)).coeFn_toLp 2 volume,(𝓕 f).coeFn_toLp 2 volume] with z h1 h2
  rw [h1,h2,SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply htemp]
  simp [directionSymbol,real_inner_comm,smul_eq_mul,mul_assoc]
lemma hasDerivAt_translateL2_of_fourier (f df : PlaneL2) (v : ℂ)
    (hae : planeFourier df =ᵐ[volume] fun z => directionSymbol v z*planeFourier f z) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) f) df 0 := by
  have hd : MemLp (fun z => directionSymbol v z*planeFourier f z) 2 volume :=
    MemLp.ae_eq hae (Lp.memLp (planeFourier df))
  have he : hd.toLp (fun z => directionSymbol v z*planeFourier f z)=planeFourier df := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp hd).trans hae.symm
  have hh := hasDerivAt_translateL2 f v hd
  have hi : planeFourier.symm (hd.toLp (fun z => directionSymbol v z*planeFourier f z))=df := by
    rw [he,planeFourier.symm_apply_apply]
  rw [hi] at hh
  exact hh
lemma schwartz_translation_derivative (f : SchwartzMap ℂ ℂ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => translateL2 (t • v) (f.toLp 2)) ((∂_{v} f).toLp 2) 0 :=
  hasDerivAt_translateL2_of_fourier (f.toLp 2) ((∂_{v} f).toLp 2) v
    (fourier_schwartz_derivative_ae f v)
lemma schwartz_sobolev (n : ℕ) (f : SchwartzMap ℂ ℂ) : Sobolev n (f.toLp 2) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih f, fun b => ⟨(∂_{axis b} f).toLp 2,
      schwartz_translation_derivative f (axis b), ih _⟩⟩
theorem solve_schwartz_beltrami (μ b : SchwartzMap ℂ ℂ) {k : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ h : PlaneL2,
      h-multiplier μ μ.continuous.aestronglyMeasurable hk (.of_forall hb) (beurling h)=b.toLp 2 ∧
      ‖h‖ ≤ ‖b.toLp 2‖/(1-k) ∧ ∀ n : ℕ, Sobolev n h := by
  obtain ⟨h,he,hn,hu⟩ := solve_beltrami_l2 μ μ.continuous.aestronglyMeasurable hk hk1
    (.of_forall hb) (b.toLp 2)
  exact ⟨h,he,hn,fun n => beltrami_sobolev μ (schwartz_boundedSmooth n μ)
    μ.continuous.aestronglyMeasurable hk hk1 (.of_forall hb) h (b.toLp 2) he (schwartz_sobolev n b)⟩
lemma Sobolev.smul {n : ℕ} {f : PlaneL2} (hf : Sobolev n f) (c : ℂ) :
    Sobolev n (c • f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1, fun b => ?_⟩
    obtain ⟨df, hdf, hrf⟩ := hf.2 b
    refine ⟨c • df, ?_, ih hrf⟩
    have heq : (fun t : ℝ => translateL2 (t • axis b) (c • f)) =
        fun t => c • translateL2 (t • axis b) f :=
      funext fun t => map_smul (translateL2 (t • axis b)) c f
    rw [heq]; exact hdf.const_smul c
lemma Sobolev.sub {n : ℕ} {f g : PlaneL2} (hf : Sobolev n f) (hg : Sobolev n g) :
    Sobolev n (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))
public def SmoothL2 (f : PlaneL2) : Prop := ∀ n : ℕ, Sobolev n f
lemma SmoothL2.derivative {f : PlaneL2} (hf : SmoothL2 f) (j : Bool) :
    ∃ df : PlaneL2, SmoothL2 df ∧
      planeFourier df =ᵐ[volume] fun z => directionSymbol (axis j) z*planeFourier f z := by
  obtain ⟨C,hC,hCt⟩ := (hf 1).translation_bound
  let hd := (memLp_directionSymbol_of_translation_bound f hC hCt (axis j)).1
  let df := planeFourier.symm (hd.toLp (fun z => directionSymbol (axis j) z*planeFourier f z))
  have hdf : HasDerivAt (fun t : ℝ => translateL2 (t • axis j) f) df 0 :=
    hasDerivAt_translateL2 f (axis j) hd
  refine ⟨df,?_,?_⟩
  · intro n
    obtain ⟨g,hg,hrg⟩ := (hf (n+1)).2 j
    rwa [hdf.unique hg]
  · change planeFourier (planeFourier.symm _) =ᵐ[volume] _
    rw [planeFourier.apply_symm_apply]
    exact MemLp.coeFn_toLp hd
lemma directionSymbol_square_sum (z : ℂ) :
    directionSymbol 1 z ^ 2 + directionSymbol Complex.I z ^ 2 =
      -(4*Real.pi^2:ℂ)*(‖z‖^2:ℝ) := by
  have hx : inner ℝ (1:ℂ) z=z.re := by
    simp [real_inner_eq_re_inner,RCLike.inner_apply]
  have hy : inner ℝ Complex.I z=z.im := by
    simp [real_inner_eq_re_inner,RCLike.inner_apply]
  rw [directionSymbol,directionSymbol,hx,hy,Complex.sq_norm,Complex.normSq_apply]
  push_cast
  calc
    (2*↑Real.pi*Complex.I*↑z.re)^2+(2*↑Real.pi*Complex.I*↑z.im)^2 =
      4*↑Real.pi^2*Complex.I^2*((z.re:ℂ)^2+(z.im:ℂ)^2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring
lemma bessel_pointwise (z w : ℂ) :
    w-(4*Real.pi^2:ℂ)⁻¹*
      (directionSymbol 1 z*(directionSymbol 1 z*w)+
       directionSymbol Complex.I z*(directionSymbol Complex.I z*w)) =
      (1+(‖z‖^2:ℝ):ℂ)*w := by
  have hpi : (4*Real.pi^2:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : (0:ℝ)<4*Real.pi^2))
  calc
    _ = w-(4*Real.pi^2:ℂ)⁻¹*
      ((directionSymbol 1 z^2+directionSymbol Complex.I z^2)*w) := by ring
    _ = _ := by rw [directionSymbol_square_sum]; field_simp; ring
lemma fourier_bessel_ae (f dxx dyy : PlaneL2) :
    planeFourier (f-(4*Real.pi^2:ℂ)⁻¹ • (dxx+dyy)) =ᵐ[volume]
      fun z => planeFourier f z-(4*Real.pi^2:ℂ)⁻¹*
        (planeFourier dxx z+planeFourier dyy z) := by
  let c : ℂ := (4*Real.pi^2:ℂ)⁻¹
  rw [map_sub,map_smul,map_add]
  filter_upwards [Lp.coeFn_sub (planeFourier f) (c • (planeFourier dxx+planeFourier dyy)),
    Lp.coeFn_smul c (planeFourier dxx+planeFourier dyy),
    Lp.coeFn_add (planeFourier dxx) (planeFourier dyy)] with z h1 h2 h3
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply] at h1 h2 h3
  rw [h1,h2,h3]
  rfl
lemma SmoothL2.bessel_step {f : PlaneL2} (hf : SmoothL2 f) :
    ∃ g : PlaneL2, SmoothL2 g ∧
      planeFourier g =ᵐ[volume] fun z => (1+(‖z‖^2:ℝ):ℂ)*planeFourier f z := by
  obtain ⟨dx,hrx,hx⟩ := hf.derivative false
  obtain ⟨dy,hry,hy⟩ := hf.derivative true
  obtain ⟨dxx,hrxx,hxx⟩ := hrx.derivative false
  obtain ⟨dyy,hryy,hyy⟩ := hry.derivative true
  let c : ℂ := (4*Real.pi^2:ℂ)⁻¹
  refine ⟨f-c • (dxx+dyy),fun n => (hf n).sub (((hrxx n).add (hryy n)).smul c),?_⟩
  filter_upwards [hx,hy,hxx,hyy,fourier_bessel_ae f dxx dyy] with z hx hy hxx hyy hz
  rw [hz,hxx,hyy,hx,hy]
  exact bessel_pointwise z (planeFourier f z)
lemma SmoothL2.fourier_weighted_memLp {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    MemLp (fun z => ((1+‖z‖^2)^n:ℝ)*planeFourier f z) 2 volume := by
  induction n generalizing f with
  | zero => simpa using Lp.memLp (planeFourier f)
  | succ n ih =>
    obtain ⟨g,hrg,hg⟩ := hf.bessel_step
    apply MemLp.ae_eq (hf_Lp:=ih hrg)
    filter_upwards [hg] with z hz
    rw [hz]
    push_cast
    ring
open scoped ContDiff
lemma inverse_weight_memLp : MemLp (fun z : ℂ => (1+‖z‖^2)⁻¹) 2 volume := by
  have hc : Continuous (fun z : ℂ => (1+‖z‖^2)⁻¹) :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z : ℂ => show 1+‖z‖^2 ≠ 0 from ne_of_gt (by positivity))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hdim : (Module.finrank ℝ ℂ:ℝ)<4 := by norm_num
  have hi : Integrable (fun z : ℂ => Real.rpow (1+‖z‖^2) (-4/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E:=ℂ) hdim
  apply hi.congr
  filter_upwards with z
  norm_num [Real.rpow_neg (by positivity : (0:ℝ)≤1+‖z‖^2),Real.rpow_two,inv_pow]
lemma SmoothL2.fourier_weighted_integrable {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    Integrable (fun z => (1+‖z‖^2)^n*‖planeFourier f z‖) volume := by
  have hi := inverse_weight_memLp.integrable_mul (hf.fourier_weighted_memLp (n+1)).norm
  apply hi.congr
  filter_upwards with z
  change (1+‖z‖^2)⁻¹*‖((1+‖z‖^2)^(n+1):ℝ)*planeFourier f z‖=_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+‖z‖^2)^(n+1)),pow_succ]
  have hn : (1+‖z‖^2) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  rw [pow_succ]
  ring
lemma SmoothL2.fourier_moments {f : PlaneL2} (hf : SmoothL2 f) (n : ℕ) :
    Integrable (fun z => ‖z‖^n*‖planeFourier f z‖) volume := by
  apply (hf.fourier_weighted_integrable n).mono'
    (((continuous_norm.pow n).aestronglyMeasurable).mul
      (Lp.memLp (planeFourier f)).aestronglyMeasurable.norm)
  apply Filter.Eventually.of_forall
  intro z
  change ‖‖z‖^n*‖planeFourier f z‖‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  nlinarith [sq_nonneg (‖z‖-1)]
lemma SmoothL2.fourier_integrable {f : PlaneL2} (hf : SmoothL2 f) :
    Integrable (planeFourier f : ℂ → ℂ) volume := by
  apply integrable_norm_iff (Lp.memLp (planeFourier f)).aestronglyMeasurable |>.mp
  simpa using hf.fourier_moments 0
public def smoothRepresentative (f : PlaneL2) : ℂ → ℂ := 𝓕⁻ (planeFourier f : ℂ → ℂ)
lemma SmoothL2.contDiff {f : PlaneL2} (hf : SmoothL2 f) :
    ContDiff ℝ ∞ (smoothRepresentative f) := by
  have hc : ContDiff ℝ ∞ (𝓕 (planeFourier f : ℂ → ℂ)) :=
    Real.contDiff_fourier (fun n _ => hf.fourier_moments n)
  have he : smoothRepresentative f=(fun z => (𝓕 (planeFourier f : ℂ → ℂ)) (-z)) := by
    funext z
    exact Real.fourierInv_eq_fourier_neg _ _
  rw [he]
  exact hc.comp contDiff_neg
end CannonBeltrami
end
end
end
end
end
end
end
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m22 : Prop := ∀ (i : Fin 2), Function.Involutive (OAI.CircleDomainRigidity.axialSwap i)
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m22
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → OAI.CD_SM.m22 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
