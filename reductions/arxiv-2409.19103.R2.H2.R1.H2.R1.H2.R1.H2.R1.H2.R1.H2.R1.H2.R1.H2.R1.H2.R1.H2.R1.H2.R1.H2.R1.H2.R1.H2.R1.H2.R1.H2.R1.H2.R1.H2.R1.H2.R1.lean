import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Uniformization.HeightTestLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem height_test_integral_tendsto
    (f : ℕ → EuclideanPlane → ℝ) (hf : ∀ n, Continuous (f n))
    {v : EuclideanPlane → ℝ}
    (hp : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (v p)))
    (hb : ∀ K : Set EuclideanPlane, IsCompact K →
      ∃ C : ℝ, ∀ n p, p ∈ K → ‖f n p‖ ≤ C)
    {ψ : EuclideanPlane → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ p, f n p*ψ p) atTop (𝓝 (∫ p, v p*ψ p)) := by
  obtain ⟨C, hC⟩ := hb (tsupport ψ) hs.isCompact
  apply tendsto_integral_of_dominated_convergence (bound := fun p => C*‖ψ p‖)
  · intro n
    exact (hf n).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · exact (hψ.integrable_of_hasCompactSupport hs).norm.const_mul C
  · intro n
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ tsupport ψ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC n p hp) (norm_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero, norm_zero, le_refl]
  · exact Eventually.of_forall (fun p => (hp p).mul_const (ψ p))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakHeightIdentification ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def heightLimitGradient (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
    (p : EuclideanPlane) : EuclideanPlane :=
  WithLp.toLp 2 (fun i => if i = 0 then G₀ p else G₁ p+1)
 theorem weak_height_identification
    (f : ℕ → EuclideanPlane → ℂ) (D : ∀ n, PlaneLocalWeakComplex (f n))
    (hf : ∀ n, Continuous (f n)) {v : EuclideanPlane → ℝ}
    (hp : ∀ p, Tendsto (fun n => (f n p).im) atTop (𝓝 (v p)))
    (hb : ∀ K : Set EuclideanPlane, IsCompact K →
      ∃ C : ℝ, ∀ n p, p ∈ K → ‖(f n p).im‖ ≤ C)
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
    (h₀ : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ p, (D n).imagGradient p 0*w p) atTop (𝓝 (∫ p, G₀ p*w p)))
    (h₁ : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ p, ((D n).imagGradient p 1-1)*w p) atTop (𝓝 (∫ p, G₁ p*w p))) :
    DeGiorgi.HasWeakGrad (heightLimitGradient G₀ G₁) v univ := by
  have hpair {u : ℕ → EuclideanPlane → ℝ} {G : EuclideanPlane → ℝ}
      (h : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
        Tendsto (fun n => ∫ p, u n p*w p) atTop (𝓝 (∫ p, G p*w p)))
      {ψ : EuclideanPlane → ℝ} (hψ : MemLp ψ 2 volume) :
      Tendsto (fun n => ∫ p, u n p*ψ p) atTop (𝓝 (∫ p, G p*ψ p)) := by
    have he (a : EuclideanPlane → ℝ) :
        (∫ p, a p*hψ.toLp ψ p) = ∫ p, a p*ψ p := by
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with p hp
      rw [hp]
    simpa only [he] using h (hψ.toLp ψ)
  intro i ψ hψ hs _
  simp only [Measure.restrict_univ]
  let test : EuclideanPlane → ℝ := fun p => fderiv ℝ ψ p (EuclideanSpace.single i 1)
  have ht : Continuous test := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hst : HasCompactSupport test := hs.fderiv_apply (𝕜 := ℝ) _
  have hl := height_test_integral_tendsto (fun n p => (f n p).im)
    (fun n => Complex.continuous_im.comp (hf n)) hp hb ht hst
  have hψL : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hs
  have hright : Tendsto (fun n => ∫ p, (D n).imagGradient p i*ψ p) atTop
      (𝓝 (∫ p, heightLimitGradient G₀ G₁ p i*ψ p)) := by
    fin_cases i
    · simpa [heightLimitGradient] using hpair h₀ hψL
    · have hh := (hpair h₁ hψL).add_const (∫ p, ψ p)
      have hψI : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hs
      have he (n : ℕ) : (∫ p, ((D n).imagGradient p 1-1)*ψ p)+(∫ p, ψ p) =
          ∫ p, (D n).imagGradient p 1*ψ p := by
        have hadd := integral_add (((D n).error_memLp (hI n)).2.integrable_mul hψL) hψI
        simp only [Pi.mul_apply] at hadd
        rw [← hadd]
        congr 1
        funext p
        ring
      have hG : (∫ p, G₁ p*ψ p)+(∫ p, ψ p) = ∫ p, (G₁ p+1)*ψ p := by
        have hadd := integral_add ((Lp.memLp G₁).integrable_mul hψL) hψI
        simp only [Pi.mul_apply] at hadd
        rw [← hadd]
        congr 1
        funext p
        ring
      simpa [he, hG, heightLimitGradient] using hh
  have hweak (n : ℕ) : (∫ p, (f n p).im*test p) =
      -(∫ p, (D n).imagGradient p i*ψ p) := by
    simpa only [Measure.restrict_univ] using (D n).imag_weak i ψ hψ hs (subset_univ _)
  have hh : Tendsto (fun n => -(∫ p, (D n).imagGradient p i*ψ p)) atTop
      (𝓝 (∫ p, v p*test p)) := hl.congr' (Eventually.of_forall hweak)
  exact tendsto_nhds_unique hh hright.neg
 public def heightLimitWitness (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    (hw : DeGiorgi.HasWeakGrad (heightLimitGradient G₀ G₁) v univ) (R : ℝ) :
    DeGiorgi.MemW1pWitness 2 v (ball 0 R) where
  memLp := continuous_memLp_ball hv R
  weakGrad := heightLimitGradient G₀ G₁
  weakGrad_component_memLp := by
    intro i
    let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    fin_cases i
    · exact (Lp.memLp G₀).restrict _
    · exact ((Lp.memLp G₁).restrict _).add (memLp_const 1)
  isWeakGrad := fun i => weakPartial_restrict_from_univ (hw i) _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakHeightNull ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weak_height_gradient_zero
    (f : ℕ → EuclideanPlane → ℂ) (D : ∀ n, PlaneLocalWeakComplex (f n))
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
    (h₀ : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ p, (D n).imagGradient p 0*w p) atTop (𝓝 (∫ p, G₀ p*w p)))
    (h₁ : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ p, ((D n).imagGradient p 1-1)*w p) atTop (𝓝 (∫ p, G₁ p*w p)))
    {F : Set EuclideanPlane} (hF : MeasurableSet F) (hFfin : volume F < ∞)
    (he : Tendsto (fun n => ∫ p in F,
      (D n).imagGradient p 0^2+(D n).imagGradient p 1^2) atTop (𝓝 0)) :
    ∀ᵐ p ∂volume.restrict F, heightLimitGradient G₀ G₁ p = 0 := by
  let μ := volume.restrict F
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFfin.ne
  have hG₀ : MemLp G₀ 2 μ := (Lp.memLp G₀).restrict F
  have hG₁ : MemLp (fun p => G₁ p+1) 2 μ := ((Lp.memLp G₁).restrict F).add (memLp_const 1)
  let V₀ := hG₀.toLp G₀
  let V₁ := hG₁.toLp (fun p => G₁ p+1)
  have hm₀ (n : ℕ) : MemLp (fun p => (D n).imagGradient p 0) 2 μ :=
    (((D n).error_memLp (hI n)).1).restrict F
  have hm₁ (n : ℕ) : MemLp (fun p => (D n).imagGradient p 1) 2 μ := by
    have hh := ((((D n).error_memLp (hI n)).2).restrict F).add (memLp_const (1 : ℝ))
    convert hh using 1
    funext p
    simp only [Pi.add_apply]
    ring
  have hp₀ (w : Lp ℝ 2 μ) :
      Tendsto (fun n => ∫ p, (D n).imagGradient p 0*w p ∂μ) atTop
        (𝓝 (∫ p, V₀ p*w p ∂μ)) := by
    have hh := restricted_shifted_weak_pairing hF
      (fun n => ((D n).error_memLp (hI n)).1) G₀ h₀ 0 w
    simp only [add_zero] at hh
    convert hh using 1
    congr 1
    apply integral_congr_ae
    filter_upwards [hG₀.coeFn_toLp] with p hp
    rw [hp]
  have hp₁ (w : Lp ℝ 2 μ) :
      Tendsto (fun n => ∫ p, (D n).imagGradient p 1*w p ∂μ) atTop
        (𝓝 (∫ p, V₁ p*w p ∂μ)) := by
    have hh := restricted_shifted_weak_pairing hF
      (fun n => ((D n).error_memLp (hI n)).2) G₁ h₁ 1 w
    simp only [sub_add_cancel] at hh
    convert hh using 1
    congr 1
    apply integral_congr_ae
    filter_upwards [hG₁.coeFn_toLp] with p hp
    rw [hp]
  have hb : (∫ p, V₀ p^2+V₁ p^2 ∂μ) ≤ 0 :=
    paired_L2_energy_le hm₀ hm₁ V₀ V₁ (B := 0) he (Eventually.of_forall (fun n => by
      change (∫ p in F, (D n).imagGradient p 0^2+(D n).imagGradient p 1^2) ≤
        0+(∫ p in F, (D n).imagGradient p 0^2+(D n).imagGradient p 1^2)
      exact le_add_of_nonneg_left (le_refl 0)))
      (hp₀ V₀) (hp₁ V₁)
  have hi : Integrable (fun p => V₀ p^2+V₁ p^2) μ :=
    (Lp.memLp V₀).integrable_sq.add (Lp.memLp V₁).integrable_sq
  have hzero : (∫ p, V₀ p^2+V₁ p^2 ∂μ) = 0 :=
    le_antisymm hb (integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun p => add_nonneg (sq_nonneg (V₀ p)) (sq_nonneg (V₁ p))) hi).mp hzero
  filter_upwards [hae, hG₀.coeFn_toLp, hG₁.coeFn_toLp] with p hp h0 h1
  change V₀ p^2+V₁ p^2 = 0 at hp
  change V₀ p = G₀ p at h0
  change V₁ p = G₁ p+1 at h1
  rw [h0, h1] at hp
  have hp' : G₀ p^2+(G₁ p+1)^2 = 0 := hp
  have hz0 : G₀ p = 0 := by nlinarith [sq_nonneg (G₁ p+1)]
  have hz1 : G₁ p+1 = 0 := by nlinarith [sq_nonneg (G₀ p)]
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i <;> simp [heightLimitGradient, hz0, hz1]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityHeightLimit ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_conductivity_height_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (φ : ℕ → ℂ ≃ₜ ℂ)
    (D : ∀ n, PlaneLocalWeakComplex (fun p => φ n (complexPlaneCoordinates p)))
    {B R : ℝ} (hB0 : 0 ≤ B) (hR : 0 < R)
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (hB : ∀ n, (∫ p, (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) ≤ B)
    (hh : ∀ n, DifferentiableOn ℂ (φ n) {z | R < ‖z‖})
    (hnorm : ∀ n, (fun z => φ n z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hFE : Tendsto (fun n => ∫ p in F,
      (D n).imagGradient p 0^2+(D n).imagGradient p 1^2) atTop (𝓝 0)) :
    ∃ (v : C(ℂ, ℝ)) (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane)) (s : ℕ → ℕ),
      StrictMono s ∧ TendstoLocallyUniformly (fun n z => (φ (s n) z).im) v atTop ∧
      DeGiorgi.HasWeakGrad (heightLimitGradient G₀ G₁) (v ∘ complexPlaneCoordinates) univ ∧
      (∫ p, G₀ p^2+G₁ p^2) ≤ B ∧
      (∀ᵐ p ∂volume.restrict F, heightLimitGradient G₀ G₁ p = 0) := by
  obtain ⟨v, s₀, hs₀, hv⟩ := conductivity_height_subsequence harea φ D hB0 hR hI hB hh hnorm
  obtain ⟨G₀, G₁, s₁, hs₁, h₀, h₁, henergy⟩ := conductivity_weak_error_fields
    (fun n p => φ (s₀ n) (complexPlaneCoordinates p)) (fun n => D (s₀ n))
    (fun n => hI (s₀ n)) (fun n => hB (s₀ n))
  let s := s₀ ∘ s₁
  have hs : StrictMono s := hs₀.comp hs₁
  have hlim : TendstoLocallyUniformly (fun n z => (φ (s n) z).im) v atTop := by
    intro U hU z
    obtain ⟨O, hO, h⟩ := hv U hU z
    exact ⟨O, hO, hs₁.tendsto_atTop.eventually h⟩
  have hpoint (p : EuclideanPlane) :
      Tendsto (fun n => (φ (s n) (complexPlaneCoordinates p)).im) atTop
        (𝓝 (v (complexPlaneCoordinates p))) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ _)
  have hbounded (K : Set EuclideanPlane) (hK : IsCompact K) :
      ∃ C : ℝ, ∀ n p, p ∈ K → ‖(φ (s n) (complexPlaneCoordinates p)).im‖ ≤ C := by
    obtain ⟨S, hS⟩ := hK.isBounded.subset_ball 0
    let T := max (2*R) S
    refine ⟨T+R, ?_⟩
    intro n p hp
    have hpT : complexPlaneCoordinates p ∈ closedBall 0 T := by
      have hpS : ‖p‖ < S := by simpa only [mem_ball, dist_zero_right] using hS hp
      simpa only [mem_closedBall, dist_zero_right, complexPlaneCoordinates_norm] using
        hpS.le.trans (le_max_right (2*R) S)
    simpa only [Real.norm_eq_abs] using normalized_homeomorphic_height_bound harea hR
      (le_max_left (2*R) S) (hh (s n)) (hnorm (s n)) (complexPlaneCoordinates p) hpT
  have hw := weak_height_identification (fun n p => φ (s n) (complexPlaneCoordinates p))
    (fun n => D (s n)) (fun n => (φ (s n)).continuous.comp complexPlaneCoordinates.continuous)
    hpoint hbounded (fun n => hI (s n)) G₀ G₁ h₀ h₁
  have hz := weak_height_gradient_zero (fun n p => φ (s n) (complexPlaneCoordinates p))
    (fun n => D (s n)) (fun n => hI (s n)) G₀ G₁ h₀ h₁ hF.measurableSet
    hF.measure_lt_top (hFE.comp hs.tendsto_atTop)
  exact ⟨v, G₀, G₁, s, hs, hlim, hw, henergy, hz⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.QuasiconformalSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def physicalHomeomorph (φ : ℂ ≃ₜ ℂ) : EuclideanPlane ≃ₜ EuclideanPlane :=
  (complexPlaneCoordinates.toHomeomorph.trans φ).trans
    complexPlaneCoordinates.toHomeomorph.symm
@[simp] theorem physicalHomeomorph_apply (φ : ℂ ≃ₜ ℂ) (x : EuclideanPlane) :
    physicalHomeomorph φ x = complexPlaneCoordinates.symm (φ (complexPlaneCoordinates x)) := rfl
@[simp] theorem physicalHomeomorph_symm (φ : ℂ ≃ₜ ℂ) :
    (physicalHomeomorph φ).symm = physicalHomeomorph φ.symm := rfl
 theorem planeSphere_physicalHomeomorph (φ : ℂ ≃ₜ ℂ) (x : EuclideanPlane) :
    planeSphere (physicalHomeomorph φ x) = φ.onePointCongr (planeSphere x) := by
  simp [planeSphere]
 public def PlaneLocalWeakComplex.HasBoundedDistortion {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ᵐ x ∂volume,
    (D.realGradient x 0)^2 + (D.realGradient x 1)^2 +
      (D.imagGradient x 0)^2 + (D.imagGradient x 1)^2 ≤
        K * |D.realGradient x 0 * D.imagGradient x 1 -
          D.realGradient x 1 * D.imagGradient x 0|
 public def PlaneQuasiconformalCalculus : Prop :=
  ∀ (φ : ℂ ≃ₜ ℂ)
    (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
    D.HasBoundedDistortion →
    ∃ E : PlaneLocalWeakComplex (fun x => φ.symm (complexPlaneCoordinates x)),
      Measure.QuasiMeasurePreserving (physicalHomeomorph φ.symm) volume volume ∧
      ∀ (u : EuclideanPlane → ℝ), Continuous u → HasCompactSupport u →
        ∀ H : DeGiorgi.MemW1pWitness 2 u univ,
        ∃ V : DeGiorgi.MemW1pWitness 2 (u ∘ physicalHomeomorph φ.symm) univ,
          ∀ᵐ x ∂volume, ∀ j : Fin 2,
            V.weakGrad x j =
              H.weakGrad (physicalHomeomorph φ.symm x) 0 * E.realGradient x j +
              H.weakGrad (physicalHomeomorph φ.symm x) 1 * E.imagGradient x j
 theorem quasiconformal_compact_zero_gradient (hqc : PlaneQuasiconformalCalculus)
    (φ : ℂ ≃ₜ ℂ)
    (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hd : D.HasBoundedDistortion) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (H : DeGiorgi.MemW1pWitness 2 u univ) (F : Set EuclideanPlane)
    (hz : ∀ j, ∀ᵐ x ∂volume, x ∈ F → H.weakGrad x j = 0) :
    ∃ V : DeGiorgi.MemW1pWitness 2 (u ∘ physicalHomeomorph φ.symm) univ,
      ∀ j, ∀ᵐ x ∂volume, x ∈ physicalHomeomorph φ '' F → V.weakGrad x j = 0 := by
  obtain ⟨E, hN, hcomp⟩ := hqc φ D hd
  obtain ⟨V, hV⟩ := hcomp u hu hs H
  refine ⟨V, fun j => ?_⟩
  filter_upwards [hV, hN.ae (hz 0), hN.ae (hz 1)] with x hx h0 h1 hxF
  have hin : physicalHomeomorph φ.symm x ∈ F := by
    obtain ⟨y, hy, rfl⟩ := hxF
    simpa only [← physicalHomeomorph_symm, Homeomorph.symm_apply_apply] using hy
  rw [hx j, h0 hin, h1 hin, zero_mul, zero_mul, add_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityDistortion ===
section
open Set Function Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem conductivity_frobenius_bound {k N aX aY vX vY : ℝ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hx : aX = k*vY) (hy : aY = -k*vX) :
    aX^2+aY^2+vX^2+vY^2 ≤ (N+1)*|aX*vY-aY*vX| := by
  have hS : 0 ≤ vX^2+vY^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hk0 : 0 ≤ k := by linarith
  have hc : k^2+1 ≤ (N+1)*k := by
    nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hkN)]
  rw [conductivity_jacobian hx hy, abs_of_nonneg (mul_nonneg hk0 hS), hx, hy]
  nlinarith [mul_le_mul_of_nonneg_right hc hS]
 theorem PlaneLocalWeakComplex.conductivity_boundedDistortion
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (F : Set EuclideanPlane) (n : ℕ) (hn : 1 ≤ n)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) :
    D.HasBoundedDistortion := by
  refine ⟨(n : ℝ)+1, by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  filter_upwards [hsys] with x hx
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 1 ≤ conductivityValue F n x := by
    classical
    simp only [conductivityValue]
    split <;> linarith
  have hkN : conductivityValue F n x ≤ n := by
    classical
    simp only [conductivityValue]
    split <;> linarith
  exact conductivity_frobenius_bound hk hkN hx.1 hx.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalExteriorGerm ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def invertedPrincipalRemainder (F : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun w => F w⁻¹ - w⁻¹) 0 0
 theorem invertedPrincipalRemainder_analytic {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    AnalyticAt ℂ (invertedPrincipalRemainder F) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hd := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).eventually hF
    filter_upwards [hd, self_mem_nhdsWithin] with w hw hw0
    have hn : w ≠ 0 := hw0
    have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hn
    have hh := (hw.comp w hi).sub hi
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hn] with z hz
    exact Function.update_of_ne hz _ _
  · exact continuousAt_update_same.mpr
      (ht.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
 theorem principal_exterior_expansion {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    ∃ (c : ℂ) (T : ℂ → ℂ), AnalyticAt ℂ T 0 ∧
      ∀ z : ℂ, z ≠ 0 → F z - z = c * z⁻¹ + z⁻¹ ^ 2 * T z⁻¹ := by
  let u := invertedPrincipalRemainder F
  have hu : AnalyticAt ℂ u 0 := invertedPrincipalRemainder_analytic hF ht
  have hu0 : u 0 = 0 := Function.update_self _ _ _
  let v := dslope u 0
  let T := dslope v 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  refine ⟨v 0, T, analyticAt_dslope_zero hv, ?_⟩
  intro z hz
  have h1 : z⁻¹ * v z⁻¹ = u z⁻¹ := by
    simpa only [sub_zero, smul_eq_mul, hu0] using sub_smul_dslope u 0 z⁻¹
  have h2 : z⁻¹ * T z⁻¹ = v z⁻¹ - v 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope v 0 z⁻¹
  have he : u z⁻¹ = F z - z := by
    dsimp only [u, invertedPrincipalRemainder]
    rw [Function.update_of_ne (inv_ne_zero hz), inv_inv]
  rw [he] at h1
  linear_combination -h1 - z⁻¹ * h2
 theorem principal_bigO_of_exterior_holomorphic {F : ℂ → ℂ}
    (hF : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  let u := invertedPrincipalRemainder F
  have hu : AnalyticAt ℂ u 0 := invertedPrincipalRemainder_analytic hF ht
  have hu0 : u 0 = 0 := Function.update_self _ _ _
  let v := dslope u 0
  have hv : AnalyticAt ℂ v 0 := analyticAt_dslope_zero hu
  have hb : (fun z : ℂ => v z⁻¹) =O[cobounded ℂ] (fun _ => (1 : ℂ)) := by
    simpa only [Function.comp_def] using
      (hv.continuousAt.isBigO (F := ℂ)).comp_tendsto (tendsto_inv₀_cobounded (α := ℂ))
  have hp := (isBigO_refl (fun z : ℂ => z⁻¹) (cobounded ℂ)).mul hb
  apply hp.congr'
  · have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_singleton.compl_mem_cocompact : {0}ᶜ ∈ cocompact ℂ)
    filter_upwards [hn] with z hz
    have hh := sub_smul_dslope u 0 z⁻¹
    simp only [sub_zero, smul_eq_mul] at hh
    change z⁻¹ * v z⁻¹ = u z⁻¹ - u 0 at hh
    rw [hu0, sub_zero] at hh
    simpa only [u, invertedPrincipalRemainder,
      Function.update_of_ne (inv_ne_zero hz), inv_inv] using hh
  · exact Eventually.of_forall (fun z => mul_one z⁻¹)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalMollificationCongruence ===
section
open Set Filter MeasureTheory Metric Function
open scoped Topology Convolution
noncomputable section
namespace CircleDomainRigidity
 theorem planarMollification_congr_on_ball {u v : EuclideanPlane → ℝ}
    {U : Set EuclideanPlane} (huv : ∀ᵐ y ∂volume, y ∈ U → u y = v y)
    (n : ℕ) (x : EuclideanPlane)
    (hball : ball x (DeGiorgi.shrinkingBump (d := 2) n).rOut ⊆ U) :
    planarMollification u n x = planarMollification v n x := by
  let κ := (DeGiorgi.shrinkingBump (d := 2) n).normed volume
  have hflip (f : EuclideanPlane → ℝ) : planarMollification f n x =
      ∫ y, f y * κ (x-y) := by
    rw [planarMollification, ← convolution_flip]
    change (∫ y, κ (x-y) * f y) = _
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [hflip u, hflip v]
  apply integral_congr_ae
  filter_upwards [huv] with y hy
  by_cases hk : κ (x-y) = 0
  · rw [hk, mul_zero, mul_zero]
  · have hm : x-y ∈ support κ := hk
    rw [(DeGiorgi.shrinkingBump (d := 2) n).support_normed_eq] at hm
    have hd : y ∈ ball x (DeGiorgi.shrinkingBump (d := 2) n).rOut := by
      simpa only [mem_ball, dist_eq_norm, sub_zero, norm_sub_rev] using hm
    rw [hy (hball hd)]
 theorem planarMollification_congr_on_compact_eventually {u v : EuclideanPlane → ℝ}
    {K U : Set EuclideanPlane} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (huv : ∀ᵐ y ∂volume, y ∈ U → u y = v y) :
    ∀ᶠ n in atTop, ∀ x ∈ K, planarMollification u n x = planarMollification v n x := by
  filter_upwards [planarMollifier_samples_eventually hK hU hKU] with n hn x hx
  exact planarMollification_congr_on_ball huv n x (hn x hx)
 theorem planarMollification_neg (u : EuclideanPlane → ℝ) (n : ℕ) :
    planarMollification (fun x => -u x) n = fun x => -planarMollification u n x := by
  funext x
  simp only [planarMollification, convolution, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, mul_neg, integral_neg]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCauchyRiemann ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem differentiableAt_complex_of_real_linear {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hI : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1) :
    DifferentiableAt ℂ f z := by
  let A : ℂ →L[ℂ] ℂ := (fderiv ℝ f z 1) • ContinuousLinearMap.id ℂ ℂ
  apply (hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt (f' := A) ?_).differentiableAt
  ext w
  change fderiv ℝ f z 1 * w = fderiv ℝ f z w
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hw, map_add, map_smul, map_smul, hI]
  simp only [Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im w]
  ring
 public def complexifyPair (a b : EuclideanPlane → ℝ) (z : ℂ) : ℂ :=
  (a (complexPlaneCoordinates.symm z) : ℂ) + Complex.I * (b (complexPlaneCoordinates.symm z) : ℂ)
 theorem complexifyPair_differentiableAt {a b : EuclideanPlane → ℝ} {x : EuclideanPlane}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hX : fderiv ℝ a x (EuclideanSpace.single 0 1) =
      fderiv ℝ b x (EuclideanSpace.single 1 1))
    (hY : fderiv ℝ a x (EuclideanSpace.single 1 1) =
      -fderiv ℝ b x (EuclideanSpace.single 0 1)) :
    DifferentiableAt ℂ (complexifyPair a b) (complexPlaneCoordinates x) := by
  have haa : HasFDerivAt a (fderiv ℝ a x)
      (complexPlaneCoordinates.symm (complexPlaneCoordinates x)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using ha.hasFDerivAt
  have hbb : HasFDerivAt b (fderiv ℝ b x)
      (complexPlaneCoordinates.symm (complexPlaneCoordinates x)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb.hasFDerivAt
  have hax := haa.comp (complexPlaneCoordinates x) complexPlaneCoordinates.symm.hasFDerivAt
  have hbx := hbb.comp (complexPlaneCoordinates x) complexPlaneCoordinates.symm.hasFDerivAt
  have har := Complex.ofRealCLM.hasFDerivAt.comp _ hax
  have hbr := Complex.ofRealCLM.hasFDerivAt.comp _ hbx
  have hd := har.add (hbr.const_mul Complex.I)
  apply differentiableAt_complex_of_real_linear hd.differentiableAt
  rw [hd.fderiv]
  have h0 : complexPlaneCoordinates.symm (1 : ℂ) = EuclideanSpace.single 0 1 := by
    apply complexPlaneCoordinates.injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    apply Complex.ext <;> simp [complexPlaneCoordinates_apply]
  have h1 : complexPlaneCoordinates.symm Complex.I = EuclideanSpace.single 1 1 := by
    apply complexPlaneCoordinates.injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    apply Complex.ext <;> simp [complexPlaneCoordinates_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearEquiv.coe_coe,
    Complex.ofRealCLM_apply, smul_eq_mul, h0, h1]
  rw [hX, hY]
  apply Complex.ext <;> simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalComplexWeyl ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology Convolution
noncomputable section
namespace CircleDomainRigidity
 theorem complexifyPair_mollification_tendsto {a b : EuclideanPlane → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    TendstoLocallyUniformly
      (fun n => complexifyPair (planarMollification a n) (planarMollification b n))
      (complexifyPair a b) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hKi : IsCompact (complexPlaneCoordinates.symm '' K) := hK.image
    complexPlaneCoordinates.symm.continuous
  have hpa := planarMollification_uniform_on_compact ha.aestronglyMeasurable hKi
    isOpen_univ (subset_univ _) ha.continuousOn (half_pos hε)
  have hpb := planarMollification_uniform_on_compact hb.aestronglyMeasurable hKi
    isOpen_univ (subset_univ _) hb.continuousOn (half_pos hε)
  filter_upwards [hpa, hpb] with n hnA hnB z hz
  have hzi : complexPlaneCoordinates.symm z ∈ complexPlaneCoordinates.symm '' K :=
    mem_image_of_mem _ hz
  have he : complexifyPair a b z - complexifyPair (planarMollification a n)
      (planarMollification b n) z =
      ((a (complexPlaneCoordinates.symm z) - planarMollification a n (complexPlaneCoordinates.symm z) : ℝ) : ℂ) +
      Complex.I * ((b (complexPlaneCoordinates.symm z) - planarMollification b n (complexPlaneCoordinates.symm z) : ℝ) : ℂ) := by
    simp only [complexifyPair, Complex.ofReal_sub]
    ring
  rw [dist_eq_norm, he]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (a _), abs_sub_comm (b _)]
  linarith [hnA _ hzi, hnB _ hzi]
namespace PlaneLocalWeakComplex
 theorem mollified_differentiableAt {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) (hf : Continuous f) {U : Set EuclideanPlane}
    (hcr : ∀ᵐ x ∂volume, x ∈ U →
      D.realGradient x 0 = D.imagGradient x 1 ∧ D.realGradient x 1 = -D.imagGradient x 0)
    (n : ℕ) (x : EuclideanPlane)
    (hball : ball x (DeGiorgi.shrinkingBump (d := 2) n).rOut ⊆ U) :
    DifferentiableAt ℂ
      (complexifyPair (planarMollification (fun y => (f y).re) n)
        (planarMollification (fun y => (f y).im) n)) (complexPlaneCoordinates x) := by
  have ha : LocallyIntegrable (fun y => (f y).re) volume :=
    (Complex.continuous_re.comp hf).locallyIntegrable
  have hb : LocallyIntegrable (fun y => (f y).im) volume :=
    (Complex.continuous_im.comp hf).locallyIntegrable
  apply complexifyPair_differentiableAt
    ((planarMollification_smooth ha n).differentiable (by simp) x)
    ((planarMollification_smooth hb n).differentiable (by simp) x)
  · rw [planarMollification_derivative_of_weak ha 0 (D.real_weak 0),
      planarMollification_derivative_of_weak hb 1 (D.imag_weak 1)]
    exact planarMollification_congr_on_ball (hcr.mono fun y hy hyU => (hy hyU).1) n x hball
  · rw [planarMollification_derivative_of_weak ha 1 (D.real_weak 1),
      planarMollification_derivative_of_weak hb 0 (D.imag_weak 0)]
    change planarMollification (fun y => D.realGradient y 1) n x =
      -planarMollification (fun y => D.imagGradient y 0) n x
    calc
      _ = planarMollification (fun y => -D.imagGradient y 0) n x :=
        planarMollification_congr_on_ball (hcr.mono fun y hy hyU => (hy hyU).2) n x hball
      _ = _ := congrFun (planarMollification_neg (fun y => D.imagGradient y 0) n) x
 theorem holomorphic_on_of_cauchyRiemann {f : EuclideanPlane → ℂ}
    (D : PlaneLocalWeakComplex f) (hf : Continuous f) {U : Set EuclideanPlane} (hU : IsOpen U)
    (hcr : ∀ᵐ x ∂volume, x ∈ U →
      D.realGradient x 0 = D.imagGradient x 1 ∧ D.realGradient x 1 = -D.imagGradient x 0) :
    DifferentiableOn ℂ (fun z => f (complexPlaneCoordinates.symm z))
      (complexPlaneCoordinates '' U) := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let K := closedBall x (r/2)
  let V := complexPlaneCoordinates '' ball x (r/2)
  have hK : IsCompact K := isCompact_closedBall x (r/2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hV : IsOpen V := complexPlaneCoordinates.toHomeomorph.isOpenMap _ isOpen_ball
  have hxV : complexPlaneCoordinates x ∈ V :=
    mem_image_of_mem _ (mem_ball_self (half_pos hr))
  let fn (n : ℕ) := complexifyPair (planarMollification (fun y => (f y).re) n)
    (planarMollification (fun y => (f y).im) n)
  have hfn : ∀ᶠ n in atTop, DifferentiableOn ℂ (fn n) V := by
    filter_upwards [planarMollifier_samples_eventually hK hU hKU] with n hn
    rintro w ⟨y, hy, rfl⟩
    exact (D.mollified_differentiableAt hf hcr n y (hn y (ball_subset_closedBall hy))).differentiableWithinAt
  have hlim : TendstoLocallyUniformly fn (fun z => f (complexPlaneCoordinates.symm z)) atTop := by
    have hh := complexifyPair_mollification_tendsto
      (Complex.continuous_re.comp hf) (Complex.continuous_im.comp hf)
    apply hh.congr_right
    intro w
    apply Complex.ext <;> simp [complexifyPair]
  have hlimV : TendstoLocallyUniformlyOn fn (fun z => f (complexPlaneCoordinates.symm z)) atTop V :=
    (tendstoLocallyUniformlyOn_univ.mpr hlim).mono (subset_univ V)
  have hd := hlimV.differentiableOn hfn hV
  exact (hd.differentiableAt (hV.mem_nhds hxV)).differentiableWithinAt
end PlaneLocalWeakComplex
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityExterior ===
section
open Set Filter Function MeasureTheory Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem PlaneLocalWeakComplex.conductivity_holomorphic_off
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hφ : Continuous φ) {F : Set EuclideanPlane} (hF : IsClosed F) (n : ℕ)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) :
    DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ := by
  have hcr : ∀ᵐ x ∂volume, x ∈ Fᶜ →
      D.realGradient x 0 = D.imagGradient x 1 ∧ D.realGradient x 1 = -D.imagGradient x 0 := by
    filter_upwards [hsys] with x hx hxF
    simpa only [conductivityValue, if_neg hxF, one_mul, neg_mul, one_mul] using hx
  have hh := D.holomorphic_on_of_cauchyRiemann (hφ.comp complexPlaneCoordinates.continuous)
    hF.isOpen_compl hcr
  simpa only [ContinuousLinearEquiv.apply_symm_apply,
    image_compl_eq complexPlaneCoordinates.bijective] using hh
 theorem exists_principal_conductivity_holomorphic (hprincipal : PrincipalRealBeltrami)
    {F : Set EuclideanPlane} (hF : IsCompact F) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
      Tendsto (fun z => φ z-z) (cobounded ℂ) (𝓝 0) ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) ∧
      DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ ∧
      (fun z => φ z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  obtain ⟨φ, D, ht, hsys⟩ := exists_principal_conductivity_coordinate hprincipal hF n hn
  have hh := D.conductivity_holomorphic_off φ.continuous hF.isClosed n hsys
  have hclosed := (hF.image complexPlaneCoordinates.continuous).isClosed
  have hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ φ z := by
    have hmem : ∀ᶠ z in cobounded ℂ, z ∈ (complexPlaneCoordinates '' F)ᶜ := by
      rw [Metric.cobounded_eq_cocompact]
      exact (hF.image complexPlaneCoordinates.continuous).compl_mem_cocompact
    exact hmem.mono fun z hz => hh.differentiableAt (hclosed.isOpen_compl.mem_nhds hz)
  exact ⟨φ, D, ht, hsys, hh, principal_bigO_of_exterior_holomorphic hd ht⟩
 theorem principal_conductivity_exterior_decay
    (harea : ExteriorCoefficientAreaTheorem) {F : Set EuclideanPlane}
    {φ : ℂ ≃ₜ ℂ} (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    (hnorm : (fun z => φ z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    {R : ℝ} (hR : 0 < R) (hFR : complexPlaneCoordinates '' F ⊆ Metric.ball 0 R) :
    ∀ z : ℂ, 2*R ≤ ‖z‖ → ‖φ z-z‖ ≤ 2*R^2/‖z‖ := by
  have hext : {z : ℂ | R < ‖z‖} ⊆ (complexPlaneCoordinates '' F)ᶜ := by
    intro z hz hzF
    have hzR := hFR hzF
    have hlt : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hzR
    exact (not_lt_of_ge hz.le) hlt
  exact harea.scaled_exterior_decay hR (hh.mono hext) (φ.injective.injOn) hnorm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.CircleFluxStability ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem unitCircleParam_deriv_norm {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (unitCircleParam 0 R) t‖ = 2*Real.pi*R := by
  rw [(unitCircleParam_hasDerivAt R t).deriv]
  simp only [norm_mul, norm_circleMap_zero, abs_of_nonneg hR, Complex.norm_I,
    mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  ring
 theorem unitCircleParam_deriv_continuous (R : ℝ) :
    Continuous (deriv (unitCircleParam 0 R)) := by
  have heq : deriv (unitCircleParam 0 R) =
      fun t => circleMap 0 R (2*Real.pi*t) * Complex.I * (2*Real.pi) := by
    funext t
    exact (unitCircleParam_hasDerivAt R t).deriv
  rw [heq]
  exact (((continuous_circleMap 0 R).comp (continuous_const.mul continuous_id)).mul
    continuous_const).mul continuous_const
 theorem vertical_circle_flux_stability {F G : ℂ → ℂ} {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hF : Continuous (fun t => F (unitCircleParam 0 R t)))
    (hG : Continuous (fun t => G (unitCircleParam 0 R t)))
    (hbound : ∀ t : ℝ, ‖F (unitCircleParam 0 R t) - G (unitCircleParam 0 R t)‖ ≤ ε) :
    |planarFormIntegral (fun z => -(F z).im) (fun _ => 0) (unitCircleParam 0 R) -
      planarFormIntegral (fun z => -(G z).im) (fun _ => 0) (unitCircleParam 0 R)| ≤
      2*Real.pi*R*ε := by
  have hd := Complex.continuous_re.comp (unitCircleParam_deriv_continuous R)
  have hf : IntervalIntegrable (fun t => -(F (unitCircleParam 0 R t)).im *
      (deriv (unitCircleParam 0 R) t).re) volume 0 1 :=
    ((Complex.continuous_im.comp hF).neg.mul hd).intervalIntegrable 0 1
  have hg : IntervalIntegrable (fun t => -(G (unitCircleParam 0 R t)).im *
      (deriv (unitCircleParam 0 R) t).re) volume 0 1 :=
    ((Complex.continuous_im.comp hG).neg.mul hd).intervalIntegrable 0 1
  simp only [planarFormIntegral, zero_mul, add_zero]
  rw [← intervalIntegral.integral_sub hf hg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := 2*Real.pi*R*ε) (fun t _ht => show
      ‖-(F (unitCircleParam 0 R t)).im * (deriv (unitCircleParam 0 R) t).re -
        -(G (unitCircleParam 0 R t)).im * (deriv (unitCircleParam 0 R) t).re‖ ≤ _ from by
      have heq : -(F (unitCircleParam 0 R t)).im * (deriv (unitCircleParam 0 R) t).re -
          -(G (unitCircleParam 0 R t)).im * (deriv (unitCircleParam 0 R) t).re =
          -(F (unitCircleParam 0 R t)-G (unitCircleParam 0 R t)).im *
            (deriv (unitCircleParam 0 R) t).re := by
        simp only [Complex.sub_im]
        ring
      rw [heq, norm_mul, norm_neg]
      have h1 := mul_le_mul (Complex.abs_im_le_norm (F (unitCircleParam 0 R t)-G (unitCircleParam 0 R t)))
        (Complex.abs_re_le_norm (deriv (unitCircleParam 0 R) t))
        (abs_nonneg _) (norm_nonneg _)
      have h2 := mul_le_mul (hbound t) (le_of_eq (unitCircleParam_deriv_norm hR t))
        (norm_nonneg _) hε
      exact h1.trans (h2.trans_eq (by ring)))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, one_mul, mul_one] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalCircleFlux ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_unit_sin_sq :
    (∫ t in (0 : ℝ)..1, Real.sin (2*Real.pi*t)^2) = 1/2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x^2)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp only [mul_zero, mul_one, integral_sin_sq, Real.sin_zero, zero_mul,
    Real.sin_two_pi, sub_zero, mul_zero, zero_add, smul_eq_mul]
  field_simp
 theorem integral_unit_sin_cos :
    (∫ t in (0 : ℝ)..1, Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x*Real.cos x)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp [integral_sin_mul_cos₁, Real.sin_two_pi]
 theorem principal_leading_circle_flux (R : ℝ) (hR : 0 < R) (c : ℂ) :
    planarFormIntegral (fun z => -(z+c/z).im) (fun _ => 0) (unitCircleParam 0 R) =
      Real.pi*R^2-Real.pi*c.re := by
  have hnorm (t : ℝ) : Complex.normSq (circleMap 0 R t) = R^2 := by
    rw [Complex.normSq_eq_norm_sq]
    simp only [norm_circleMap_zero, abs_of_pos hR]
  have hi (t : ℝ) :
      -(unitCircleParam 0 R t + c/unitCircleParam 0 R t).im *
        (deriv (unitCircleParam 0 R) t).re + 0 * (deriv (unitCircleParam 0 R) t).im =
      2*Real.pi*R^2 * Real.sin (2*Real.pi*t)^2 +
        2*Real.pi*c.im * (Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) -
        2*Real.pi*c.re * Real.sin (2*Real.pi*t)^2 := by
    rw [(unitCircleParam_hasDerivAt R t).deriv]
    simp only [unitCircleParam, Complex.add_im, Complex.div_im, hnorm, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
      circleMap_zero_re, circleMap_zero_im]
    field_simp [hR.ne']
    ring
  have hs : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)^2) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2 |>.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp only [planarFormIntegral, hi]
  rw [intervalIntegral.integral_sub ((hs.const_mul _).add (hc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_add (hs.const_mul _) (hc.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_unit_sin_sq,
    integral_unit_sin_cos, mul_zero, add_zero]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalCircleFluxLimit ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem inverse_circle_remainder_bound {T : ℂ → ℂ} (hT : ContinuousAt T 0) :
    ∃ B R₀ : ℝ, 0 ≤ B ∧ ∀ R ≥ R₀, 0 < R ∧
      ∀ t : ℝ, ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hT 1 zero_lt_one
  refine ⟨‖T 0‖+1, max 1 (δ⁻¹+1), by positivity, ?_⟩
  intro R hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨hRp, ?_⟩
  intro t
  have hn : ‖(unitCircleParam 0 R t)⁻¹‖ < δ := by
    rw [norm_inv]
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
    apply (inv_lt_comm₀ hRp hδ).mpr
    have hh := (le_max_right 1 (δ⁻¹+1)).trans hR
    linarith
  have he := hd (show dist ((unitCircleParam 0 R t)⁻¹) 0 < δ by
    simpa only [dist_zero_right] using hn)
  have hl : ‖T (unitCircleParam 0 R t)⁻¹-T 0‖ < 1 := by
    simpa only [dist_eq_norm] using he
  have ht := norm_add_le (T (unitCircleParam 0 R t)⁻¹-T 0) (T 0)
  rw [sub_add_cancel] at ht
  linarith
 theorem principal_circle_flux_estimate {F : ℂ → ℂ} (hF : Continuous F)
    {c : ℂ} {T : ℂ → ℂ}
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hT : ∀ t : ℝ, ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B) :
    |planarFormIntegral (fun z => -(F z).im) (fun _ => 0) (unitCircleParam 0 R) -
      Real.pi*R^2 + Real.pi*c.re| ≤ 2*Real.pi*B/R := by
  have hn (t : ℝ) : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
  have hne (t : ℝ) : unitCircleParam 0 R t ≠ 0 := by
    intro he
    have hh := hn t
    rw [he, norm_zero] at hh
    linarith
  have hb (t : ℝ) : ‖F (unitCircleParam 0 R t) -
      (unitCircleParam 0 R t+c/unitCircleParam 0 R t)‖ ≤ B/R^2 := by
    have he := hexp _ (hne t)
    have heq : F (unitCircleParam 0 R t) -
        (unitCircleParam 0 R t+c/unitCircleParam 0 R t) =
        (unitCircleParam 0 R t)⁻¹^2*T (unitCircleParam 0 R t)⁻¹ := by
      rw [div_eq_mul_inv]
      linear_combination he
    rw [heq, norm_mul, norm_pow, norm_inv, hn]
    calc
      _ ≤ R⁻¹^2*B := mul_le_mul_of_nonneg_left (hT t) (sq_nonneg _)
      _ = _ := by field_simp
  have hγ : Continuous (unitCircleParam 0 R) :=
    (continuous_circleMap 0 R).comp (continuous_const.mul continuous_id)
  have hfl := vertical_circle_flux_stability (G := fun z => z+c/z) hR.le (div_nonneg hB (sq_nonneg R))
    (hF.comp hγ) (hγ.add (continuous_const.div hγ hne)) hb
  rw [principal_leading_circle_flux R hR c] at hfl
  have heq : 2*Real.pi*R*(B/R^2) = 2*Real.pi*B/R := by field_simp
  rw [heq] at hfl
  convert hfl using 1
  congr 1
  ring
 theorem principal_circle_flux_limit {F : ℂ → ℂ} (hF : Continuous F)
    {c : ℂ} {T : ℂ → ℂ} (hT : ContinuousAt T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) :
    Tendsto (fun R : ℝ =>
      planarFormIntegral (fun z => -(F z).im) (fun _ => 0) (unitCircleParam 0 R) -
        Real.pi*R^2) atTop (𝓝 (-Real.pi*c.re)) := by
  obtain ⟨B, R₀, hB, hb⟩ := inverse_circle_remainder_bound hT
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max R₀ (2*Real.pi*B/ε+1), ?_⟩
  intro R hR
  have hRR : R₀ ≤ R := (le_max_left _ _).trans hR
  obtain ⟨hRp, hTbound⟩ := hb R hRR
  have he := principal_circle_flux_estimate hF hexp hB hRp hTbound
  have hRlarge := (le_max_right R₀ (2*Real.pi*B/ε+1)).trans hR
  have hlt : 2*Real.pi*B/R < ε := by
    apply (div_lt_iff₀ hRp).mpr
    have hh : 2*Real.pi*B/ε < R := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    nlinarith
  rw [dist_eq_norm, Real.norm_eq_abs]
  calc
    _ = |planarFormIntegral (fun z => -(F z).im) (fun _ => 0) (unitCircleParam 0 R) -
        Real.pi*R^2 + Real.pi*c.re| := by congr 1; ring
    _ ≤ _ := he
    _ < _ := hlt
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactSobolevJacobian ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem tendsto_integral_mul_of_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} {G φ : X → ℝ}
    (hg : ∀ n, MemLp (g n) 2 μ) (hG : MemLp G 2 μ) (hφ : MemLp φ 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun x => g n x-G x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x * φ x ∂μ) atTop (𝓝 (∫ x, G x * φ x ∂μ)) := by
  have ht := tendsto_integral_bounded_mul_L2 hg hG hφ hl
    (h := fun _ _ => (1 : ℝ)) (H := fun _ => (1 : ℝ))
    (fun _ => aestronglyMeasurable_const) (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ => Eventually.of_forall (fun _ => by norm_num))
    (Eventually.of_forall (fun _ => tendsto_const_nhds))
  simpa only [one_mul] using ht
 theorem smooth_partial_commute {v : EuclideanPlane → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : EuclideanPlane) (i j : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.contDiffAt.fderiv_right (m := 1) (by change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num))
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact hv.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) _ _
 theorem integral_compact_sobolev_jacobian_zero {u v : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hv : DeGiorgi.MemW1pWitness 2 v univ)
    (hsv : HasCompactSupport v) :
    (∫ x, hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) = 0 := by
  have hvL : MemLp v 2 volume := by simpa only [Measure.restrict_univ] using hv.memLp
  let vₙ := planarMollification v
  have hsm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vₙ n) :=
    planarMollification_smooth (hvL.locallyIntegrable (by norm_num)) n
  have hs (n : ℕ) : HasCompactSupport (vₙ n) := planarMollification_hasCompactSupport hsv n
  have htest (n : ℕ) (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (vₙ n) x (EuclideanSpace.single i 1)) :=
    (((hsm n).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
  have hidentity (n : ℕ) :
      (∫ x, hu.weakGrad x 0 * fderiv ℝ (vₙ n) x (EuclideanSpace.single 1 1)) =
      ∫ x, hu.weakGrad x 1 * fderiv ℝ (vₙ n) x (EuclideanSpace.single 0 1) := by
    have h0 := hu.isWeakGrad 0 _ (htest n 1) ((hs n).fderiv_apply (𝕜 := ℝ) _) (subset_univ _)
    have h1 := hu.isWeakGrad 1 _ (htest n 0) ((hs n).fderiv_apply (𝕜 := ℝ) _) (subset_univ _)
    simp only [Measure.restrict_univ] at h0 h1
    have he (x : EuclideanPlane) :
        fderiv ℝ (fun y => fderiv ℝ (vₙ n) y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 0 1) =
        fderiv ℝ (fun y => fderiv ℝ (vₙ n) y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 1 1) :=
      smooth_partial_commute (hsm n) x 0 1
    simp_rw [he] at h0
    linarith [h0, h1]
  have huG (i : Fin 2) : MemLp (fun x => hu.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i
  have hvG (i : Fin 2) : MemLp (fun x => hv.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hv.weakGrad_component_memLp i
  have ht (i j : Fin 2) := tendsto_integral_mul_of_L2
    (fun n => planarMollification_partial_memLp hv hsv n j) (hvG j) (huG i)
    (planarMollification_tendsto_gradient_L2 hv j)
  have ht' (i j : Fin 2) : Tendsto
      (fun n => ∫ x, hu.weakGrad x i * fderiv ℝ (vₙ n) x (EuclideanSpace.single j 1))
      atTop (𝓝 (∫ x, hu.weakGrad x i * hv.weakGrad x j)) := by
    simpa only [mul_comm] using ht i j
  have heq : (∫ x, hu.weakGrad x 0 * hv.weakGrad x 1) =
      ∫ x, hu.weakGrad x 1 * hv.weakGrad x 0 := by
    apply tendsto_nhds_unique (ht' 0 1)
    convert ht' 1 0 using 1
    funext n
    exact hidentity n
  have h01 : Integrable (fun x => hu.weakGrad x 0 * hv.weakGrad x 1) :=
    (huG 0).integrable_mul (hvG 1)
  have h10 : Integrable (fun x => hu.weakGrad x 1 * hv.weakGrad x 0) :=
    (huG 1).integrable_mul (hvG 0)
  rw [integral_sub h01 h10, heq, sub_self]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevJacobianLocality ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakGradient_eq_on_open {u v : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hv : DeGiorgi.MemW1pWitness 2 v univ)
    {U : Set EuclideanPlane} (hU : IsOpen U) (heq : EqOn u v U) (i : Fin 2) :
    (fun x => hu.weakGrad x i) =ᵐ[volume.restrict U] fun x => hv.weakGrad x i := by
  let huU := hu.restrict hU (subset_univ U)
  let hvU := hv.restrict hU (subset_univ U)
  have hh := weakPartial_congrOn hU (huU.isWeakGrad i) heq
  exact hh.ae_eq hU (hvU.isWeakGrad i)
    ((huU.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((hvU.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
 theorem sobolev_jacobian_integral_locality {u v a b : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hv : DeGiorgi.MemW1pWitness 2 v univ)
    (ha : DeGiorgi.MemW1pWitness 2 a univ) (hb : DeGiorgi.MemW1pWitness 2 b univ)
    (hsv : HasCompactSupport v) (hsb : HasCompactSupport b)
    {K : Set EuclideanPlane} (hK : IsClosed K) (hua : EqOn u a Kᶜ) (hvb : EqOn v b Kᶜ) :
    (∫ x in K, hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) =
    ∫ x in K, ha.weakGrad x 0 * hb.weakGrad x 1 - ha.weakGrad x 1 * hb.weakGrad x 0 := by
  have h0 := integral_compact_sobolev_jacobian_zero hu hv hsv
  have h1 := integral_compact_sobolev_jacobian_zero ha hb hsb
  have huG (i : Fin 2) : MemLp (fun x => hu.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i
  have hvG (i : Fin 2) : MemLp (fun x => hv.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hv.weakGrad_component_memLp i
  have haG (i : Fin 2) : MemLp (fun x => ha.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using ha.weakGrad_component_memLp i
  have hbG (i : Fin 2) : MemLp (fun x => hb.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hb.weakGrad_component_memLp i
  have hI : Integrable (fun x => hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) :=
    ((huG 0).integrable_mul (hvG 1)).sub ((huG 1).integrable_mul (hvG 0))
  have hJ : Integrable (fun x => ha.weakGrad x 0 * hb.weakGrad x 1 - ha.weakGrad x 1 * hb.weakGrad x 0) :=
    ((haG 0).integrable_mul (hbG 1)).sub ((haG 1).integrable_mul (hbG 0))
  have hcomp : (∫ x in Kᶜ, hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) =
      ∫ x in Kᶜ, ha.weakGrad x 0 * hb.weakGrad x 1 - ha.weakGrad x 1 * hb.weakGrad x 0 := by
    apply integral_congr_ae
    filter_upwards [weakGradient_eq_on_open hu ha hK.isOpen_compl hua 0,
      weakGradient_eq_on_open hu ha hK.isOpen_compl hua 1,
      weakGradient_eq_on_open hv hb hK.isOpen_compl hvb 0,
      weakGradient_eq_on_open hv hb hK.isOpen_compl hvb 1] with x hu0 hu1 hv0 hv1
    rw [hu0, hu1, hv0, hv1]
  have hsum0 := integral_add_compl hK.measurableSet hI
  have hsum1 := integral_add_compl hK.measurableSet hJ
  rw [h0] at hsum0
  rw [h1] at hsum1
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactWeakDerivativeIntegral ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem compact_weakGradient_zero_off {u : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    ∀ᵐ x ∂volume, x ∉ tsupport u → hu.weakGrad x i = 0 := by
  have heq : EqOn u (fun x => (0 : ℝ) * u x) (tsupport u)ᶜ := by
    intro x hx
    simp only [zero_mul]
    exact image_eq_zero_of_notMem_tsupport hx
  have hh := weakGradient_eq_on_open hu (hu.smul 0) isClosed_closure.isOpen_compl heq i
  have hh' := (ae_restrict_iff' isClosed_closure.measurableSet.compl).mp hh
  filter_upwards [hh'] with x hx hxU
  simpa only [DeGiorgi.MemW1pWitness.smul, zero_smul, PiLp.zero_apply] using hx hxU
 theorem compact_weakGradient_integrable {u : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hs : HasCompactSupport u) (i : Fin 2) :
    Integrable (fun x => hu.weakGrad x i) := by
  let : IsFiniteMeasure (volume.restrict (tsupport u)) :=
    isFiniteMeasure_restrict.mpr hs.isCompact.measure_lt_top.ne
  have hG : MemLp (fun x => hu.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i
  have hi : IntegrableOn (fun x => hu.weakGrad x i) (tsupport u) :=
    (hG.restrict _).integrable (by norm_num)
  exact hi.integrable_of_ae_notMem_eq_zero (compact_weakGradient_zero_off hu i)
 theorem integral_compact_weakGradient_eq_zero {u : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u univ) (hs : HasCompactSupport u) (i : Fin 2) :
    (∫ x, hu.weakGrad x i) = 0 := by
  obtain ⟨η, V, hη, hsη, _hunit, _hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hs.isCompact isOpen_univ (subset_univ _)
  have hd (x : EuclideanPlane) (hx : x ∈ tsupport u) : fderiv ℝ η x = 0 := by
    have hh : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset (hV.mem_nhds (hKV hx)) (fun y hy => hone y hy)
    rw [hh.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  have hleft : (∫ x, u x * fderiv ℝ η x (EuclideanSpace.single i 1)) = 0 := by
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    change u x * fderiv ℝ η x (EuclideanSpace.single i 1) = 0
    by_cases hx : x ∈ tsupport u
    · rw [hd x hx, _root_.zero_apply, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hright : (∫ x, hu.weakGrad x i * η x) = ∫ x, hu.weakGrad x i := by
    apply integral_congr_ae
    filter_upwards [compact_weakGradient_zero_off hu i] with x hx
    by_cases hxU : x ∈ tsupport u
    · rw [hone x (hKV hxU), mul_one]
    · rw [hx hxU, zero_mul]
  have hw := hu.isWeakGrad i η hη hsη (subset_univ _)
  simp only [Measure.restrict_univ] at hw
  rw [hleft, hright] at hw
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothExteriorReplacement ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_smooth_exterior_replacement {K : Set EuclideanPlane} (hK : IsCompact K)
    {R : ℝ} (hKR : K ⊆ Metric.ball 0 R) {u : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball 0 R))
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) u Kᶜ) :
    ∃ (v e : EuclideanPlane → ℝ) (_ : DeGiorgi.MemW1pWitness 2 e univ),
      ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport e ∧
      tsupport e ⊆ Metric.ball 0 R ∧ (∀ x, u x = v x + e x) ∧ EqOn v u (Metric.ball 0 R)ᶜ := by
  obtain ⟨η, V, hη, hsη, _hunit, hηsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK Metric.isOpen_ball hKR
  let v : EuclideanPlane → ℝ := fun x => (1-η x) * u x
  let e : EuclideanPlane → ℝ := fun x => η x * u x
  obtain ⟨he⟩ := exists_global_compact_cutoff_witness Metric.isOpen_ball hu.memW1p hη hsη hηsub
  refine ⟨v, e, he, ?_, hsη.mul_right, tsupport_mul_subset_left.trans hηsub, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ K
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds (hKV hx)] with y hy
      change (1-η y) * u y = 0
      rw [hone y hy, sub_self, zero_mul]
    · exact (contDiffAt_const.sub hη.contDiffAt).mul
        (hsmooth.contDiffAt (hK.isClosed.isOpen_compl.mem_nhds hx))
  · intro x
    dsimp only [v, e]
    ring
  · intro x hx
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hηsub ht))
    change (1-η x) * u x = u x
    rw [hz, sub_zero, one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SmoothReplacementFlux ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem integral_weakGradient_eq_smooth_replacement {u v e : EuclideanPlane → ℝ}
    {R : ℝ} (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball 0 R))
    (he : DeGiorgi.MemW1pWitness 2 e univ)
    (hs : HasCompactSupport e) (hsub : tsupport e ⊆ Metric.ball 0 R)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hue : ∀ x, u x = v x + e x) (i : Fin 2) :
    (∫ x in Metric.ball 0 R, hu.weakGrad x i) =
      ∫ x in Metric.ball 0 R, fderiv ℝ v x (EuclideanSpace.single i 1) := by
  let V : DeGiorgi.MemW1pWitness 2 v (Metric.ball 0 R) :=
    smoothPlaneSobolevWitness Metric.isOpen_ball (hv.of_le (by simp)).contDiffOn
      (continuous_memLp_ball hv.continuous R)
      (fun j => continuous_memLp_ball
        ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) R)
  have hdiff : (fun x => u x-v x) =ᵐ[volume.restrict (Metric.ball 0 R)] e :=
    Eventually.of_forall (fun x => by change u x-v x = e x; rw [hue x]; ring)
  let W := (hu.sub V).congr_ae hdiff
  let E : DeGiorgi.MemW1pWitness 2 e (Metric.ball 0 R) :=
    he.restrict Metric.isOpen_ball (subset_univ _)
  have hg := (W.isWeakGrad i).ae_eq Metric.isOpen_ball (E.isWeakGrad i)
    ((W.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((E.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  have hg' : (fun x => hu.weakGrad x i - fderiv ℝ v x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict (Metric.ball 0 R)] fun x => he.weakGrad x i := by
    simpa [W, E, V, DeGiorgi.MemW1pWitness.sub, DeGiorgi.MemW1pWitness.congr_ae,
      DeGiorgi.MemW1pWitness.add, DeGiorgi.MemW1pWitness.smul,
      DeGiorgi.MemW1pWitness.restrict, smoothPlaneSobolevWitness, sub_eq_add_neg] using hg
  have he0 : (∫ x in Metric.ball 0 R, he.weakGrad x i) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    · exact integral_compact_weakGradient_eq_zero he hs i
    · filter_upwards [compact_weakGradient_zero_off he i] with x hx hxB
      exact hx (fun ht => hxB (hsub ht))
  have huint : IntegrableOn (fun x => hu.weakGrad x i) (Metric.ball 0 R) := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanPlane) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (hu.weakGrad_component_memLp i).integrable (by norm_num)
  have hvint : IntegrableOn (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
      (Metric.ball 0 R) := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanPlane) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (V.weakGrad_component_memLp i).integrable (by norm_num)
  have hh := integral_congr_ae hg'
  rw [integral_sub huint hvint, he0] at hh
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityFlux ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem holomorphic_physical_im_smooth {φ : ℂ → ℂ} {F : Set EuclideanPlane}
    (hF : IsClosed F) (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (φ (complexPlaneCoordinates x)).im) Fᶜ := by
  have hO : IsOpen (complexPlaneCoordinates '' F)ᶜ :=
    (complexPlaneCoordinates.toHomeomorph.isClosedMap _ hF).isOpen_compl
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) φ (complexPlaneCoordinates '' F)ᶜ :=
    (hh.contDiffOn hO).restrict_scalars ℝ
  have hp := hc.comp complexPlaneCoordinates.contDiff.contDiffOn
    (show MapsTo complexPlaneCoordinates Fᶜ (complexPlaneCoordinates '' F)ᶜ from by
      intro x hx hm
      obtain ⟨y, hy, heq⟩ := hm
      exact hx (complexPlaneCoordinates.injective heq ▸ hy))
  exact Complex.imCLM.contDiff.contDiffOn.comp hp (mapsTo_univ _ _)
 theorem PlaneLocalWeakComplex.vertical_flux_boundary
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hgreen : UnorientedFiniteCircleGreenFormula) (hφ : Continuous φ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hFr : F ⊆ ball 0 r₀) (hR : r₀ < R) :
    (∫ x in ball (0 : EuclideanPlane) R, D.imagGradient x 1) =
      planarFormIntegral (fun z => -(φ z).im) (fun _ => 0) (unitCircleParam 0 R) := by
  have hcont := hφ.comp complexPlaneCoordinates.continuous
  obtain ⟨v, e, he, hv, hs, hsub, hue, hext⟩ := exists_smooth_exterior_replacement hF hFr
    (D.imagWitness hcont r₀) (holomorphic_physical_im_smooth hF.isClosed hh)
  have hRpos : 0 < R := hr₀.trans hR
  have hflux := integral_weakGradient_eq_smooth_replacement (D.imagWitness hcont R)
    he hs (hsub.trans (ball_subset_ball hR.le)) hv hue 1
  change (∫ x in ball (0 : EuclideanPlane) R, D.imagGradient x 1) = _ at hflux
  rw [hflux, smooth_physical_disk_vertical_flux hgreen R hRpos hv]
  unfold planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _ht
  have hn : ‖complexPlaneCoordinates.symm (unitCircleParam 0 R t)‖ = R := by
    rw [← complexPlaneCoordinates_norm, ContinuousLinearEquiv.apply_symm_apply]
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRpos]
  have hout : complexPlaneCoordinates.symm (unitCircleParam 0 R t) ∉ ball 0 r₀ := by
    simp only [mem_ball, dist_zero_right, hn]
    exact not_lt_of_gt hR
  have hvv := hext hout
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hvv
  simp only [hvv]
 theorem PlaneLocalWeakComplex.vertical_flux_limit
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hgreen : UnorientedFiniteCircleGreenFormula) (hφ : Continuous φ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hFr : F ⊆ ball 0 r₀)
    {c : ℂ} {T : ℂ → ℂ} (hT : ContinuousAt T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → φ z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) :
    Tendsto (fun R : ℝ => (∫ x in ball (0 : EuclideanPlane) R, D.imagGradient x 1) -
      (volume (ball (0 : EuclideanPlane) R)).toReal) atTop (𝓝 (-Real.pi*c.re)) := by
  apply (principal_circle_flux_limit hφ hT hexp).congr'
  filter_upwards [eventually_gt_atTop r₀] with R hR
  rw [D.vertical_flux_boundary hgreen hφ hF hh hr₀ hFr hR,
    physical_real_volume_ball R (hr₀.trans hR).le]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevJacobianReplacement ===
section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_sobolev_jacobian_integral_locality
    {U K : Set EuclideanPlane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u v a b : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u U) (hv : DeGiorgi.MemW1pWitness 2 v U)
    (ha : DeGiorgi.MemW1pWitness 2 a U) (hb : DeGiorgi.MemW1pWitness 2 b U)
    (hua : EqOn u a (U \ K)) (hvb : EqOn v b (U \ K)) :
    (∫ x in K, hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) =
    ∫ x in K, ha.weakGrad x 0 * hb.weakGrad x 1 - ha.weakGrad x 1 * hb.weakGrad x 0 := by
  obtain ⟨η, V, hη, hsη, _hunit, hηU, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hU hKU
  have hVU : V ⊆ U := by
    intro x hx
    apply hηU
    apply subset_tsupport η
    change η x ≠ 0
    rw [hone x hx]
    exact one_ne_zero
  obtain ⟨hu'⟩ := exists_global_compact_cutoff_witness hU hu.memW1p hη hsη hηU
  obtain ⟨hv'⟩ := exists_global_compact_cutoff_witness hU hv.memW1p hη hsη hηU
  obtain ⟨ha'⟩ := exists_global_compact_cutoff_witness hU ha.memW1p hη hsη hηU
  obtain ⟨hb'⟩ := exists_global_compact_cutoff_witness hU hb.memW1p hη hsη hηU
  have heq {f g : EuclideanPlane → ℝ} (hfg : EqOn f g (U \ K)) :
      EqOn (fun x => η x*f x) (fun x => η x*g x) Kᶜ := by
    intro x hx
    change η x*f x = η x*g x
    by_cases hxU : x ∈ U
    · rw [hfg ⟨hxU, hx⟩]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hxU (hηU ht)), zero_mul, zero_mul]
  have hj := sobolev_jacobian_integral_locality hu' hv' ha' hb'
    hsη.mul_right hsη.mul_right hK.isClosed (heq hua) (heq hvb)
  have huG (i : Fin 2) := ae_restrict_of_ae_restrict_of_subset hKV
    (weakGrad_eq_on_cutoff_plateau hV hVU hu hu' hone i)
  have hvG (i : Fin 2) := ae_restrict_of_ae_restrict_of_subset hKV
    (weakGrad_eq_on_cutoff_plateau hV hVU hv hv' hone i)
  have haG (i : Fin 2) := ae_restrict_of_ae_restrict_of_subset hKV
    (weakGrad_eq_on_cutoff_plateau hV hVU ha ha' hone i)
  have hbG (i : Fin 2) := ae_restrict_of_ae_restrict_of_subset hKV
    (weakGrad_eq_on_cutoff_plateau hV hVU hb hb' hone i)
  calc
    _ = ∫ x in K, hu'.weakGrad x 0 * hv'.weakGrad x 1 -
        hu'.weakGrad x 1 * hv'.weakGrad x 0 := by
      apply integral_congr_ae
      filter_upwards [huG 0, huG 1, hvG 0, hvG 1] with x hu0 hu1 hv0 hv1
      rw [hu0, hu1, hv0, hv1]
    _ = _ := hj
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [haG 0, haG 1, hbG 0, hbG 1] with x ha0 ha1 hb0 hb1
      rw [ha0, ha1, hb0, hb1]
 theorem volume_restrict_closedBall_eq_ball (R : ℝ) :
    volume.restrict (Metric.closedBall (0 : EuclideanPlane) R) =
      volume.restrict (Metric.ball (0 : EuclideanPlane) R) := by
  apply Measure.restrict_congr_set
  have hs : ∀ᵐ x ∂(volume : Measure EuclideanPlane), x ∉ Metric.sphere 0 R := by
    exact compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : EuclideanPlane) R)
  filter_upwards [hs] with x hx
  apply propext
  constructor
  · intro hxC
    have hle : dist x 0 ≤ R := hxC
    have hne : dist x 0 ≠ R := hx
    exact lt_of_le_of_ne hle hne
  · intro hx
    exact Metric.ball_subset_closedBall hx
 theorem local_sobolev_jacobian_ball_replacement {R S : ℝ} (hRS : R < S)
    {u v a b : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball 0 S))
    (hv : DeGiorgi.MemW1pWitness 2 v (Metric.ball 0 S))
    (ha : DeGiorgi.MemW1pWitness 2 a (Metric.ball 0 S))
    (hb : DeGiorgi.MemW1pWitness 2 b (Metric.ball 0 S))
    (hua : EqOn u a (Metric.ball 0 S \ Metric.ball 0 R))
    (hvb : EqOn v b (Metric.ball 0 S \ Metric.ball 0 R)) :
    (∫ x in Metric.ball 0 R,
      hu.weakGrad x 0 * hv.weakGrad x 1 - hu.weakGrad x 1 * hv.weakGrad x 0) =
    ∫ x in Metric.ball 0 R,
      ha.weakGrad x 0 * hb.weakGrad x 1 - ha.weakGrad x 1 * hb.weakGrad x 0 := by
  have he := local_sobolev_jacobian_integral_locality Metric.isOpen_ball
    (isCompact_closedBall (0 : EuclideanPlane) R) (Metric.closedBall_subset_ball hRS)
    hu hv ha hb
    (fun x hx => hua ⟨hx.1, fun hxB => hx.2 (Metric.ball_subset_closedBall hxB)⟩)
    (fun x hx => hvb ⟨hx.1, fun hxB => hx.2 (Metric.ball_subset_closedBall hxB)⟩)
  simpa only [volume_restrict_closedBall_eq_ball R] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothImageArea ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def signedCurveArea (γ : ℝ → ℂ) : ℝ :=
    ∫ t in (0 : ℝ)..1, (γ t).re * (deriv γ t).im
 theorem complex_real_linear_decomposition (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = L 1 * z.re + L Complex.I * z.im := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring
 theorem signedCurveArea_smooth_image {F : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) :
    signedCurveArea (F ∘ γ) =
      planarFormIntegral (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z 1)
        (fun z => (F z).re * fderiv ℝ (fun w => (F w).im) z Complex.I) γ := by
  unfold signedCurveArea planarFormIntegral
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp only [Function.comp_def]
  have hf := (hF.differentiable (by simp)).differentiableAt (x := γ t)
  have hg := (hγ.differentiable (by simp)).differentiableAt (x := t)
  have hd := hf.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp (γ t) hf.hasFDerivAt
  have hie (v : ℂ) : fderiv ℝ (fun w => (F w).im) (γ t) v =
      (fderiv ℝ F (γ t) v).im := by
    change fderiv ℝ (Complex.imCLM ∘ F) (γ t) v = _
    rw [hi.fderiv]
    rfl
  have hde : deriv (fun x => F (γ x)) t = fderiv ℝ F (γ t) (deriv γ t) := by
    simpa only [Function.comp_def] using hd.deriv
  rw [hde]
  rw [← hie]
  rw [complex_real_linear_decomposition]
  ring
 theorem signedCurveArea_congr {γ η : ℝ → ℂ} (heq : γ = η) :
    signedCurveArea γ = signedCurveArea η := by rw [heq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityJacobianBoundary ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem holomorphic_physical_re_smooth {φ : ℂ → ℂ} {F : Set EuclideanPlane}
    (hF : IsClosed F) (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (φ (complexPlaneCoordinates x)).re) Fᶜ := by
  have hO : IsOpen (complexPlaneCoordinates '' F)ᶜ :=
    (complexPlaneCoordinates.toHomeomorph.isClosedMap _ hF).isOpen_compl
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) φ (complexPlaneCoordinates '' F)ᶜ :=
    (hh.contDiffOn hO).restrict_scalars ℝ
  have hp := hc.comp complexPlaneCoordinates.contDiff.contDiffOn
    (show MapsTo complexPlaneCoordinates Fᶜ (complexPlaneCoordinates '' F)ᶜ from by
      intro x hx hm
      obtain ⟨y, hy, heq⟩ := hm
      exact hx (complexPlaneCoordinates.injective heq ▸ hy))
  exact Complex.reCLM.contDiff.contDiffOn.comp hp (mapsTo_univ _ _)
 theorem PlaneLocalWeakComplex.jacobian_boundary
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hgreen : UnorientedFiniteCircleGreenFormula) (hφ : Continuous φ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hFr : F ⊆ ball 0 r₀) (hR : r₀ < R) :
    (∫ x in ball (0 : EuclideanPlane) R,
      D.realGradient x 0 * D.imagGradient x 1 -
        D.realGradient x 1 * D.imagGradient x 0) =
      signedCurveArea (φ ∘ unitCircleParam 0 R) := by
  have hcont := hφ.comp complexPlaneCoordinates.continuous
  obtain ⟨a, e, _he, ha, _hse, _hsube, _hue, hexta⟩ := exists_smooth_exterior_replacement hF hFr
    (D.realWitness hcont r₀) (holomorphic_physical_re_smooth hF.isClosed hh)
  obtain ⟨b, f, _hf, hb, _hsf, _hsubf, _huf, hextb⟩ := exists_smooth_exterior_replacement hF hFr
    (D.imagWitness hcont r₀) (holomorphic_physical_im_smooth hF.isClosed hh)
  have hRpos : 0 < R := hr₀.trans hR
  let A : DeGiorgi.MemW1pWitness 2 a (ball 0 (R+1)) :=
    smoothPlaneSobolevWitness isOpen_ball (ha.of_le (by simp)).contDiffOn
      (continuous_memLp_ball ha.continuous (R+1))
      (fun i => continuous_memLp_ball
        ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (R+1))
  let B : DeGiorgi.MemW1pWitness 2 b (ball 0 (R+1)) :=
    smoothPlaneSobolevWitness isOpen_ball (hb.of_le (by simp)).contDiffOn
      (continuous_memLp_ball hb.continuous (R+1))
      (fun i => continuous_memLp_ball
        ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) (R+1))
  have houtside {x : EuclideanPlane} (hx : x ∉ ball 0 R) : x ∉ ball 0 r₀ :=
    fun hm => hx (ball_subset_ball hR.le hm)
  have hj := local_sobolev_jacobian_ball_replacement (show R < R+1 by linarith)
    (D.realWitness hcont (R+1)) (D.imagWitness hcont (R+1)) A B
    (fun x hx => (hexta (houtside hx.2)).symm)
    (fun x hx => (hextb (houtside hx.2)).symm)
  change (∫ x in ball (0 : EuclideanPlane) R,
      D.realGradient x 0 * D.imagGradient x 1 - D.realGradient x 1 * D.imagGradient x 0) =
    (∫ x in ball (0 : EuclideanPlane) R,
      fderiv ℝ a x (EuclideanSpace.single 0 1) * fderiv ℝ b x (EuclideanSpace.single 1 1) -
        fderiv ℝ a x (EuclideanSpace.single 1 1) * fderiv ℝ b x (EuclideanSpace.single 0 1)) at hj
  rw [hj, smooth_physical_disk_jacobian hgreen R hRpos ha hb]
  let Ψ : ℂ → ℂ := fun z => (a (complexPlaneCoordinates.symm z) : ℂ) +
    Complex.I * (b (complexPlaneCoordinates.symm z) : ℂ)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (Complex.ofRealCLM.contDiff.comp (ha.comp complexPlaneCoordinates.symm.contDiff)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (hb.comp complexPlaneCoordinates.symm.contDiff)))
  have hre : (fun z => (Ψ z).re) = fun z => a (complexPlaneCoordinates.symm z) := by
    funext z
    simp [Ψ]
  have him : (fun z => (Ψ z).im) = fun z => b (complexPlaneCoordinates.symm z) := by
    funext z
    simp [Ψ]
  have hcurve : Ψ ∘ unitCircleParam 0 R = φ ∘ unitCircleParam 0 R := by
    funext t
    have hn : ‖complexPlaneCoordinates.symm (unitCircleParam 0 R t)‖ = R := by
      rw [← complexPlaneCoordinates_norm, ContinuousLinearEquiv.apply_symm_apply]
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRpos]
    have hout : complexPlaneCoordinates.symm (unitCircleParam 0 R t) ∉ ball 0 r₀ := by
      simp only [mem_ball, dist_zero_right, hn]
      exact not_lt_of_gt hR
    have haeq := hexta hout
    have hbeq := hextb hout
    simp only [ContinuousLinearEquiv.apply_symm_apply] at haeq hbeq
    apply Complex.ext <;> simp [Ψ, haeq, hbeq]
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam 0 R) :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  rw [← hcurve, signedCurveArea_smooth_image hΨ hγ]
  simp only [him]
  congr 1 <;> funext z <;> rw [congrFun hre z]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalCircleArea ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def principalLeadingCurve (R : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
    unitCircleParam 0 R t + c/unitCircleParam 0 R t
 theorem principalLeadingCurve_hasDerivAt (R : ℝ) (hR : 0 < R) (c : ℂ) (t : ℝ) :
    HasDerivAt (principalLeadingCurve R c)
      ((unitCircleParam 0 R t-c/unitCircleParam 0 R t)*Complex.I*(2*Real.pi)) t := by
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hd := unitCircleParam_hasDerivAt R t
  have he := hd.add ((hd.inv hn).const_mul c)
  have hf : principalLeadingCurve R c =
      unitCircleParam 0 R + fun y => c * (unitCircleParam 0 R)⁻¹ y := by
    funext s; simp only [principalLeadingCurve, div_eq_mul_inv, Pi.add_apply, Pi.inv_apply]
  have hdv : (unitCircleParam 0 R t - c / unitCircleParam 0 R t) * Complex.I * (2 * ↑Real.pi) =
      circleMap 0 R (2 * Real.pi * t) * Complex.I * (2 * ↑Real.pi) +
        c * (-(circleMap 0 R (2 * Real.pi * t) * Complex.I * (2 * ↑Real.pi)) / unitCircleParam 0 R t ^ 2) := by
    change (circleMap 0 R (2 * Real.pi * t) - c / circleMap 0 R (2 * Real.pi * t)) * Complex.I * (2 * ↑Real.pi) =
      circleMap 0 R (2 * Real.pi * t) * Complex.I * (2 * ↑Real.pi) +
        c * (-(circleMap 0 R (2 * Real.pi * t) * Complex.I * (2 * ↑Real.pi)) / circleMap 0 R (2 * Real.pi * t) ^ 2)
    have hcm : circleMap 0 R (2 * Real.pi * t) ≠ 0 := hn
    field_simp; ring
  rw [hf, hdv]; exact he
 theorem integral_unit_cos_sq :
    (∫ t in (0 : ℝ)..1, Real.cos (2*Real.pi*t)^2) = 1/2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x^2)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simp only [mul_zero, mul_one, integral_cos_sq, Real.sin_zero, mul_zero,
    Real.sin_two_pi, sub_zero, zero_add, smul_eq_mul]
  field_simp
 theorem principal_leading_circle_area (R : ℝ) (hR : 0 < R) (c : ℂ) :
    signedCurveArea (principalLeadingCurve R c) = Real.pi*R^2-Real.pi*‖c‖^2/R^2 := by
  have hn (t : ℝ) : Complex.normSq (circleMap 0 R t) = R^2 := by
    rw [Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hR]
  have hi (t : ℝ) :
      (principalLeadingCurve R c t).re * (deriv (principalLeadingCurve R c) t).im =
      (2*Real.pi*(R^2-c.re^2/R^2)) * Real.cos (2*Real.pi*t)^2 -
        (4*Real.pi*c.re*c.im/R^2) * (Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) -
        (2*Real.pi*c.im^2/R^2) * Real.sin (2*Real.pi*t)^2 := by
    rw [(principalLeadingCurve_hasDerivAt R hR c t).deriv]
    simp only [principalLeadingCurve, unitCircleParam, Complex.add_re, Complex.sub_re,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.div_re, hn,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
      circleMap_zero_re, circleMap_zero_im]
    field_simp [hR.ne']
    ring
  have hs : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)^2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t : ℝ => Real.cos (2*Real.pi*t)^2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  have hsc : IntervalIntegrable (fun t : ℝ => Real.sin (2*Real.pi*t)*Real.cos (2*Real.pi*t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp only [signedCurveArea, hi]
  rw [intervalIntegral.integral_sub ((hc.const_mul _).sub (hsc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_sub (hc.const_mul _) (hsc.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_unit_cos_sq,
    integral_unit_sin_sq, integral_unit_sin_cos, mul_zero, sub_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalLeadingBounds ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principalLeadingCurve_norm {R : ℝ} (hR : 1 ≤ R) (c : ℂ) (t : ℝ) :
    ‖principalLeadingCurve R c t‖ ≤ (1+‖c‖)*R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hq : ‖c/unitCircleParam 0 R t‖ ≤ ‖c‖*R := by
    rw [norm_div, hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
  calc
    _ ≤ ‖unitCircleParam 0 R t‖+‖c/unitCircleParam 0 R t‖ := norm_add_le _ _
    _ ≤ R+‖c‖*R := add_le_add (le_of_eq hn) hq
    _ = _ := by ring
 theorem principalLeadingCurve_deriv_norm {R : ℝ} (hR : 1 ≤ R) (c : ℂ) (t : ℝ) :
    ‖deriv (principalLeadingCurve R c) t‖ ≤ 2*Real.pi*(1+‖c‖)*R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hq : ‖c/unitCircleParam 0 R t‖ ≤ ‖c‖*R := by
    rw [norm_div, hn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hR).trans hR) (norm_nonneg c)
  rw [(principalLeadingCurve_hasDerivAt R hRp c t).deriv, norm_mul, norm_mul,
    Complex.norm_I, mul_one]
  have hc : ‖(2*Real.pi : ℂ)‖ = 2*Real.pi := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    _ ≤ (‖unitCircleParam 0 R t‖+‖c/unitCircleParam 0 R t‖)*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ ≤ (R+‖c‖*R)*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (add_le_add (le_of_eq hn) hq) (by positivity)
    _ = _ := by ring
 theorem principalLeadingCurve_smooth {R : ℝ} (hR : 0 < R) (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (principalLeadingCurve R c) := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam 0 R) :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  have hn (t : ℝ) : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => unitCircleParam 0 R t+c*(unitCircleParam 0 R t)⁻¹)
  exact hγ.add (contDiff_const.mul (hγ.inv hn))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CurveAreaStability ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem signedCurveArea_stability {F G : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    {A B ε η : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hε : 0 ≤ ε) (_hη : 0 ≤ η)
    (hGval : ∀ t, ‖G t‖ ≤ A) (hGder : ∀ t, ‖deriv G t‖ ≤ B)
    (hval : ∀ t, ‖F t-G t‖ ≤ ε) (hder : ∀ t, ‖deriv F t-deriv G t‖ ≤ η) :
    |signedCurveArea F-signedCurveArea G| ≤ ε*B+(A+ε)*η := by
  have hFi : IntervalIntegrable (fun t => (F t).re*(deriv F t).im) volume 0 1 :=
    ((Complex.continuous_re.comp hF.continuous).mul
      (Complex.continuous_im.comp hF.continuous_deriv_one)).intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun t => (G t).re*(deriv G t).im) volume 0 1 :=
    ((Complex.continuous_re.comp hG.continuous).mul
      (Complex.continuous_im.comp hG.continuous_deriv_one)).intervalIntegrable _ _
  unfold signedCurveArea
  rw [← intervalIntegral.integral_sub hFi hGi]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := ε*B+(A+ε)*η) (fun t _ht => show
      ‖(F t).re*(deriv F t).im-(G t).re*(deriv G t).im‖ ≤ _ from by
      have hFn : ‖F t‖ ≤ A+ε := by
        calc
          _ = ‖(F t-G t)+G t‖ := by rw [sub_add_cancel]
          _ ≤ ‖F t-G t‖+‖G t‖ := norm_add_le _ _
          _ ≤ ε+A := add_le_add (hval t) (hGval t)
          _ = _ := add_comm _ _
      have heq : (F t).re*(deriv F t).im-(G t).re*(deriv G t).im =
          (F t-G t).re*(deriv G t).im+(F t).re*(deriv F t-deriv G t).im := by
        simp only [Complex.sub_re, Complex.sub_im]
        ring
      rw [heq]
      calc
        _ ≤ ‖(F t-G t).re*(deriv G t).im‖+‖(F t).re*(deriv F t-deriv G t).im‖ := norm_add_le _ _
        _ ≤ ‖F t-G t‖*‖deriv G t‖+‖F t‖*‖deriv F t-deriv G t‖ := by
          simp only [norm_mul, Real.norm_eq_abs]
          exact add_le_add
            (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
              (abs_nonneg _) (norm_nonneg _))
        _ ≤ _ := add_le_add
          (mul_le_mul (hval t) (hGder t) (norm_nonneg _) hε)
          (mul_le_mul hFn (hder t) (norm_nonneg _) (add_nonneg hA hε)))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrincipalCircleRemainder ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def principalCircleRemainder (R : ℝ) (T : ℂ → ℂ) (t : ℝ) : ℂ :=
    (unitCircleParam 0 R t)⁻¹^2 * T (unitCircleParam 0 R t)⁻¹
 theorem principalCircleRemainder_hasDerivAt {R : ℝ} (hR : 0 < R)
    {T : ℂ → ℂ} (t : ℝ) (hT : DifferentiableAt ℂ T (unitCircleParam 0 R t)⁻¹) :
    HasDerivAt (principalCircleRemainder R T)
      (2*(unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2) *
          T (unitCircleParam 0 R t)⁻¹ +
        (unitCircleParam 0 R t)⁻¹^2 * (deriv T (unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2))) t := by
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hd : HasDerivAt (unitCircleParam 0 R) (deriv (unitCircleParam 0 R) t) t :=
    (unitCircleParam_hasDerivAt R t).differentiableAt.hasDerivAt
  have hi := hd.inv hn
  have ht := hT.hasDerivAt.comp t hi
  have hdv : 2 * (unitCircleParam 0 R t)⁻¹ * (-deriv (unitCircleParam 0 R) t / unitCircleParam 0 R t ^ 2) *
        T (unitCircleParam 0 R t)⁻¹ +
      (unitCircleParam 0 R t)⁻¹ ^ 2 *
        (deriv T (unitCircleParam 0 R t)⁻¹ * (-deriv (unitCircleParam 0 R) t / unitCircleParam 0 R t ^ 2)) =
      (2 : ℕ) * (unitCircleParam 0 R)⁻¹ t ^ (2 - 1) * (-deriv (unitCircleParam 0 R) t / unitCircleParam 0 R t ^ 2) *
        (T ∘ (unitCircleParam 0 R)⁻¹) t +
      ((unitCircleParam 0 R)⁻¹ ^ 2) t *
        (deriv T (unitCircleParam 0 R t)⁻¹ * (-deriv (unitCircleParam 0 R) t / unitCircleParam 0 R t ^ 2)) := by
    simp only [Nat.cast_ofNat, pow_one, Pi.inv_apply, Pi.pow_apply, Function.comp_apply]
    norm_num
  rw [hdv]; exact (hi.pow 2).mul ht
 theorem principalCircleRemainder_deriv_bound {R B C : ℝ} (hR : 1 ≤ R)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) {T : ℂ → ℂ} (t : ℝ)
    (hT : DifferentiableAt ℂ T (unitCircleParam 0 R t)⁻¹)
    (hb : ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B)
    (hc : ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C) :
    ‖deriv (principalCircleRemainder R T) t‖ ≤ 2*Real.pi*(2*B+C)/R^2 := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hn : ‖unitCircleParam 0 R t‖ = R := by
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  have hi : ‖(unitCircleParam 0 R t)⁻¹‖ = R⁻¹ := by rw [norm_inv, hn]
  have hd : ‖-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2‖ = 2*Real.pi/R := by
    rw [norm_div, norm_neg, unitCircleParam_deriv_norm hRp.le, norm_pow, hn]
    field_simp
  rw [(principalCircleRemainder_hasDerivAt hRp t hT).deriv]
  calc
    _ ≤ ‖2*(unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2) *
          T (unitCircleParam 0 R t)⁻¹‖ +
        ‖(unitCircleParam 0 R t)⁻¹^2 * (deriv T (unitCircleParam 0 R t)⁻¹ *
          (-(deriv (unitCircleParam 0 R) t)/(unitCircleParam 0 R t)^2))‖ := norm_add_le _ _
    _ = 2*R⁻¹*(2*Real.pi/R)*‖T (unitCircleParam 0 R t)⁻¹‖ +
        R⁻¹^2*(‖deriv T (unitCircleParam 0 R t)⁻¹‖*(2*Real.pi/R)) := by
      simp only [norm_mul, Complex.norm_ofNat, hi, hd, norm_pow]
    _ ≤ 2*R⁻¹*(2*Real.pi/R)*B + R⁻¹^2*(C*(2*Real.pi/R)) := by gcongr
    _ = 2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^3) := by field_simp
    _ ≤ 2*Real.pi*(2*B*R⁻¹^2+C*R⁻¹^2) := by
      have hri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have hh : R⁻¹^3 ≤ R⁻¹^2 := by
        calc
          _ = R⁻¹^2*R⁻¹ := by ring
          _ ≤ R⁻¹^2*1 := mul_le_mul_of_nonneg_left hri (sq_nonneg _)
          _ = _ := mul_one _
      gcongr
    _ = _ := by field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InverseCircleAnalytic ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem analyticAt_on_inverse_circles {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹ := by
  obtain ⟨r, hr, hball⟩ := hT.exists_ball_analyticOnNhd
  filter_upwards [eventually_gt_atTop (max 1 r⁻¹)] with R hR
  have hRp : 0 < R := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hR)
  refine ⟨((le_max_left _ _).trans hR.le), ?_⟩
  intro t
  apply hball
  change dist (unitCircleParam 0 R t)⁻¹ 0 < r
  rw [dist_zero_right, norm_inv]
  simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
  exact (inv_lt_comm₀ hRp hr).mpr ((le_max_right _ _).trans_lt hR)
 theorem analytic_inverse_circle_bounds {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹ ∧
        ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B ∧
        ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C := by
  obtain ⟨B, RB, hB, hb⟩ := inverse_circle_remainder_bound hT.continuousAt
  obtain ⟨C, RC, hC, hc⟩ := inverse_circle_remainder_bound hT.deriv.continuousAt
  refine ⟨B, C, hB, hC, ?_⟩
  filter_upwards [analyticAt_on_inverse_circles hT, eventually_ge_atTop RB,
    eventually_ge_atTop RC] with R hA hRB hRC
  refine ⟨hA.1, ?_⟩
  intro t
  exact ⟨hA.2 t, (hb R hRB).2 t, (hc R hRC).2 t⟩
 theorem principalCircleRemainder_smooth {R : ℝ} (hR : 0 < R) {T : ℂ → ℂ}
    (hT : ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹) :
    ContDiff ℝ (⊤ : ℕ∞) (principalCircleRemainder R T) := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (unitCircleParam 0 R) :=
    (contDiff_circleMap 0 R).comp (contDiff_const.mul contDiff_id)
  have hn (t : ℝ) : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun t => (unitCircleParam 0 R t)⁻¹) := hγ.inv hn
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (hi.contDiffAt.pow 2).mul
    (((hT t).contDiffAt.restrict_scalars ℝ).comp t hi.contDiffAt)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalCircleAreaEstimate ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def principalAreaErrorBudget (K B C : ℝ) : ℝ :=
    2*Real.pi*K*(3*B+C)+2*Real.pi*B*(2*B+C)
 theorem principal_area_budget_le {R K B C : ℝ} (hR : 1 ≤ R)
    (_hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (B/R^2)*(2*Real.pi*K*R)+(K*R+B/R^2)*(2*Real.pi*(2*B+C)/R^2) ≤
      principalAreaErrorBudget K B C/R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hri : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hri0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hRp.le
  have hp : R⁻¹^4 ≤ R⁻¹ := by
    calc
      _ = R⁻¹*R⁻¹^3 := by ring
      _ ≤ R⁻¹*1^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hri0 hri 3) hri0
      _ = _ := by ring
  calc
    _ = 2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹^4 := by
      field_simp
      ring
    _ ≤ 2*Real.pi*K*(3*B+C)*R⁻¹+2*Real.pi*B*(2*B+C)*R⁻¹ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 2*Real.pi*B*(2*B+C) by positivity))
    _ = _ := by unfold principalAreaErrorBudget; rw [div_eq_mul_inv]; ring
 theorem principal_circle_decomposition {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    {R : ℝ} (hR : 0 < R) :
    (fun t => F (unitCircleParam 0 R t)) =
      principalLeadingCurve R c + principalCircleRemainder R T := by
  funext t
  have hn : unitCircleParam 0 R t ≠ 0 := by
    have hh : ‖unitCircleParam 0 R t‖ = R := by
      simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hR]
    intro he
    rw [he, norm_zero] at hh
    linarith
  have hh := hexp _ hn
  change F (unitCircleParam 0 R t) = unitCircleParam 0 R t+c/unitCircleParam 0 R t +
    (unitCircleParam 0 R t)⁻¹^2*T (unitCircleParam 0 R t)⁻¹
  rw [div_eq_mul_inv]
  linear_combination hh
 theorem principal_circle_area_estimate {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    {R B C : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hT : ∀ t : ℝ, AnalyticAt ℂ T (unitCircleParam 0 R t)⁻¹)
    (hb : ∀ t : ℝ, ‖T (unitCircleParam 0 R t)⁻¹‖ ≤ B)
    (hc : ∀ t : ℝ, ‖deriv T (unitCircleParam 0 R t)⁻¹‖ ≤ C) :
    |signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      (Real.pi*R^2-Real.pi*‖c‖^2/R^2)| ≤ principalAreaErrorBudget (1+‖c‖) B C/R := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let γ : ℝ → ℂ := fun t => F (unitCircleParam 0 R t)
  let G := principalLeadingCurve R c
  let E := principalCircleRemainder R T
  have heq : γ = G+E := principal_circle_decomposition hexp hRp
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := principalLeadingCurve_smooth hRp c
  have hE : ContDiff ℝ (⊤ : ℕ∞) E := principalCircleRemainder_smooth hRp hT
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ := by rw [heq]; exact hG.add hE
  have hval (t : ℝ) : ‖γ t-G t‖ ≤ B/R^2 := by
    rw [heq]
    simp only [Pi.add_apply, add_sub_cancel_left]
    change ‖(unitCircleParam 0 R t)⁻¹^2*T (unitCircleParam 0 R t)⁻¹‖ ≤ _
    rw [norm_mul, norm_pow, norm_inv]
    simp only [unitCircleParam, norm_circleMap_zero, abs_of_pos hRp]
    calc
      _ ≤ R⁻¹^2*B := mul_le_mul_of_nonneg_left (hb t) (sq_nonneg _)
      _ = _ := by field_simp
  have hder (t : ℝ) : ‖deriv γ t-deriv G t‖ ≤ 2*Real.pi*(2*B+C)/R^2 := by
    rw [heq, deriv_add (hG.differentiable (by simp)).differentiableAt
      (hE.differentiable (by simp)).differentiableAt, add_sub_cancel_left]
    exact principalCircleRemainder_deriv_bound hR hB hC t (hT t).differentiableAt (hb t) (hc t)
  have hs := signedCurveArea_stability (hγ.of_le (by simp)) (hG.of_le (by simp))
    (show 0 ≤ (1+‖c‖)*R by positivity)
    (show 0 ≤ 2*Real.pi*(1+‖c‖)*R by positivity)
    (show 0 ≤ B/R^2 by positivity) (show 0 ≤ 2*Real.pi*(2*B+C)/R^2 by positivity)
    (principalLeadingCurve_norm hR c) (principalLeadingCurve_deriv_norm hR c) hval hder
  dsimp only [γ, G] at hs
  rw [principal_leading_circle_area R hRp c] at hs
  exact hs.trans (principal_area_budget_le hR (by positivity) hB hC)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalCircleAreaLimit ===
section
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principal_circle_area_limit {F : ℂ → ℂ} {c : ℂ} {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) :
    Tendsto (fun R : ℝ => signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      Real.pi*R^2) atTop (𝓝 0) := by
  obtain ⟨B, C, hB, hC, hbounds⟩ := analytic_inverse_circle_bounds hT
  let M := principalAreaErrorBudget (1+‖c‖) B C
  have hlim : Tendsto (fun R : ℝ => M/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)))
  have herr : Tendsto (fun R : ℝ => signedCurveArea (fun t => F (unitCircleParam 0 R t)) -
      signedCurveArea (principalLeadingCurve R c)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hbounds] with R hR
    rw [Real.norm_eq_abs, principal_leading_circle_area R
      (lt_of_lt_of_le zero_lt_one hR.1) c]
    exact principal_circle_area_estimate hexp hR.1 hB hC
      (fun t => (hR.2 t).1) (fun t => (hR.2 t).2.1) (fun t => (hR.2 t).2.2)
  have hbase : Tendsto (fun R : ℝ => signedCurveArea (principalLeadingCurve R c) -
      Real.pi*R^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun R : ℝ => (-Real.pi*‖c‖^2)*(R⁻¹)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
        ((tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2).const_mul
          (-Real.pi*‖c‖^2)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [principal_leading_circle_area R hR c]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have hh := herr.add hbase
  convert hh using 1
  · funext R
    ring
  · simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityJacobianLimit ===
section
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem PlaneLocalWeakComplex.jacobian_area_limit
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hgreen : UnorientedFiniteCircleGreenFormula) (hφ : Continuous φ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hFr : F ⊆ ball 0 r₀)
    {c : ℂ} {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → φ z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) :
    Tendsto (fun R : ℝ =>
      (∫ x in ball (0 : EuclideanPlane) R,
        D.realGradient x 0 * D.imagGradient x 1 -
          D.realGradient x 1 * D.imagGradient x 0) -
        (volume (ball (0 : EuclideanPlane) R)).toReal) atTop (𝓝 0) := by
  apply (principal_circle_area_limit hT hexp).congr'
  filter_upwards [eventually_gt_atTop r₀] with R hR
  rw [D.jacobian_boundary hgreen hφ hF hh hr₀ hFr hR,
    physical_real_volume_ball R (hr₀.trans hR).le]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ConductivityEnergy ===
section
open Set Filter Function MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem PlaneLocalWeakComplex.conductivity_energy_of_principal_expansion
    {φ : ℂ → ℂ} (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hgreen : UnorientedFiniteCircleGreenFormula) (hφ : Continuous φ)
    {F : Set EuclideanPlane} (hF : IsCompact F)
    (hh : DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hFr : F ⊆ ball 0 r₀)
    {c : ℂ} {T : ℂ → ℂ} (hT : AnalyticAt ℂ T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → φ z-z = c*z⁻¹+z⁻¹^2*T z⁻¹)
    (n : ℕ) (hn : 2 ≤ n)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) :
    Integrable (fun x => (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ∧
    (∫ x, (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) +
      ((n : ℝ)-1)*(∫ x in F, (D.imagGradient x 0)^2+(D.imagGradient x 1)^2) =
        2*Real.pi*c.re :=
  D.conductivity_global_energy hF n (by omega) c.re hsys
    (D.jacobian_area_limit hgreen hφ hF hh hr₀ hFr hT hexp)
    (D.vertical_flux_limit hgreen hφ hF hh hr₀ hFr hT.continuousAt hexp)
 theorem exists_principal_conductivity_energy (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : Set EuclideanPlane}
    (hF : IsCompact F) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
      (c : ℂ) (T : ℂ → ℂ),
      AnalyticAt ℂ T 0 ∧
      Tendsto (fun z => φ z-z) (cobounded ℂ) (𝓝 0) ∧
      (∀ z : ℂ, z ≠ 0 → φ z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) ∧
      DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ ∧
      Integrable (fun x => (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ∧
      (∫ x, (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) +
        ((n : ℝ)-1)*(∫ x in F, (D.imagGradient x 0)^2+(D.imagGradient x 1)^2) =
          2*Real.pi*c.re := by
  obtain ⟨φ, D, ht, hsys, hh, _hbig⟩ :=
    exists_principal_conductivity_holomorphic hprincipal hF n (by omega)
  have hFc := hF.image complexPlaneCoordinates.continuous
  have hdiff : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ φ z := by
    have hmem : ∀ᶠ z in cobounded ℂ, z ∈ (complexPlaneCoordinates '' F)ᶜ := by
      rw [Metric.cobounded_eq_cocompact]
      exact hFc.compl_mem_cocompact
    exact hmem.mono fun z hz => hh.differentiableAt (hFc.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨c, T, hT, hexp⟩ := principal_exterior_expansion hdiff ht
  obtain ⟨R, hFR⟩ := hF.isBounded.subset_ball (0 : EuclideanPlane)
  have hr₀ : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFr₀ : F ⊆ ball 0 (max R 1) := hFR.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨hI, hE⟩ := D.conductivity_energy_of_principal_expansion hgreen φ.continuous
    hF hh hr₀ hFr₀ hT hexp n hn hsys
  exact ⟨φ, D, c, T, hT, ht, hexp, hsys, hh, hI, hE⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalScalarSolver ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def CompactScalarPullback (φ : ℂ ≃ₜ ℂ) : Prop :=
  ∀ (u : EuclideanPlane → ℝ), Continuous u → HasCompactSupport u →
    ∀ W : DeGiorgi.MemW1pWitness 2 u univ,
    ∀ F : Set EuclideanPlane, IsCompact F →
      (∀ i, ∀ᵐ x ∂volume, x ∈ F → W.weakGrad x i=0) →
      ∃ V : DeGiorgi.MemW1pWitness 2 (u ∘ physicalHomeomorph φ.symm) univ,
        ∀ i, ∀ᵐ x ∂volume, x ∈ physicalHomeomorph φ '' F → V.weakGrad x i=0
public def PrincipalConductivityScalarSolver : Prop :=
  ∀ F : Set EuclideanPlane, IsCompact F → ∀ n : ℕ, 1 ≤ n →
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))),
      Tendsto (fun z => φ z-z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue F n x*D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue F n x*D.imagGradient x 0) ∧
      CompactScalarPullback φ
lemma principalConductivityScalarSolver_of_published_inputs
    (hqc : PlaneQuasiconformalCalculus) (hprincipal : PrincipalRealBeltrami) :
    PrincipalConductivityScalarSolver := by
  intro F hF n hn
  obtain ⟨φ, D, ht, hsys⟩ := exists_principal_conductivity_coordinate hprincipal hF n hn
  refine ⟨φ, D, ht, hsys, ?_⟩
  intro u hu hs W A _hA hz
  exact quasiconformal_compact_zero_gradient hqc φ D
    (D.conductivity_boundedDistortion F n hn hsys) hu hs W A hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrincipalScalarEnergy ===
section
open Set Filter Function MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_principal_conductivity_energy_scalar
    (hsolver : PrincipalConductivityScalarSolver)
    (hgreen : UnorientedFiniteCircleGreenFormula) {F : Set EuclideanPlane}
    (hF : IsCompact F) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
      (c : ℂ) (T : ℂ → ℂ),
      AnalyticAt ℂ T 0 ∧
      Tendsto (fun z => φ z-z) (cobounded ℂ) (𝓝 0) ∧
      (∀ z : ℂ, z ≠ 0 → φ z-z = c*z⁻¹+z⁻¹^2*T z⁻¹) ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue F n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue F n x * D.imagGradient x 0) ∧
      DifferentiableOn ℂ φ (complexPlaneCoordinates '' F)ᶜ ∧
      Integrable (fun x => (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ∧
      (∫ x, (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) +
        ((n : ℝ)-1)*(∫ x in F, (D.imagGradient x 0)^2+(D.imagGradient x 1)^2) =
          2*Real.pi*c.re ∧ CompactScalarPullback φ := by
  obtain ⟨φ, D, ht, hsys, hscalar⟩ := hsolver F hF n (by omega)
  have hh := D.conductivity_holomorphic_off φ.continuous hF.isClosed n hsys
  have hFc := hF.image complexPlaneCoordinates.continuous
  have hdiff : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ φ z := by
    have hmem : ∀ᶠ z in cobounded ℂ, z ∈ (complexPlaneCoordinates '' F)ᶜ := by
      rw [Metric.cobounded_eq_cocompact]
      exact hFc.compl_mem_cocompact
    exact hmem.mono fun z hz => hh.differentiableAt (hFc.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨c, T, hT, hexp⟩ := principal_exterior_expansion hdiff ht
  obtain ⟨R, hFR⟩ := hF.isBounded.subset_ball (0 : EuclideanPlane)
  have hr₀ : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFr₀ : F ⊆ ball 0 (max R 1) := hFR.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨hI, hE⟩ := D.conductivity_energy_of_principal_expansion hgreen φ.continuous
    hF hh hr₀ hFr₀ hT hexp n hn hsys
  exact ⟨φ, D, c, T, hT, ht, hexp, hsys, hh, hI, hE, hscalar⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HolomorphicHomeomorph ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem holomorphicHomeomorph_deriv_not_locally_zero
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : ¬ ∀ᶠ w in 𝓝 z, deriv φ w = 0 := by
  intro hzero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((show ∀ᶠ w in 𝓝 z, w ∈ U from hU.mem_nhds hz).and hzero)
  have hsub : ball z r ⊆ U := fun w hw => (hball (by simpa only [mem_ball] using hw)).1
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected (hφ.mono hsub)
    (fun w hw => (hball (by simpa only [mem_ball] using hw)).2)
  let w : ℂ := z + (r/2 : ℝ)
  have hw : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have heq : w = z := φ.injective ((hc w hw).trans (hc z (mem_ball_self hr)).symm)
  have hr0 : (r/2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  exact hr0 (Complex.ofReal_injective (add_left_cancel (show z + (r/2 : ℝ) = z+0 by
    simpa only [add_zero] using heq)))
 theorem holomorphicHomeomorph_inverse_differentiableAt
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ φ.symm (φ z) := by
  have ha := hφ.analyticAt (hU.mem_nhds hz)
  have hn : ∀ᶠ w in 𝓝[≠] z, deriv φ w ≠ 0 :=
    ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (holomorphicHomeomorph_deriv_not_locally_zero φ hU hφ hz)
  have ht : Tendsto φ.symm (𝓝[≠] (φ z)) (𝓝[≠] z) := by
    change map φ.symm (𝓝[≠] (φ z)) ≤ 𝓝[≠] z
    rw [φ.symm.map_punctured_nhds_eq, φ.symm_apply_apply]
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ φ.symm.continuous.continuousAt).differentiableAt
  have hu : ∀ᶠ y in 𝓝 (φ z), φ.symm y ∈ U := by
    have ht₀ : Tendsto φ.symm (𝓝 (φ z)) (𝓝 z) := by
      simpa only [φ.symm_apply_apply] using φ.symm.continuous.tendsto (φ z)
    exact ht₀.eventually (hU.mem_nhds hz)
  filter_upwards [ht.eventually hn, hu.filter_mono nhdsWithin_le_nhds] with y hy hyU
  have hcont : ContDiffAt ℂ 1 φ (φ.symm y) :=
    (hφ.analyticAt (hU.mem_nhds hyU)).contDiffAt
  have hs := hcont.hasStrictDerivAt'
    ((hφ _ hyU).differentiableAt (hU.mem_nhds hyU)).hasDerivAt (by norm_num)
  have hi := hs.to_local_left_inverse hy (Eventually.of_forall φ.symm_apply_apply)
  simpa only [φ.apply_symm_apply] using hi.hasDerivAt.differentiableAt
 theorem holomorphicHomeomorph_deriv_ne_zero
    (φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    {z : ℂ} (hz : z ∈ U) : deriv φ z ≠ 0 := by
  have hf := ((hφ z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hi := (holomorphicHomeomorph_inverse_differentiableAt φ hU hφ hz).hasDerivAt
  have hh := (hi.comp z hf).deriv
  have hid : ((φ.symm : ℂ → ℂ) ∘ (φ : ℂ → ℂ)) = id := funext φ.symm_apply_apply
  have hidder : deriv (id : ℂ → ℂ) z = 1 := (hasDerivAt_id z).deriv
  rw [hid, hidder] at hh
  intro hzero
  rw [hzero, mul_zero] at hh
  exact one_ne_zero hh
 theorem holomorphicHomeomorph_conformal (φ : ℂ ≃ₜ ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hb : (fun z => φ z-z) =O[Bornology.cobounded ℂ] (fun z => z⁻¹)) :
    IsConformalOn φ.onePointCongr (((↑) : ℂ → Sphere) '' U ∪ {OnePoint.infty}) := by
  have he : (φ.onePointCongr : Sphere → Sphere) = extendAtInfinity φ := by
    funext p
    cases p using OnePoint.rec <;> rfl
  rw [he]
  exact isConformalOn_extendAtInfinity hU hφ
    (fun z hz => holomorphicHomeomorph_deriv_ne_zero φ hU hφ hz) hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalCoefficientLimit ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def HasPrincipalCoefficient (F : ℂ → ℂ) (b : ℂ) : Prop :=
  Tendsto (fun z => z*(F z-z)) (cobounded ℂ) (𝓝 b)
 theorem HasPrincipalCoefficient.bigO {F : ℂ → ℂ} {b : ℂ}
    (hb : HasPrincipalCoefficient F b) :
    (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  have hB : (fun z => z*(F z-z)) =O[cobounded ℂ] (fun _ => (1 : ℂ)) :=
    isBigO_const_of_tendsto hb (by norm_num : (1 : ℂ) ≠ 0)
  have h := (isBigO_refl (fun z : ℂ => z⁻¹) (cobounded ℂ)).mul hB
  apply h.congr' _ (Eventually.of_forall (fun z => mul_one z⁻¹))
  have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    exact isCompact_singleton.compl_mem_cocompact
  filter_upwards [hn] with z hz
  simp [hz]
 theorem hasPrincipalCoefficient_of_expansion {F T : ℂ → ℂ} {b : ℂ}
    (hT : ContinuousAt T 0)
    (hexp : ∀ z : ℂ, z ≠ 0 → F z-z = b*z⁻¹+z⁻¹^2*T z⁻¹) :
    HasPrincipalCoefficient F b := by
  have hi := tendsto_inv₀_cobounded (α := ℂ)
  have hlim := (tendsto_const_nhds (x := b)).add (hi.mul (hT.tendsto.comp hi))
  simp only [zero_mul, add_zero] at hlim
  apply hlim.congr'
  have hn : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    exact isCompact_singleton.compl_mem_cocompact
  filter_upwards [hn] with z hz
  dsimp only [Function.comp_apply]
  rw [hexp z hz]
  field_simp
 theorem exists_principal_coefficient {F : ℂ → ℂ}
    (hd : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ F z)
    (hn : (fun z => F z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∃ b, HasPrincipalCoefficient F b := by
  obtain ⟨b, T, hT, hexp⟩ := principal_exterior_expansion hd (principal_remainder_tendsto_zero hn)
  exact ⟨b, hasPrincipalCoefficient_of_expansion hT.continuousAt hexp⟩
 theorem HasPrincipalCoefficient.comp {F P : ℂ → ℂ} {b c : ℂ}
    (hb : HasPrincipalCoefficient F b) (hc : HasPrincipalCoefficient P c) :
    HasPrincipalCoefficient (P ∘ F) (b+c) := by
  have hFt := principal_tendsto_cobounded hb.bigO
  have hF0 := principal_remainder_tendsto_zero hb.bigO
  have hP0 := (principal_remainder_tendsto_zero hc.bigO).comp hFt
  have hh := ((Filter.Tendsto.comp hc hFt).sub (hF0.mul hP0)).add hb
  simp only [zero_mul, sub_zero] at hh
  rw [add_comm b c]
  apply hh.congr'
  filter_upwards [] with z
  dsimp only [Function.comp_apply]
  ring
 theorem HasPrincipalCoefficient.norm_le_of_exterior
    {F : ℂ → ℂ} {b : ℂ} (hb : HasPrincipalCoefficient F b)
    (harea : ExteriorCoefficientAreaTheorem) {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj : InjOn F {z | R < ‖z‖}) :
    ‖b‖ ≤ 2*R^2 := by
  apply le_of_tendsto hb.norm
  have he := harea.scaled_exterior_decay hR hd hinj hb.bigO
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2*R)] with z hz
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  rw [norm_mul]
  calc
    ‖z‖ * ‖F z-z‖ ≤ ‖z‖ * (2*R^2/‖z‖) := mul_le_mul_of_nonneg_left (he z hz) (norm_nonneg _)
    _ = 2*R^2 := by field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactScalarModel ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 public structure CompactScalarModel (G : Set Sphere) {m : ℕ}
    (u : Fin m → EuclideanPlane → ℝ) where
  function : ℂ → ℂ
  coefficient : ℂ
  coefficient_limit : HasPrincipalCoefficient function coefficient
  conformal : IsConformalEquivalence (extendAtInfinity function) G (extendAtInfinity function '' G)
  roundDomain : Set Sphere
  round_circle : IsCircleDomain roundDomain
  deformation : ℂ ≃ₜ ℂ
  image_eq : extendAtInfinity function '' G = deformation.onePointCongr '' roundDomain
  projection : Sphere → Sphere
  projection_continuous : Continuous projection
  projection_inverse : ∀ p ∈ G, projection (extendAtInfinity function p) = p
  projection_outside : ∀ p ∉ extendAtInfinity function '' G, projection p ∈ Gᶜ
  projection_component : ∀ p ∉ extendAtInfinity function '' G,
    ∀ q ∈ connectedComponentIn (extendAtInfinity function '' G)ᶜ p, projection q = projection p
  witness : ∀ i, DeGiorgi.MemW1pWitness 2
    (fun x => sphereFromPlaneFunction (u i) (projection (planeSphere x))) univ
  gradient_zero : ∀ i j, ∀ᵐ x ∂volume,
    x ∉ physicalPlaneDomain (extendAtInfinity function '' G) → (witness i).weakGrad x j = 0
  scalar_compact : ∀ i, HasCompactSupport
    (fun x => sphereFromPlaneFunction (u i) (projection (planeSphere x)))
 namespace CompactScalarModel
 variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem normalized (M : CompactScalarModel G u) :
    IsPrincipalNormalized (extendAtInfinity M.function) :=
  isPrincipalNormalized_extendAtInfinity M.coefficient_limit.bigO
 theorem image_open (M : CompactScalarModel G u) :
    IsOpen (extendAtInfinity M.function '' G) := by
  rw [M.image_eq]
  exact M.deformation.onePointCongr.isOpenMap _ M.round_circle.1
 theorem image_connected (M : CompactScalarModel G u) :
    IsConnected (extendAtInfinity M.function '' G) := by
  rw [M.image_eq]
  exact M.round_circle.2.1.image _ M.deformation.onePointCongr.continuous.continuousOn
 theorem scalar_continuous (M : CompactScalarModel G u)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i)) (i : Fin m) :
    Continuous (fun x => sphereFromPlaneFunction (u i) (M.projection (planeSphere x))) := by
  have huc : Continuous (sphereFromPlaneFunction (u i)) := continuousOn_univ.mp
    (sphereFromPlaneFunction_continuousOn isOpen_univ (hu i).continuousOn (hs i).isCompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx))
  exact huc.comp (M.projection_continuous.comp continuous_planeSphere)
 end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ScalarModelPostcomposition ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem extendAtInfinity_postcompose (φ : ℂ ≃ₜ ℂ) (f : ℂ → ℂ) :
    extendAtInfinity (φ ∘ f) = φ.onePointCongr ∘ extendAtInfinity f := by
  funext p
  cases p using OnePoint.rec <;> rfl
 theorem physicalPlaneDomain_homeomorph_image (φ : ℂ ≃ₜ ℂ) (Ω : Set Sphere) :
    physicalPlaneDomain (φ.onePointCongr '' Ω) =
      physicalHomeomorph φ '' physicalPlaneDomain Ω := by
  ext x
  rw [φ.onePointCongr.image_eq_preimage_symm,
    (physicalHomeomorph φ).image_eq_preimage_symm]
  change φ.onePointCongr.symm (planeSphere x) ∈ Ω ↔
    planeSphere ((physicalHomeomorph φ).symm x) ∈ Ω
  rw [physicalHomeomorph_symm, planeSphere_physicalHomeomorph]
  rfl
 namespace CompactScalarModel
 variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public def postcomposeWithScalarTransport (M : CompactScalarModel G u)
    (φ : ℂ ≃ₜ ℂ)
    (htransport : ∀ i, ∃ V : DeGiorgi.MemW1pWitness 2
      ((fun x => sphereFromPlaneFunction (u i) (M.projection (planeSphere x))) ∘
        physicalHomeomorph φ.symm) univ,
      ∀ j, ∀ᵐ x ∂volume,
        x ∈ physicalHomeomorph φ '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ →
          V.weakGrad x j=0)
    (c : ℂ) (hc : HasPrincipalCoefficient φ c)
    (hconf : IsConformalEquivalence φ.onePointCongr
      (extendAtInfinity M.function '' G)
      (φ.onePointCongr '' (extendAtInfinity M.function '' G))) : CompactScalarModel G u := by
  let f := φ ∘ M.function
  let Ω := extendAtInfinity M.function '' G
  let e := φ.onePointCongr
  have hf : extendAtInfinity f = e ∘ extendAtInfinity M.function :=
    extendAtInfinity_postcompose φ M.function
  have him : extendAtInfinity f '' G = e '' Ω := by rw [hf, image_comp]
  let P : Sphere → Sphere := M.projection ∘ e.symm
  have hscalar (i : Fin m) :
      (fun x => sphereFromPlaneFunction (u i) (P (planeSphere x))) =
        (fun x => sphereFromPlaneFunction (u i) (M.projection (planeSphere x))) ∘
          physicalHomeomorph φ.symm := by
    funext x
    rw [comp_apply, planeSphere_physicalHomeomorph]
    rfl
  have hphys : (physicalPlaneDomain (extendAtInfinity f '' G))ᶜ =
      physicalHomeomorph φ '' (physicalPlaneDomain Ω)ᶜ := by
    rw [him, physicalPlaneDomain_homeomorph_image, (physicalHomeomorph φ).image_compl]
  choose V hV using htransport
  let hV' (i : Fin m) : DeGiorgi.MemW1pWitness 2
      (fun x => sphereFromPlaneFunction (u i) (P (planeSphere x))) univ :=
    (V i).congr_ae (Eventually.of_forall (fun x => congrFun (hscalar i).symm x))
  refine {
    function := f
    coefficient := M.coefficient+c
    coefficient_limit := M.coefficient_limit.comp hc
    conformal := ?_
    roundDomain := M.roundDomain
    round_circle := M.round_circle
    deformation := M.deformation.trans φ
    image_eq := ?_
    projection := P
    projection_continuous := M.projection_continuous.comp e.symm.continuous
    projection_inverse := ?_
    projection_outside := ?_
    projection_component := ?_
    witness := hV'
    gradient_zero := ?_
    scalar_compact := ?_ }
  · rw [hf, image_comp]
    exact M.conformal.trans hconf
  · rw [him]
    change e '' (extendAtInfinity M.function '' G) = _
    rw [M.image_eq, ← image_comp]
    congr 1
    funext p
    cases p using OnePoint.rec <;> rfl
  · intro p hp
    change M.projection (e.symm (extendAtInfinity f p)) = p
    rw [hf, comp_apply, e.symm_apply_apply]
    exact M.projection_inverse p hp
  · intro p hp
    apply M.projection_outside
    intro hh
    apply hp
    rw [him]
    exact ⟨e.symm p, hh, e.apply_symm_apply p⟩
  · intro p hp q hq
    have hpold : e.symm p ∉ Ω := by
      intro hh
      apply hp
      rw [him]
      exact ⟨e.symm p, hh, e.apply_symm_apply p⟩
    have hback : e.symm '' (extendAtInfinity f '' G)ᶜ = Ωᶜ := by
      rw [him, ← e.image_compl, image_image]
      simp only [e.symm_apply_apply, image_id']
    have hqback := e.symm.continuous.continuousOn.image_connectedComponentIn_subset hp
      (mem_image_of_mem e.symm hq)
    rw [hback] at hqback
    exact M.projection_component (e.symm p) hpold (e.symm q) hqback
  · intro i j
    have he := hV i j
    rw [← hphys] at he
    exact he
  · intro i
    rw [hscalar]
    exact (M.scalar_compact i).comp_homeomorph (physicalHomeomorph φ.symm)
 public def postcompose (M : CompactScalarModel G u) (hqc : PlaneQuasiconformalCalculus)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (φ : ℂ ≃ₜ ℂ)
    (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hd : D.HasBoundedDistortion) (c : ℂ) (hc : HasPrincipalCoefficient φ c)
    (hconf : IsConformalEquivalence φ.onePointCongr
      (extendAtInfinity M.function '' G)
      (φ.onePointCongr '' (extendAtInfinity M.function '' G))) : CompactScalarModel G u := by
  exact M.postcomposeWithScalarTransport φ
    (fun i => quasiconformal_compact_zero_gradient hqc φ D hd
      (M.scalar_continuous hu hs i) (M.scalar_compact i) (M.witness i)
      (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ (M.gradient_zero i))
    c hc hconf
 @[simp] theorem postcompose_coefficient (M : CompactScalarModel G u)
    (hqc : PlaneQuasiconformalCalculus)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hd : D.HasBoundedDistortion) (c : ℂ) (hc : HasPrincipalCoefficient φ c)
    (hconf : IsConformalEquivalence φ.onePointCongr
      (extendAtInfinity M.function '' G)
      (φ.onePointCongr '' (extendAtInfinity M.function '' G))) :
    (M.postcompose hqc hu hs φ D hd c hc hconf).coefficient = M.coefficient+c := rfl
 end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ScalarModelCoefficients ===
section
open Set Function Filter Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem finite_differentiable_of_sphere_conformal
    {f : ℂ → ℂ} {z : ℂ} (hf : IsConformalAt (extendAtInfinity f) (z : Sphere)) :
    DifferentiableAt ℂ f z := by
  obtain ⟨_, d, _, hd⟩ := hf
  have he : (fun w => chart (extendAtInfinity f (z : Sphere))
      (extendAtInfinity f (chartSymm (z : Sphere) w))) = f := by
    funext w
    simp only [extendAtInfinity_coe, chart_coe_apply, chartSymm_coe_apply, finiteCoord_coe]
  rw [he, chart_coe_self] at hd
  exact hd.differentiableAt
 namespace CompactScalarModel
 variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem coefficient_bound (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) {R : ℝ} (hR : 0 < R)
    (hsource : ∀ z : ℂ, R < ‖z‖ → (z : Sphere) ∈ G) :
    ‖M.coefficient‖ ≤ 2*R^2 := by
  apply M.coefficient_limit.norm_le_of_exterior harea hR
  · intro z hz
    exact (finite_differentiable_of_sphere_conformal (M.conformal.1 _ (hsource z hz))).differentiableWithinAt
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply M.conformal.bijOn.injOn (hsource z hz) (hsource w hw)
    exact congrArg ((↑) : ℂ → Sphere) he
 public def coefficientSet (G : Set Sphere) {m : ℕ} (u : Fin m → EuclideanPlane → ℝ) : Set ℝ :=
  Set.range (fun M : CompactScalarModel G u => M.coefficient.re)
 theorem coefficientSet_bddAbove (harea : ExteriorCoefficientAreaTheorem)
    {R : ℝ} (hR : 0 < R) (hsource : ∀ z : ℂ, R < ‖z‖ → (z : Sphere) ∈ G) :
    BddAbove (coefficientSet G u) := by
  refine ⟨2*R^2, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (Complex.re_le_norm M.coefficient).trans (M.coefficient_bound harea hR hsource)
 theorem exists_near_maximal (hne : Nonempty (CompactScalarModel G u))
    {d : ℝ} (hd : 0 < d) :
    ∃ M : CompactScalarModel G u,
      sSup (coefficientSet G u)-d < M.coefficient.re := by
  have hS : (coefficientSet G u).Nonempty := by
    obtain ⟨M⟩ := hne
    exact ⟨M.coefficient.re, M, rfl⟩
  obtain ⟨b, ⟨M, rfl⟩, hb⟩ := exists_lt_of_lt_csSup hS
    (show sSup (coefficientSet G u)-d < sSup (coefficientSet G u) by linarith)
  exact ⟨M, hb⟩
 theorem increment_le_of_near_maximal (M N : CompactScalarModel G u)
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ}
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re)
    {c : ℂ} (hc : N.coefficient = M.coefficient+c) : c.re ≤ d := by
  have hN : N.coefficient.re ≤ sSup (coefficientSet G u) :=
    le_csSup hbound ⟨N, rfl⟩
  rw [hc, Complex.add_re] at hN
  linarith
 end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ScalarModelConductivity ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem complement_compact (M : CompactScalarModel G u) (hinf : OnePoint.infty ∈ G) :
    IsCompact (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ := by
  have hi : OnePoint.infty ∈ extendAtInfinity M.function '' G := ⟨_, hinf, rfl⟩
  have hK := (isCompact_finite_preimage M.image_open.isClosed_compl (not_not.mpr hi)).image
    complexPlaneCoordinates.symm.continuous
  convert hK using 1
  ext x
  constructor
  · intro hx
    exact ⟨complexPlaneCoordinates x, hx, complexPlaneCoordinates.symm_apply_apply x⟩
  · rintro ⟨z, hz, rfl⟩
    change planeSphere (complexPlaneCoordinates.symm z) ∉ extendAtInfinity M.function '' G
    simpa only [planeSphere, ContinuousLinearEquiv.apply_symm_apply, mem_preimage, mem_compl_iff] using hz
 theorem conductivity_conformal (M : CompactScalarModel G u)
    (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hb : (fun z => φ z-z) =O[cobounded ℂ] (fun z => z⁻¹))
    (n : ℕ)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 0) :
    IsConformalEquivalence φ.onePointCongr (extendAtInfinity M.function '' G)
      (φ.onePointCongr '' (extendAtInfinity M.function '' G)) := by
  let Ω := extendAtInfinity M.function '' G
  let F := (physicalPlaneDomain Ω)ᶜ
  have hF : IsClosed F := (isOpen_physicalPlaneDomain M.image_open).isClosed_compl
  have hh := D.conductivity_holomorphic_off φ.continuous hF n hsys
  have hC : IsConformalOn φ.onePointCongr
      (((↑) : ℂ → Sphere) '' (complexPlaneCoordinates '' F)ᶜ ∪ {OnePoint.infty}) :=
    holomorphicHomeomorph_conformal φ
      ((complexPlaneCoordinates.toHomeomorph.isClosedMap _ hF).isOpen_compl) hh hb
  apply isConformalEquivalence_of_injOn (hC.mono ?_) M.image_open φ.onePointCongr.injective.injOn
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    apply Or.inl
    refine ⟨z, ?_, rfl⟩
    rintro ⟨x, hx, hxz⟩
    apply hx
    change (complexPlaneCoordinates x : Sphere) ∈ Ω
    simpa only [hxz] using hp
 theorem conductivity_coefficient_le (M : CompactScalarModel G u)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ}
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re)
    (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x)))
    (hscalar : CompactScalarPullback φ)
    (hFc : IsCompact (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ)
    (c : ℂ) (hc : HasPrincipalCoefficient φ c) (n : ℕ) (_hn : 1 ≤ n)
    (hsys : ∀ᵐ x ∂volume,
      D.realGradient x 0 = conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 1 ∧
      D.realGradient x 1 = -conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 0) :
    c.re ≤ d := by
  let N := M.postcomposeWithScalarTransport φ
    (fun i => hscalar _ (M.scalar_continuous hu hs i) (M.scalar_compact i)
      (M.witness i) _ hFc (M.gradient_zero i)) c hc
    (M.conductivity_conformal φ D hc.bigO n hsys)
  exact M.increment_le_of_near_maximal N hbound hnear rfl
 theorem near_extremal_conductivity_energy (M : CompactScalarModel G u)
    (hsolver : PrincipalConductivityScalarSolver) (_hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ}
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))) (c : ℂ),
      HasPrincipalCoefficient φ c ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 0) ∧
      Integrable (fun x => (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ∧
      (∫ x, (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ≤ 2*Real.pi*d ∧
      (∫ x in (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
        (D.imagGradient x 0)^2+(D.imagGradient x 1)^2) ≤ 2*Real.pi*d/((n : ℝ)-1) := by
  obtain ⟨φ, D, c, T, hT, _ht, hexp, hsys, _hh, hI, hE, hscalar⟩ :=
    exists_principal_conductivity_energy_scalar hsolver hgreen (M.complement_compact hinf) n hn
  have hc := hasPrincipalCoefficient_of_expansion hT.continuousAt hexp
  have hcd := M.conductivity_coefficient_le hu hs hbound hnear φ D hscalar (M.complement_compact hinf) c hc n (by omega) hsys
  obtain ⟨hH, hF⟩ := D.conductivity_energy_bounds hn hcd hE
  exact ⟨φ, D, c, hc, hsys, hI, hH, hF⟩
 theorem exists_near_extremal_conductivity_family
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hne : Nonempty (CompactScalarModel G u))
    {R : ℝ} (hR : 0 < R) (hsource : ∀ z : ℂ, R < ‖z‖ → (z : Sphere) ∈ G)
    {d : ℝ} (hd : 0 < d) :
    ∃ M : CompactScalarModel G u, ∀ n : ℕ, 2 ≤ n →
    ∃ (φ : ℂ ≃ₜ ℂ) (D : PlaneLocalWeakComplex (fun x => φ (complexPlaneCoordinates x))) (c : ℂ),
      HasPrincipalCoefficient φ c ∧
      (∀ᵐ x ∂volume,
        D.realGradient x 0 = conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 1 ∧
        D.realGradient x 1 = -conductivityValue (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ n x * D.imagGradient x 0) ∧
      Integrable (fun x => (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ∧
      (∫ x, (D.imagGradient x 0)^2+(D.imagGradient x 1-1)^2) ≤ 2*Real.pi*d ∧
      (∫ x in (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
        (D.imagGradient x 0)^2+(D.imagGradient x 1)^2) ≤ 2*Real.pi*d/((n : ℝ)-1) := by
  obtain ⟨M, hM⟩ := exists_near_maximal hne hd
  exact ⟨M, fun n hn => M.near_extremal_conductivity_energy hsolver hprincipal hgreen
    hinf hu hs (coefficientSet_bddAbove harea hR hsource) hM.le n hn⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.LimitHeightBounds ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem limit_height_exterior_bound
    (harea : ExteriorCoefficientAreaTheorem)
    (φ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ}
    (hv : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    {R : ℝ} (hR : 0 < R)
    (hh : ∀ n, DifferentiableOn ℂ (φ n) {z | R < ‖z‖})
    (hnorm : ∀ n, (fun z => φ n z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2*R ≤ ‖z‖ → |v z-z.im| ≤ 2*R^2/‖z‖ := by
  intro z hz
  have hp : Tendsto (fun n => (φ n z).im) atTop (𝓝 (v z)) :=
    hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  apply le_of_tendsto ((hp.sub_const z.im).abs)
  apply Eventually.of_forall
  intro n
  calc
    |(φ n z).im-z.im| = |(φ n z-z).im| := by rw [Complex.sub_im]
    _ ≤ ‖φ n z-z‖ := Complex.abs_im_le_norm _
    _ ≤ _ := harea.scaled_exterior_decay hR (hh n) (φ n).injective.injOn (hnorm n) z hz
 theorem limit_height_local_bound
    (harea : ExteriorCoefficientAreaTheorem)
    (φ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ}
    (hv : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    {R S : ℝ} (hR : 0 < R) (hS : 2*R ≤ S)
    (hh : ∀ n, DifferentiableOn ℂ (φ n) {z | R < ‖z‖})
    (hnorm : ∀ n, (fun z => φ n z-z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z ∈ closedBall (0 : ℂ) S, |v z| ≤ S+R := by
  intro z hz
  have hp : Tendsto (fun n => (φ n z).im) atTop (𝓝 (v z)) :=
    hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  apply le_of_tendsto hp.abs
  exact Eventually.of_forall (fun n =>
    normalized_homeomorphic_height_bound harea hR hS (hh n) (hnorm n) z hz)
 theorem limit_height_log_bound
    (φ : ℕ → ℂ ≃ₜ ℂ)
    (D : ∀ n, PlaneLocalWeakComplex (fun p => φ n (complexPlaneCoordinates p)))
    {v : ℂ → ℝ} (hv : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    {B : ℝ}
    (hI : ∀ n, Integrable (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2))
    (hB : ∀ n, (∫ p, (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) ≤ B)
    (c : ℂ) {r R T : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hT : ‖c‖+R < T)
    {x y : ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    |v x-v y|^2*Real.log (R/r) ≤
      16*Real.pi*(2*B+2*(volume (ball (0 : EuclideanPlane) T)).toReal) := by
  have hp (z : ℂ) : Tendsto (fun n => (φ n z).im) atTop (𝓝 (v z)) :=
    hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  apply le_of_tendsto ((((hp x).sub (hp y)).abs.pow 2).mul_const _)
  exact Eventually.of_forall (fun n =>
    height_log_bound_from_error (φ n) c (D n) hr hrR hT (hI n) (hB n) hx hy)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.LimitHeightEquicontinuity ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem heights_equicontinuous_of_log_bound {ι : Type*} (v : ι → ℂ → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hlog : ∀ i c r, 0 < r → r ≤ 1 → ∀ z ∈ closedBall c r,
      |v i c-v i z|^2*Real.log (1/r) ≤
        16*Real.pi*(2*B+2*(volume (ball (0 : EuclideanPlane) (‖c‖+2))).toReal)) :
    Equicontinuous v := by
  intro c
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let C := 16*Real.pi*(2*B+2*(volume (ball (0 : EuclideanPlane) (‖c‖+2))).toReal)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let L := (C+1)/ε^2
  have hL : 0 < L := div_pos (by linarith) (sq_pos_of_pos hε)
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le)
  have hlg : Real.log (1/δ) = L := by
    dsimp only [δ]
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hEL : ε^2*L = C+1 := by dsimp only [L]; field_simp
  refine ⟨δ, hδ, ?_⟩
  intro z hz i
  have hh := hlog i c δ hδ hδ1 z (mem_closedBall.mpr hz.le)
  rw [hlg] at hh
  change |v i c-v i z|^2*L ≤ C at hh
  rw [Real.dist_eq]
  by_contra hn
  have hp := pow_le_pow_left₀ hε.le (le_of_not_gt hn) 2
  have hm := mul_le_mul_of_nonneg_right hp hL.le
  nlinarith
 theorem limiting_heights_equicontinuous {ι : Type*}
    (φ : ι → ℕ → ℂ ≃ₜ ℂ)
    (D : ∀ i n, PlaneLocalWeakComplex (fun p => φ i n (complexPlaneCoordinates p)))
    (v : ι → ℂ → ℝ)
    (hv : ∀ i, TendstoLocallyUniformly (fun n z => (φ i n z).im) (v i) atTop)
    {B : ℝ} (hB : 0 ≤ B)
    (hI : ∀ i n, Integrable (fun p => (D i n).imagGradient p 0^2+((D i n).imagGradient p 1-1)^2))
    (hE : ∀ i n, (∫ p, (D i n).imagGradient p 0^2+((D i n).imagGradient p 1-1)^2) ≤ B) :
    Equicontinuous v := by
  apply heights_equicontinuous_of_log_bound v hB
  intro i c r hr hr1 z hz
  exact limit_height_log_bound (φ i) (D i) (hv i) (hI i) (hE i) c hr hr1
    (T := ‖c‖+2) (by linarith) (mem_closedBall_self hr.le) hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NearExtremalHeight ===
section
open Set Function Filter MeasureTheory Metric Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_near_extremal_height_at_radius (M : CompactScalarModel G u)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ} (hd : 0 < d)
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re)
    {R : ℝ} (hR : 0 < R)
    (hFR : complexPlaneCoordinates ''
      (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ ⊆ ball 0 R) :
    ∃ (v : C(ℂ, ℝ)) (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
      (φ : ℕ → ℂ ≃ₜ ℂ),
      TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop ∧
      DeGiorgi.HasWeakGrad (heightLimitGradient G₀ G₁) (v ∘ complexPlaneCoordinates) univ ∧
      (∫ p, G₀ p^2+G₁ p^2) ≤ 2*Real.pi*d ∧
      (∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
        heightLimitGradient G₀ G₁ p = 0) ∧
      (∀ n, DifferentiableOn ℂ (φ n) {z | R < ‖z‖}) ∧
      (∀ n, (fun z => φ n z-z) =O[cobounded ℂ] (fun z => z⁻¹)) ∧
      (∀ c r, 0 < r → r ≤ 1 → ∀ z ∈ closedBall c r,
        |v c-v z|^2*Real.log (1/r) ≤
          16*Real.pi*(2*(2*Real.pi*d)+2*(volume (ball (0 : EuclideanPlane) (‖c‖+2))).toReal)) := by
  let F := (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ
  have hF : IsCompact F := M.complement_compact hinf
  have H (n : ℕ) := M.near_extremal_conductivity_energy hsolver hprincipal hgreen hinf
    hu hs hbound hnear (n+2) (by omega)
  choose φ D c hc hsys hI hE hFE using H
  have hh (n : ℕ) : DifferentiableOn ℂ (φ n) {z | R < ‖z‖} := by
    apply ((D n).conductivity_holomorphic_off (φ n).continuous hF.isClosed (n+2) (hsys n)).mono
    intro z hz hzF
    have hSz : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hFR hzF
    exact (not_lt_of_ge hz.le) hSz
  have hsmall : Tendsto (fun n => ∫ p in F,
      (D n).imagGradient p 0^2+(D n).imagGradient p 1^2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 2*Real.pi*d/((n : ℝ)+1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*Real.pi*d)
      simpa only [mul_one_div, mul_zero] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro n
      exact integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    · intro n
      have he : (((n+2 : ℕ) : ℝ)-1) = (n : ℝ)+1 := by push_cast; ring
      simpa only [he] using hFE n
  obtain ⟨v, G₀, G₁, s, _hs, hv, hw, he, hz⟩ := exists_conductivity_height_limit harea φ D
    (by positivity : 0 ≤ 2*Real.pi*d) hR hI hE hh (fun n => (hc n).bigO) hF hsmall
  refine ⟨v, G₀, G₁, φ ∘ s, hv, hw, he, hz, fun n => hh (s n),
    fun n => (hc (s n)).bigO, ?_⟩
  intro c r hr hr1 z hz
  exact limit_height_log_bound (φ ∘ s) (fun n => D (s n)) hv
    (fun n => hI (s n)) (fun n => hE (s n)) c hr hr1
    (T := ‖c‖+2) (by linarith) (mem_closedBall_self hr.le) hz
 theorem exists_near_extremal_height (M : CompactScalarModel G u)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ} (hd : 0 < d)
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re) :
    ∃ (v : C(ℂ, ℝ)) (G₀ G₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
      (φ : ℕ → ℂ ≃ₜ ℂ),
      TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop ∧
      DeGiorgi.HasWeakGrad (heightLimitGradient G₀ G₁) (v ∘ complexPlaneCoordinates) univ ∧
      (∫ p, G₀ p^2+G₁ p^2) ≤ 2*Real.pi*d ∧
      (∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
        heightLimitGradient G₀ G₁ p = 0) := by
  obtain ⟨S, hS⟩ := ((M.complement_compact hinf).image
    complexPlaneCoordinates.continuous).isBounded.subset_ball 0
  obtain ⟨v, G₀, G₁, φ, hv, hw, he, hz, _, _, _⟩ :=
    M.exists_near_extremal_height_at_radius hsolver hprincipal hgreen harea hinf hu hs hbound hd hnear
      (R := max S 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (hS.trans (ball_subset_ball (le_max_left _ _)))
  exact ⟨v, G₀, G₁, φ, hv, hw, he, hz⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HomeomorphicLevelContinuum ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem homeomorphic_level_continuum (φ : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ x ∈ K ∧
      K ⊆ closedBall x r ∧ (∀ y ∈ K, (φ y).im = (φ x).im) ∧
      (K ∩ sphere x r).Nonempty := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x r).image φ.continuous).isBounded.subset_ball 0
  let q : ℂ := ⟨max B 0+1, (φ x).im⟩
  have hq : φ.symm q ∉ closedBall x r := by
    intro h
    have hb : ‖q‖ < B := by
      have hh := hB (mem_image_of_mem φ h)
      simpa only [φ.apply_symm_apply, mem_ball, dist_zero_right] using hh
    have hle : max B 0+1 ≤ ‖q‖ := Complex.re_le_norm q
    linarith [le_max_left B 0]
  let γ : C(PathTime, ℂ) := ⟨fun t => φ.symm (φ x+(t : ℝ) • (q-φ x)), by fun_prop⟩
  have hstart : γ ⊥ = x := by simp [γ]
  have hstop : γ ⊤ ∉ ball x r := by
    have he : γ ⊤ = φ.symm q := by simp [γ]
    rw [he]
    exact fun h => hq (ball_subset_closedBall h)
  let τ := firstExitTime γ (ball x r)
  have hstartB : γ ⊥ ∈ ball x r := hstart ▸ mem_ball_self hr
  have hboundary : γ τ ∈ sphere x r := by
    have h := firstExit_frontier γ isOpen_ball hstartB hstop
    simpa only [frontier_ball x hr.ne'] using h
  let K := γ '' Iic τ
  have hc : IsConnected (Iic τ : Set PathTime) :=
    ⟨⟨⊥, mem_Iic.mpr bot_le⟩, isPreconnected_Iic⟩
  refine ⟨K, isClosed_Iic.isCompact.image γ.continuous, hc.image _ γ.continuous.continuousOn,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨⊥, mem_Iic.mpr bot_le, hstart⟩
  · rintro y ⟨t, ht, rfl⟩
    have hh := firstExit_initial_segment γ isOpen_ball hstartB hstop ht
    simpa only [closure_ball x hr.ne'] using hh
  · rintro y ⟨t, ht, rfl⟩
    simp [γ, q, Complex.add_im, Complex.sub_im]
  · exact ⟨γ τ, ⟨τ, mem_Iic.mpr le_rfl, rfl⟩, hboundary⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.NestedCompactContinua ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem preconnected_iInter_compact_antitone
    {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hc : ∀ n, IsPreconnected (K n)) (hm : Antitone K) :
    IsPreconnected (⋂ n, K n) := by
  have hclosed : IsClosed (⋂ n, K n) := isClosed_iInter (fun n => (hK n).isClosed)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hclosed]
  intro a b ha hb hcover hab
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation ha hb hab
  have hdis : Disjoint (K 0 ∩ (U ∪ V)ᶜ) (⋂ n, K n) := by
    apply Set.disjoint_left.mpr
    intro p hp hpK
    exact hp.2 ((hcover hpK).elim (fun h => Or.inl (haU h)) (fun h => Or.inr (hbV h)))
  have hcompact := (hK 0).inter_right (hU.union hV).isClosed_compl
  obtain ⟨n, hn⟩ := hcompact.elim_directed_family_closed K
    (fun n => (hK n).isClosed) (disjoint_iff_inter_eq_empty.mp hdis) hm.directed_ge
  have hKn : K n ⊆ U ∪ V := by
    intro p hp
    by_contra hout
    exact Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hn) ⟨hm (Nat.zero_le n) hp, hout⟩ hp
  rcases (hc n).subset_or_subset hU hV hUV hKn with hleft | hright
  · left
    intro p hp
    rcases hcover hp with hpA | hpB
    · exact hpA
    · exact False.elim (Set.disjoint_left.mp hUV (hleft (mem_iInter.mp hp n)) (hbV hpB))
  · right
    intro p hp
    rcases hcover hp with hpA | hpB
    · exact False.elim (Set.disjoint_left.mp hUV (haU hpA) (hright (mem_iInter.mp hp n)))
    · exact hpB
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LimitLevelContinuum ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_limit_level_continuum
    {X : Type*} [MetricSpace X] {S E : Set X} (hS : IsCompact S) (hE : IsClosed E)
    (f : ℕ → X → ℝ) {v : X → ℝ} (hv : Continuous v)
    (hlim : TendstoUniformlyOn f v atTop S)
    (K : ℕ → Set X) (hc : ∀ n, IsConnected (K n)) (hKS : ∀ n, K n ⊆ S)
    {x : X} (hx : ∀ n, x ∈ K n)
    (hlevel : ∀ n y, y ∈ K n → f n y = f n x)
    (hmeet : ∀ n, (K n ∩ E).Nonempty) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ x ∈ C ∧ C ⊆ S ∧
      (∀ y ∈ C, v y = v x) ∧ (C ∩ E).Nonempty := by
  let T (n : ℕ) : Set X := closure (⋃ m : {m : ℕ // n ≤ m}, K m.val)
  have hsub (n : ℕ) : T n ⊆ S := by
    apply closure_minimal _ hS.isClosed
    exact iUnion_subset (fun m => hKS m.val)
  have hxT (n : ℕ) : x ∈ T n :=
    subset_closure (mem_iUnion_of_mem ⟨n, le_rfl⟩ (hx n))
  have hm : Antitone T := by
    intro n m hnm
    apply closure_mono
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    exact mem_iUnion_of_mem ⟨k.val, hnm.trans k.property⟩ hk
  have hTc (n : ℕ) : IsCompact (T n) :=
    hS.of_isClosed_subset isClosed_closure (hsub n)
  have hTp (n : ℕ) : IsPreconnected (T n) := by
    apply IsPreconnected.closure
    apply isPreconnected_iUnion
    · exact ⟨x, mem_iInter.mpr (fun _ => hx _)⟩
    · exact fun m => (hc m.val).isPreconnected
  let C := ⋂ n, T n
  have hxC : x ∈ C := mem_iInter.mpr hxT
  have hCS : C ⊆ S := (iInter_subset T 0).trans (hsub 0)
  have hCc : IsCompact C :=
    hS.of_isClosed_subset (isClosed_iInter (fun _ => isClosed_closure)) hCS
  have hconn : IsConnected C :=
    ⟨⟨x, hxC⟩, preconnected_iInter_compact_antitone T hTc hTp hm⟩
  have hCE : (C ∩ E).Nonempty := by
    have hmE : Antitone (fun n => T n ∩ E) := fun n m h => inter_subset_inter_left _ (hm h)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun n => T n ∩ E) hmE.directed_ge
      (fun n => by
        obtain ⟨y, hyK, hyE⟩ := hmeet n
        exact ⟨y, subset_closure (mem_iUnion_of_mem ⟨n, le_rfl⟩ hyK), hyE⟩)
      (fun n => (hTc n).inter_right hE) (fun _ => isClosed_closure.inter hE)
    exact ⟨y, mem_iInter.mpr (fun n => (mem_iInter.mp hy n).1), (mem_iInter.mp hy 0).2⟩
  refine ⟨C, hCc, hconn, hxC, hCS, ?_, hCE⟩
  intro y hy
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hlim) (ε/2) (half_pos hε))
  have hband : T N ⊆ {z | dist (v z) (v x) ≤ ε} := by
    apply closure_minimal _ (isClosed_le (hv.dist continuous_const) continuous_const)
    intro z hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    change dist (v z) (v x) ≤ ε
    have ha := hN m.val m.property z (hKS m.val hm)
    have hb := hN m.val m.property x (hKS m.val (hx m.val))
    rw [hlevel m.val z hm] at ha
    have ht := dist_triangle (v z) (f m.val z) (v x)
    rw [hlevel m.val z hm, dist_comm (f m.val x)] at ht
    linarith
  exact hband (mem_iInter.mp hy N)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HeightLevelContinuum ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem height_level_continuum
    (φ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set ℂ, IsCompact C ∧ IsConnected C ∧ C.Nontrivial ∧ x ∈ C ∧
      C ⊆ closedBall x r ∧ (∀ y ∈ C, v y = v x) ∧
      (C ∩ sphere x r).Nonempty := by
  choose K hK hc hx hsub hlevel hmeet using
    (fun n => homeomorphic_level_continuum (φ n) x hr)
  obtain ⟨C, hCc, hconn, hxC, hCS, hCv, hCE⟩ :=
    exists_limit_level_continuum (isCompact_closedBall x r) isClosed_sphere
      (fun n z => (φ n z).im) hv
      ((tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) _ (isCompact_closedBall x r))
      K hc hsub hx hlevel hmeet
  obtain ⟨y, hyC, hy⟩ := hCE
  have hne : x ≠ y := by
    intro he
    rw [← he, mem_sphere, dist_self] at hy
    exact hr.ne' hy.symm
  exact ⟨C, hCc, hconn, ⟨x, hxC, y, hyC, hne⟩, hxC, hCS, hCv, y, hyC, hy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalZeroGradientConstant ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem constant_on_closure_of_zero_weak_gradient
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (G : EuclideanPlane → EuclideanPlane)
    (hw : DeGiorgi.HasWeakGrad G u univ)
    (hLp : ∀ R i, MemLp (fun p => G p i) 2 (volume.restrict (Metric.ball 0 R)))
    {U : Set EuclideanPlane} (hU : IsOpen U) (hconn : IsConnected U)
    (hz : ∀ᵐ p ∂volume.restrict U, G p = 0) :
    ∃ c : ℝ, ∀ p ∈ closure U, u p = c := by
  let f : EuclideanPlane → ℂ := fun p => (u p : ℂ)
  let D : PlaneLocalWeakComplex f := {
    realGradient := G
    imagGradient := fun _ => 0
    real_weak := by simpa only [f, Complex.ofReal_re] using hw
    imag_weak := by
      intro i ψ hψ hs hsub
      simp [f]
    real_memLp := hLp
    imag_memLp := fun _ _ => MemLp.zero }
  have hz' : ∀ᵐ p ∂volume, p ∈ U → G p = 0 := by
    exact (ae_restrict_iff' hU.measurableSet).mp hz
  have hcr : ∀ᵐ p ∂volume, p ∈ U →
      D.realGradient p 0 = D.imagGradient p 1 ∧
      D.realGradient p 1 = -D.imagGradient p 0 := by
    filter_upwards [hz'] with p hp hpU
    simp [D, hp hpU]
  have hd := D.holomorphic_on_of_cauchyRiemann (Complex.continuous_ofReal.comp hu) hU hcr
  let V := complexPlaneCoordinates '' U
  have hV : IsOpen V := complexPlaneCoordinates.toHomeomorph.isOpenMap _ hU
  have hcV : IsConnected V := hconn.image _ complexPlaneCoordinates.continuous.continuousOn
  have ha : AnalyticOnNhd ℂ (fun z => f (complexPlaneCoordinates.symm z)) V :=
    fun z hz => hd.analyticAt (hV.mem_nhds hz)
  obtain ⟨c, hc⟩ := ha.eq_const_of_im_eq_const (c₀ := 0) (fun _ _ => rfl) hV hcV
  have hcu : U ⊆ {p | u p = c.re} := by
    intro p hp
    have hh := congrArg Complex.re (hc (complexPlaneCoordinates p) ⟨p, hp, rfl⟩)
    change u p = c.re
    simpa only [f, ContinuousLinearEquiv.symm_apply_apply, Complex.ofReal_re] using hh
  exact ⟨c.re, fun p hp => (closure_minimal hcu (isClosed_eq hu continuous_const)) hp⟩
 theorem constant_on_homeomorphic_disk
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (G : EuclideanPlane → EuclideanPlane)
    (hw : DeGiorgi.HasWeakGrad G u univ)
    (hLp : ∀ R i, MemLp (fun p => G p i) 2 (volume.restrict (Metric.ball 0 R)))
    (e : ℂ ≃ₜ EuclideanPlane) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ᵐ p ∂volume.restrict (e '' Metric.closedBall c r), G p = 0) :
    ∃ a : ℝ, ∀ p ∈ e '' Metric.closedBall c r, u p = a := by
  have hU : IsOpen (e '' Metric.ball c r) := e.isOpenMap _ Metric.isOpen_ball
  have hc : IsConnected (Metric.ball c r) :=
    ⟨⟨c, Metric.mem_ball_self hr⟩, (convex_ball c r).isPreconnected⟩
  have hUc : IsConnected (e '' Metric.ball c r) := hc.image _ e.continuous.continuousOn
  have hzU : ∀ᵐ p ∂volume.restrict (e '' Metric.ball c r), G p = 0 :=
    hz.filter_mono (ae_mono (Measure.restrict_mono (image_mono Metric.ball_subset_closedBall) le_rfl))
  obtain ⟨a, ha⟩ := constant_on_closure_of_zero_weak_gradient hu G hw hLp hU hUc hzU
  rw [← e.image_closure, closure_ball c hr.ne'] at ha
  exact ⟨a, ha⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.VerticalWeakConstant ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def verticalLinear : EuclideanPlane →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp euclideanPlaneCoordinates.toContinuousLinearMap
 @[simp] theorem verticalLinear_apply (p : EuclideanPlane) : verticalLinear p = p 1 := rfl
 theorem vertical_translation_of_weak_gradient
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    (hw : DeGiorgi.HasWeakGrad (heightLimitGradient 0 0) v univ) :
    ∃ c : ℝ, ∀ p, v p = p 1+c := by
  have hY (i : Fin 2) : DeGiorgi.HasWeakPartialDeriv i
      (fun _ : EuclideanPlane => if i = 0 then 0 else 1) (fun p => p 1) univ := by
    have h := weakPartial_of_smooth_on isOpen_univ
      verticalLinear.contDiff.contDiffOn i
    convert h using 1
    · funext p
      fin_cases i <;> simp [ContinuousLinearMap.fderiv, verticalLinear_apply]
    · rfl
  have hw' (i : Fin 2) : DeGiorgi.HasWeakPartialDeriv i
      (fun _ : EuclideanPlane => if i = 0 then 0 else 1) v univ := by
    apply (hw i).congr_ae (Filter.EventuallyEq.rfl) ?_
    simp only [Measure.restrict_univ]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure EuclideanPlane)] with p hp
    simp [heightLimitGradient]
  have hz : DeGiorgi.HasWeakGrad (fun _ => 0) (fun p => v p-p 1) univ := by
    intro i ψ hψ hs hsub
    have h0 := hw' i ψ hψ hs hsub
    have h1 := hY i ψ hψ hs hsub
    simp only [Measure.restrict_univ] at h0 h1 ⊢
    let t : EuclideanPlane → ℝ := fun p => fderiv ℝ ψ p (EuclideanSpace.single i 1)
    have ht : Continuous t := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hts : HasCompactSupport t := hs.fderiv_apply (𝕜 := ℝ) _
    have hvi : Integrable (fun p => v p*t p) volume := (hv.mul ht).integrable_of_hasCompactSupport hts.mul_left
    have hyi : Integrable (fun p => verticalLinear p*t p) volume := (verticalLinear.continuous.mul ht).integrable_of_hasCompactSupport hts.mul_left
    simp only [PiLp.zero_apply, zero_mul, integral_zero, neg_zero]
    simp_rw [sub_mul]
    change (∫ p, v p*t p-verticalLinear p*t p) = 0
    rw [integral_sub hvi hyi]
    change (∫ p, v p*t p)-(∫ p, p 1*t p) = 0
    exact sub_eq_zero.mpr (h0.trans h1.symm)
  obtain ⟨c, hc⟩ := constant_on_closure_of_zero_weak_gradient
    (hv.sub verticalLinear.continuous) (fun _ => 0) hz (fun _ _ => MemLp.zero)
    isOpen_univ isConnected_univ (Eventually.of_forall (fun _ => rfl))
  refine ⟨c, fun p => ?_⟩
  have h := hc p (by simp)
  change v p-p 1=c at h
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.HeightNormalization ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem normalized_vertical_weak_gradient
    {v : ℂ → ℝ} (hv : Continuous v)
    (hw : DeGiorgi.HasWeakGrad (heightLimitGradient 0 0) (v ∘ complexPlaneCoordinates) univ)
    {R A : ℝ} (hdecay : ∀ z : ℂ, R ≤ ‖z‖ → |v z-z.im| ≤ A/‖z‖) :
    v = Complex.im := by
  obtain ⟨c, hc⟩ := vertical_translation_of_weak_gradient
    (hv.comp complexPlaneCoordinates.continuous) hw
  have hcz (z : ℂ) : v z = z.im+c := by
    have h := hc (complexPlaneCoordinates.symm z)
    have hy : (complexPlaneCoordinates.symm z) 1 = z.im :=
      congrArg Complex.im (complexPlaneCoordinates.apply_symm_apply z)
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hy] using h
  have hc0 : c = 0 := by
    by_contra hn
    have hcp : 0 < |c| := abs_pos.mpr hn
    let T := max R ((|A|+1)/|c|)
    have hT : 0 < T := lt_of_lt_of_le (div_pos (by positivity) hcp) (le_max_right _ _)
    have hnorm : ‖(⟨T, 0⟩ : ℂ)‖ = T := by
      change ‖(T : ℂ)‖ = T
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have h := hdecay (⟨T, 0⟩ : ℂ) (by rw [hnorm]; exact le_max_left _ _)
    rw [hcz, add_sub_cancel_left, hnorm] at h
    have hm : |c| * T ≤ A := (le_div_iff₀ hT).mp h
    have ht : |A|+1 ≤ |c| * T := by
      have ht := mul_le_mul_of_nonneg_left (le_max_right R ((|A|+1)/|c|)) hcp.le
      rwa [mul_div_cancel₀ _ hcp.ne'] at ht
    linarith [le_abs_self A]
  funext z
  simpa only [hc0, add_zero] using hcz z
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.VanishingL2Pairings ===
section
open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem tendsto_L2_pairing_zero_of_energy
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} (hg : ∀ n, MemLp (g n) 2 μ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ n, (∫ x, g n x^2 ∂μ) ≤ b n)
    {w : X → ℝ} (hw : MemLp w 2 μ) :
    Tendsto (fun n => ∫ x, g n x*w x ∂μ) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => (eLpNorm (g n) 2 μ).toReal^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    · exact fun n => sq_nonneg _
    · intro n
      change (eLpNorm (g n) 2 μ).toReal^2 ≤ b n
      rw [← integral_sq_eq_eLpNorm_toReal_sq (hg n)]
      exact he n
  have hn : Tendsto (fun n => (eLpNorm (g n) 2 μ).toReal) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      Real.sqrt_zero] using h
  apply squeeze_zero_norm' _ (by simpa using hn.mul_const (eLpNorm w 2 μ).toReal)
  exact Eventually.of_forall (fun n => by
    simpa only [Real.norm_eq_abs] using abs_integral_mul_le_eLpNorm_two (hg n) hw)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HeightZeroEnergyLimit ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem height_zero_energy_limit
    (v : ℕ → C(ℂ, ℝ)) (G₀ G₁ : ℕ → Lp ℝ 2 (volume : Measure EuclideanPlane))
    (hw : ∀ n, DeGiorgi.HasWeakGrad (heightLimitGradient (G₀ n) (G₁ n))
      (v n ∘ complexPlaneCoordinates) univ)
    {V : ℂ → ℝ} (hv : TendstoLocallyUniformly (fun n z => v n z) V atTop)
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ n z, z ∈ K → |v n z| ≤ C)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ n, (∫ p, G₀ n p^2+G₁ n p^2) ≤ e n) :
    DeGiorgi.HasWeakGrad (heightLimitGradient 0 0) (V ∘ complexPlaneCoordinates) univ := by
  let f : ℕ → EuclideanPlane → ℂ := fun n p => ⟨0, v n (complexPlaneCoordinates p)⟩
  let D (n : ℕ) : PlaneLocalWeakComplex (f n) := {
    realGradient := fun _ => 0
    imagGradient := heightLimitGradient (G₀ n) (G₁ n)
    real_weak := by intro i ψ hψ hs hsub; simp [f]
    imag_weak := hw n
    real_memLp := fun _ _ => MemLp.zero
    imag_memLp := fun R => (heightLimitWitness (G₀ n) (G₁ n)
      ((v n).continuous.comp complexPlaneCoordinates.continuous) (hw n) R).weakGrad_component_memLp }
  have hI (n : ℕ) : Integrable
      (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) := by
    have heq : (fun p => (D n).imagGradient p 0^2+((D n).imagGradient p 1-1)^2) =
        (fun p => G₀ n p^2+G₁ n p^2) := by
      funext p
      simp [D, heightLimitGradient]
    rw [heq]
    exact (Lp.memLp (G₀ n)).integrable_sq.add (Lp.memLp (G₁ n)).integrable_sq
  have h0 (n : ℕ) : (∫ p, G₀ n p^2) ≤ e n := by
    have h := hE n
    rw [integral_add (Lp.memLp (G₀ n)).integrable_sq (Lp.memLp (G₁ n)).integrable_sq] at h
    have hp : 0 ≤ (∫ p, G₁ n p^2) := integral_nonneg (fun p => sq_nonneg (G₁ n p))
    linarith
  have h1 (n : ℕ) : (∫ p, G₁ n p^2) ≤ e n := by
    have h := hE n
    rw [integral_add (Lp.memLp (G₀ n)).integrable_sq (Lp.memLp (G₁ n)).integrable_sq] at h
    have hp : 0 ≤ (∫ p, G₀ n p^2) := integral_nonneg (fun p => sq_nonneg (G₀ n p))
    linarith
  have hz (w : Lp ℝ 2 (volume : Measure EuclideanPlane)) :
      (∫ p, (0 : Lp ℝ 2 (volume : Measure EuclideanPlane)) p*w p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure EuclideanPlane)] with p hp
    simp
  apply weak_height_identification f D
    (fun n => Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk ((v n).continuous.comp complexPlaneCoordinates.continuous)))
  · intro p
    exact hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ _)
  · intro K hK
    obtain ⟨C, hC⟩ := hb (complexPlaneCoordinates '' K) (hK.image complexPlaneCoordinates.continuous)
    exact ⟨C, fun n p hp => by simpa only [f, Real.norm_eq_abs] using hC n _ ⟨p, hp, rfl⟩⟩
  · exact hI
  · intro w
    simpa [D, heightLimitGradient, hz] using
      tendsto_L2_pairing_zero_of_energy (fun n => Lp.memLp (G₀ n)) he h0 (Lp.memLp w)
  · intro w
    simpa [D, heightLimitGradient, hz] using
      tendsto_L2_pairing_zero_of_energy (fun n => Lp.memLp (G₁ n)) he h1 (Lp.memLp w)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.HeightVanishingConvergence ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem heights_tendsto_vertical_of_energy
    (v : ℕ → C(ℂ, ℝ)) (G₀ G₁ : ℕ → Lp ℝ 2 (volume : Measure EuclideanPlane))
    (hw : ∀ n, DeGiorgi.HasWeakGrad (heightLimitGradient (G₀ n) (G₁ n))
      (v n ∘ complexPlaneCoordinates) univ)
    (heq : Equicontinuous (fun n z => v n z))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ n z, z ∈ K → |v n z| ≤ C)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ n, (∫ p, G₀ n p^2+G₁ n p^2) ≤ e n)
    {R A : ℝ} (hd : ∀ n z, R ≤ ‖z‖ → |v n z-z.im| ≤ A/‖z‖) :
    TendstoLocallyUniformly (fun n z => v n z) Complex.im atTop := by
  let Y : C(ℂ, ℝ) := ⟨Complex.im, Complex.continuous_im⟩
  have ht : Tendsto v atTop (𝓝 Y) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨V, s, hs, hv⟩ := locally_uniform_height_subsequence (v ∘ ns) (heq.comp ns)
      (fun z => by
        obtain ⟨C, hC⟩ := hb {z} isCompact_singleton
        exact ⟨C, fun n => hC (ns n) z (mem_singleton z)⟩)
    have hwV := height_zero_energy_limit (fun n => v (ns (s n)))
      (fun n => G₀ (ns (s n))) (fun n => G₁ (ns (s n)))
      (fun n => hw (ns (s n))) hv
      (fun K hK => by
        obtain ⟨C, hC⟩ := hb K hK
        exact ⟨C, fun n => hC (ns (s n))⟩)
      (he.comp (hns.comp hs.tendsto_atTop)) (fun n => hE (ns (s n)))
    have hdV : ∀ z : ℂ, R ≤ ‖z‖ → |V z-z.im| ≤ A/‖z‖ := by
      intro z hz
      apply le_of_tendsto ((hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).sub_const z.im).abs
      exact Eventually.of_forall (fun n => hd (ns (s n)) z hz)
    have hV : V = Y := ContinuousMap.ext (congrFun
      (normalized_vertical_weak_gradient V.continuous hwV hdV))
    refine ⟨s, ?_⟩
    rw [hV] at hv
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr hv
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.UniformHeightCloseness ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem uniform_height_closeness {ι : Type*}
    (v : ι → C(ℂ, ℝ)) (G₀ G₁ : ι → Lp ℝ 2 (volume : Measure EuclideanPlane))
    (hw : ∀ i, DeGiorgi.HasWeakGrad (heightLimitGradient (G₀ i) (G₁ i))
      (v i ∘ complexPlaneCoordinates) univ)
    (heq : Equicontinuous (fun i z => v i z))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ i z, z ∈ K → |v i z| ≤ C)
    (e : ι → ℝ) (hE : ∀ i, (∫ p, G₀ i p^2+G₁ i p^2) ≤ e i)
    {R A : ℝ} (hd : ∀ i z, R ≤ ‖z‖ → |v i z-z.im| ≤ A/‖z‖)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i, e i < δ → ∀ z ∈ K, |v i z-z.im| < ε := by
  by_contra hn
  push Not at hn
  have hbad (n : ℕ) : ∃ i, e i < 1/((n : ℝ)+1) ∧
      ∃ z ∈ K, ε ≤ |v i z-z.im| := hn _ (by positivity)
  choose ix hix z hz hbadz using hbad
  have hn0 (i : ι) : 0 ≤ e i :=
    (integral_nonneg (fun p => add_nonneg (sq_nonneg (G₀ i p)) (sq_nonneg (G₁ i p)))).trans (hE i)
  have he : Tendsto (fun n => e (ix n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n => hn0 (ix n)) (fun n => (hix n).le)
  have hlim := heights_tendsto_vertical_of_energy (v ∘ ix) (G₀ ∘ ix) (G₁ ∘ ix)
    (fun n => hw (ix n)) (heq.comp ix)
    (fun L hL => by
      obtain ⟨C, hC⟩ := hb L hL
      exact ⟨C, fun n => hC (ix n)⟩)
    he (fun n => hE (ix n)) (fun n => hd (ix n))
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hlim.tendstoLocallyUniformlyOn.mono (subset_univ K))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hU ε hε).exists
  have hclose : |v (ix n) (z n)-(z n).im| < ε := by
    simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm] using hn (z n) (hz n)
  exact (not_lt_of_ge (hbadz n)) hclose
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ControlledHeight ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public structure ControlledHeight (R d : ℝ) where
  height : C(ℂ, ℝ)
  error₀ : Lp ℝ 2 (volume : Measure EuclideanPlane)
  error₁ : Lp ℝ 2 (volume : Measure EuclideanPlane)
  weak_gradient : DeGiorgi.HasWeakGrad (heightLimitGradient error₀ error₁)
    (height ∘ complexPlaneCoordinates) univ
  error_bound : (∫ p, error₀ p^2+error₁ p^2) ≤ 2*Real.pi*d
  log_bound : ∀ c r, 0 < r → r ≤ 1 → ∀ z ∈ closedBall c r,
    |height c-height z|^2*Real.log (1/r) ≤
      16*Real.pi*(2*(2*Real.pi*d)+2*(volume (ball (0 : EuclideanPlane) (‖c‖+2))).toReal)
  local_bound : ∀ S, 2*R ≤ S → ∀ z ∈ closedBall 0 S, |height z| ≤ S+R
  exterior_bound : ∀ z, 2*R ≤ ‖z‖ → |height z-z.im| ≤ 2*R^2/‖z‖
  approximants : ℕ → ℂ ≃ₜ ℂ
  height_limit : TendstoLocallyUniformly (fun n z => (approximants n z).im) height atTop
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_controlled_height (M : CompactScalarModel G u)
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (coefficientSet G u)) {d : ℝ} (hd : 0 < d)
    (hnear : sSup (coefficientSet G u)-d ≤ M.coefficient.re)
    {R : ℝ} (hR : 0 < R)
    (hFR : complexPlaneCoordinates ''
      (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ ⊆ ball 0 R) :
    ∃ H : ControlledHeight R d,
      ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
        heightLimitGradient H.error₀ H.error₁ p = 0 := by
  obtain ⟨v, G₀, G₁, φ, hv, hw, hE, hz, hh, hn, hl⟩ :=
    M.exists_near_extremal_height_at_radius hsolver hprincipal hgreen harea hinf hu hs hbound hd hnear hR hFR
  exact ⟨{
    height := v
    error₀ := G₀
    error₁ := G₁
    weak_gradient := hw
    error_bound := hE
    log_bound := hl
    local_bound := fun _ hS => limit_height_local_bound harea φ hv hR hS hh hn
    exterior_bound := limit_height_exterior_bound harea φ hv hR hh hn
    approximants := φ
    height_limit := hv }, hz⟩
end CompactScalarModel
 theorem ControlledHeight.level_continuum {R d : ℝ} (H : ControlledHeight R d)
    (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set ℂ, IsCompact C ∧ IsConnected C ∧ C.Nontrivial ∧ x ∈ C ∧
      C ⊆ closedBall x r ∧ (∀ y ∈ C, H.height y = H.height x) ∧
      (C ∩ sphere x r).Nonempty :=
  height_level_continuum H.approximants H.height.continuous H.height_limit x hr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevScalarCoarea ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def sobolevLevelIntegral (E : Set EuclideanPlane) (v : EuclideanPlane → ℝ)
    (q : EuclideanPlane → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in E ∩ {p | v p = t}, q p ∂(μH[1] : Measure EuclideanPlane)
 public def PlanarSobolevCoarea : Prop :=
  ∀ (v : EuclideanPlane → ℝ), Continuous v →
  ∀ (V : EuclideanPlane → EuclideanPlane), DeGiorgi.HasWeakGrad V v univ →
  (∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R))) →
  ∀ (E : Set EuclideanPlane), MeasurableSet E → IsBounded E →
  ∀ (q : EuclideanPlane → ℝ≥0∞), Measurable q →
    AEMeasurable (sobolevLevelIntegral E v q) volume ∧
    (∫⁻ t, sobolevLevelIntegral E v q t) =
      ∫⁻ p in E, q p * ENNReal.ofReal ‖V p‖
 theorem sobolev_level_integral_zero_of_gradient_zero
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    (hz : ∀ᵐ p ∂volume.restrict E, V p = 0)
    {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q) :
    ∀ᵐ t ∂volume, sobolevLevelIntegral E v q t = 0 := by
  obtain ⟨hm, he⟩ := hcoarea v hv V hw hLp E hE hb q hq
  have hr : (∫⁻ p in E, q p * ENNReal.ofReal ‖V p‖) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hz] with p hp
    simp only [hp, norm_zero, ENNReal.ofReal_zero, mul_zero, Pi.zero_apply]
  rw [hr] at he
  exact (lintegral_eq_zero_iff' hm).mp he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevCoareaFiniteLevels ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_gradient_integrableOn_bounded
    {V : EuclideanPlane → EuclideanPlane}
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hb : IsBounded E) : IntegrableOn (fun p => ‖V p‖) E := by
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hV : MemLp V 2 (volume.restrict E) :=
    (memLp_piLp_iff.mpr (hLp R)).mono_measure (Measure.restrict_mono hR le_rfl)
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact hV.norm.integrable (by norm_num)
 theorem sobolev_coarea_ae_finite_levels
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E) :
    ∀ᵐ t ∂volume, (μH[1] : Measure EuclideanPlane) (E ∩ {p | v p = t}) < ∞ := by
  obtain ⟨hm, he⟩ := hcoarea v hv V hw hLp E hE hb (fun _ => 1) measurable_const
  simp only [one_mul] at he
  have hi : (∫⁻ p in E, ENNReal.ofReal ‖V p‖) < ∞ := by
    simpa only [hasFiniteIntegral_iff_enorm, enorm_norm, ofReal_norm] using
      (local_gradient_integrableOn_bounded hLp hb).hasFiniteIntegral
  have ha := ae_lt_top' hm (he.trans_lt hi).ne
  simpa only [sobolevLevelIntegral, lintegral_one, Measure.restrict_apply_univ] using ha
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevNullLevels ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem sobolev_gradient_zero_on_null_values
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    {N : Set ℝ} (hN : MeasurableSet N) (hNzero : volume N = 0) :
    ∀ᵐ p ∂volume.restrict (E ∩ v ⁻¹' N), V p = 0 := by
  let A := E ∩ v ⁻¹' N
  have hA : MeasurableSet A := hE.inter (hv.measurable hN)
  have hAb : IsBounded A := hb.subset inter_subset_left
  obtain ⟨hm, he⟩ := hcoarea v hv V hw hLp A hA hAb (fun _ => 1) measurable_const
  have hz : (∫⁻ t, sobolevLevelIntegral A v (fun _ => 1) t) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    have havoid : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hNzero
    filter_upwards [havoid] with t ht
    have htn : t ∉ N := ht
    have hempty : A ∩ {p | v p = t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact htn (hp.2 ▸ hp.1.2)
    simp only [sobolevLevelIntegral, hempty, Measure.restrict_empty, lintegral_zero_measure, Pi.zero_apply]
  simp only [one_mul] at he
  have hnorm : AEMeasurable (fun p => ENNReal.ofReal ‖V p‖) (volume.restrict A) :=
    (local_gradient_integrableOn_bounded hLp hAb).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have ha := (lintegral_eq_zero_iff' hnorm).mp (he.symm.trans hz)
  filter_upwards [ha] with p hp
  exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (norm_nonneg _))
 theorem sobolev_gradient_zero_on_level
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E) (t : ℝ) :
    ∀ᵐ p ∂volume.restrict (E ∩ {p | v p = t}), V p = 0 := by
  exact sobolev_gradient_zero_on_null_values hcoarea hv hw hLp hE hb
    (measurableSet_singleton t) (measure_singleton t)
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevNullLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_sobolev_gradient_zero_on_null_values_compact
    (hcoarea : PlanarSobolevCoarea)
    {U K : Set EuclideanPlane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {N : Set ℝ} (hN : MeasurableSet N) (hNz : volume N = 0) :
    ∀ᵐ p ∂volume.restrict (K ∩ u ⁻¹' N), W.weakGrad p = 0 := by
  obtain ⟨η, V, hη, hsη, _, hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hU hKU
  have hVU : V ⊆ U := by
    intro p hp
    apply hsub
    apply subset_tsupport η
    change η p ≠ 0
    rw [hone p hp]
    exact one_ne_zero
  let w := fun p => η p*u p
  obtain ⟨Ww⟩ := exists_global_compact_cutoff_witness hU W.memW1p hη hsη hsub
  have hwK : EqOn w u K := fun p hp => by dsimp only [w]; rw [hone p (hKV hp), one_mul]
  have hsame : K ∩ w ⁻¹' N = K ∩ u ⁻¹' N := by
    ext p
    constructor <;> intro hp
    · exact ⟨hp.1, by change u p ∈ N; rw [← hwK hp.1]; exact hp.2⟩
    · exact ⟨hp.1, by change w p ∈ N; rw [hwK hp.1]; exact hp.2⟩
  have hWL (i : Fin 2) : MemLp (fun p => Ww.weakGrad p i) 2 volume := by
    simpa only [Measure.restrict_univ] using Ww.weakGrad_component_memLp i
  have hz := sobolev_gradient_zero_on_null_values hcoarea (hη.continuous.mul hu) Ww.isWeakGrad
    (fun R i => (hWL i).restrict (Metric.ball 0 R)) hK.measurableSet hK.isBounded hN hNz
  change ∀ᵐ p ∂volume.restrict (K ∩ w ⁻¹' N), Ww.weakGrad p = 0 at hz
  rw [hsame] at hz
  have hg (i : Fin 2) : (fun p => Ww.weakGrad p i) =ᵐ[volume.restrict (K ∩ u ⁻¹' N)]
      fun p => W.weakGrad p i :=
    (weakGrad_eq_on_cutoff_plateau hV hVU W Ww hone i).filter_mono
      (ae_mono (Measure.restrict_mono (inter_subset_left.trans hKV) le_rfl))
  filter_upwards [hz, hg 0, hg 1] with p hp hp0 hp1
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i
  · simpa [hp] using hp0.symm
  · simpa [hp] using hp1.symm
 theorem local_sobolev_gradient_zero_on_null_values
    (hcoarea : PlanarSobolevCoarea)
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {N : Set ℝ} (hN : MeasurableSet N) (hNz : volume N = 0) :
    ∀ᵐ p ∂volume.restrict (U ∩ u ⁻¹' N), W.weakGrad p = 0 := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let L : ℕ → Set EuclideanPlane := fun n => Subtype.val '' K n
  have hL (n : ℕ) : IsCompact (L n) := (K.isCompact n).image continuous_subtype_val
  have hLU (n : ℕ) : L n ⊆ U := by rintro p ⟨q, _, rfl⟩; exact q.property
  have hn (n : ℕ) : ∀ᵐ p ∂volume, p ∈ L n ∩ u ⁻¹' N → W.weakGrad p = 0 :=
    (ae_restrict_iff' ((hL n).measurableSet.inter (hu.measurable hN))).mp
      (local_sobolev_gradient_zero_on_null_values_compact hcoarea hU (hL n) (hLU n) hu W hN hNz)
  rw [ae_restrict_iff' (hU.measurableSet.inter (hu.measurable hN))]
  filter_upwards [ae_all_iff.mpr hn] with p hp hpU
  obtain ⟨n, hn⟩ := K.exists_mem (⟨p, hpU.1⟩ : U)
  exact hp n ⟨⟨⟨p, hpU.1⟩, hn, rfl⟩, hpU.2⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarEnergyMeasure ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def scalarEnergyMeasure (E : Set EuclideanPlane) (v : EuclideanPlane → ℝ)
    (V : EuclideanPlane → EuclideanPlane) : Measure ℝ :=
  Measure.map v ((volume.restrict E).withDensity (fun p => ENNReal.ofReal (‖V p‖^2)))
 theorem scalarEnergyMeasure_finite
    {E : Set EuclideanPlane} {v : EuclideanPlane → ℝ} {V : EuclideanPlane → EuclideanPlane}
    (hV : MemLp V 2 (volume.restrict E)) : IsFiniteMeasure (scalarEnergyMeasure E v V) := by
  have hi := hV.norm.integrable_sq
  have hfin : (∫⁻ p in E, ENNReal.ofReal (‖V p‖^2)) < ∞ := by
    simpa only [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal_abs,
      abs_sq] using hi.hasFiniteIntegral
  let := isFiniteMeasure_withDensity hfin.ne
  exact Measure.isFiniteMeasure_map _ _
 theorem scalarEnergyMeasure_nullSingleton
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E) :
    NullSingletonClass (scalarEnergyMeasure E v V) := by
  constructor
  intro t
  rw [scalarEnergyMeasure, Measure.map_apply hv.measurable (measurableSet_singleton t),
    withDensity_apply _ (hv.measurable (measurableSet_singleton t)),
    Measure.restrict_restrict (hv.measurable (measurableSet_singleton t))]
  apply lintegral_eq_zero_of_ae_eq_zero
  have hz := sobolev_gradient_zero_on_level hcoarea hv hw hLp hE hb t
  rw [inter_comm] at hz
  filter_upwards [hz] with p hp
  simp only [hp, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, Pi.zero_apply]
 theorem exists_small_open_energy_cover
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {C : Set ℝ} (hC : C.Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ O : Set ℝ, C ⊆ O ∧ IsOpen O ∧ volume O < ε ∧ μ O < ε := by
  obtain ⟨U, hCU, hU, hμU⟩ :=
    C.exists_isOpen_lt_of_lt (μ := μ) ε (by rw [hC.measure_zero μ]; exact hε)
  obtain ⟨V, hCV, hV, hvolV⟩ :=
    C.exists_isOpen_lt_of_lt (μ := volume) ε (by rw [hC.measure_zero volume]; exact hε)
  exact ⟨U ∩ V, subset_inter hCU hCV, hU.inter hV,
    (measure_mono inter_subset_right).trans_lt hvolV,
    (measure_mono inter_subset_left).trans_lt hμU⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalScalarEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_scalar_energy_nullSingleton
    (hcoarea : PlanarSobolevCoarea)
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U) :
    NullSingletonClass (scalarEnergyMeasure U u W.weakGrad) := by
  constructor
  intro t
  rw [scalarEnergyMeasure, Measure.map_apply hu.measurable (measurableSet_singleton t),
    withDensity_apply _ (hu.measurable (measurableSet_singleton t)),
    Measure.restrict_restrict (hu.measurable (measurableSet_singleton t))]
  apply lintegral_eq_zero_of_ae_eq_zero
  have hz := local_sobolev_gradient_zero_on_null_values hcoarea hU hu W
    (measurableSet_singleton t) (measure_singleton t)
  rw [inter_comm] at hz
  filter_upwards [hz] with p hp
  simp only [hp, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, Pi.zero_apply]
 theorem exists_small_open_local_energy_cover
    (hcoarea : PlanarSobolevCoarea)
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {C : Set ℝ} (hC : C.Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ O : Set ℝ, C ⊆ O ∧ IsOpen O ∧ volume O < ε ∧
      scalarEnergyMeasure U u W.weakGrad O < ε := by
  let μ := scalarEnergyMeasure U u W.weakGrad
  let : IsFiniteMeasure μ := scalarEnergyMeasure_finite (memLp_piLp_iff.mpr W.weakGrad_component_memLp)
  let : NullSingletonClass μ := local_scalar_energy_nullSingleton hcoarea hU hu W
  exact exists_small_open_energy_cover μ hC hε
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalBoundedSobolevChain ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem bounded_sobolev_chain_rule_on_symmetric
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 u U)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ U, u x ∈ Icc (-B) B) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => deriv F (u x) * hw.weakGrad x i)
      (F ∘ u) U := by
  intro φ hφ hs hsub
  obtain ⟨η, V, hη, hsη, hηunit, hηsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hs hU hsub
  have hVU : V ⊆ U := by
    intro x hx
    apply hηsub
    apply subset_tsupport η
    change η x ≠ 0
    rw [hone x hx]
    exact one_ne_zero
  let v : EuclideanPlane → ℝ := fun x => η x * u x
  obtain ⟨hv⟩ := exists_global_compact_cutoff_witness hU hw.memW1p hη hsη hηsub
  have hvunit : ∀ x, v x ∈ Icc (-B) B := by
    intro x
    apply abs_le.mp
    by_cases hx : x ∈ U
    · have hux : |u x| ≤ B := abs_le.mpr (hu x hx)
      change |η x * u x| ≤ B
      rw [abs_mul, abs_of_nonneg (hηunit x).1]
      exact (mul_le_mul (hηunit x).2 hux (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    · have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hηsub h))
      change |η x * u x| ≤ B
      simpa only [hz, zero_mul, abs_zero] using hB
  have heq : EqOn v u V := fun x hx => by dsimp [v]; rw [hone x hx, one_mul]
  have hg := weakGrad_eq_on_cutoff_plateau hV hVU hw hv hone i
  have hg' : ∀ᵐ x ∂volume, x ∈ V → hv.weakGrad x i = hw.weakGrad x i := by
    change ∀ᵐ x ∂volume.restrict V, hv.weakGrad x i = hw.weakGrad x i at hg
    exact (ae_restrict_iff' hV.measurableSet).mp hg
  have hc := bounded_sobolev_chain_rule_Icc hv hsη.mul_right hvunit hF i φ hφ hs (subset_univ _)
  simp only [Measure.restrict_univ] at hc
  have hderiv (x : EuclideanPlane) (hx : x ∉ V) :
      fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    have hn : x ∉ tsupport (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
      fun h => hx (hKV ((tsupport_fderiv_apply_subset ℝ _) h))
    exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) hn
  have hφzero (x : EuclideanPlane) (hx : x ∉ V) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hKV h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hderiv x (fun h => hx (hVU h)), mul_zero])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)), mul_zero])]
  calc
    _ = ∫ x, (F ∘ v) x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [comp_apply]
        by_cases hx : x ∈ V
        · rw [heq hx]
        · rw [hderiv x hx, mul_zero, mul_zero]
    _ = -(∫ x, (deriv F (v x) * hv.weakGrad x i) * φ x) := hc
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hg'] with x hx
      by_cases hxV : x ∈ V
      · rw [heq hxV, hx hxV]
      · rw [hφzero x hxV, mul_zero, mul_zero]
 theorem bounded_sobolev_chain_rule_on
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 u U)
    (hu : ∀ x ∈ U, u x ∈ Icc 0 1) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => deriv F (u x) * hw.weakGrad x i)
      (F ∘ u) U :=
  bounded_sobolev_chain_rule_on_symmetric hU hw (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx => ⟨by linarith [(hu x hx).1], (hu x hx).2⟩) hF i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarFlattening ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Interval
noncomputable section
namespace CircleDomainRigidity
 public def flattenValues (O : Set ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Oᶜ.indicator (fun _ => (1 : ℝ)) s
 theorem flattenValues_integrable {O : Set ℝ} (hO : MeasurableSet O) (a b : ℝ) :
    IntervalIntegrable (Oᶜ.indicator (fun _ => (1 : ℝ))) volume a b := by
  apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).mono_fun
    ((measurable_const.indicator hO.compl).aestronglyMeasurable)
  exact Eventually.of_forall fun s => by by_cases hs : s ∈ O <;> simp [hs]
 theorem flattenValues_sub {O : Set ℝ} (hO : MeasurableSet O) (a b : ℝ) :
    flattenValues O b - flattenValues O a =
      ∫ s in a..b, Oᶜ.indicator (fun _ => (1 : ℝ)) s := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (flattenValues_integrable hO 0 a) (flattenValues_integrable hO a b)
  dsimp only [flattenValues]
  linarith
 theorem flattenValues_lipschitz {O : Set ℝ} (hO : MeasurableSet O) :
    LipschitzWith 1 (flattenValues O) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [flattenValues_sub hO]
  simpa only [Real.norm_eq_abs, one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Oᶜ.indicator (fun _ => (1 : ℝ))) (a := b) (b := a) (C := 1) (fun s _ => by by_cases hs : s ∈ O <;> simp [hs]))
 theorem flattenValues_locally_constant {O : Set ℝ} (hO : IsOpen O) {x : ℝ} (hx : x ∈ O) :
    ∃ U ∈ 𝓝 x, EqOn (flattenValues O) (fun _ => flattenValues O x) U := by
  obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hx)
  refine ⟨Ioo a b, Ioo_mem_nhds hax hxb, ?_⟩
  intro y hy
  have hzero : (∫ s in x..y, Oᶜ.indicator (fun _ => (1 : ℝ)) s) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Eventually.of_forall fun s hs => by
      have hsO : s ∈ O := hab ⟨lt_of_lt_of_le (lt_min hax hy.1) (le_of_lt hs.1),
        lt_of_le_of_lt hs.2 (max_lt hxb hy.2)⟩
      simp [hsO]
  have h := flattenValues_sub hO.measurableSet x y
  rw [hzero] at h
  exact sub_eq_zero.mp h
 theorem flattenValues_close {O : Set ℝ} (hO : MeasurableSet O) (hOfin : volume O ≠ ∞) (t : ℝ) :
    |flattenValues O t - t| ≤ (volume O).toReal := by
  have hI : IntervalIntegrable (O.indicator (fun _ => (1 : ℝ))) volume 0 t := by
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t).mono_fun
      ((measurable_const.indicator hO).aestronglyMeasurable)
    exact Eventually.of_forall fun s => by by_cases hs : s ∈ O <;> simp [hs]
  have hsum : flattenValues O t + (∫ s in (0 : ℝ)..t, O.indicator (fun _ => (1 : ℝ)) s) = t := by
    rw [flattenValues, ← intervalIntegral.integral_add (flattenValues_integrable hO 0 t) hI]
    have heq : (fun s => Oᶜ.indicator (fun _ => (1 : ℝ)) s +
        O.indicator (fun _ => (1 : ℝ)) s) = fun _ => (1 : ℝ) := by
      funext s
      by_cases hs : s ∈ O <;> simp [hs]
    rw [heq, intervalIntegral.integral_const]
    simp
  have hbound := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := O.indicator (fun _ => (1 : ℝ))) (a := 0) (b := t) (μ := volume)
  have heq : (fun s => ‖O.indicator (fun _ => (1 : ℝ)) s‖) =
      O.indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : s ∈ O <;> simp [hs]
  rw [heq] at hbound
  change ‖∫ s in (0 : ℝ)..t, O.indicator (fun _ => (1 : ℝ)) s‖ ≤
    ∫ s, O.indicator (1 : ℝ → ℝ) s ∂(volume.restrict (Ι (0 : ℝ) t)) at hbound
  rw [integral_indicator_one hO] at hbound
  have hm : ((volume.restrict (Ι (0 : ℝ) t)) O).toReal ≤ (volume O).toReal :=
    ENNReal.toReal_mono hOfin (Measure.restrict_apply_le _ _)
  have he : flattenValues O t - t = -(∫ s in (0 : ℝ)..t, O.indicator (fun _ => (1 : ℝ)) s) := by
    linarith
  rw [he, abs_neg]
  have hb : |∫ s in (0 : ℝ)..t, O.indicator (fun _ => (1 : ℝ)) s| ≤
      ((volume.restrict (Ι (0 : ℝ) t)) O).toReal := by
    simpa only [Real.norm_eq_abs, measureReal_def] using hbound
  exact hb.trans hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarFlatteningApproximation ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Interval
noncomputable section
namespace CircleDomainRigidity
 theorem exists_flattenValues_smooth_approximation {O : Set ℝ} (hO : IsOpen O) :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 1 (F n) ∧ F n 0 = 0 ∧ LipschitzWith 1 (F n)) ∧
      (∀ t, Tendsto (fun n => F n t) atTop (𝓝 (flattenValues O t))) ∧
      (∀ n t, deriv (F n) t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, Tendsto (fun n => deriv (F n) t) atTop
        (𝓝 (Oᶜ.indicator (fun _ => (1 : ℝ)) t))) := by
  obtain ⟨b, hbs, hbc, hb⟩ := hO.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  let a : ℕ → ℝ → ℝ := fun n t => 1 - Real.smoothTransition (((n : ℝ)+1)*b t-1)
  have haSmooth (n : ℕ) : ContDiff ℝ 1 (a n) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hbc).sub contDiff_const)) |>.of_le (by simp)
  have haUnit (n : ℕ) (t : ℝ) : a n t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [a]
    constructor <;> linarith [Real.smoothTransition.nonneg (((n : ℝ)+1)*b t-1),
      Real.smoothTransition.le_one (((n : ℝ)+1)*b t-1)]
  have haLim (t : ℝ) : Tendsto (fun n => a n t) atTop
      (𝓝 (Oᶜ.indicator (fun _ => (1 : ℝ)) t)) := by
    by_cases ht : t ∈ O
    · have hbpos : 0 < b t := by
        have hn : b t ≠ 0 := by simpa only [← hbs, mem_support] using ht
        exact lt_of_le_of_ne (hb (mem_range_self t)).1 (Ne.symm hn)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / b t)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlarge : 2 ≤ ((n : ℝ)+1)*b t := by
        have hN' : 2 < (N : ℝ)*b t := (div_lt_iff₀ hbpos).mp hN
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      simp only [a, Real.smoothTransition.one_of_one_le (by linarith :
        1 ≤ ((n : ℝ)+1)*b t-1), sub_self, indicator_of_notMem (show t ∉ Oᶜ by simpa only [mem_compl_iff, not_not] using ht)]
    · have hbzero : b t = 0 := by
        by_contra hn
        exact ht (hbs ▸ (show t ∈ support b from hn))
      have heq : ∀ n, a n t = Oᶜ.indicator (fun _ => (1 : ℝ)) t := by
        intro n
        simp [a, hbzero, ht, Real.smoothTransition.zero_of_nonpos]
      simpa only [heq] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => Oᶜ.indicator (fun _ => (1 : ℝ)) t) atTop _)
  let F : ℕ → ℝ → ℝ := fun n t => ∫ s in (0 : ℝ)..t, a n s
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (F n) (a n t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((haSmooth n).continuous.intervalIntegrable 0 t)
      (haSmooth n).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (haSmooth n).continuous.continuousAt
  have hFderiv (n : ℕ) : deriv (F n) = a n := funext fun t => (hderiv n t).deriv
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hderiv n t).differentiableAt,
      by rw [hFderiv]; exact (haSmooth n).continuous⟩, by simp [F], ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hinc := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((haSmooth n).continuous.intervalIntegrable 0 y)
      ((haSmooth n).continuous.intervalIntegrable y x)
    have he : F n x - F n y = ∫ s in y..x, a n s := by dsimp only [F]; linarith
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, he]
    simpa only [Real.norm_eq_abs, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := a n) (a := y) (b := x) (C := 1)
        (fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (haUnit n s).1]; exact (haUnit n s).2)
  · intro t
    let : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) t)) :=
      isFiniteMeasure_restrict.mpr (by simp [uIoc, Real.volume_Ioc])
    have hlim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ι (0 : ℝ) t)) (bound := fun _ => (1 : ℝ))
      (fun n => (haSmooth n).continuous.aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n => Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (haUnit n s).1]; exact (haUnit n s).2)
      (Eventually.of_forall haLim)
    dsimp only [F, flattenValues]
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hlim.const_smul _
  · intro n t
    rw [hFderiv]
    exact haUnit n t
  · intro t
    simp only [hFderiv]
    exact haLim t
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarFlatteningWeak ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem flattenValues_weak_partial
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ∈ U, u p ∈ Icc (-B) B)
    {O : Set ℝ} (hO : IsOpen O) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun p => Oᶜ.indicator (fun _ => (1 : ℝ)) (u p) * W.weakGrad p i)
      (flattenValues O ∘ u) U := by
  obtain ⟨F, hF, hlim, hd, hdlim⟩ := exists_flattenValues_smooth_approximation hO
  intro φ hφ hs hsub
  let dφ : EuclideanPlane → ℝ := fun p => fderiv ℝ φ p (EuclideanSpace.single i 1)
  have hdc : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport dφ := hs.fderiv_apply (𝕜 := ℝ) _
  have hFbound (n : ℕ) (p : EuclideanPlane) : ‖F n (u p)‖ ≤ ‖u p‖ := by
    have h := (hF n).2.2.dist_le_mul (u p) 0
    simpa only [(hF n).2.1, dist_zero_right, NNReal.coe_one, one_mul] using h
  have hleft : Tendsto (fun n => ∫ p in U, F n (u p)*dφ p) atTop
      (𝓝 (∫ p in U, flattenValues O (u p)*dφ p)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun p => B*‖dφ p‖)
    · intro n
      exact (((hF n).1.continuous.comp hu).aestronglyMeasurable).mul hdc.aestronglyMeasurable
    · exact ((hdc.integrable_of_hasCompactSupport hds).norm.const_mul B).restrict
    · intro n
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hFbound n p).trans
        (by simpa only [Real.norm_eq_abs] using abs_le.mpr (hb p hp))) (norm_nonneg _)
    · exact Eventually.of_forall fun p => (hlim (u p)).mul_const (dφ p)
  have hφL : MemLp φ 2 (volume.restrict U) :=
    (hφ.continuous.memLp_of_hasCompactSupport hs).restrict U
  have hgφ : Integrable (fun p => W.weakGrad p i*φ p) (volume.restrict U) :=
    (W.weakGrad_component_memLp i).integrable_mul
      hφL
  have hright : Tendsto (fun n => ∫ p in U, deriv (F n) (u p)*W.weakGrad p i*φ p) atTop
      (𝓝 (∫ p in U, Oᶜ.indicator (fun _ => (1 : ℝ)) (u p)*W.weakGrad p i*φ p)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun p => ‖W.weakGrad p i*φ p‖)
    · intro n
      exact ((((hF n).1.continuous_deriv le_rfl).comp hu).aestronglyMeasurable.mul
        (W.weakGrad_component_memLp i).aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable
    · exact hgφ.norm
    · intro n
      exact Eventually.of_forall fun p => by
        rw [mul_assoc, norm_mul]
        exact (mul_le_mul_of_nonneg_right (by
          rw [Real.norm_eq_abs, abs_of_nonneg (hd n (u p)).1]
          exact (hd n (u p)).2) (norm_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun p => ((hdlim (u p)).mul_const (W.weakGrad p i)).mul_const (φ p)
  have heq (n : ℕ) : (∫ p in U, F n (u p)*dφ p) =
      -(∫ p in U, deriv (F n) (u p)*W.weakGrad p i*φ p) := by
    simpa only [comp_apply, dφ] using
      bounded_sobolev_chain_rule_on_symmetric hU W hB hb (hF n).1 i φ hφ hs hsub
  exact tendsto_nhds_unique hleft (by simpa only [heq] using hright.neg)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarFlatteningEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem flattenValues_zero (O : Set ℝ) : flattenValues O 0 = 0 := by
  simp [flattenValues]
 theorem flattenValues_norm_le {O : Set ℝ} (hO : MeasurableSet O) (t : ℝ) :
    ‖flattenValues O t‖ ≤ ‖t‖ := by
  simpa only [flattenValues_zero, dist_zero_right, NNReal.coe_one, one_mul] using
    (flattenValues_lipschitz hO).dist_le_mul t 0
 theorem flattenValues_monotone {O : Set ℝ} (hO : MeasurableSet O) :
    Monotone (flattenValues O) := by
  intro a b hab
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := Oᶜ.indicator (fun _ => (1 : ℝ)))
    hab (fun t => by by_cases ht : t ∈ O <;> simp [ht])
  rw [← flattenValues_sub hO] at h
  linarith
 theorem flattenValues_unit_interval {O : Set ℝ} (hO : MeasurableSet O)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : flattenValues O t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa only [flattenValues_zero] using flattenValues_monotone hO ht.1
  · have h := flattenValues_norm_le hO t
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using h) |>.trans ht.2
 public def flattenedGradient (O : Set ℝ) (u : EuclideanPlane → ℝ)
    (V : EuclideanPlane → EuclideanPlane) : EuclideanPlane → EuclideanPlane :=
  (u ⁻¹' Oᶜ).indicator V
 public def flattenedSobolevWitness
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ∈ U, u p ∈ Icc (-B) B)
    {O : Set ℝ} (hO : IsOpen O) : DeGiorgi.MemW1pWitness 2 (flattenValues O ∘ u) U where
  memLp := W.memLp.norm.mono' ((flattenValues_lipschitz hO.measurableSet).continuous.comp hu).aestronglyMeasurable
    (Eventually.of_forall (fun p => by simpa only [Function.comp_apply, norm_norm] using flattenValues_norm_le hO.measurableSet (u p)))
  weakGrad := flattenedGradient O u W.weakGrad
  weakGrad_component_memLp := by
    intro i
    have he : (fun p => flattenedGradient O u W.weakGrad p i) =
        (u ⁻¹' Oᶜ).indicator (fun p => W.weakGrad p i) := by
      funext p
      by_cases hp : u p ∈ O <;> simp [flattenedGradient, hp]
    rw [he]
    exact (W.weakGrad_component_memLp i).indicator (hu.measurable hO.measurableSet.compl)
  isWeakGrad := by
    intro i
    have he : (fun p => flattenedGradient O u W.weakGrad p i) =
        (fun p => Oᶜ.indicator (fun _ => (1 : ℝ)) (u p)*W.weakGrad p i) := by
      funext p
      by_cases hp : u p ∈ O <;> simp [flattenedGradient, hp]
    rw [he]
    exact flattenValues_weak_partial hU hu W hB hb hO i
 theorem flattenValues_compact_support {u : EuclideanPlane → ℝ}
    (hu : HasCompactSupport u) (O : Set ℝ) : HasCompactSupport (flattenValues O ∘ u) :=
  hu.comp_left (flattenValues_zero O)
 theorem flattenedGradient_energy_error (E : Set EuclideanPlane)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (V : EuclideanPlane → EuclideanPlane)
    {O : Set ℝ} (hO : MeasurableSet O) :
    (∫⁻ p in E, ENNReal.ofReal (‖flattenedGradient O u V p - V p‖^2)) =
      scalarEnergyMeasure E u V O := by
  rw [scalarEnergyMeasure, Measure.map_apply hu.measurable hO,
    withDensity_apply _ (hu.measurable hO)]
  rw [← lintegral_indicator (hu.measurable hO)]
  apply lintegral_congr
  intro p
  by_cases hp : u p ∈ O <;> simp [flattenedGradient, hp]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CountableValueFlattening ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_countable_value_flattening
    (hcoarea : PlanarSobolevCoarea)
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (W : DeGiorgi.MemW1pWitness 2 u U)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p ∈ U, u p ∈ Icc (-B) B)
    {C : Set ℝ} (hC : C.Countable) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ O : Set ℝ, ∃ W' : DeGiorgi.MemW1pWitness 2 (flattenValues O ∘ u) U,
      IsOpen O ∧ C ⊆ O ∧ LipschitzWith 1 (flattenValues O) ∧
      (∀ t, |flattenValues O t-t| < δ) ∧
      (∫⁻ p in U, ENNReal.ofReal (‖W'.weakGrad p-W.weakGrad p‖^2)) < ENNReal.ofReal ε ∧
      (∀ c ∈ C, ∃ V ∈ 𝓝 c, EqOn (flattenValues O) (fun _ => flattenValues O c) V) ∧
      (∀ p, W.weakGrad p = 0 → W'.weakGrad p = 0) := by
  obtain ⟨O, hCO, hO, hvol, henergy⟩ := exists_small_open_local_energy_cover
    hcoarea hU hu W hC (lt_min (ENNReal.ofReal_pos.mpr hδ) (ENNReal.ofReal_pos.mpr hε))
  let W' := flattenedSobolevWitness hU hu W hB hb hO
  have hvolδ := hvol.trans_le (min_le_left _ _)
  have hOfin : volume O ≠ ∞ := (hvolδ.trans_le (le_of_lt ENNReal.ofReal_lt_top)).ne
  refine ⟨O, W', hO, hCO, flattenValues_lipschitz hO.measurableSet, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (flattenValues_close hO.measurableSet hOfin t).trans_lt
      (ENNReal.toReal_lt_of_lt_ofReal hvolδ)
  · change (∫⁻ p in U, ENNReal.ofReal
      (‖flattenedGradient O u W.weakGrad p-W.weakGrad p‖^2)) < ENNReal.ofReal ε
    rw [flattenedGradient_energy_error U hu W.weakGrad hO.measurableSet]
    exact henergy.trans_le (min_le_right _ _)
  · intro c hc
    exact flattenValues_locally_constant hO (hCO hc)
  · intro p hp
    change flattenedGradient O u W.weakGrad p = 0
    by_cases hpu : u p ∈ O <;> simp [flattenedGradient, hpu, hp]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalHeightFlattening ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem ControlledHeight.exists_local_value_flattening
    (hcoarea : PlanarSobolevCoarea) {R d : ℝ} (H : ControlledHeight R d)
    (A : ℝ) {C : Set ℝ} (hC : C.Countable)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let W := heightLimitWitness H.error₀ H.error₁
      (H.height.continuous.comp complexPlaneCoordinates.continuous) H.weak_gradient A
    ∃ O : Set ℝ, ∃ W' : DeGiorgi.MemW1pWitness 2
      (flattenValues O ∘ H.height ∘ complexPlaneCoordinates) (ball 0 A),
      IsOpen O ∧ C ⊆ O ∧ LipschitzWith 1 (flattenValues O) ∧
      (∀ t, |flattenValues O t-t| < δ) ∧
      (∫⁻ p in ball 0 A, ENNReal.ofReal (‖W'.weakGrad p-W.weakGrad p‖^2)) < ENNReal.ofReal ε ∧
      (∀ c ∈ C, ∃ V ∈ 𝓝 c, EqOn (flattenValues O) (fun _ => flattenValues O c) V) ∧
      (∀ p, W.weakGrad p = 0 → W'.weakGrad p = 0) := by
  have hv := H.height.continuous.comp complexPlaneCoordinates.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanPlane) A).bddAbove_image hv.norm.continuousOn
  apply exists_countable_value_flattening hcoarea isOpen_ball hv
    (heightLimitWitness H.error₀ H.error₁ hv H.weak_gradient A)
    (le_max_right B 0) ?_ hC hδ hε
  intro p hp
  apply abs_le.mp
  have hh : ‖H.height (complexPlaneCoordinates p)‖ ≤ B :=
    hB ⟨p, ball_subset_closedBall hp, rfl⟩
  exact (show |H.height (complexPlaneCoordinates p)| ≤ B from hh).trans (le_max_left _ _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FlattenedHeightError ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem norm_add_sq_le_twice {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a+b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
  have h := (sq_le_sq₀ (norm_nonneg (a+b))
    (add_nonneg (norm_nonneg a) (norm_nonneg b))).mpr (norm_add_le a b)
  nlinarith [sq_nonneg (‖a‖-‖b‖)]
 theorem heightLimitGradient_vertical_error (g₀ g₁ : Lp ℝ 2 (volume : Measure EuclideanPlane))
    (x : EuclideanPlane) :
    ‖heightLimitGradient g₀ g₁ x-EuclideanSpace.single (1 : Fin 2) 1‖^2 =
      g₀ x^2+g₁ x^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, heightLimitGradient]
 theorem ControlledHeight.flattened_energy_error {R d : ℝ} (H : ControlledHeight R d)
    (A : ℝ) {v : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 v (ball 0 A)) {ε : ℝ} (hε : 0 < ε)
    (he : (∫⁻ x in ball 0 A,
      ENNReal.ofReal (‖W.weakGrad x-heightLimitGradient H.error₀ H.error₁ x‖^2)) < ENNReal.ofReal ε) :
    (∫ x in ball 0 A, ‖W.weakGrad x-EuclideanSpace.single (1 : Fin 2) 1‖^2) <
      2*ε+4*Real.pi*d := by
  let Y : EuclideanPlane := EuclideanSpace.single (1 : Fin 2) 1
  let V := heightLimitGradient H.error₀ H.error₁
  let W₀ := heightLimitWitness H.error₀ H.error₁
    (H.height.continuous.comp complexPlaneCoordinates.continuous) H.weak_gradient A
  let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) A)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hF := (W.weakGrad_memLp.sub W₀.weakGrad_memLp).norm.integrable_sq
  change Integrable (fun x => ‖W.weakGrad x-V x‖^2) (volume.restrict (ball 0 A)) at hF
  have hB := (W₀.weakGrad_memLp.sub (memLp_const Y)).norm.integrable_sq
  change Integrable (fun x => ‖V x-Y‖^2) (volume.restrict (ball 0 A)) at hB
  have hW := (W.weakGrad_memLp.sub (memLp_const Y)).norm.integrable_sq
  change Integrable (fun x => ‖W.weakGrad x-Y‖^2) (volume.restrict (ball 0 A)) at hW
  have he' : (∫ x in ball 0 A, ‖W.weakGrad x-V x‖^2) < ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall (fun _ => sq_nonneg _))]
    exact he
  have hlim : (∫ x in ball 0 A, ‖V x-Y‖^2) ≤ 2*Real.pi*d := by
    calc
      _ = ∫ x in ball 0 A, H.error₀ x^2+H.error₁ x^2 := by
        apply integral_congr_ae
        exact Eventually.of_forall (heightLimitGradient_vertical_error _ _)
      _ ≤ ∫ x, H.error₀ x^2+H.error₁ x^2 :=
        setIntegral_le_integral ((Lp.memLp H.error₀).integrable_sq.add (Lp.memLp H.error₁).integrable_sq)
          (Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ ≤ _ := H.error_bound
  have hbound : (∫ x in ball 0 A, ‖W.weakGrad x-Y‖^2) ≤
      2*(∫ x in ball 0 A, ‖W.weakGrad x-V x‖^2)+
      2*(∫ x in ball 0 A, ‖V x-Y‖^2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hF.const_mul 2) (hB.const_mul 2)]
    apply integral_mono hW ((hF.const_mul 2).add (hB.const_mul 2))
    intro x
    change ‖W.weakGrad x-Y‖^2 ≤ 2*‖W.weakGrad x-V x‖^2+2*‖V x-Y‖^2
    simpa only [sub_add_sub_cancel] using
      norm_add_sq_le_twice (W.weakGrad x-V x) (V x-Y)
  change (∫ x in ball 0 A, ‖W.weakGrad x-Y‖^2) < _
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CutoffEnergyAlgebra ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem plane_norm_sq (v : EuclideanPlane) : ‖v‖^2 = v 0^2+v 1^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
 theorem cutoff_gradient_square_bound {η u a b c d C₀ C₁ e : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (he : 0 ≤ e)
    (hη : |η| ≤ C₀) (hu : |u| ≤ e) (hc : |c| ≤ C₁) (hd : |d| ≤ C₁) :
    (η*a+c*u)^2+(η*b+d*u)^2 ≤ 2*C₀^2*(a^2+b^2)+4*C₁^2*e^2 := by
  have hηsq : η^2 ≤ C₀^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg η) hC₀).mpr hη
  have ha := mul_le_mul_of_nonneg_right hηsq (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_right hηsq (sq_nonneg b)
  have hcu : |c*u| ≤ C₁*e := by
    rw [abs_mul]
    exact mul_le_mul hc hu (abs_nonneg u) hC₁
  have hdu : |d*u| ≤ C₁*e := by
    rw [abs_mul]
    exact mul_le_mul hd hu (abs_nonneg u) hC₁
  have hcs : (c*u)^2 ≤ (C₁*e)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (c*u)) (mul_nonneg hC₁ he)).mpr hcu
  have hds : (d*u)^2 ≤ (C₁*e)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (d*u)) (mul_nonneg hC₁ he)).mpr hdu
  nlinarith [sq_nonneg (η*a-c*u), sq_nonneg (η*b-d*u)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PlanarPairCalculus ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def planePair (a b : ℝ) : EuclideanPlane :=
  a • EuclideanSpace.single (0 : Fin 2) 1+b • EuclideanSpace.single (1 : Fin 2) 1
 @[simp] theorem planePair_zero (a b : ℝ) : planePair a b 0 = a := by
  simp [planePair]
 @[simp] theorem planePair_one (a b : ℝ) : planePair a b 1 = b := by
  simp [planePair]
 theorem planePair_coordinates (x : EuclideanPlane) : planePair (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp
 theorem planePair_covector (L : EuclideanPlane →L[ℝ] ℝ) (a b : ℝ) :
    L (planePair a b) = a*L (EuclideanSpace.single (0 : Fin 2) 1)+
      b*L (EuclideanSpace.single (1 : Fin 2) 1) := by
  simp only [planePair, map_add, map_smul, smul_eq_mul]
 theorem continuous_planePair {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => planePair (a x) (b x)) :=
  (ha.smul continuous_const).add (hb.smul continuous_const)
 theorem contDiff_planePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {n : WithTop ℕ∞} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun x => planePair (a x) (b x)) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)
 theorem hasFDerivAt_planePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {Da Db : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a Da x) (hb : HasFDerivAt b Db x) :
    HasFDerivAt (fun y => planePair (a y) (b y))
      (Da.smulRight (EuclideanSpace.single (0 : Fin 2) 1)+
       Db.smulRight (EuclideanSpace.single (1 : Fin 2) 1)) x :=
  (ha.smul_const _).add (hb.smul_const _)
 theorem fderiv_planePair_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {Φ : EuclideanPlane → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hΦ : DifferentiableAt ℝ Φ (planePair (a x) (b x))) (v : E) :
    fderiv ℝ (fun y => Φ (planePair (a y) (b y))) x v =
      fderiv ℝ Φ (planePair (a x) (b x)) (EuclideanSpace.single (0 : Fin 2) 1)*fderiv ℝ a x v+
      fderiv ℝ Φ (planePair (a x) (b x)) (EuclideanSpace.single (1 : Fin 2) 1)*fderiv ℝ b x v := by
  have ht := hΦ.hasFDerivAt.comp x (hasFDerivAt_planePair ha.hasFDerivAt hb.hasFDerivAt)
  change fderiv ℝ (Φ ∘ fun y => planePair (a y) (b y)) x v = _
  rw [ht.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteLengthTopology ===
section
open Set Function MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem finite_length_continuum_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [IsFiniteMeasure (μH[1] : Measure X)] : HasFiniteLargeContinuumBound X := by
  apply finite_large_continuum_bound_of_measure (μH[1] : Measure X)
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro C _hC hc hdiam
  apply hdiam.trans
  apply diam_le_of_forall_dist_le (measureReal_nonneg (μ := (μH[1] : Measure X)))
  intro x hx y hy
  have h := dist_le_hausdorffMeasure_one_of_preconnected hc.isPreconnected hy hx
  have hr := ENNReal.toReal_mono (measure_ne_top (μH[1] : Measure X) C) h
  simpa only [ENNReal.toReal_ofReal dist_nonneg, measureReal_def] using hr
 theorem finite_length_subspace_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : (μH[1] : Measure X) K < ∞) :
    HasFiniteLargeContinuumBound K := by
  have he : (μH[1] : Measure K) univ = (μH[1] : Measure X) K := by
    have hi : Isometry (Subtype.val : K → X) := fun _ _ => rfl
    simpa only [image_univ, Subtype.range_val] using
      (hi.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) univ).symm
  let : IsFiniteMeasure (μH[1] : Measure K) := ⟨he ▸ hK⟩
  exact finite_length_continuum_bound
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevLevelOscillation ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem connected_level_oscillation_of_approximation
    {K : Set ℂ} (hKfin : (μH[1] : Measure ℂ) K < ∞)
    (u : ℕ → ℂ → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) {v : ℂ → ℝ}
    (hv : ∀ z ∈ K, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (e : ℕ → ℂ → ℝ≥0∞)
    (hgrad : ∀ n, ∀ᵐ z ∂(μH[1] : Measure ℂ).restrict K,
      ENNReal.ofReal ‖fderiv ℝ (u n) z‖ ≤ g z+e n z)
    (herror : Tendsto (fun n => ∫⁻ z in K, e n z ∂(μH[1] : Measure ℂ)) atTop (𝓝 0))
    {O : Set ℂ} (hO : MeasurableSet O) (hOK : O ⊆ K) (hconn : IsPreconnected O)
    {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) :
    ENNReal.ofReal |v x-v y| ≤ ∫⁻ z in O, g z ∂(μH[1] : Measure ℂ) := by
  have hpay (n : ℕ) : ENNReal.ofReal |u n x-u n y| ≤
      (∫⁻ z in O, g z ∂(μH[1] : Measure ℂ))+
        ∫⁻ z in K, e n z ∂(μH[1] : Measure ℂ) := by
    have hi := dist_le_hausdorffMeasure_one_of_preconnected
      (hconn.image (u n) (hu n).continuous.continuousOn)
      (mem_image_of_mem (u n) hy) (mem_image_of_mem (u n) hx)
    rw [hausdorffMeasure_real, Real.dist_eq] at hi
    calc
      _ ≤ volume (u n '' O) := hi
      _ ≤ ∫⁻ z in O, ENNReal.ofReal ‖fderiv ℝ (u n) z‖ ∂(μH[1] : Measure ℂ) :=
        smooth_curve_image_bound isOpen_univ hO (subset_univ _)
          ((measure_mono hOK).trans_lt hKfin) (hu n).contDiffOn
      _ ≤ ∫⁻ z in O, g z+e n z ∂(μH[1] : Measure ℂ) := by
        apply lintegral_mono_ae
        exact (hgrad n).filter_mono (ae_mono (Measure.restrict_mono hOK le_rfl))
      _ = (∫⁻ z in O, g z ∂(μH[1] : Measure ℂ))+
          ∫⁻ z in O, e n z ∂(μH[1] : Measure ℂ) := lintegral_add_left hg _
      _ ≤ _ := add_le_add le_rfl (lintegral_mono_set (μ := (μH[1] : Measure ℂ)) (f := e n) hOK)
  have hl := ENNReal.tendsto_ofReal (((hv x (hOK hx)).sub (hv y (hOK hy))).abs)
  have hr := (tendsto_const_nhds (x := ∫⁻ z in O, g z ∂(μH[1] : Measure ℂ))).add herror
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hpay)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FiniteLevelNullImage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem finite_level_null_image_of_approximation
    {K F : Set ℂ} (hK : IsCompact K) (hKfin : (μH[1] : Measure ℂ) K < ∞)
    [LocallyConnectedSpace K]
    (u : ℕ → ℂ → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) {v : ℂ → ℝ}
    (hv : ∀ z ∈ K, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hgfin : (∫⁻ z in K, g z ∂(μH[1] : Measure ℂ)) < ∞)
    (hF : MeasurableSet F)
    (hgF : (∫⁻ z in F ∩ K, g z ∂(μH[1] : Measure ℂ)) = 0)
    (e : ℕ → ℂ → ℝ≥0∞)
    (hgrad : ∀ n, ∀ᵐ z ∂(μH[1] : Measure ℂ).restrict K,
      ENNReal.ofReal ‖fderiv ℝ (u n) z‖ ≤ g z+e n z)
    (herror : Tendsto (fun n => ∫⁻ z in K, e n z ∂(μH[1] : Measure ℂ)) atTop (𝓝 0)) :
    volume (v '' (F ∩ K)) = 0 := by
  let μ : Measure ℂ := ((μH[1] : Measure ℂ).restrict K).withDensity g
  let : IsFiniteMeasure μ := ⟨by
    change ((μH[1] : Measure ℂ).restrict K).withDensity g univ < ∞
    simpa only [withDensity_apply g MeasurableSet.univ, Measure.restrict_univ] using hgfin⟩
  have hμ (A : Set ℂ) (hA : MeasurableSet A) (hAK : A ⊆ K) :
      μ A = ∫⁻ z in A, g z ∂(μH[1] : Measure ℂ) := by
    rw [show μ = ((μH[1] : Measure ℂ).restrict K).withDensity g from rfl,
      withDensity_apply g hA, Measure.restrict_restrict hA, inter_eq_left.mpr hAK]
  have hμF : μ (F ∩ K) = 0 := by
    rw [hμ _ (hF.inter hK.isClosed.measurableSet) inter_subset_right, hgF]
  have hemb : MeasurableEmbedding (Subtype.val : K → ℂ) :=
    MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet
  let ν : Measure K := μ.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change μ.comap Subtype.val univ < ∞
    rw [hemb.comap_apply]
    exact measure_lt_top μ _⟩
  have hν (A : Set K) (hA : MeasurableSet A) :
      ν A = ∫⁻ z in Subtype.val '' A, g z ∂(μH[1] : Measure ℂ) := by
    rw [show ν = μ.comap Subtype.val from rfl, hemb.comap_apply]
    exact hμ _ (hemb.measurableSet_image.mpr hA) (by rintro _ ⟨z, _, rfl⟩; exact z.property)
  have hνF : ν (Subtype.val ⁻¹' F) = 0 := by
    change μ.comap Subtype.val (Subtype.val ⁻¹' F) = 0
    rw [hemb.comap_apply, Subtype.image_preimage_coe, inter_comm, hμF]
  have hn := null_image_of_connected_open_oscillation (μ := ν) hνF
    (fun z : K => v z.val) (by norm_num : (0 : ℝ) ≤ 1) (by
      intro A hA hc x hx y hy
      have hAK : Subtype.val '' A ⊆ K := by rintro _ ⟨z, _, rfl⟩; exact z.property
      have hp := connected_level_oscillation_of_approximation hKfin u hu hv g hg e hgrad herror
        (hemb.measurableSet_image.mpr hA.measurableSet) hAK
        (hc.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn)
        (mem_image_of_mem Subtype.val hx.2) (mem_image_of_mem Subtype.val hy.2)
      rw [← hν A hA.measurableSet] at hp
      have hr := ENNReal.toReal_mono (measure_ne_top ν A) hp
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def, one_mul] using hr)
  have himage : (fun z : K => v z.val) '' (Subtype.val ⁻¹' F) = v '' (F ∩ K) := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, ⟨hz, z.property⟩, rfl⟩
    · rintro ⟨z, ⟨hzF, hzK⟩, rfl⟩
      exact ⟨⟨z, hzK⟩, hzF, rfl⟩
  rwa [himage] at hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteLevelComponents ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem finite_level_components_null_image
    {K F : Set ℂ} (hK : IsCompact K) (hKfin : (μH[1] : Measure ℂ) K < ∞)
    (u : ℕ → ℂ → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) {v : ℂ → ℝ}
    (hv : ∀ z ∈ K, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g)
    (hgfin : (∫⁻ z in K, g z ∂(μH[1] : Measure ℂ)) < ∞)
    (hF : MeasurableSet F)
    (hgF : (∫⁻ z in F ∩ K, g z ∂(μH[1] : Measure ℂ)) = 0)
    (e : ℕ → ℂ → ℝ≥0∞)
    (hgrad : ∀ n, ∀ᵐ z ∂(μH[1] : Measure ℂ).restrict K,
      ENNReal.ofReal ‖fderiv ℝ (u n) z‖ ≤ g z+e n z)
    (herror : Tendsto (fun n => ∫⁻ z in K, e n z ∂(μH[1] : Measure ℂ)) atTop (𝓝 0))
    (hcover : ∀ z (_hzF : z ∈ F) (hzK : z ∈ K),
      (connectedComponent (⟨z, hzK⟩ : K)).Nontrivial) :
    volume (v '' (F ∩ K)) = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (Set K) := {C | (∃ x, C = connectedComponent x) ∧ C.Nontrivial}
  have hS : S.Countable := countable_nontrivial_connectedComponents (finite_length_subspace_bound hKfin)
  have hnull (C : Set K) (hC : C ∈ S) : volume (v '' (F ∩ (Subtype.val '' C))) = 0 := by
    obtain ⟨⟨x, rfl⟩, _⟩ := hC
    let D : Set ℂ := Subtype.val '' connectedComponent x
    have hDc : IsCompact D := isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hDconn : IsConnected D := isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hDK : D ⊆ K := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hDfin : (μH[1] : Measure ℂ) D < ∞ := (measure_mono hDK).trans_lt hKfin
    let : CompactSpace D := isCompact_iff_compactSpace.mp hDc
    let : PreconnectedSpace D := Subtype.preconnectedSpace hDconn.isPreconnected
    let : LocallyConnectedSpace D := locallyConnectedSpace_of_finite_large_continuum_bound
      (finite_length_subspace_bound hDfin)
    apply finite_level_null_image_of_approximation hDc hDfin u hu
      (fun z hz => hv z (hDK hz)) g hg
      ((lintegral_mono_set hDK).trans_lt hgfin) hF ?_ e ?_ ?_
    · apply le_antisymm _ bot_le
      exact (lintegral_mono_set (μ := (μH[1] : Measure ℂ)) (f := g)
        (inter_subset_inter_right F hDK)).trans_eq hgF
    · intro n
      exact (hgrad n).filter_mono (ae_mono (Measure.restrict_mono hDK le_rfl))
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herror
        (fun _ => bot_le) (fun n => lintegral_mono_set hDK)
  have himage : v '' (F ∩ K) ⊆ ⋃ C ∈ S, v '' (F ∩ (Subtype.val '' C)) := by
    rintro _ ⟨z, hz, rfl⟩
    let x : K := ⟨z, hz.2⟩
    refine mem_iUnion.mpr ⟨connectedComponent x, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact ⟨⟨x, rfl⟩, hcover z hz.1 hz.2⟩
    · exact ⟨z, ⟨hz.1, x, mem_connectedComponent, rfl⟩, rfl⟩
  exact measure_mono_null himage ((measure_biUnion_null_iff hS).mpr hnull)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LevelComponentNontrivial ===
section
open Set Function Filter MeasureTheory Metric Topology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem nontrivial_component_of_continuum
    {K C : Set ℂ} {x : ℂ} (hx : x ∈ K)
    (hc : IsConnected C) (hnt : C.Nontrivial) (hxC : x ∈ C) (hCK : C ⊆ K) :
    (connectedComponent (⟨x, hx⟩ : K)).Nontrivial := by
  let A : Set K := Subtype.val ⁻¹' C
  have him : Subtype.val '' A = C := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCK]
  have hA : IsPreconnected A := IsInducing.subtypeVal.isPreconnected_image.mp (him ▸ hc.isPreconnected)
  have hsub : A ⊆ connectedComponent (⟨x, hx⟩ : K) := hA.subset_connectedComponent hxC
  apply Set.Nontrivial.mono ?_ hsub
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  exact ⟨⟨a, hCK ha⟩, ha, ⟨b, hCK hb⟩, hb, fun he => hab (congrArg Subtype.val he)⟩
 theorem height_level_component_nontrivial
    (φ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    {Q : Set ℂ} {x : ℂ} (hxQ : x ∈ interior Q) :
    (connectedComponent (⟨x, ⟨interior_subset hxQ, rfl⟩⟩ :
      {z : ℂ // z ∈ Q ∧ v z = v x})).Nontrivial := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hxQ)
  obtain ⟨C, _, hc, hnt, hx, hCb, hlev, _⟩ := height_level_continuum φ hv hlim x hr
  apply nontrivial_component_of_continuum _ hc hnt hx
  intro y hy
  exact ⟨hsub (hCb hy), hlev y hy⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.FullLevelNullImage ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem full_level_null_image_of_approximation
    (φ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (φ n z).im) v atTop)
    {Q F : Set ℂ} (hQ : IsCompact Q) (hF : MeasurableSet F) (hFQ : F ⊆ interior Q)
    (u : ℕ → ℂ → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) {U : ℂ → ℝ}
    (hU : ∀ z ∈ Q, Tendsto (fun n => u n z) atTop (𝓝 (U z)))
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) (e : ℕ → ℂ → ℝ≥0∞)
    (hgrad : ∀ n z, ENNReal.ofReal ‖fderiv ℝ (u n) z‖ ≤ g z+e n z)
    (hfinite : ∀ᵐ t ∂volume, (μH[1] : Measure ℂ) (Q ∩ {z | v z = t}) < ∞)
    (hgfinite : ∀ᵐ t ∂volume,
      (∫⁻ z in Q ∩ {z | v z = t}, g z ∂(μH[1] : Measure ℂ)) < ∞)
    (hgzero : ∀ᵐ t ∂volume,
      (∫⁻ z in F ∩ {z | v z = t}, g z ∂(μH[1] : Measure ℂ)) = 0)
    (herror : ∀ᵐ t ∂volume, Tendsto (fun n =>
      ∫⁻ z in Q ∩ {z | v z = t}, e n z ∂(μH[1] : Measure ℂ)) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume, volume (U '' (F ∩ {z | v z = t})) = 0 := by
  have hFQ' : F ⊆ Q := hFQ.trans interior_subset
  filter_upwards [hfinite, hgfinite, hgzero, herror] with t ht hgt hgzt het
  have heq : F ∩ (Q ∩ {z | v z = t}) = F ∩ {z | v z = t} := by
    rw [← inter_assoc, inter_eq_left.mpr hFQ']
  have hK : IsCompact (Q ∩ {z | v z = t}) := hQ.inter_right (isClosed_eq hv continuous_const)
  have hh := finite_level_components_null_image hK ht u hu
    (fun z hz => hU z hz.1) g hg hgt hF (by rwa [heq]) e
    (fun n => Eventually.of_forall (hgrad n)) het (by
      intro z hzF hzK
      have hzt : v z = t := hzK.2
      subst t
      exact height_level_component_nontrivial φ hv hlim (hFQ hzF))
  rwa [heq] at hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BorelSobolevGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def scalarGradientRepresentative {u : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    Lp ℝ 2 (volume : Measure EuclideanPlane) :=
  (show MemLp (fun p => W.weakGrad p i) 2 volume by
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i).toLp _
 theorem scalarGradientRepresentative_ae {u : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 u univ) (i : Fin 2) :
    scalarGradientRepresentative W i =ᵐ[volume] (fun p => W.weakGrad p i) :=
  MemLp.coeFn_toLp _
 public def borelSobolevWitness {u : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 u univ) : DeGiorgi.MemW1pWitness 2 u univ where
  memLp := W.memLp
  weakGrad := fun p => WithLp.toLp 2 (fun i => scalarGradientRepresentative W i p)
  weakGrad_component_memLp := fun i => (Lp.memLp (scalarGradientRepresentative W i)).restrict univ
  isWeakGrad := by
    intro i
    apply (W.isWeakGrad i).congr_ae (EventuallyEq.rfl)
    simpa only [Measure.restrict_univ] using (scalarGradientRepresentative_ae W i).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaSummableErrors ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem coarea_summable_errors
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    (e : ℕ → EuclideanPlane → ℝ≥0∞) (he : ∀ n, Measurable (e n))
    (hsum : (∑' n, ∫⁻ p in E, e n p * ENNReal.ofReal ‖V p‖) < ∞) :
    ∀ᵐ t ∂volume,
      (∑' n, sobolevLevelIntegral E v (e n) t) < ∞ ∧
      Tendsto (fun n => sobolevLevelIntegral E v (e n) t) atTop (𝓝 0) := by
  have hm (n : ℕ) := (hcoarea v hv V hw hLp E hE hb (e n) (he n)).1
  have hi : (∫⁻ t, ∑' n, sobolevLevelIntegral E v (e n) t) < ∞ := by
    rw [lintegral_tsum hm]
    convert hsum using 1
    congr 1
    funext n
    exact (hcoarea v hv V hw hLp E hE hb (e n) (he n)).2
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hi.ne] with t ht
  exact ⟨ht, ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2WeightedErrorSeries ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem lintegral_norm_mul_le_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫⁻ p, ENNReal.ofReal ‖f p‖*ENNReal.ofReal ‖g p‖ ∂μ) ≤
      ENNReal.ofReal ((eLpNorm f 2 μ).toReal*(eLpNorm g 2 μ).toReal) := by
  simp_rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  have hi := ofReal_integral_eq_lintegral_ofReal (hf.norm.integrable_mul hg.norm)
    (Eventually.of_forall (fun p => mul_nonneg (norm_nonneg (f p)) (norm_nonneg (g p))))
  simp only [Pi.mul_apply] at hi
  rw [← hi]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∫ p, ‖f p‖*‖g p‖ ∂μ) ≤ |∫ p, ‖f p‖*‖g p‖ ∂μ| := le_abs_self _
    _ ≤ _ := by
      simpa only [eLpNorm_norm] using
        abs_integral_mul_le_eLpNorm_two hf.norm hg.norm
 theorem weighted_L2_errors_summable
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) {g : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hs : Summable (fun n => (eLpNorm (f n) 2 μ).toReal)) :
    (∑' n, ∫⁻ p, ENNReal.ofReal ‖f n p‖*ENNReal.ofReal ‖g p‖ ∂μ) < ∞ := by
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => lintegral_norm_mul_le_L2 (hf n) hg))
    (hs.mul_right (eLpNorm g 2 μ).toReal).tsum_ofReal_lt_top
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaL2Errors ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem coarea_L2_errors
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    (f : ℕ → EuclideanPlane → ℝ) (hf : ∀ n, Measurable (f n))
    (hL : ∀ n, MemLp (f n) 2 (volume.restrict E))
    (hs : Summable (fun n => (eLpNorm (f n) 2 (volume.restrict E)).toReal)) :
    ∀ᵐ t ∂volume,
      Tendsto (fun n => sobolevLevelIntegral E v (fun p => ENNReal.ofReal ‖f n p‖) t)
        atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hV : MemLp V 2 (volume.restrict E) :=
    (memLp_piLp_iff.mpr (hLp R)).mono_measure (Measure.restrict_mono hR le_rfl)
  have hsum := weighted_L2_errors_summable f hL hV.norm hs
  have hh := coarea_summable_errors hcoarea hv hw hLp hE hb
    (fun n p => ENNReal.ofReal ‖f n p‖)
    (fun n => ENNReal.measurable_ofReal.comp (hf n).norm) (by simpa only [norm_norm] using hsum)
  exact hh.mono (fun _ h => h.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaL2Weight ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem coarea_L2_weight_finite
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    {q : EuclideanPlane → ℝ} (hq : Measurable q) (hL : MemLp q 2 (volume.restrict E)) :
    ∀ᵐ t ∂volume, sobolevLevelIntegral E v (fun p => ENNReal.ofReal ‖q p‖) t < ∞ := by
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hV : MemLp V 2 (volume.restrict E) :=
    (memLp_piLp_iff.mpr (hLp R)).mono_measure (Measure.restrict_mono hR le_rfl)
  obtain ⟨hm, he⟩ := hcoarea v hv V hw hLp E hE hb
    (fun p => ENNReal.ofReal ‖q p‖) (ENNReal.measurable_ofReal.comp hq.norm)
  have hbound := lintegral_norm_mul_le_L2 hL hV.norm
  simp only [norm_norm] at hbound
  apply ae_lt_top' hm
  rw [he]
  exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ComplexHausdorffTransport ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def complexPlaneIsometry : EuclideanPlane ≃ᵢ ℂ where
  toEquiv := complexPlaneCoordinates.toEquiv
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro p q
    change dist (complexPlaneCoordinates p) (complexPlaneCoordinates q) = dist p q
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, complexPlaneCoordinates_norm]
 theorem complexPlaneCoordinates_hausdorff_preserving :
    MeasurePreserving complexPlaneCoordinates (μH[1] : Measure EuclideanPlane) (μH[1] : Measure ℂ) :=
  complexPlaneIsometry.measurePreserving_hausdorffMeasure 1
 theorem complex_hausdorff_set_integral (E : Set ℂ) (q : ℂ → ℝ≥0∞) :
    (∫⁻ p in complexPlaneCoordinates ⁻¹' E, q (complexPlaneCoordinates p)
      ∂(μH[1] : Measure EuclideanPlane)) = ∫⁻ z in E, q z ∂(μH[1] : Measure ℂ) :=
  complexPlaneCoordinates_hausdorff_preserving.setLIntegral_comp_preimage_emb
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding q E
 theorem complex_sobolev_level_integral (E : Set ℂ) (v : ℂ → ℝ) (q : ℂ → ℝ≥0∞) (t : ℝ) :
    sobolevLevelIntegral (complexPlaneCoordinates ⁻¹' E)
      (v ∘ complexPlaneCoordinates) (q ∘ complexPlaneCoordinates) t =
      ∫⁻ z in E ∩ {z | v z = t}, q z ∂(μH[1] : Measure ℂ) := by
  exact complex_hausdorff_set_integral (E ∩ {z | v z = t}) q
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexCoareaControls ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem physical_complex_level_integral (E : Set ℂ) (v : ℂ → ℝ)
    (q : EuclideanPlane → ℝ≥0∞) (t : ℝ) :
    sobolevLevelIntegral (complexPlaneCoordinates ⁻¹' E) (v ∘ complexPlaneCoordinates) q t =
      ∫⁻ z in E ∩ {z | v z = t}, q (complexPlaneCoordinates.symm z) ∂(μH[1] : Measure ℂ) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    complex_sobolev_level_integral E v (q ∘ complexPlaneCoordinates.symm) t
 theorem complex_coarea_finite_levels (hcoarea : PlanarSobolevCoarea)
    {v : ℂ → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set ℂ} (hE : IsCompact E) :
    ∀ᵐ t ∂volume, (μH[1] : Measure ℂ) (E ∩ {z | v z = t}) < ∞ := by
  have hEc := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hE
  have ht := sobolev_coarea_ae_finite_levels hcoarea
    (hv.comp complexPlaneCoordinates.continuous) hw hLp hEc.measurableSet hEc.isBounded
  filter_upwards [ht] with t ht
  have he := physical_complex_level_integral E v (fun _ => 1) t
  simp only [sobolevLevelIntegral, lintegral_one, Measure.restrict_apply_univ] at he
  rwa [← he]
 theorem complex_coarea_L2_weight_finite (hcoarea : PlanarSobolevCoarea)
    {v : ℂ → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set ℂ} (hE : IsCompact E)
    {q : EuclideanPlane → ℝ} (hq : Measurable q)
    (hL : MemLp q 2 (volume.restrict (complexPlaneCoordinates ⁻¹' E))) :
    ∀ᵐ t ∂volume,
      (∫⁻ z in E ∩ {z | v z = t}, ENNReal.ofReal ‖q (complexPlaneCoordinates.symm z)‖
        ∂(μH[1] : Measure ℂ)) < ∞ := by
  have hEc := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hE
  have ht := coarea_L2_weight_finite hcoarea
    (hv.comp complexPlaneCoordinates.continuous) hw hLp hEc.measurableSet hEc.isBounded hq hL
  change ∀ᵐ t ∂volume, sobolevLevelIntegral (complexPlaneCoordinates ⁻¹' E)
    (v ∘ complexPlaneCoordinates) (fun p => ENNReal.ofReal ‖q p‖) t < ∞ at ht
  simpa only [physical_complex_level_integral] using ht
 theorem complex_coarea_L2_errors (hcoarea : PlanarSobolevCoarea)
    {v : ℂ → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set ℂ} (hE : IsCompact E)
    (f : ℕ → EuclideanPlane → ℝ) (hf : ∀ n, Measurable (f n))
    (hL : ∀ n, MemLp (f n) 2 (volume.restrict (complexPlaneCoordinates ⁻¹' E)))
    (hs : Summable (fun n => (eLpNorm (f n) 2
      (volume.restrict (complexPlaneCoordinates ⁻¹' E))).toReal)) :
    ∀ᵐ t ∂volume, Tendsto (fun n =>
      ∫⁻ z in E ∩ {z | v z = t}, ENNReal.ofReal ‖f n (complexPlaneCoordinates.symm z)‖
        ∂(μH[1] : Measure ℂ)) atTop (𝓝 0) := by
  have hEc := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hE
  have ht := coarea_L2_errors hcoarea
    (hv.comp complexPlaneCoordinates.continuous) hw hLp hEc.measurableSet hEc.isBounded f hf hL hs
  change ∀ᵐ t ∂volume, Tendsto (fun n => sobolevLevelIntegral (complexPlaneCoordinates ⁻¹' E)
    (v ∘ complexPlaneCoordinates) (fun p => ENNReal.ofReal ‖f n p‖) t) atTop (𝓝 0) at ht
  simpa only [physical_complex_level_integral] using ht
 theorem complex_coarea_zero_weight (hcoarea : PlanarSobolevCoarea)
    {v : ℂ → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {F : Set ℂ} (hF : IsCompact F)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), V p = 0)
    {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q) :
    ∀ᵐ t ∂volume,
      (∫⁻ z in F ∩ {z | v z = t}, q (complexPlaneCoordinates.symm z) ∂(μH[1] : Measure ℂ)) = 0 := by
  have hFc := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hF
  have ht := sobolev_level_integral_zero_of_gradient_zero hcoarea
    (hv.comp complexPlaneCoordinates.continuous) hw hLp hFc.measurableSet hFc.isBounded hz hq
  change ∀ᵐ t ∂volume, sobolevLevelIntegral (complexPlaneCoordinates ⁻¹' F)
    (v ∘ complexPlaneCoordinates) q t = 0 at ht
  simpa only [physical_complex_level_integral] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CoareaZeroProduct ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem sobolev_level_integral_zero_of_product_zero
    (hcoarea : PlanarSobolevCoarea)
    {v : EuclideanPlane → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane} (hw : DeGiorgi.HasWeakGrad V v univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {E : Set EuclideanPlane} (hE : MeasurableSet E) (hb : IsBounded E)
    {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q)
    (hz : ∀ᵐ p ∂volume.restrict E, q p*ENNReal.ofReal ‖V p‖ = 0) :
    ∀ᵐ t ∂volume, sobolevLevelIntegral E v q t = 0 := by
  obtain ⟨hm, he⟩ := hcoarea v hv V hw hLp E hE hb q hq
  have hzero : (∫⁻ p in E, q p*ENNReal.ofReal ‖V p‖) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hz
  rw [hzero] at he
  exact (lintegral_eq_zero_iff' hm).mp he
 theorem complex_coarea_zero_product (hcoarea : PlanarSobolevCoarea)
    {v : ℂ → ℝ} (hv : Continuous v)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {F : Set ℂ} (hF : IsCompact F)
    {q : EuclideanPlane → ℝ≥0∞} (hq : Measurable q)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F),
      q p*ENNReal.ofReal ‖V p‖ = 0) :
    ∀ᵐ t ∂volume,
      (∫⁻ z in F ∩ {z | v z = t}, q (complexPlaneCoordinates.symm z) ∂(μH[1] : Measure ℂ)) = 0 := by
  have hFc : IsCompact (complexPlaneCoordinates ⁻¹' F) :=
    complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hF
  have ht := sobolev_level_integral_zero_of_product_zero hcoarea
    (hv.comp complexPlaneCoordinates.continuous) hw hLp hFc.measurableSet hFc.isBounded hq hz
  simpa only [physical_complex_level_integral] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexGradientError ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem complexCovector_norm_le_abs (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ≤ |L 1|+|L Complex.I| := by
  have h := complexCovector_norm_sq L
  nlinarith [norm_nonneg L, abs_nonneg (L 1), abs_nonneg (L Complex.I),
    sq_abs (L 1), sq_abs (L Complex.I), mul_nonneg (abs_nonneg (L 1)) (abs_nonneg (L Complex.I))]
 theorem complex_scalar_gradient_error {u : EuclideanPlane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (p : EuclideanPlane) (a b : ℝ) :
    ‖fderiv ℝ (u ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates p)‖ ≤
      |a|+|b| + (|fderiv ℝ u p (EuclideanSpace.single 0 1)-a|+
        |fderiv ℝ u p (EuclideanSpace.single 1 1)-b|) := by
  have h := complexCovector_norm_le_abs
    (fderiv ℝ (u ∘ complexPlaneCoordinates.symm) (complexPlaneCoordinates p))
  dsimp only [Function.comp_def] at h
  rw [← complexPlaneCoordinates_zero, physical_complex_partial hu,
    ← complexPlaneCoordinates_one, physical_complex_partial hu] at h
  have h0 : |fderiv ℝ u p (EuclideanSpace.single 0 1)| ≤
      |a|+|fderiv ℝ u p (EuclideanSpace.single 0 1)-a| := by
    calc
      _ = |a+(fderiv ℝ u p (EuclideanSpace.single 0 1)-a)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have h1 : |fderiv ℝ u p (EuclideanSpace.single 1 1)| ≤
      |b|+|fderiv ℝ u p (EuclideanSpace.single 1 1)-b| := by
    calc
      _ = |b+(fderiv ℝ u p (EuclideanSpace.single 1 1)-b)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  dsimp only [Function.comp_def]
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SummableErrorExtraction ===
section
open Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_summable_error_extraction {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (ht : Tendsto b atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Summable (fun n => b (s n)) := by
  have hex (j : ℕ) : ∃ n, j ≤ n ∧ b n ≤ (1/2 : ℝ)^j := by
    have hs := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1/2 : ℝ)^j))
    obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop j).and hs).exists
    exact ⟨n, hn, hn'.le⟩
  choose s hs he using hex
  refine ⟨s, tendsto_atTop_mono hs tendsto_id, ?_⟩
  exact Summable.of_nonneg_of_le (fun n => hb (s n)) he
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.UniformSobolevApproximation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_uniform_sobolev_approximation
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hc : Continuous u) :
    ∃ φ : ℕ → EuclideanPlane → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      TendstoUniformlyOn φ u atTop K ∧
      (∀ i : Fin 2, Tendsto (fun n => eLpNorm (fun p =>
        fderiv ℝ (φ n) p (EuclideanSpace.single i 1)-hu.weakGrad p i)
        2 (volume.restrict K)) atTop (𝓝 0)) := by
  obtain ⟨η, V, hη, hsη, _, hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro p hp
    apply hsub
    apply subset_tsupport η
    change η p ≠ 0
    rw [hone p hp]
    exact one_ne_zero
  let w : EuclideanPlane → ℝ := fun p => η p*u p
  obtain ⟨hw⟩ := exists_global_compact_cutoff_witness hΩ hu.memW1p hη hsη hsub
  have hwL : MemLp w 2 volume := by simpa only [Measure.restrict_univ] using hw.memLp
  have heq : EqOn w u V := fun p hp => by dsimp only [w]; rw [hone p hp, one_mul]
  refine ⟨planarMollification w, fun n =>
    ⟨planarMollification_smooth (hwL.locallyIntegrable (by norm_num)) n,
      planarMollification_hasCompactSupport hsη.mul_right n⟩, ?_, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := planarMollification_uniform_on_compact hwL.aestronglyMeasurable hK
      hV hKV (hη.continuous.mul hc).continuousOn hε
    filter_upwards [ht] with n hn p hp
    rw [Real.dist_eq, abs_sub_comm, ← heq (hKV hp)]
    exact hn p hp
  · intro i
    have hg := weakGrad_eq_on_cutoff_plateau hV hVΩ hu hw hone i
    have hl := tendsto_eLpNorm_restrict_zero (V := K)
      (planarMollification_tendsto_gradient_L2 hw i)
    convert hl using 1
    funext n
    apply eLpNorm_congr_ae
    have hgK := hg.filter_mono
      (ae_mono (Measure.restrict_mono hKV le_rfl))
    filter_upwards [hgK] with p hp
    rw [hp]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SummableSobolevApproximation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_summable_sobolev_approximation
    {Ω K : Set EuclideanPlane} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hc : Continuous u) :
    ∃ φ : ℕ → EuclideanPlane → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      TendstoUniformlyOn φ u atTop K ∧
      (∀ i : Fin 2, Summable (fun n => (eLpNorm (fun p =>
        fderiv ℝ (φ n) p (EuclideanSpace.single i 1)-hu.weakGrad p i)
        2 (volume.restrict K)).toReal)) := by
  obtain ⟨φ, hφ, hU, hG⟩ := exists_uniform_sobolev_approximation hΩ hK hKΩ hu hc
  let a (i : Fin 2) (n : ℕ) := (eLpNorm (fun p =>
    fderiv ℝ (φ n) p (EuclideanSpace.single i 1)-hu.weakGrad p i)
    2 (volume.restrict K)).toReal
  have ht (i : Fin 2) : Tendsto (a i) atTop (𝓝 0) := by
    simpa only [a, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp)).comp (hG i)
  obtain ⟨s, hs, hsum⟩ := exists_summable_error_extraction
    (b := fun n => a 0 n+a 1 n) (fun n => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (by simpa using (ht 0).add (ht 1))
  refine ⟨φ ∘ s, fun n => hφ (s n), ?_, ?_⟩
  · intro U hU'
    exact hs.eventually (hU U hU')
  · intro i
    change Summable (fun n => a i (s n))
    apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _ hsum
    intro n
    fin_cases i
    · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevHeightLevelNull ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem sobolev_coordinate_level_null_image
    (hcoarea : PlanarSobolevCoarea)
    (ψ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (ψ n z).im) v atTop)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {F Q : Set ℂ} (hF : IsCompact F) (hQ : IsCompact Q) (hFQ : F ⊆ interior Q)
    {U : EuclideanPlane → ℝ} (hU : Continuous U)
    (W : DeGiorgi.MemW1pWitness 2 U univ)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), V p = 0 ∨ W.weakGrad p = 0) :
    ∀ᵐ t ∂volume, volume ((U ∘ complexPlaneCoordinates.symm) '' (F ∩ {z | v z = t})) = 0 := by
  let K := complexPlaneCoordinates ⁻¹' Q
  have hK : IsCompact K := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hQ
  let B := borelSobolevWitness W
  let G : Fin 2 → Lp ℝ 2 (volume : Measure EuclideanPlane) := scalarGradientRepresentative W
  obtain ⟨φ, hφ, hφU, hφG⟩ := exists_summable_sobolev_approximation isOpen_univ hK
    (subset_univ _) B hU
  let f : Fin 2 → ℕ → EuclideanPlane → ℝ := fun i n p =>
    fderiv ℝ (φ n) p (EuclideanSpace.single i 1)-G i p
  have hf (i : Fin 2) (n : ℕ) : Measurable (f i n) :=
    (((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.sub
      (Lp.stronglyMeasurable (G i)).measurable
  have hfL (i : Fin 2) (n : ℕ) : MemLp (f i n) 2 (volume.restrict K) := by
    have hD : MemLp (fun p => fderiv ℝ (φ n) p (EuclideanSpace.single i 1)) 2 volume := (((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφ n).2.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
    exact (hD.restrict K).sub ((Lp.memLp (G i)).restrict K)
  have hfs (i : Fin 2) : Summable (fun n => (eLpNorm (f i n) 2 (volume.restrict K)).toReal) :=
    hφG i
  let q : EuclideanPlane → ℝ := fun p => |G 0 p|+|G 1 p|
  have hq : Measurable q := (Lp.stronglyMeasurable (G 0)).measurable.abs.add
    (Lp.stronglyMeasurable (G 1)).measurable.abs
  have hq0 (p : EuclideanPlane) : 0 ≤ q p := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hqL : MemLp q 2 (volume.restrict K) :=
    (((Lp.memLp (G 0)).norm.add (Lp.memLp (G 1)).norm).restrict K)
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (q (complexPlaneCoordinates.symm z))
  let e : ℕ → ℂ → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal ‖f 0 n (complexPlaneCoordinates.symm z)‖+
      ENNReal.ofReal ‖f 1 n (complexPlaneCoordinates.symm z)‖
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (hq.comp complexPlaneCoordinates.symm.continuous.measurable)
  have hgf : ∀ᵐ t ∂volume,
      (∫⁻ z in Q ∩ {z | v z = t}, g z ∂(μH[1] : Measure ℂ)) < ∞ := by
    have ht := complex_coarea_L2_weight_finite hcoarea hv hw hLp hQ hq hqL
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hq0 _)] using ht
  have hgz : ∀ᵐ t ∂volume,
      (∫⁻ z in F ∩ {z | v z = t}, g z ∂(μH[1] : Measure ℂ)) = 0 :=
    complex_coarea_zero_product hcoarea hv hw hLp hF (ENNReal.measurable_ofReal.comp hq) (by
      have h0 := (scalarGradientRepresentative_ae W 0).filter_mono
        (ae_mono (Measure.restrict_le_self (s := complexPlaneCoordinates ⁻¹' F)))
      have h1 := (scalarGradientRepresentative_ae W 1).filter_mono
        (ae_mono (Measure.restrict_le_self (s := complexPlaneCoordinates ⁻¹' F)))
      filter_upwards [hz, h0, h1] with p hp hp0 hp1
      rcases hp with hp | hp
      · simp only [hp, norm_zero, ENNReal.ofReal_zero, mul_zero]
      · have hG0 : G 0 p = 0 := by simpa only [hp, PiLp.zero_apply] using hp0
        have hG1 : G 1 p = 0 := by simpa only [hp, PiLp.zero_apply] using hp1
        simp [q, hG0, hG1])
  have he (i : Fin 2) := complex_coarea_L2_errors hcoarea hv hw hLp hQ
    (f i) (hf i) (hfL i) (hfs i)
  have he0 : ∀ᵐ t ∂volume, Tendsto (fun n =>
      ∫⁻ z in Q ∩ {z | v z = t}, e n z ∂(μH[1] : Measure ℂ)) atTop (𝓝 0) := by
    filter_upwards [he 0, he 1] with t ht0 ht1
    have ht := ht0.add ht1
    simp only [add_zero] at ht
    convert ht using 1
    funext n
    exact lintegral_add_left
      (ENNReal.measurable_ofReal.comp ((hf 0 n).norm.comp
        complexPlaneCoordinates.symm.continuous.measurable)) _
  apply full_level_null_image_of_approximation ψ hv hlim hQ hF.measurableSet hFQ
    (fun n => φ n ∘ complexPlaneCoordinates.symm)
    (fun n => ((hφ n).1.comp complexPlaneCoordinates.symm.contDiff).of_le (by simp))
    (fun z hzQ => hφU.tendsto_at hzQ) g hg e ?_
    (complex_coarea_finite_levels hcoarea hv hw hLp hQ) hgf hgz he0
  intro n z
  have hp := complex_scalar_gradient_error (hφ n).1 (complexPlaneCoordinates.symm z)
    (G 0 (complexPlaneCoordinates.symm z)) (G 1 (complexPlaneCoordinates.symm z))
  rw [complexPlaneCoordinates.apply_symm_apply] at hp
  have hh := ENNReal.ofReal_le_ofReal hp
  change ENNReal.ofReal ‖fderiv ℝ (φ n ∘ complexPlaneCoordinates.symm) z‖ ≤
    ENNReal.ofReal (q (complexPlaneCoordinates.symm z) +
      (|f 0 n (complexPlaneCoordinates.symm z)|+|f 1 n (complexPlaneCoordinates.symm z)|)) at hh
  have hsplit : ENNReal.ofReal (q (complexPlaneCoordinates.symm z) +
      (|f 0 n (complexPlaneCoordinates.symm z)|+|f 1 n (complexPlaneCoordinates.symm z)|)) =
      g z+e n z := by
    calc
      _ = ENNReal.ofReal (q (complexPlaneCoordinates.symm z)) +
          ENNReal.ofReal (|f 0 n (complexPlaneCoordinates.symm z)|+|f 1 n (complexPlaneCoordinates.symm z)|) :=
        ENNReal.ofReal_add (hq0 _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by
        dsimp only [g, e]
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        congr 1
        exact ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
  exact hh.trans_eq hsplit
 theorem sobolev_height_level_null_image
    (hcoarea : PlanarSobolevCoarea)
    (ψ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (ψ n z).im) v atTop)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (ball 0 R)))
    {F Q : Set ℂ} (hF : IsCompact F) (hQ : IsCompact Q) (hFQ : F ⊆ interior Q)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), V p = 0)
    {U : EuclideanPlane → ℝ} (hU : Continuous U)
    (W : DeGiorgi.MemW1pWitness 2 U univ) :
    ∀ᵐ t ∂volume, volume ((U ∘ complexPlaneCoordinates.symm) '' (F ∩ {z | v z = t})) = 0 :=
  sobolev_coordinate_level_null_image hcoarea ψ hv hlim hw hLp hF hQ hFQ hU W
    (hz.mono (fun _ hp => Or.inl hp))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.NullPairFromLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem null_pair_image_of_null_level_images
    {F : Set ℂ} (hF : IsCompact F) {u v : ℂ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hlevel : ∀ᵐ t ∂volume, volume (u '' (F ∩ {z | v z = t})) = 0) :
    volume ((fun z => (u z, v z)) '' F) = 0 := by
  have hcompact : IsCompact ((fun z => (u z, v z)) '' F) := hF.image (hu.prodMk hv)
  change (volume.prod volume) ((fun z => (u z, v z)) '' F) = 0
  rw [Measure.prod_apply_symm hcompact.measurableSet]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hlevel] with t ht
  have he : (fun x : ℝ => (x, t)) ⁻¹' ((fun z => (u z, v z)) '' F) =
      u '' (F ∩ {z | v z = t}) := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z, ⟨hz, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
    · rintro ⟨z, ⟨hz, hvz⟩, huz⟩
      exact ⟨z, hz, Prod.ext huz hvz⟩
  change volume ((fun x : ℝ => (x, t)) ⁻¹' ((fun z => (u z, v z)) '' F)) = 0
  rwa [he]
 theorem sobolev_height_pair_null_image
    (hcoarea : PlanarSobolevCoarea)
    (ψ : ℕ → ℂ ≃ₜ ℂ) {v : ℂ → ℝ} (hv : Continuous v)
    (hlim : TendstoLocallyUniformly (fun n z => (ψ n z).im) v atTop)
    {V : EuclideanPlane → EuclideanPlane}
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    {F Q : Set ℂ} (hF : IsCompact F) (hQ : IsCompact Q) (hFQ : F ⊆ interior Q)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), V p = 0)
    {U : EuclideanPlane → ℝ} (hU : Continuous U)
    (W : DeGiorgi.MemW1pWitness 2 U univ) :
    volume ((fun z => (U (complexPlaneCoordinates.symm z), v z)) '' F) = 0 := by
  apply null_pair_image_of_null_level_images hF (hU.comp complexPlaneCoordinates.symm.continuous) hv
  exact sobolev_height_level_null_image hcoarea ψ hv hlim hw hLp hF hQ hFQ hz hU W
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.HorizontalNullPair ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def horizontalLinear : EuclideanPlane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp euclideanPlaneCoordinates.toContinuousLinearMap
 @[simp] theorem horizontalLinear_apply (p : EuclideanPlane) : horizontalLinear p = p 0 := rfl
 public def horizontalGradient (_ : EuclideanPlane) : EuclideanPlane :=
  WithLp.toLp 2 (fun i => if i = 0 then 1 else 0)
 theorem horizontal_weak_gradient :
    DeGiorgi.HasWeakGrad horizontalGradient (Complex.re ∘ complexPlaneCoordinates) univ := by
  intro i
  have h := weakPartial_of_smooth_on isOpen_univ horizontalLinear.contDiff.contDiffOn i
  convert h using 1
  · funext p
    fin_cases i <;> simp [horizontalGradient, ContinuousLinearMap.fderiv, horizontalLinear_apply]
  · rfl
 theorem horizontal_gradient_memLp (R : ℝ) (i : Fin 2) :
    MemLp (fun p => horizontalGradient p i) 2 (volume.restrict (ball 0 R)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  fin_cases i
  · exact memLp_const 1
  · exact memLp_const 0
 theorem horizontal_as_height :
    TendstoLocallyUniformly
      (fun (_ : ℕ) z => (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero z).im) Complex.re atTop := by
  have h : TendstoLocallyUniformly (fun (_ : ℕ) z => z.re) Complex.re atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_const_nhds (x := (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ))))
  change TendstoLocallyUniformly (fun (_ : ℕ) z => (Complex.I*z).im) Complex.re atTop
  simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] using h
 theorem sobolev_horizontal_pair_null_image
    (hcoarea : PlanarSobolevCoarea)
    {F Q : Set ℂ} (hF : IsCompact F) (hQ : IsCompact Q) (hFQ : F ⊆ interior Q)
    {U : EuclideanPlane → ℝ} (hU : Continuous U)
    (W : DeGiorgi.MemW1pWitness 2 U univ)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), W.weakGrad p = 0) :
    volume ((fun z => (U (complexPlaneCoordinates.symm z), z.re)) '' F) = 0 := by
  apply null_pair_image_of_null_level_images hF
    (hU.comp complexPlaneCoordinates.symm.continuous) Complex.continuous_re
  exact sobolev_coordinate_level_null_image hcoarea
    (fun _ => Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) Complex.continuous_re
    horizontal_as_height horizontal_weak_gradient horizontal_gradient_memLp hF hQ hFQ hU W
    (hz.mono (fun _ hp => Or.inr hp))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.LocalHorizontalNullPair ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_sobolev_horizontal_pair_null_image
    (hcoarea : PlanarSobolevCoarea)
    {F Q : Set ℂ} (hF : IsCompact F) (hQ : IsCompact Q) (hFQ : F ⊆ interior Q)
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    (hKΩ : complexPlaneCoordinates ⁻¹' F ⊆ Ω)
    {U : EuclideanPlane → ℝ} (hU : Continuous U)
    (W : DeGiorgi.MemW1pWitness 2 U Ω)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F), W.weakGrad p = 0) :
    volume ((fun z => (U (complexPlaneCoordinates.symm z), z.re)) '' F) = 0 := by
  let K := complexPlaneCoordinates ⁻¹' F
  have hK : IsCompact K := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hF
  obtain ⟨η, V, hη, hsη, _, hsub, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hΩ hKΩ
  have hVΩ : V ⊆ Ω := by
    intro p hp
    apply hsub
    apply subset_tsupport η
    change η p ≠ 0
    rw [hone p hp]
    exact one_ne_zero
  obtain ⟨Ww⟩ := exists_global_compact_cutoff_witness hΩ W.memW1p hη hsη hsub
  have hg (i : Fin 2) := ae_restrict_of_ae_restrict_of_subset hKV
    (weakGrad_eq_on_cutoff_plateau hV hVΩ W Ww hone i)
  have hzero : ∀ᵐ p ∂volume.restrict K, Ww.weakGrad p = 0 := by
    filter_upwards [hz, hg 0, hg 1] with p hp hp0 hp1
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    fin_cases i <;> simp_all
  have hh := sobolev_horizontal_pair_null_image hcoarea hF hQ hFQ
    (hη.continuous.mul hU) Ww hzero
  apply measure_mono_null (t := (fun z =>
    (η (complexPlaneCoordinates.symm z)*U (complexPlaneCoordinates.symm z), z.re)) '' F) ?_ hh
  rintro _ ⟨z, hzF, rfl⟩
  refine ⟨z, hzF, ?_⟩
  have hzK : complexPlaneCoordinates.symm z ∈ K := by
    change complexPlaneCoordinates (complexPlaneCoordinates.symm z) ∈ F
    rwa [complexPlaneCoordinates.apply_symm_apply]
  simp only [hone _ (hKV hzK), one_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.HeightHorizontalNullPair ===
section
open Set Function MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem ControlledHeight.horizontal_pair_null
    (hcoarea : PlanarSobolevCoarea) {R d : ℝ} (H : ControlledHeight R d)
    {F : Set ℂ} (hF : IsCompact F)
    (hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F),
      heightLimitGradient H.error₀ H.error₁ p = 0) :
    volume ((fun z => (H.height z, z.re)) '' F) = 0 := by
  obtain ⟨S, hS⟩ := hF.isBounded.subset_ball 0
  let T := max S 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFT : F ⊆ interior (closedBall (0 : ℂ) T) := by
    rw [interior_closedBall _ hT.ne']
    exact hS.trans (ball_subset_ball (le_max_left _ _))
  let K := complexPlaneCoordinates ⁻¹' F
  have hK : IsCompact K := complexPlaneCoordinates.toHomeomorph.isCompact_preimage.mpr hF
  obtain ⟨A, hA⟩ := hK.isBounded.subset_ball 0
  have hh := local_sobolev_horizontal_pair_null_image hcoarea hF
    (isCompact_closedBall 0 T) hFT isOpen_ball hA
    (H.height.continuous.comp complexPlaneCoordinates.continuous)
    (heightLimitWitness H.error₀ H.error₁
      (H.height.continuous.comp complexPlaneCoordinates.continuous) H.weak_gradient A) hz
  simpa only [Function.comp_apply, complexPlaneCoordinates.apply_symm_apply] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ModelHeightTracePairs ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem height_trace_pairs (M : CompactScalarModel G u)
    (hcoarea : PlanarSobolevCoarea) (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0) (i : Fin m) :
    let F := complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ
    let U := fun z : ℂ => sphereFromPlaneFunction (u i)
      (M.projection (planeSphere (complexPlaneCoordinates.symm z)))
    volume ((fun z => (U z, H.height z)) '' F) = 0 ∧
      volume ((fun z => (U z, z.re)) '' F) = 0 := by
  let F₀ := (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ
  let F := complexPlaneCoordinates '' F₀
  let U := fun p => sphereFromPlaneFunction (u i) (M.projection (planeSphere p))
  have hF₀ : IsCompact F₀ := M.complement_compact hinf
  have hF : IsCompact F := hF₀.image complexPlaneCoordinates.continuous
  have hpre : complexPlaneCoordinates ⁻¹' F = F₀ :=
    Set.preimage_image_eq F₀ complexPlaneCoordinates.injective
  obtain ⟨S, hS⟩ := hF.isBounded.subset_ball 0
  let T := max S 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFQ : F ⊆ interior (closedBall (0 : ℂ) T) := by
    rw [interior_closedBall _ hT.ne']
    exact hS.trans (ball_subset_ball (le_max_left _ _))
  have hUc : Continuous U := M.scalar_continuous hu hs i
  have hWz (j : Fin 2) : ∀ᵐ p ∂volume.restrict F₀, (M.witness i).weakGrad p j = 0 := by
    apply (ae_restrict_iff' hF₀.measurableSet).mpr
    exact M.gradient_zero i j
  have hWzero : ∀ᵐ p ∂volume.restrict F₀, (M.witness i).weakGrad p = 0 := by
    filter_upwards [hWz 0, hWz 1] with p hp0 hp1
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext j
    fin_cases j <;> assumption
  constructor
  · apply sobolev_height_pair_null_image hcoarea H.approximants H.height.continuous H.height_limit
      H.weak_gradient (fun r j => (heightLimitWitness H.error₀ H.error₁
        (H.height.continuous.comp complexPlaneCoordinates.continuous) H.weak_gradient r).weakGrad_component_memLp j)
      hF (isCompact_closedBall 0 T) hFQ _ hUc (M.witness i)
    simpa only [hpre] using hHz
  · apply sobolev_horizontal_pair_null_image hcoarea hF (isCompact_closedBall 0 T) hFQ hUc (M.witness i)
    simpa only [hpre] using hWzero
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorityInterpolation ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 public def priorityBlend : List ((E → ℝ) × ℝ) → (E → ℝ) → E → ℝ
  | [], X => X
  | e :: L, X => fun p => e.1 p*e.2+(1-e.1 p)*priorityBlend L X p
 public def priorityResidual : List ((E → ℝ) × ℝ) → E → ℝ
  | [] => fun _ => 1
  | e :: L => fun p => (1-e.1 p)*priorityResidual L p
 omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
 theorem priorityBlend_norm_le {L : List ((E → ℝ) × ℝ)} {X : E → ℝ} {p : E} {B : ℝ}
    (hX : ‖X p‖ ≤ B) (hL : ∀ e ∈ L, e.1 p ∈ Icc (0 : ℝ) 1 ∧ ‖e.2‖ ≤ B) :
    ‖priorityBlend L X p‖ ≤ B := by
  induction L with
  | nil => exact hX
  | cons e L ih =>
    have he := hL e (by simp)
    have ht := ih (fun a ha => hL a (by simp [ha]))
    have h0 : 0 ≤ 1-e.1 p := by linarith [he.1.2]
    calc
      ‖priorityBlend (e::L) X p‖ ≤ ‖e.1 p*e.2‖+‖(1-e.1 p)*priorityBlend L X p‖ := norm_add_le _ _
      _ = e.1 p*‖e.2‖+(1-e.1 p)*‖priorityBlend L X p‖ := by
        simp only [norm_mul, Real.norm_eq_abs (e.1 p), abs_of_nonneg he.1.1,
          Real.norm_eq_abs (1-e.1 p), abs_of_nonneg h0]
      _ ≤ e.1 p*B+(1-e.1 p)*B := add_le_add
        (mul_le_mul_of_nonneg_left he.2 he.1.1) (mul_le_mul_of_nonneg_left ht h0)
      _ = B := by ring
 omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
 theorem priorityResidual_unit {L : List ((E → ℝ) × ℝ)} {p : E}
    (hL : ∀ e ∈ L, e.1 p ∈ Icc (0 : ℝ) 1) : priorityResidual L p ∈ Icc (0 : ℝ) 1 := by
  induction L with
  | nil => simp [priorityResidual]
  | cons e L ih =>
    have he := hL e (by simp)
    have ht := ih (fun a ha => hL a (by simp [ha]))
    have hnonneg : 0 ≤ 1-e.1 p := by linarith [he.2]
    exact ⟨mul_nonneg hnonneg ht.1,
      (mul_le_mul (by linarith [he.1] : 1-e.1 p ≤ 1) ht.2 ht.1 zero_le_one).trans_eq (one_mul 1)⟩
 theorem priorityBlend_differentiableAt {L : List ((E → ℝ) × ℝ)} {X : E → ℝ} {p : E}
    (hX : DifferentiableAt ℝ X p) (hL : ∀ e ∈ L, DifferentiableAt ℝ e.1 p) :
    DifferentiableAt ℝ (priorityBlend L X) p := by
  induction L with
  | nil => exact hX
  | cons e L ih =>
    have he := hL e (by simp)
    exact (he.mul_const e.2).add ((differentiableAt_const 1).sub he |>.mul
      (ih (fun a ha => hL a (by simp [ha]))))
 theorem priorityBlend_derivative_bound {L : List ((E → ℝ) × ℝ)} {X : E → ℝ} {p : E} {B : ℝ}
    (hX : DifferentiableAt ℝ X p) (hXbound : ‖X p‖ ≤ B)
    (hL : ∀ e ∈ L, DifferentiableAt ℝ e.1 p ∧ e.1 p ∈ Icc (0 : ℝ) 1 ∧ ‖e.2‖ ≤ B) :
    ‖fderiv ℝ (priorityBlend L X) p-priorityResidual L p • fderiv ℝ X p‖ ≤
      2*B*(L.map (fun e => ‖fderiv ℝ e.1 p‖)).sum := by
  induction L with
  | nil => simp [priorityBlend, priorityResidual]
  | cons e L ih =>
    have he := hL e (by simp)
    have ht (a) (ha : a ∈ L) := hL a (by simp [ha])
    have htd := priorityBlend_differentiableAt hX (fun a ha => (ht a ha).1)
    have htb := priorityBlend_norm_le hXbound (fun a ha => (ht a ha).2)
    have hdiff := (he.1.hasFDerivAt.mul_const e.2).add
      (((hasFDerivAt_const (1 : ℝ) p).sub he.1.hasFDerivAt).mul htd.hasFDerivAt)
    have hform : fderiv ℝ (priorityBlend (e::L) X) p =
        (e.2-priorityBlend L X p) • fderiv ℝ e.1 p +
          (1-e.1 p) • fderiv ℝ (priorityBlend L X) p := by
      have hdEq := hdiff.fderiv
      change fderiv ℝ (priorityBlend (e::L) X) p = _ at hdEq
      simp only [Pi.sub_apply, zero_sub] at hdEq
      rw [hdEq]; module
    have herror : fderiv ℝ (priorityBlend (e::L) X) p -
        priorityResidual (e::L) p • fderiv ℝ X p =
        (e.2-priorityBlend L X p) • fderiv ℝ e.1 p + (1-e.1 p) •
          (fderiv ℝ (priorityBlend L X) p-priorityResidual L p • fderiv ℝ X p) := by
      rw [hform]
      dsimp only [priorityResidual]; module
    have hnonneg : 0 ≤ 1-e.1 p := by linarith [he.2.1.2]
    have hcoef : ‖1-e.1 p‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      linarith [he.2.1.1]
    have hval : ‖e.2-priorityBlend L X p‖ ≤ 2*B :=
      (norm_sub_le _ _).trans (by linarith [he.2.2, htb])
    rw [herror, List.map_cons, List.sum_cons, mul_add]
    calc
      _ ≤ ‖(e.2-priorityBlend L X p) • fderiv ℝ e.1 p‖ +
          ‖(1-e.1 p) • (fderiv ℝ (priorityBlend L X) p-priorityResidual L p • fderiv ℝ X p)‖ :=
        norm_add_le _ _
      _ ≤ 2*B*‖fderiv ℝ e.1 p‖ +
          ‖fderiv ℝ (priorityBlend L X) p-priorityResidual L p • fderiv ℝ X p‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right hval (norm_nonneg _))
          ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ _ := add_le_add le_rfl (ih ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PriorityWeights ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def priorityRemainder (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1-χ i)
 public def priorityWeight (χ : ℕ → ℝ) (n : ℕ) : ℝ := χ n*priorityRemainder χ n
 theorem priorityRemainder_succ (χ : ℕ → ℝ) (n : ℕ) :
    priorityRemainder χ (n+1) = priorityRemainder χ n*(1-χ n) := by
  simp only [priorityRemainder, Finset.prod_range_succ]
 theorem priorityRemainder_mem_unit {χ : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    priorityRemainder χ n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [priorityRemainder]
  | succ n ih =>
    rw [priorityRemainder_succ]
    have h0 : 0 ≤ 1-χ n := by linarith [(hχ n).2]
    exact ⟨mul_nonneg ih.1 h0,
      (mul_le_mul ih.2 (by linarith [(hχ n).1] : 1-χ n ≤ 1) h0 zero_le_one).trans_eq (one_mul 1)⟩
 theorem priorityWeight_nonneg {χ : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ priorityWeight χ n := mul_nonneg (hχ n).1 (priorityRemainder_mem_unit hχ n).1
 theorem priorityWeight_sum (χ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, priorityWeight χ i = 1-priorityRemainder χ n := by
  induction n with
  | zero => simp [priorityRemainder]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, priorityRemainder_succ]
    dsimp only [priorityWeight]
    ring
 theorem priorityWeight_summable {χ : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1) :
    Summable (priorityWeight χ) := by
  apply summable_of_sum_range_le (c := 1) (priorityWeight_nonneg hχ)
  intro n
  rw [priorityWeight_sum]
  linarith [(priorityRemainder_mem_unit hχ n).1]
 theorem priorityWeight_tsum_mem_unit {χ : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1) :
    (∑' n, priorityWeight χ n) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (priorityWeight_nonneg hχ), ?_⟩
  apply Real.tsum_le_of_sum_range_le (priorityWeight_nonneg hχ)
  intro n
  rw [priorityWeight_sum]
  linarith [(priorityRemainder_mem_unit hχ n).1]
 theorem priorityWeighted_summable {χ c : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1)
    {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) : Summable (fun n => priorityWeight χ n*c n) := by
  apply Summable.of_norm_bounded ((priorityWeight_summable hχ).mul_right B)
  intro n
  rw [norm_mul, Real.norm_eq_abs (priorityWeight χ n), abs_of_nonneg (priorityWeight_nonneg hχ n)]
  exact mul_le_mul_of_nonneg_left (hc n) (priorityWeight_nonneg hχ n)
 public def priorityInfiniteValue (χ c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1-∑' n, priorityWeight χ n)*x + ∑' n, priorityWeight χ n*c n
 theorem priorityInfiniteValue_norm_le {χ c : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1)
    {B x : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (hx : ‖x‖ ≤ B) :
    ‖priorityInfiniteValue χ c x‖ ≤ B := by
  have hw := priorityWeight_tsum_mem_unit hχ
  have hrem : 0 ≤ 1-∑' n, priorityWeight χ n := by linarith [hw.2]
  have hsum : ‖∑' n, priorityWeight χ n*c n‖ ≤ (∑' n, priorityWeight χ n)*B := by
    have h := tsum_of_norm_bounded (f := fun n => priorityWeight χ n*c n)
      ((priorityWeight_summable hχ).mul_right B).hasSum (fun n => by
      rw [norm_mul, Real.norm_eq_abs (priorityWeight χ n), abs_of_nonneg (priorityWeight_nonneg hχ n)]
      exact mul_le_mul_of_nonneg_left (hc n) (priorityWeight_nonneg hχ n))
    simpa only [(priorityWeight_summable hχ).tsum_mul_right] using h
  calc
    ‖priorityInfiniteValue χ c x‖ ≤ ‖(1-∑' n, priorityWeight χ n)*x‖ +
      ‖∑' n, priorityWeight χ n*c n‖ := norm_add_le _ _
    _ ≤ (1-∑' n, priorityWeight χ n)*B+(∑' n, priorityWeight χ n)*B := by
      rw [norm_mul, Real.norm_eq_abs (1-∑' n, priorityWeight χ n), abs_of_nonneg hrem]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hrem) hsum
    _ = B := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorityStability ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem priorityInfiniteValue_stability
    {χ c d : ℕ → ℝ} (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1)
    {B C ε x y : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (hd : ∀ n, ‖d n‖ ≤ C)
    (hxy : ‖x-y‖ ≤ ε) (hcd : ∀ n, χ n = 0 ∨ ‖c n-d n‖ ≤ ε) :
    ‖priorityInfiniteValue χ c x-priorityInfiniteValue χ d y‖ ≤ ε := by
  have hw := priorityWeight_tsum_mem_unit hχ
  have hrem : 0 ≤ 1-∑' n, priorityWeight χ n := by linarith [hw.2]
  have hcs := priorityWeighted_summable hχ hc
  have hds := priorityWeighted_summable hχ hd
  have hdiff : (∑' n, priorityWeight χ n*(c n-d n)) =
      (∑' n, priorityWeight χ n*c n)-(∑' n, priorityWeight χ n*d n) := by
    simp_rw [mul_sub]
    exact hcs.tsum_sub hds
  have hterm (n : ℕ) : ‖priorityWeight χ n*(c n-d n)‖ ≤ priorityWeight χ n*ε := by
    rcases hcd n with hn | hn
    · simp [priorityWeight, hn]
    · rw [norm_mul, Real.norm_eq_abs (priorityWeight χ n), abs_of_nonneg (priorityWeight_nonneg hχ n)]
      exact mul_le_mul_of_nonneg_left hn (priorityWeight_nonneg hχ n)
  have hsum : ‖∑' n, priorityWeight χ n*(c n-d n)‖ ≤ (∑' n, priorityWeight χ n)*ε := by
    have h := tsum_of_norm_bounded (f := fun n => priorityWeight χ n*(c n-d n))
      ((priorityWeight_summable hχ).mul_right ε).hasSum hterm
    simpa only [(priorityWeight_summable hχ).tsum_mul_right] using h
  have heq : priorityInfiniteValue χ c x-priorityInfiniteValue χ d y =
      (1-∑' n, priorityWeight χ n)*(x-y)+∑' n, priorityWeight χ n*(c n-d n) := by
    rw [priorityInfiniteValue, priorityInfiniteValue, hdiff]
    ring
  rw [heq]
  calc
    _ ≤ ‖(1-∑' n, priorityWeight χ n)*(x-y)‖+‖∑' n, priorityWeight χ n*(c n-d n)‖ := norm_add_le _ _
    _ ≤ (1-∑' n, priorityWeight χ n)*ε+(∑' n, priorityWeight χ n)*ε := by
      rw [norm_mul, Real.norm_eq_abs (1-∑' n, priorityWeight χ n), abs_of_nonneg hrem]
      exact add_le_add (mul_le_mul_of_nonneg_left hxy hrem) hsum
    _ = ε := by ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorityTermination ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem priorityRemainder_zero_of_one {χ : ℕ → ℝ} {j n : ℕ} (hj : χ j = 1) (hjn : j < n) :
    priorityRemainder χ n = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hjn)
  simp only [hj, sub_self]
 theorem priorityWeight_zero_after_one {χ : ℕ → ℝ} {j n : ℕ} (hj : χ j = 1) (hjn : j < n) :
    priorityWeight χ n = 0 := by
  rw [priorityWeight, priorityRemainder_zero_of_one hj hjn, mul_zero]
 theorem priorityInfiniteValue_eq_prefix {χ c : ℕ → ℝ} {j : ℕ} (hj : χ j = 1) (x : ℝ) :
    priorityInfiniteValue χ c x = ∑ n ∈ Finset.range (j+1), priorityWeight χ n*c n := by
  have hw : (∑' n, priorityWeight χ n) = 1 := by
    have hsum : (∑' n, priorityWeight χ n) = ∑ n ∈ Finset.range (j+1), priorityWeight χ n := by
      apply tsum_eq_sum
      intro n hn
      have hn' : j+1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      exact priorityWeight_zero_after_one hj (by omega)
    rw [hsum, priorityWeight_sum, priorityRemainder_zero_of_one hj (Nat.lt_succ_self j), sub_zero]
  rw [priorityInfiniteValue, hw, sub_self, zero_mul, zero_add]
  apply tsum_eq_sum
  intro n hn
  rw [priorityWeight_zero_after_one hj (by
    have hn' : j+1 ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
    omega), zero_mul]
 theorem priorityWeight_continuousAt {X : Type*} [TopologicalSpace X]
    {χ : ℕ → X → ℝ} {p : X} (hχ : ∀ n, ContinuousAt (χ n) p) (n : ℕ) :
    ContinuousAt (fun q => priorityWeight (fun i => χ i q) n) p := by
  apply (hχ n).mul
  exact tendsto_finsetProd _ (fun i _ => continuousAt_const.sub (hχ i))
 theorem priorityInfiniteValue_continuousAt_of_one {X : Type*} [TopologicalSpace X]
    {χ : ℕ → X → ℝ} {p : X} (hχ : ∀ n, ContinuousAt (χ n) p)
    (c : ℕ → ℝ) (x : X → ℝ) {j : ℕ} (hj : ∀ᶠ q in 𝓝 p, χ j q = 1) :
    ContinuousAt (fun q => priorityInfiniteValue (fun i => χ i q) c (x q)) p := by
  have hfinite : ContinuousAt (fun q =>
      ∑ n ∈ Finset.range (j+1), priorityWeight (fun i => χ i q) n*c n) p :=
    tendsto_finsetSum _ (fun n _ => (priorityWeight_continuousAt hχ n).mul continuousAt_const)
  apply hfinite.congr_of_eventuallyEq
  filter_upwards [hj] with q hq
  exact priorityInfiniteValue_eq_prefix (χ := fun i => χ i q) (c := c) hq (x q)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PriorityPointTrace ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def priorityTruncatedValues (c : ℕ → ℝ) (a : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  if n < N then c n else a
 theorem priorityTruncatedValues_bound {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B)
    (a : ℝ) (N n : ℕ) : ‖priorityTruncatedValues c a N n‖ ≤ max B ‖a‖ := by
  by_cases hn : n < N
  · simp only [priorityTruncatedValues, if_pos hn]
    exact (hc n).trans (le_max_left _ _)
  · simp only [priorityTruncatedValues, if_neg hn]
    exact le_max_right _ _
 theorem priorityInfiniteValue_constant_tail {χ c : ℕ → ℝ}
    (hχ : ∀ n, χ n ∈ Icc (0 : ℝ) 1) {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (a : ℝ) (N : ℕ) :
    priorityInfiniteValue χ (priorityTruncatedValues c a N) a =
      a + ∑ n ∈ Finset.range N, priorityWeight χ n*(c n-a) := by
  let d := priorityTruncatedValues c a N
  have hds := priorityWeighted_summable hχ (priorityTruncatedValues_bound hc a N)
  have has := (priorityWeight_summable hχ).mul_right a
  have hdiff : (∑' n, priorityWeight χ n*(d n-a)) =
      (∑' n, priorityWeight χ n*d n)-(∑' n, priorityWeight χ n)*a := by
    simp_rw [mul_sub]
    rw [hds.tsum_sub has, (priorityWeight_summable hχ).tsum_mul_right]
  have hfinite : (∑' n, priorityWeight χ n*(d n-a)) =
      ∑ n ∈ Finset.range N, priorityWeight χ n*(c n-a) := by
    calc
      _ = ∑ n ∈ Finset.range N, priorityWeight χ n*(d n-a) := by
        apply tsum_eq_sum
        intro n hn
        simp only [d, priorityTruncatedValues, if_neg (by simpa only [Finset.mem_range] using hn),
          sub_self, mul_zero]
      _ = _ := Finset.sum_congr rfl (fun n hn => by
        simp only [d, priorityTruncatedValues, if_pos (Finset.mem_range.mp hn)])
  change (1-∑' n, priorityWeight χ n)*a+(∑' n, priorityWeight χ n*d n) = _
  rw [← hfinite, hdiff]
  ring
 theorem priorityInfiniteValue_continuousAt_point_trace
    {X : Type*} [TopologicalSpace X] {p : X}
    (χ : ℕ → X → ℝ) (c : ℕ → ℝ) (x : X → ℝ)
    (hχc : ∀ n, ContinuousAt (χ n) p)
    (hχ : ∀ q n, χ n q ∈ Icc (0 : ℝ) 1)
    {B : ℝ} (hc : ∀ n, ‖c n‖ ≤ B) (hx : ContinuousAt x p)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ q in 𝓝 p,
      ∀ n, N ≤ n → χ n q ≠ 0 → ‖c n-x p‖ ≤ ε) :
    ContinuousAt (fun q => priorityInfiniteValue (fun n => χ n q) c (x q)) p := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := htail δ hδ
  let d := priorityTruncatedValues c (x p) N
  let Q := fun q => priorityInfiniteValue (fun n => χ n q) d (x p)
  have hQ : ContinuousAt Q p := by
    have hh : ContinuousAt (fun q => x p+
        ∑ n ∈ Finset.range N, priorityWeight (fun i => χ i q) n*(c n-x p)) p :=
      continuousAt_const.add (tendsto_finsetSum _ (fun n _ =>
        (priorityWeight_continuousAt hχc n).mul continuousAt_const))
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun q => priorityInfiniteValue_constant_tail (hχ q) hc (x p) N
  have hnearX : ∀ᶠ q in 𝓝 p, ‖x q-x p‖ < δ := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hx) δ hδ
  have hnearQ : ∀ᶠ q in 𝓝 p, dist (Q q) (Q p) < δ :=
    (Metric.tendsto_nhds.mp hQ) δ hδ
  have hcompare (q : X) (hq : ∀ n, N ≤ n → χ n q ≠ 0 → ‖c n-x p‖ ≤ δ)
      (hxq : ‖x q-x p‖ ≤ δ) :
      dist (priorityInfiniteValue (fun n => χ n q) c (x q)) (Q q) ≤ δ := by
    apply priorityInfiniteValue_stability (hχ q) hc (priorityTruncatedValues_bound hc (x p) N) hxq
    intro n
    by_cases hz : χ n q = 0
    · exact Or.inl hz
    · apply Or.inr
      by_cases hn : n < N
      · simp only [priorityTruncatedValues, if_pos hn, sub_self, norm_zero]
        exact hδ.le
      · simpa only [d, priorityTruncatedValues, if_neg hn] using hq n (Nat.le_of_not_gt hn) hz
  have hp : dist (priorityInfiniteValue (fun n => χ n p) c (x p)) (Q p) ≤ δ :=
    hcompare p (mem_of_mem_nhds hN) (by simpa only [sub_self, norm_zero] using hδ.le)
  filter_upwards [hN, hnearX, hnearQ] with q hq hxq hQq
  have hqq := hcompare q hq hxq.le
  calc
    _ ≤ dist (priorityInfiniteValue (fun n => χ n q) c (x q)) (Q q)+
        dist (Q q) (Q p)+dist (Q p) (priorityInfiniteValue (fun n => χ n p) c (x p)) :=
      dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (Q p)] ; dsimp [δ] at hqq hQq hp; linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConcentratedCutoffs ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem concentrated_cutoffs_eventually_zero
    {X : Type*} [MetricSpace X] {B : Set X} (hB : IsClosed B)
    (c : ℕ → X) (hc : ∀ n, c n ∈ B) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → X → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (c n) (r n))
    {x : X} (hx : x ∉ B) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ V, χ n y = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hx)
  have hsmall : ∀ᶠ n in atTop, r n < δ/2 := hr.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨ball x (δ/2), isOpen_ball, mem_ball_self (by linarith), N, ?_⟩
  intro n hn y hy
  by_contra hne
  have hyc := hs n hne
  have hcx : dist (c n) x < δ := by
    calc
      dist (c n) x ≤ dist (c n) y+dist y x := dist_triangle _ _ _
      _ < δ/2+δ/2 := add_lt_add (by simpa only [dist_comm] using hyc.trans (hN n hn)) hy
      _ = δ := by ring
  exact (hball hcx) (hc n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PointFiberConcentration ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem closed_map_singleton_value_neighborhood
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {P : X → Y} (hP : IsClosedMap P) {p : X}
    (hfiber : P ⁻¹' {P p} = {p}) {a : X → ℝ} (ha : ContinuousAt a p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, dist (P z) (P p) < δ → ‖a z-a p‖ < ε := by
  have hn : a ⁻¹' ball (a p) ε ∈ 𝓝 p := ha.preimage_mem_nhds (ball_mem_nhds _ hε)
  obtain ⟨U, hUn, hU, hpU⟩ := mem_nhds_iff.mp hn
  have hV : IsOpen (kernImage P U) := isClosedMap_iff_kernImage.mp hP hU
  have hpV : P p ∈ kernImage P U := by
    intro z hz
    have hzmem : z ∈ P ⁻¹' {P p} := hz
    rw [hfiber] at hzmem
    simpa only [mem_singleton_iff.mp hzmem] using hpU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have hzU : z ∈ U := hball hz rfl
  simpa only [mem_preimage, mem_ball, dist_eq_norm] using hUn hzU
 theorem closed_map_section_value_continuousAt
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {P : X → Y} (hP : IsClosedMap P) {p : X}
    (hfiber : P ⁻¹' {P p} = {p}) {a : X → ℝ} (ha : ContinuousAt a p)
    (s : Y → X) (hs : ∀ y, P (s y) = y) :
    ContinuousAt (a ∘ s) (P p) := by
  have hsp : s (P p) = p := by
    have hh : s (P p) ∈ P ⁻¹' {P p} := hs (P p)
    rwa [hfiber, mem_singleton_iff] at hh
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := closed_map_singleton_value_neighborhood hP hfiber ha hε
  filter_upwards [ball_mem_nhds (P p) hδ] with y hy
  simpa only [comp_apply, hsp, dist_eq_norm] using hnear (s y) (by rwa [hs y])
 theorem concentrated_fiber_values
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {P : X → Y} (hP : IsClosedMap P) {p : X}
    (hfiber : P ⁻¹' {P p} = {p}) {a : X → ℝ} (ha : ContinuousAt a p)
    (z : ℕ → X) (b : ℕ → Y) (hz : ∀ n, P (z n) = b n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → Y → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ y in 𝓝 (P p),
      ∀ n, N ≤ n → χ n y ≠ 0 → ‖a (z n)-a p‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := closed_map_singleton_value_neighborhood hP hfiber ha hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds (show 0 < δ/2 by linarith)))
  refine ⟨N, ?_⟩
  filter_upwards [ball_mem_nhds (P p) (show 0 < δ/2 by linarith)] with y hy
  intro n hn hχ
  apply (hnear (z n) ?_).le
  rw [hz n]
  calc
    dist (b n) (P p) ≤ dist (b n) y+dist y (P p) := dist_triangle _ _ _
    _ < δ/2+δ/2 := add_lt_add (by simpa only [dist_comm] using (hs n hχ).trans (hN n hn)) hy
    _ = δ := by ring
 theorem priority_continuousAt_singleton_fiber
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {P : X → Y} (hP : IsClosedMap P) {p : X}
    (hfiber : P ⁻¹' {P p} = {p}) {a : X → ℝ} (ha : ContinuousAt a p)
    (z : ℕ → X) (b : ℕ → Y) (hz : ∀ n, P (z n) = b n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → Y → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (hχc : ∀ n, ContinuousAt (χ n) (P p))
    (hχ : ∀ y n, χ n y ∈ Icc (0 : ℝ) 1)
    {B : ℝ} (hb : ∀ n, ‖a (z n)‖ ≤ B) {x : Y → ℝ}
    (hx : ContinuousAt x (P p)) (hxp : x (P p) = a p) :
    ContinuousAt (fun y => priorityInfiniteValue (fun n => χ n y) (fun n => a (z n)) (x y)) (P p) := by
  apply priorityInfiniteValue_continuousAt_point_trace χ (fun n => a (z n)) x hχc hχ hb hx
  rw [hxp]
  exact concentrated_fiber_values hP hfiber ha z b hz r hr χ hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelProjectionFibers ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem projection_fiber (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {p : Sphere} (hp : p ∉ extendAtInfinity M.function '' G) :
    M.projection ⁻¹' {M.projection p} =
      connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p := by
  obtain ⟨C, J, hstrict, hcover, hd, he, hb, hs⟩ := exists_matched_jordan_exhaustion
    hsard hsch hG hconn hinf M.conformal.1 M.conformal.bijOn.injOn rfl
  exact (inverse_projection_component_eq_fiber hG hTD M.conformal.1 M.conformal.bijOn.injOn
    M.projection_continuous M.projection_inverse M.projection_outside
    C J hstrict hcover hd he hb hs hp).symm
 theorem projection_surjective (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ) :
    Surjective M.projection := by
  obtain ⟨C, J, hstrict, hcover, hd, he, hb, hs⟩ := exists_matched_jordan_exhaustion
    hsard hsch hG hconn hinf M.conformal.1 M.conformal.bijOn.injOn rfl
  intro q
  by_cases hq : q ∈ G
  · exact ⟨extendAtInfinity M.function q, M.projection_inverse q hq⟩
  · obtain ⟨b, p, hp, hsource, htarget, _⟩ := corresponding_target_end_of_source hG
      M.conformal.1 M.conformal.bijOn.injOn C J hstrict hcover hd he hb hs hq
    refine ⟨p, ?_⟩
    have hmem : M.projection p ∈ connectedComponentIn Gᶜ q := by
      rw [hsource]
      apply mem_iInter.mpr
      intro n
      have hfront : ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk (b n))) ⊆ G := by
        intro x hx
        apply (C n).subset
        have hh : x ∈ frontier (C n).carrier := by
          rw [SmoothJordanCore.carrier, frontier_closedJordanCore (C n).disk (C n).disjoint]
          exact mem_iUnion.mpr ⟨b n, hx⟩
        simpa only [(C n).isCompact.isClosed.closure_eq] using frontier_subset_closure hh
      apply inverse_projection_matched_cap hG M.projection_continuous
        M.projection_inverse M.projection_outside ((C n).disk (b n)) (J n (b n))
        hfront (hb n (b n)) (hs n (b n))
      exact mem_image_of_mem _ (mem_iInter.mp (htarget ▸ mem_connectedComponentIn hp) n)
    have hsingle : connectedComponentIn Gᶜ q = {q} :=
      (hTD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).eq_singleton_of_mem
        (mem_connectedComponentIn hq)
    simpa only [hsingle, mem_singleton_iff] using hmem
 theorem projection_closed (M : CompactScalarModel G u) : IsClosedMap M.projection :=
  M.projection_continuous.isClosedMap
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ModelPointTrace ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public def horizontalSection (M : CompactScalarModel G u) (q : Sphere) : ℝ :=
    (finiteCoord (invFun M.projection q)).re
 theorem horizontalSection_on_domain (M : CompactScalarModel G u)
    {q : Sphere} (hq : q ∈ G) :
    M.horizontalSection q = (finiteCoord (extendAtInfinity M.function q)).re := by
  have hh : M.projection (invFun M.projection q) = q :=
    invFun_eq ⟨extendAtInfinity M.function q, M.projection_inverse q hq⟩
  have he := (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hh
  simp only [horizontalSection, he]
 theorem horizontalSection_point_trace (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {p : Sphere} (hp : p ∉ extendAtInfinity M.function '' G)
    (hpoint : connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p = {p}) :
    ContinuousAt M.horizontalSection (M.projection p) ∧
      M.horizontalSection (M.projection p) = (finiteCoord p).re := by
  have hfiber : M.projection ⁻¹' {M.projection p} = {p} :=
    (M.projection_fiber hsard hsch hG hconn hinf hTD hp).trans hpoint
  have hsurj := M.projection_surjective hsard hsch hG hconn hinf hTD
  have hpinf : p ≠ OnePoint.infty := by
    rintro rfl
    exact hp ⟨_, hinf, rfl⟩
  have ha : ContinuousAt (fun z : Sphere => (finiteCoord z).re) p :=
    Complex.continuous_re.continuousAt.comp
      ((continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hpinf))
  constructor
  · exact closed_map_section_value_continuousAt M.projection_closed hfiber ha
      (invFun M.projection) (rightInverse_invFun hsurj)
  · have hh : invFun M.projection (M.projection p) ∈ M.projection ⁻¹' {M.projection p} :=
      rightInverse_invFun hsurj (M.projection p)
    rw [hfiber, mem_singleton_iff] at hh
    simp only [horizontalSection, hh]
 theorem priority_horizontalSection_point_trace (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {p : Sphere} (hp : p ∉ extendAtInfinity M.function '' G)
    (hpoint : connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p = {p})
    (z b : ℕ → Sphere) (hz : ∀ n, M.projection (z n) = b n)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → Sphere → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (hχc : ∀ n, ContinuousAt (χ n) (M.projection p))
    (hχ : ∀ q n, χ n q ∈ Icc (0 : ℝ) 1)
    {B : ℝ} (hb : ∀ n, ‖(finiteCoord (z n)).re‖ ≤ B) :
    ContinuousAt (fun q => priorityInfiniteValue (fun n => χ n q)
      (fun n => (finiteCoord (z n)).re) (M.horizontalSection q)) (M.projection p) := by
  have hfiber : M.projection ⁻¹' {M.projection p} = {p} :=
    (M.projection_fiber hsard hsch hG hconn hinf hTD hp).trans hpoint
  have hpinf : p ≠ OnePoint.infty := by
    rintro rfl
    exact hp ⟨_, hinf, rfl⟩
  have ha : ContinuousAt (fun z : Sphere => (finiteCoord z).re) p :=
    Complex.continuous_re.continuousAt.comp
      ((continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hpinf))
  obtain ⟨hx, hxp⟩ := M.horizontalSection_point_trace hsard hsch hG hconn hinf hTD hp hpoint
  exact priority_continuousAt_singleton_fiber M.projection_closed hfiber ha z b hz r hr χ hs hχc hχ hb hx hxp
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedMapDescent ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem closed_map_section_continuousAt_of_fiber
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Y} (hP : IsClosedMap P) (s : Y → X) (hs : ∀ y, P (s y) = y)
    {a : X → ℝ} {q : Y} {v : ℝ}
    (ha : ∀ z, P z = q → ContinuousAt a z)
    (hc : ∀ z, P z = q → a z = v) :
    ContinuousAt (a ∘ s) q ∧ a (s q) = v := by
  have hvalue : a (s q) = v := hc _ (hs q)
  refine ⟨?_, hvalue⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let U := interior (a ⁻¹' ball v ε)
  have hU : IsOpen U := isOpen_interior
  have hfiber : P ⁻¹' {q} ⊆ U := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hn : ball v ε ∈ 𝓝 (a z) := by rw [hc z hz]; exact ball_mem_nhds _ hε
    exact (ha z hz).preimage_mem_nhds hn
  have hV : IsOpen (kernImage P U) := isClosedMap_iff_kernImage.mp hP hU
  have hqV : q ∈ kernImage P U := fun _ hz => hfiber hz
  filter_upwards [hV.mem_nhds hqV] with y hy
  have hsy : s y ∈ U := hy (hs y)
  have hnear := interior_subset hsy
  simpa only [mem_preimage, mem_ball, comp_apply, hvalue] using hnear
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ModelHeightComponents ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem height_constant_on_components (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {v : ℂ → ℝ} (hv : Continuous v)
    (V : EuclideanPlane → EuclideanPlane)
    (hw : DeGiorgi.HasWeakGrad V (v ∘ complexPlaneCoordinates) univ)
    (hLp : ∀ R i, MemLp (fun p => V p i) 2 (volume.restrict (Metric.ball 0 R)))
    (hz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      V p = 0)
    {p q : EuclideanPlane} (hp : p ∉ physicalPlaneDomain (extendAtInfinity M.function '' G))
    (hq : planeSphere q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ (planeSphere p)) :
    v (complexPlaneCoordinates p) = v (complexPlaneCoordinates q) := by
  let Ω := extendAtInfinity M.function '' G
  let e := M.deformation.onePointCongr
  have he : e '' M.roundDomain = Ω := M.image_eq.symm
  have hec : e '' M.roundDomainᶜ = Ωᶜ := by rw [e.image_compl, he]
  have hp0 : e.symm (planeSphere p) ∈ M.roundDomainᶜ := by
    intro hh
    apply hp
    change planeSphere p ∈ Ω
    rw [← he]
    exact ⟨_, hh, e.apply_symm_apply _⟩
  let K := connectedComponentIn M.roundDomainᶜ (e.symm (planeSphere p))
  have hKimage : e '' K = connectedComponentIn Ωᶜ (planeSphere p) := by
    simpa only [hec, e.apply_symm_apply] using e.image_connectedComponentIn hp0
  have hpk : e.symm (planeSphere p) ∈ K := mem_connectedComponentIn hp0
  have hqk : e.symm (planeSphere q) ∈ K := by
    have hq' : planeSphere q ∈ e '' K := by rwa [hKimage]
    obtain ⟨a, ha, haq⟩ := hq'
    simpa only [← haq, e.symm_apply_apply] using ha
  rcases M.round_circle.2.2 (e.symm (planeSphere p)) hp0 with hsingle | hround
  · obtain ⟨a, ha⟩ := hsingle
    change K = {a} at ha
    have hpq : e.symm (planeSphere p) = e.symm (planeSphere q) := by
      rw [ha] at hpk hqk
      exact (mem_singleton_iff.mp hpk).trans (mem_singleton_iff.mp hqk).symm
    have hh := congrArg e hpq
    simp only [e.apply_symm_apply] at hh
    exact congrArg v (OnePoint.coe_injective hh)
  · change IsRoundClosedDisk K at hround
    have hiΩ : OnePoint.infty ∈ Ω := ⟨_, hinf, rfl⟩
    have hiround : OnePoint.infty ∈ M.roundDomain := by
      rw [← he] at hiΩ
      obtain ⟨a, ha, hai⟩ := hiΩ
      have haInf : a = OnePoint.infty := by
        apply e.injective
        exact hai
      rwa [haInf] at ha
    have hiK : OnePoint.infty ∉ K := by
      intro hh
      exact (connectedComponentIn_subset _ _ hh) hiround
    obtain ⟨c, r, hr, hK⟩ := isRoundClosedDisk_eq_euclidean hround hiK
    let E : ℂ ≃ₜ EuclideanPlane := M.deformation.trans complexPlaneCoordinates.symm.toHomeomorph
    have hE (z : ℂ) : planeSphere (E z) = e (z : Sphere) := by
      change ((complexPlaneCoordinates (complexPlaneCoordinates.symm (M.deformation z)) : ℂ) : Sphere) = _
      rw [complexPlaneCoordinates.apply_symm_apply]
      rfl
    have hsub : E '' Metric.closedBall c r ⊆ (physicalPlaneDomain Ω)ᶜ := by
      rintro a ⟨z, hz', rfl⟩
      change planeSphere (E z) ∈ Ωᶜ
      rw [hE, ← hec]
      apply mem_image_of_mem
      apply connectedComponentIn_subset M.roundDomainᶜ (e.symm (planeSphere p))
      change (z : Sphere) ∈ K
      rw [hK]
      exact ⟨z, hz', rfl⟩
    have hzE : ∀ᵐ a ∂volume.restrict (E '' Metric.closedBall c r), V a = 0 :=
      hz.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    obtain ⟨a, ha⟩ := constant_on_homeomorphic_disk (hv.comp complexPlaneCoordinates.continuous)
      V hw hLp E c hr hzE
    have hmem (t : EuclideanPlane) (ht : e.symm (planeSphere t) ∈ K) :
        t ∈ E '' Metric.closedBall c r := by
      have hback : e.symm (planeSphere t) =
          ((M.deformation.symm (complexPlaneCoordinates t) : ℂ) : Sphere) := rfl
      rw [hback, hK, OnePoint.coe_injective.mem_set_image] at ht
      refine ⟨M.deformation.symm (complexPlaneCoordinates t), ht, ?_⟩
      change complexPlaneCoordinates.symm
        (M.deformation (M.deformation.symm (complexPlaneCoordinates t))) = t
      rw [M.deformation.apply_symm_apply, complexPlaneCoordinates.symm_apply_apply]
    exact (ha p (hmem p hpk)).trans (ha q (hmem q hqk)).symm
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelHeightDescent ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem height_constant_on_sphere_components (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    {p q : Sphere} (hp : p ∉ extendAtInfinity M.function '' G)
    (hq : q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p) :
    H.height (finiteCoord p) = H.height (finiteCoord q) := by
  have hqout := connectedComponentIn_subset _ _ hq
  cases p using OnePoint.rec with
  | infty => exact (hp ⟨_, hinf, rfl⟩).elim
  | coe z =>
    cases q using OnePoint.rec with
    | infty => exact (hqout ⟨_, hinf, rfl⟩).elim
    | coe w =>
      have hp' : complexPlaneCoordinates.symm z ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) := by
        simpa only [physicalPlaneDomain, mem_preimage, planeSphere, complexPlaneCoordinates.apply_symm_apply] using hp
      have hq' : planeSphere (complexPlaneCoordinates.symm w) ∈
          connectedComponentIn (extendAtInfinity M.function '' G)ᶜ (planeSphere (complexPlaneCoordinates.symm z)) := by
        simpa only [planeSphere, complexPlaneCoordinates.apply_symm_apply] using hq
      simpa only [finiteCoord_coe, complexPlaneCoordinates.apply_symm_apply] using
        M.height_constant_on_components hinf H.height.continuous
          (heightLimitGradient H.error₀ H.error₁) H.weak_gradient
          (fun r i => (heightLimitWitness H.error₀ H.error₁
            (H.height.continuous.comp complexPlaneCoordinates.continuous) H.weak_gradient r).weakGrad_component_memLp i)
          hHz hp' hq'
 public def heightSection (M : CompactScalarModel G u) {R d : ℝ} (H : ControlledHeight R d) (q : Sphere) : ℝ :=
    H.height (finiteCoord (invFun M.projection q))
 theorem heightSection_continuousAt_end (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    {q : Sphere} (hq : q ∈ Gᶜ) (hqinf : q ≠ OnePoint.infty) :
    ContinuousAt (M.heightSection H) q := by
  have hsurj := M.projection_surjective hsard hsch hG hconn hinf hTD
  let p := invFun M.projection q
  have hpq : M.projection p = q := rightInverse_invFun hsurj q
  have hpOut : p ∉ extendAtInfinity M.function '' G := by
    rintro ⟨x, hx, he⟩
    have hpx : M.projection p = x := by rw [← he, M.projection_inverse x hx]
    have heq : x = q := hpx.symm.trans hpq
    exact hq (heq ▸ hx)
  apply (closed_map_section_continuousAt_of_fiber M.projection_closed (invFun M.projection)
    (rightInverse_invFun hsurj) (a := fun z => H.height (finiteCoord z)) (v := H.height (finiteCoord p)) ?_ ?_).1
  · intro z hz
    have hzinf : z ≠ OnePoint.infty := by
      intro he
      have hi : M.projection OnePoint.infty = OnePoint.infty := by
        simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
      rw [he, hi] at hz
      exact hqinf hz.symm
    exact H.height.continuous.continuousAt.comp
      ((continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hzinf))
  · intro z hz
    have hzp : z ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p := by
      rw [← M.projection_fiber hsard hsch hG hconn hinf hTD hpOut]
      exact hz.trans hpq.symm
    exact (M.height_constant_on_sphere_components hinf H hHz hpOut hzp).symm
 theorem heightSection_on_domain (M : CompactScalarModel G u) {R d : ℝ}
    (H : ControlledHeight R d) {q : Sphere} (hq : q ∈ G) :
    M.heightSection H q = H.height (finiteCoord (extendAtInfinity M.function q)) := by
  have hh : M.projection (invFun M.projection q) = q :=
    invFun_eq ⟨extendAtInfinity M.function q, M.projection_inverse q hq⟩
  have he := (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hh
  simp only [heightSection, he]
 theorem heightSection_continuousAt (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    {q : Sphere} (hqinf : q ≠ OnePoint.infty) :
    ContinuousAt (M.heightSection H) q := by
  by_cases hq : q ∈ G
  · have hsurj := M.projection_surjective hsard hsch hG hconn hinf hTD
    have hsingle (z : Sphere) (hz : M.projection z = q) :
        z = extendAtInfinity M.function q :=
      (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hz
    apply (closed_map_section_continuousAt_of_fiber M.projection_closed (invFun M.projection)
      (rightInverse_invFun hsurj) (a := fun z => H.height (finiteCoord z))
      (v := H.height (finiteCoord (extendAtInfinity M.function q))) ?_ ?_).1
    · intro z hz
      have hzinf : z ≠ OnePoint.infty := by
        intro he
        have hi : M.projection OnePoint.infty = OnePoint.infty := by
          simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
        rw [he, hi] at hz
        exact hqinf hz.symm
      exact H.height.continuous.continuousAt.comp
        ((continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hzinf))
    · intro z hz
      rw [hsingle z hz]
  · exact M.heightSection_continuousAt_end hsard hsch hG hconn hinf hTD H hHz hq hqinf
 theorem heightSection_plane_continuous (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0) :
    Continuous (fun z : ℂ => M.heightSection H (z : Sphere)) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (M.heightSection_continuousAt hsard hsch hG hconn hinf hTD H hHz
    (OnePoint.coe_ne_infty z)).comp OnePoint.continuous_coe.continuousAt
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ModelSourceTracePairs ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem section_target_complement (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {q : ℂ} (hq : (q : Sphere) ∉ G) :
    let p := invFun M.projection (q : Sphere)
    finiteCoord p ∈ complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ ∧
      planeSphere (complexPlaneCoordinates.symm (finiteCoord p)) = p ∧
      M.projection p = (q : Sphere) := by
  let p := invFun M.projection (q : Sphere)
  have hpq : M.projection p = (q : Sphere) :=
    rightInverse_invFun (M.projection_surjective hsard hsch hG hconn hinf hTD) _
  have hpout : p ∉ extendAtInfinity M.function '' G := by
    rintro ⟨x, hx, he⟩
    have hh : M.projection p = x := by rw [← he, M.projection_inverse x hx]
    exact hq ((hh.symm.trans hpq) ▸ hx)
  have hpinf : p ≠ OnePoint.infty := by
    rintro h
    exact hpout (h.symm ▸ ⟨_, hinf, rfl⟩)
  have hplane : planeSphere (complexPlaneCoordinates.symm (finiteCoord p)) = p := by
    simpa only [planeSphere, complexPlaneCoordinates.apply_symm_apply] using coe_finiteCoord hpinf
  refine ⟨?_, hplane, hpq⟩
  refine ⟨complexPlaneCoordinates.symm (finiteCoord p), ?_, complexPlaneCoordinates.apply_symm_apply _⟩
  simpa only [physicalPlaneDomain, mem_compl_iff, mem_preimage, hplane] using hpout
 theorem source_height_trace_pairs (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0) (i : Fin m) :
    let B := {q : ℂ | (q : Sphere) ∉ G}
    volume ((fun q : ℂ => (sphereFromPlaneFunction (u i) (q : Sphere),
      M.heightSection H (q : Sphere))) '' B) = 0 ∧
    volume ((fun q : ℂ => (sphereFromPlaneFunction (u i) (q : Sphere),
      M.horizontalSection (q : Sphere))) '' B) = 0 := by
  obtain ⟨hheight, hreal⟩ := M.height_trace_pairs hcoarea hinf hu hs H hHz i
  constructor
  · apply measure_mono_null (t := (fun z : ℂ =>
      (sphereFromPlaneFunction (u i) (M.projection (planeSphere (complexPlaneCoordinates.symm z))), H.height z)) ''
        (complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ)) ?_ hheight
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hp, hplane, hpq⟩ := M.section_target_complement hsard hsch hG hconn hinf hTD hq
    refine ⟨finiteCoord (invFun M.projection (q : Sphere)), hp, ?_⟩
    simp only [hplane, hpq, heightSection]
  · apply measure_mono_null (t := (fun z : ℂ =>
      (sphereFromPlaneFunction (u i) (M.projection (planeSphere (complexPlaneCoordinates.symm z))), z.re)) ''
        (complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ)) ?_ hreal
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hp, hplane, hpq⟩ := M.section_target_complement hsard hsch hG hconn hinf hTD hq
    refine ⟨finiteCoord (invFun M.projection (q : Sphere)), hp, ?_⟩
    simp only [hplane, hpq, horizontalSection]
 theorem source_height_horizontal_pair (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0) :
    volume ((fun q : ℂ => (M.heightSection H (q : Sphere),
      M.horizontalSection (q : Sphere))) '' {q : ℂ | (q : Sphere) ∉ G}) = 0 := by
  let F := complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ
  have hF : IsCompact F := (M.complement_compact hinf).image complexPlaneCoordinates.continuous
  have hz : ∀ᵐ p ∂volume.restrict (complexPlaneCoordinates ⁻¹' F),
      heightLimitGradient H.error₀ H.error₁ p = 0 := by
    rwa [Set.preimage_image_eq _ complexPlaneCoordinates.injective]
  have hh := H.horizontal_pair_null hcoarea hF hz
  apply measure_mono_null (t := (fun z => (H.height z, z.re)) '' F) ?_ hh
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨hp, _, _⟩ := M.section_target_complement hsard hsch hG hconn hinf hTD hq
  exact ⟨finiteCoord (invFun M.projection (q : Sphere)), hp, rfl⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactValueFlattening ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_compact_value_flattening
    (hcoarea : PlanarSobolevCoarea) {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u U) {C : Set ℝ} (hC : C.Countable)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ O : Set ℝ, ∃ W' : DeGiorgi.MemW1pWitness 2 (flattenValues O ∘ u) U,
      IsOpen O ∧ C ⊆ O ∧ Continuous (flattenValues O ∘ u) ∧
      HasCompactSupport (flattenValues O ∘ u) ∧
      (∀ t, |flattenValues O t-t| < δ) ∧
      (∫⁻ p in U, ENNReal.ofReal (‖W'.weakGrad p-W.weakGrad p‖^2)) < ENNReal.ofReal ε ∧
      (∀ p, W.weakGrad p = 0 → W'.weakGrad p = 0) := by
  obtain ⟨B, hB⟩ := hu.bounded_above_of_compact_support hs
  have hb : ∀ p ∈ U, u p ∈ Icc (-max B 0) (max B 0) := by
    intro p _
    apply abs_le.mp
    exact (show |u p| ≤ B from hB p).trans (le_max_left _ _)
  obtain ⟨O, W', hO, hCO, hLip, hclose, henergy, _, hzero⟩ :=
    exists_countable_value_flattening hcoarea hU hu W (le_max_right B 0) hb hC hδ hε
  exact ⟨O, W', hO, hCO, hLip.continuous.comp hu,
    hs.comp_left (flattenValues_zero O), hclose, henergy, hzero⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothEnergyLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_energy_limit
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : EuclideanPlane → ℝ} (hu : MemLp u 2 (volume.restrict U))
    (v : ℕ → EuclideanPlane → ℝ)
    (hv : ∀ n, ContDiffOn ℝ 1 (v n) U)
    (hgrad : ∀ n i, MemLp (fun x => fderiv ℝ (v n) x (EuclideanSpace.single i 1))
      2 (volume.restrict U))
    {C : ℝ} (hb : ∀ n x, x ∈ U → ‖v n x‖ ≤ C)
    (hp : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    {B : ℝ} (henergy : Tendsto (fun n => ∫ x in U,
      (fderiv ℝ (v n) x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (v n) x (EuclideanSpace.single 1 1)) ^ 2) atTop (𝓝 B)) :
    ∃ H : DeGiorgi.MemW1pWitness 2 u U,
      (∫ x in U, H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2) ≤ B := by
  let μ := volume.restrict U
  let g (i : Fin 2) (n : ℕ) (x : EuclideanPlane) :=
    fderiv ℝ (v n) x (EuclideanSpace.single i 1)
  let e (n : ℕ) := ∫ x, g 0 n x ^ 2 + g 1 n x ^ 2 ∂μ
  change Tendsto e atTop (𝓝 B) at henergy
  obtain ⟨M, hM⟩ := henergy.bddAbove_range
  have hMe (n : ℕ) : e n ≤ M := hM (mem_range_self n)
  have hnorm (n : ℕ) (i : Fin 2) : ‖(hgrad n i).toLp (g i n)‖ ≤ M + 1 := by
    have he (j : Fin 2) : (∫ x, g j n x ^ 2 ∂μ) = ‖(hgrad n j).toLp (g j n)‖ ^ 2 := by
      rw [Lp.norm_toLp, integral_sq_eq_eLpNorm_toReal_sq (hgrad n j)]
    have hm := hMe n
    dsimp only [e] at hm
    rw [integral_add (hgrad n 0).integrable_sq (hgrad n 1).integrable_sq, he, he] at hm
    fin_cases i
    · change ‖(hgrad n 0).toLp (g 0 n)‖ ≤ M + 1
      nlinarith [sq_nonneg (‖(hgrad n 0).toLp (g 0 n)‖ - 1),
        sq_nonneg ‖(hgrad n 1).toLp (g 1 n)‖]
    · change ‖(hgrad n 1).toLp (g 1 n)‖ ≤ M + 1
      nlinarith [sq_nonneg (‖(hgrad n 1).toLp (g 1 n)‖ - 1),
        sq_nonneg ‖(hgrad n 0).toLp (g 0 n)‖]
  obtain ⟨G₀, _, s₀, hs₀, hl₀⟩ := exists_L2_weak_subsequence μ (g 0)
    (fun n => hgrad n 0) (M + 1) (fun n => hnorm n 0)
  obtain ⟨G₁, _, s₁, hs₁, hl₁⟩ := exists_L2_weak_subsequence μ (g 1 ∘ s₀)
    (fun n => hgrad (s₀ n) 1) (M + 1) (fun n => hnorm (s₀ n) 1)
  let σ := s₀ ∘ s₁
  have hσ : Tendsto σ atTop atTop := hs₀.tendsto_atTop.comp hs₁.tendsto_atTop
  have hpair₀ (w : Lp ℝ 2 μ) :
      Tendsto (fun n => ∫ x, g 0 (σ n) x * w x ∂μ) atTop (𝓝 (∫ x, G₀ x * w x ∂μ)) :=
    (hl₀ w).comp hs₁.tendsto_atTop
  have hweak (i : Fin 2) (G : Lp ℝ 2 μ)
      (hl : ∀ w : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, g i (σ n) x * w x ∂μ)
        atTop (𝓝 (∫ x, G x * w x ∂μ))) :
      DeGiorgi.HasWeakPartialDeriv i G u U := by
    intro φ hφ hs hsub
    let ψ (x : EuclideanPlane) := fderiv ℝ φ x (EuclideanSpace.single i 1)
    have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsψ : HasCompactSupport ψ := hs.fderiv_apply (𝕜 := ℝ) _
    have hleft : Tendsto (fun n => ∫ x, v (σ n) x * ψ x ∂μ) atTop
        (𝓝 (∫ x, u x * ψ x ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (bound := fun x => C * ‖ψ x‖)
      · intro n
        exact ((hv (σ n)).continuousOn.aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact ((hψ.integrable_of_hasCompactSupport hsψ).restrict (s := U)).norm.const_mul C
      · intro n
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb (σ n) x hx) (norm_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        exact ((hp x hx).comp hσ).mul_const (ψ x)
    have hφL : MemLp φ 2 μ := (hφ.continuous.memLp_of_hasCompactSupport hs).restrict U
    have he (f : EuclideanPlane → ℝ) :
        (∫ x, f x * hφL.toLp φ x ∂μ) = ∫ x, f x * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hφL.coeFn_toLp] with x hx
      rw [hx]
    have hright := hl (hφL.toLp φ)
    simp only [he] at hright
    have hboth : ∀ n, (∫ x, v (σ n) x * ψ x ∂μ) = -(∫ x, g i (σ n) x * φ x ∂μ) :=
      fun n => weakPartial_of_smooth_on hU (hv (σ n)) i φ hφ hs hsub
    rw [show (fun n => ∫ x, v (σ n) x * ψ x ∂μ) =
      (fun n => -(∫ x, g i (σ n) x * φ x ∂μ)) from funext hboth] at hleft
    exact tendsto_nhds_unique hleft hright.neg
  let H : DeGiorgi.MemW1pWitness 2 u U := {
    memLp := hu
    weakGrad := fun x => WithLp.toLp 2 (fun i => if i = 0 then G₀ x else G₁ x)
    weakGrad_component_memLp := by
      intro i
      fin_cases i
      · exact Lp.memLp G₀
      · exact Lp.memLp G₁
    isWeakGrad := by
      intro i
      fin_cases i
      · exact hweak 0 G₀ hpair₀
      · exact hweak 1 G₁ hl₁ }
  refine ⟨H, ?_⟩
  change (∫ x, G₀ x ^ 2 + G₁ x ^ 2 ∂μ) ≤ B
  apply paired_L2_energy_le (fun n => hgrad (σ n) 0) (fun n => hgrad (σ n) 1)
    G₀ G₁ (ε := fun n => e (σ n) - B)
  · simpa only [Function.comp_def, sub_self] using (henergy.comp hσ).sub_const B
  · exact Eventually.of_forall fun n => le_of_eq (by dsimp [e]; ring)
  · exact hpair₀ G₀
  · exact hl₁ G₁
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothPlaneEnergyTransport ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public def planeInverseTransport (fi : Sphere → Sphere) (u : EuclideanPlane → ℝ) :
    EuclideanPlane → ℝ :=
  u ∘ euclideanPlaneCoordinates.symm ∘ sphereRealMap fi ∘ euclideanPlaneCoordinates
 theorem smooth_plane_energy_transport
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hf : IsConformalOn f U) {u : EuclideanPlane → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (physicalPlaneDomain U))
    (hgrad : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain U))) :
    ContDiffOn ℝ 1 (planeInverseTransport fi u) (physicalPlaneDomain V) ∧
    (∀ i : Fin 2, MemLp (fun x => fderiv ℝ (planeInverseTransport fi u) x
      (EuclideanSpace.single i 1)) 2 (volume.restrict (physicalPlaneDomain V))) ∧
    (∫ x in physicalPlaneDomain V,
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 1 1)) ^ 2) =
    ∫ x in physicalPlaneDomain U,
      (fderiv ℝ u x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ u x (EuclideanSpace.single 1 1)) ^ 2 := by
  let w := u ∘ euclideanPlaneCoordinates.symm
  let t : ℂ → ℝ := (sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)
  have hdom : euclideanPlaneCoordinates ⁻¹' realChartDomain U = physicalPlaneDomain U := by
    ext x
    rfl
  have hD := isOpen_realChartDomain hU
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w (realChartDomain U) :=
    hu.comp euclideanPlaneCoordinates.symm.contDiff.contDiffOn (fun x hx => by
      change ((Complex.equivRealProdCLM.symm (euclideanPlaneCoordinates
        (euclideanPlaneCoordinates.symm x)) : ℂ) : Sphere) ∈ U
      change ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U at hx
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx)
  have hg : MemLp (planarGradient w) 2 (volume.restrict (realChartDomain U)) :=
    real_chart_gradient_memLp hD hu hgrad
  have ht := transported_real_energy heq hU hV hinf hfix w hw
    (fun p hp => (hf p hp).isMetricConformalAt_spherical)
    (fun x _ => Matrix.PosDef.one.smul (sphericalMetricFactor_pos x))
    (integrable_gradientEnergy_spherical_of_memLp hg)
  have htdef : planeInverseTransport fi u = t ∘ complexPlaneCoordinates := by
    funext x
    simp only [planeInverseTransport, t, w, comp_apply, sphereRealMap, sphereRealFunction,
      complexPlaneCoordinates, ContinuousLinearEquiv.trans_apply]
  have hs : ContDiffOn ℝ 1 (planeInverseTransport fi u) (physicalPlaneDomain V) := by
    rw [htdef]
    exact ht.1.comp complexPlaneCoordinates.contDiff.contDiffOn (fun x hx => hx)
  have hP := isOpen_physicalPlaneDomain hV
  have hd (x : EuclideanPlane) (hx : x ∈ physicalPlaneDomain V) (i : Fin 2) :
      fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single i 1) =
        fderiv ℝ t (complexPlaneCoordinates x) (if i = 0 then 1 else Complex.I) := by
    rw [htdef, fderiv_comp x
      ((ht.1.contDiffAt ((hV.preimage OnePoint.continuous_coe).mem_nhds hx)).differentiableAt
        (by norm_num)) complexPlaneCoordinates.differentiableAt, complexPlaneCoordinates.fderiv]
    change fderiv ℝ t (complexPlaneCoordinates x)
      (complexPlaneCoordinates (EuclideanSpace.single i 1)) = _
    have haxis : complexPlaneCoordinates (EuclideanSpace.single i 1) =
        (if i = 0 then 1 else Complex.I) := by
      fin_cases i
      · exact complexPlaneCoordinates_zero
      · exact complexPlaneCoordinates_one
    rw [haxis]
  have he (x : EuclideanPlane) (hx : x ∈ physicalPlaneDomain V) :
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 1 1)) ^ 2 =
        euclideanGradientEnergy t (complexPlaneCoordinates x) := by
    rw [hd x hx 0, hd x hx 1]
    rfl
  have hmp := complexPlaneCoordinates_measurePreserving.restrict_preimage
    (hV.preimage OnePoint.continuous_coe).measurableSet
  have hi := (hmp.integrable_comp ht.2.1.aestronglyMeasurable).mpr ht.2.1
  have hie : IntegrableOn (fun x =>
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 1 1)) ^ 2)
      (physicalPlaneDomain V) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem hP.measurableSet] with x hx
    exact (he x hx).symm
  have hparts (i : Fin 2) : MemLp (fun x =>
      fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain V)) := by
    have hm : AEStronglyMeasurable (fun x => fderiv ℝ (planeInverseTransport fi u) x
        (EuclideanSpace.single i 1)) (volume.restrict (physicalPlaneDomain V)) :=
      ((hs.continuousOn_fderiv_of_isOpen hP le_rfl).clm_apply
        continuousOn_const).aestronglyMeasurable hP.measurableSet
    apply (memLp_two_iff_integrable_sq hm).mpr
    apply hie.mono' (hm.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    fin_cases i
    · change (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 0 1)) ^ 2 ≤ _
      exact le_add_of_nonneg_right (sq_nonneg _)
    · change (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 1 1)) ^ 2 ≤ _
      exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨hs, hparts, ?_⟩
  calc
    _ = ∫ x in physicalPlaneDomain V, euclideanGradientEnergy t (complexPlaneCoordinates x) :=
      setIntegral_congr_fun hP.measurableSet he
    _ = ∫ z in ((↑) : ℂ → Sphere) ⁻¹' V, euclideanGradientEnergy t z :=
      hmp.integral_comp complexPlaneCoordinates.toHomeomorph.measurableEmbedding _
    _ = ∫ x in realChartDomain U, gradientEnergy w (fun z => sphericalMetricFactor z • 1) x := ht.2.2
    _ = _ := by
      have hn₀ : eLpNorm (fun p => fderiv ℝ w p (1, 0)) 2
          (volume.restrict (realChartDomain U)) =
          eLpNorm (fun x => fderiv ℝ u x (EuclideanSpace.single 0 1)) 2
            (volume.restrict (physicalPlaneDomain U)) := by
        simpa only [↓reduceIte, hdom] using real_chart_partial_eLpNorm hD hu 0 (hgrad 0)
      have hn₁ : eLpNorm (fun p => fderiv ℝ w p (0, 1)) 2
          (volume.restrict (realChartDomain U)) =
          eLpNorm (fun x => fderiv ℝ u x (EuclideanSpace.single 1 1)) 2
            (volume.restrict (physicalPlaneDomain U)) := by
        simpa only [if_neg (show (1 : Fin 2) ≠ 0 by decide), hdom] using real_chart_partial_eLpNorm hD hu 1 (hgrad 1)
      rw [spherical_gradient_energy_eq_norms hg, hn₀, hn₁,
        ← integral_sq_eq_eLpNorm_toReal_sq (hgrad 0),
        ← integral_sq_eq_eLpNorm_toReal_sq (hgrad 1),
        integral_add (hgrad 0).integrable_sq (hgrad 1).integrable_sq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SobolevConformalTransport ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem planarMollification_tendsto_of_continuous
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (x : EuclideanPlane) :
    Tendsto (fun n => planarMollification u n x) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := planarMollification_uniform_on_compact hu.aestronglyMeasurable
    (K := {x}) isCompact_singleton isOpen_univ (subset_univ _) hu.continuousOn hε
  filter_upwards [he] with n hn
  simpa only [Real.dist_eq] using hn x (mem_singleton x)
 theorem sobolev_conformal_transport
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hf : IsConformalOn f U) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (H : DeGiorgi.MemW1pWitness 2 u univ)
    (hv : EqOn v (planeInverseTransport fi u) (physicalPlaneDomain V))
    (hL : MemLp v 2 (volume.restrict (physicalPlaneDomain V))) :
    ∃ K : DeGiorgi.MemW1pWitness 2 v (physicalPlaneDomain V),
      (∫ x in physicalPlaneDomain V, K.weakGrad x 0 ^ 2 + K.weakGrad x 1 ^ 2) ≤
      ∫ x in physicalPlaneDomain U, H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2 := by
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using H.memLp
  let a (n : ℕ) := planarMollification u n
  let b (n : ℕ) := planeInverseTransport fi (a n)
  have ha (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) :=
    planarMollification_smooth (huL.locallyIntegrable (by norm_num)) n
  have htransport (n : ℕ) := smooth_plane_energy_transport heq hU hV hinf hfix hf
    (ha n).contDiffOn (fun i => (planarMollification_partial_memLp H hs n i).restrict _)
  obtain ⟨C, hC⟩ := hu.bounded_above_of_compact_support hs
  have hunit (x : EuclideanPlane) : u x ∈ Icc (-C) C :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x)
  have hb (n : ℕ) (x : EuclideanPlane) (_hx : x ∈ physicalPlaneDomain V) : ‖b n x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (planarMollification_mem_Icc hu.aestronglyMeasurable hunit n _)
  have hp (x : EuclideanPlane) (hx : x ∈ physicalPlaneDomain V) :
      Tendsto (fun n => b n x) atTop (𝓝 (v x)) := by
    rw [hv hx]
    exact planarMollification_tendsto_of_continuous hu _
  apply smooth_energy_limit (isOpen_physicalPlaneDomain hV) hL b
    (fun n => (htransport n).1) (fun n => (htransport n).2.1) hb hp
  have he := planarMollification_energy_tendsto H hs (physicalPlaneDomain U)
  convert he using 1
  funext n
  exact (htransport n).2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ScalarQuotientDescent ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem closed_map_scalar_descent_continuous
    {X Y : Type*} [Nonempty X] [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Y} (hP : IsClosedMap P) (hsurj : Surjective P)
    {a : X → ℝ} (ha : Continuous a)
    (hc : ∀ x y, P x = P y → a x = a y) :
    Continuous (fun y => a (invFun P y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (closed_map_section_continuousAt_of_fiber hP (invFun P)
    (rightInverse_invFun hsurj) (fun x _ => ha.continuousAt)
    (fun x hx => hc x (invFun P y) (hx.trans (rightInverse_invFun hsurj y).symm))).1
 theorem scalar_descent_on_projection
    {X Y : Type*} [Nonempty X] {P : X → Y} (hsurj : Surjective P) {a : X → ℝ}
    (hc : ∀ x y, P x = P y → a x = a y) (x : X) :
    a (invFun P (P x)) = a x := hc _ _ (rightInverse_invFun hsurj _)
 theorem closed_map_zero_neighborhood_descends
    {X Y : Type*} [Nonempty X] [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Y} (hP : IsClosedMap P) (hsurj : Surjective P)
    {p : X} (hfiber : P ⁻¹' {P p} = {p}) {a : X → ℝ}
    (ha : ∀ᶠ x in 𝓝 p, a x = 0) :
    ∀ᶠ y in 𝓝 (P p), a (invFun P y) = 0 := by
  obtain ⟨U, hUzero, hU, hpU⟩ := mem_nhds_iff.mp ha
  have hV : IsOpen (kernImage P U) := isClosedMap_iff_kernImage.mp hP hU
  have hpV : P p ∈ kernImage P U := by
    intro x hx
    have hxp : x = p := by
      have hh : x ∈ P ⁻¹' {P p} := hx
      simpa only [hfiber, mem_singleton_iff] using hh
    exact hxp ▸ hpU
  filter_upwards [hV.mem_nhds hpV] with y hy
  exact hUzero (hy (rightInverse_invFun hsurj y))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelScalarDescent ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem scalar_constant_on_fibers (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {a : Sphere → ℝ}
    (ha : ∀ p, p ∉ extendAtInfinity M.function '' G →
      ∀ q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p, a p = a q) :
    ∀ p q, M.projection p = M.projection q → a p = a q := by
  intro p q hpq
  by_cases hp : p ∈ extendAtInfinity M.function '' G
  · obtain ⟨x, hx, rfl⟩ := hp
    have hp := (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hx).mp
      (hpq.symm.trans (M.projection_inverse x hx))
    rw [hp]
  · apply ha p hp q
    rw [← M.projection_fiber hsard hsch hG hconn hinf hTD hp]
    exact hpq.symm
 theorem compact_scalar_descent (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {v : EuclideanPlane → ℝ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hc : ∀ p, p ∉ extendAtInfinity M.function '' G →
      ∀ q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p,
        sphereFromPlaneFunction v p = sphereFromPlaneFunction v q) :
    let a := fun q => sphereFromPlaneFunction v (invFun M.projection q)
    Continuous a ∧
      HasCompactSupport (fun z : ℂ => a (z : Sphere)) ∧
      (∀ p ∈ G, a p = sphereFromPlaneFunction v (extendAtInfinity M.function p)) := by
  let a := sphereFromPlaneFunction v
  have ha : Continuous a := continuousOn_univ.mp
    (sphereFromPlaneFunction_continuousOn isOpen_univ hv.continuousOn hvs.isCompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx))
  have hs := M.projection_surjective hsard hsch hG hconn hinf hTD
  have hf := M.scalar_constant_on_fibers hsard hsch hG hconn hinf hTD hc
  have hi : M.projection OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
  have hfi : M.projection ⁻¹' {M.projection OnePoint.infty} = {OnePoint.infty} := by
    ext p
    simpa only [hi, mem_preimage, mem_singleton_iff, extendAtInfinity_infty] using
      inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hinf (y := p)
  have hz : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), a p = 0 := by
    have hsphere : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), p ∉ planeSphere '' tsupport v :=
      ((hvs.isCompact.image continuous_planeSphere).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨x, _, hx⟩
        exact OnePoint.coe_ne_infty (complexPlaneCoordinates x) hx))
    filter_upwards [hsphere] with p hp
    cases p using OnePoint.rec with
    | infty => simp [a, sphereFromPlaneFunction]
    | coe z =>
      have hvz : complexPlaneCoordinates.symm z ∉ tsupport v := by
        intro hx
        apply hp
        exact ⟨_, hx, by simp only [planeSphere, complexPlaneCoordinates.apply_symm_apply]⟩
      simpa only [a, sphereFromPlaneFunction_coe] using image_eq_zero_of_notMem_tsupport hvz
  have hzero := closed_map_zero_neighborhood_descends M.projection_closed hs hfi hz
  rw [hi] at hzero
  refine ⟨closed_map_scalar_descent_continuous M.projection_closed hs ha hf, ?_, ?_⟩
  · rw [hasCompactSupport_iff_eventuallyEq]
    exact OnePoint.tendsto_coe_infty.eventually hzero
  · intro p hp
    have hh := scalar_descent_on_projection hs hf (extendAtInfinity M.function p)
    simpa only [M.projection_inverse p hp] using hh
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelScalarPullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem planeInverseTransport_extendAtInfinity (f : ℂ → ℂ)
    (v : EuclideanPlane → ℝ) (x : EuclideanPlane) :
    planeInverseTransport (extendAtInfinity f) v x =
      sphereFromPlaneFunction v (extendAtInfinity f (planeSphere x)) := by
  simp only [planeInverseTransport, Function.comp_apply, sphereRealMap,
    planeSphere, extendAtInfinity_coe, finiteCoord_coe, sphereFromPlaneFunction_coe]
  rfl
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_scalar_pullback (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {v : EuclideanPlane → ℝ} (hv : Continuous v) (hvs : HasCompactSupport v)
    (V : DeGiorgi.MemW1pWitness 2 v univ)
    (hc : ∀ p, p ∉ extendAtInfinity M.function '' G →
      ∀ q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p,
        sphereFromPlaneFunction v p = sphereFromPlaneFunction v q) :
    let w := fun x => sphereFromPlaneFunction v (invFun M.projection (planeSphere x))
    Continuous w ∧ HasCompactSupport w ∧
      ∃ W : DeGiorgi.MemW1pWitness 2 w (physicalPlaneDomain G),
        (∫ x in physicalPlaneDomain G, W.weakGrad x 0^2+W.weakGrad x 1^2) ≤
          ∫ x in physicalPlaneDomain (extendAtInfinity M.function '' G),
            V.weakGrad x 0^2+V.weakGrad x 1^2 := by
  obtain ⟨hcont, hsupp, hvalue⟩ := M.compact_scalar_descent hsard hsch hG hconn hinf hTD hv hvs hc
  let w := fun x => sphereFromPlaneFunction v (invFun M.projection (planeSphere x))
  have hw : Continuous w := hcont.comp continuous_planeSphere
  have hws : HasCompactSupport w := hsupp.comp_homeomorph complexPlaneCoordinates.toHomeomorph
  obtain ⟨hfc, hmap, fi, hfic, hfimap, hl, hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence fi (extendAtInfinity M.function)
      (extendAtInfinity M.function '' G) G :=
    ⟨fun p hp => hfic.isSmoothSphereAt M.image_open hp, hfimap,
      fun p hp => hfc.isSmoothSphereAt hG hp, hmap, hr, hl⟩
  have hfi : fi OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using hl _ hinf
  have hi : OnePoint.infty ∈ extendAtInfinity M.function '' G := ⟨_, hinf, rfl⟩
  have hL : MemLp w 2 (volume.restrict (physicalPlaneDomain G)) :=
    (hw.memLp_of_hasCompactSupport hws).restrict _
  obtain ⟨W, hW⟩ := sobolev_conformal_transport heq M.image_open hG hi hfi hfic hv hvs V
    (v := w) (fun x hx => by
      rw [planeInverseTransport_extendAtInfinity]
      exact hvalue (planeSphere x) hx) hL
  exact ⟨hw, hws, W, hW⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactHeightPullback ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem height_cutoff_constant_on_components (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    (T : ℝ → ℝ) (η : EuclideanPlane → ℝ)
    (hη : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), η x = 1)
    {p q : Sphere} (hp : p ∉ extendAtInfinity M.function '' G)
    (hq : q ∈ connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p) :
    sphereFromPlaneFunction (fun x => η x*T (H.height (complexPlaneCoordinates x))) p =
      sphereFromPlaneFunction (fun x => η x*T (H.height (complexPlaneCoordinates x))) q := by
  have hheight := M.height_constant_on_sphere_components hinf H hHz hp hq
  have hqout := connectedComponentIn_subset _ _ hq
  cases p using OnePoint.rec with
  | infty => exact (hp ⟨_, hinf, rfl⟩).elim
  | coe z =>
    cases q using OnePoint.rec with
    | infty => exact (hqout ⟨_, hinf, rfl⟩).elim
    | coe w =>
      have hz : complexPlaneCoordinates.symm z ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) := by
        simpa only [physicalPlaneDomain, mem_preimage, planeSphere, complexPlaneCoordinates.apply_symm_apply] using hp
      have hw : complexPlaneCoordinates.symm w ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) := by
        simpa only [physicalPlaneDomain, mem_preimage, planeSphere, complexPlaneCoordinates.apply_symm_apply, mem_compl_iff] using hqout
      simp only [sphereFromPlaneFunction_coe, hη _ hz, hη _ hw,
        complexPlaneCoordinates.apply_symm_apply, one_mul]
      exact congrArg T (by simpa only [finiteCoord_coe] using hheight)
 theorem compact_flattened_height_pullback (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    (O : Set ℝ) (hO : MeasurableSet O) (A : ℝ)
    (W : DeGiorgi.MemW1pWitness 2 (flattenValues O ∘ H.height ∘ complexPlaneCoordinates) (Metric.ball 0 A))
    (η : EuclideanPlane → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hηA : tsupport η ⊆ Metric.ball 0 A)
    (hηF : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), η x = 1) :
    let v := fun x => η x*flattenValues O (H.height (complexPlaneCoordinates x))
    let w := fun x => sphereFromPlaneFunction v (invFun M.projection (planeSphere x))
    Continuous w ∧ HasCompactSupport w ∧
      Nonempty (DeGiorgi.MemW1pWitness 2 w (physicalPlaneDomain G)) := by
  let v := fun x => η x*flattenValues O (H.height (complexPlaneCoordinates x))
  have hv : Continuous v := hη.continuous.mul
    ((flattenValues_lipschitz hO).continuous.comp (H.height.continuous.comp complexPlaneCoordinates.continuous))
  have hvs : HasCompactSupport v := hηs.mul_right
  obtain ⟨V⟩ := exists_global_compact_cutoff_witness Metric.isOpen_ball W.memW1p hη hηs hηA
  obtain ⟨hw, hws, Ww, _⟩ := M.compact_scalar_pullback hsard hsch hG hconn hinf hTD hv hvs V
    (fun p hp q hq => M.height_cutoff_constant_on_components hinf H hHz (flattenValues O) η hηF hp hq)
  exact ⟨hw, hws, ⟨Ww⟩⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ModelCompactHeightTrace ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem scalar_section_on_domain (M : CompactScalarModel G u)
    (v : EuclideanPlane → ℝ) {q : Sphere} (hq : q ∈ G) :
    sphereFromPlaneFunction v (invFun M.projection q) =
      sphereFromPlaneFunction v (extendAtInfinity M.function q) := by
  have hh : M.projection (invFun M.projection q) = q :=
    invFun_eq ⟨extendAtInfinity M.function q, M.projection_inverse q hq⟩
  exact congrArg (sphereFromPlaneFunction v)
    ((inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hh)
 theorem compact_height_trace (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ) (η : EuclideanPlane → ℝ)
    (hη : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), η x = 1)
    {q : ℂ} (hq : (q : Sphere) ∉ G) :
    sphereFromPlaneFunction (fun x => η x*T (H.height (complexPlaneCoordinates x)))
      (invFun M.projection (q : Sphere)) = T (M.heightSection H (q : Sphere)) := by
  obtain ⟨hp, hplane, _⟩ := M.section_target_complement hsard hsch hG hconn hinf hTD hq
  let p := invFun M.projection (q : Sphere)
  have hout : complexPlaneCoordinates.symm (finiteCoord p) ∉
      physicalPlaneDomain (extendAtInfinity M.function '' G) := by
    obtain ⟨x, hx, heq⟩ := hp
    have he : complexPlaneCoordinates.symm (finiteCoord p) = x := by
      rw [← heq, complexPlaneCoordinates.symm_apply_apply]
    simpa only [he, mem_compl_iff] using hx
  change sphereFromPlaneFunction _ p = _
  change planeSphere (complexPlaneCoordinates.symm (finiteCoord p)) = p at hplane
  conv_lhs => rw [← hplane]
  simp only [planeSphere, sphereFromPlaneFunction_coe,
    hη _ hout, one_mul, complexPlaneCoordinates.apply_symm_apply, heightSection]
  rfl
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.LipschitzTracePairs ===
section
open Set Function MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
 theorem lipschitz_plane_image_null {A : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {S : Set (ℝ × ℝ)} (hS : volume S = 0) :
    volume (A '' S) = 0 := by
  have h := hA.hausdorffMeasure_image_le (d := 2) (by norm_num) S
  simpa only [hausdorffMeasure_prod_real, hS, mul_zero, nonpos_iff_eq_zero] using h
 theorem coordinate_lipschitz_pair_null {X : Type*} {S : Set X} {u v : X → ℝ}
    (hz : volume ((fun x => (u x, v x)) '' S) = 0)
    {A B : ℝ → ℝ} {L M : ℝ≥0} (hA : LipschitzWith L A) (hB : LipschitzWith M B) :
    volume ((fun x => (A (u x), B (v x))) '' S) = 0 := by
  have hmap : LipschitzWith (max (L*1) (M*1))
      (fun p : ℝ × ℝ => (A p.1, B p.2)) :=
    (hA.comp LipschitzWith.prod_fst).prodMk (hB.comp LipschitzWith.prod_snd)
  have he : (fun x => (A (u x), B (v x))) '' S =
      (fun p : ℝ × ℝ => (A p.1, B p.2)) '' ((fun x => (u x, v x)) '' S) := by
    rw [image_image]
  rw [he]
  exact lipschitz_plane_image_null hmap hz
 theorem flattened_pair_null {X : Type*} {S : Set X} {u v : X → ℝ}
    (hz : volume ((fun x => (u x, v x)) '' S) = 0)
    {O P : Set ℝ} (hO : MeasurableSet O) (hP : MeasurableSet P) :
    volume ((fun x => (flattenValues O (u x), flattenValues P (v x))) '' S) = 0 :=
  coordinate_lipschitz_pair_null hz (flattenValues_lipschitz hO) (flattenValues_lipschitz hP)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SphereTracePairNull ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem sphere_trace_pair_null_of_plane {G : Set Sphere}
    (hinf : OnePoint.infty ∈ G) (a b : Sphere → ℝ)
    (h : volume ((fun z : ℂ => (a (z : Sphere),b (z : Sphere))) ''
      {z : ℂ | (z : Sphere) ∉ G}) = 0) :
    volume ((fun z => (a z,b z)) '' Gᶜ) = 0 := by
  apply measure_mono_null (t := (fun z : ℂ => (a (z : Sphere),b (z : Sphere))) ''
    {z : ℂ | (z : Sphere) ∉ G}) ?_ h
  rintro _ ⟨z, hz, rfl⟩
  cases z using OnePoint.rec with
  | infty => exact (hz hinf).elim
  | coe z => exact ⟨z,hz,rfl⟩
 theorem plane_trace_pair_null_of_sphere {G : Set Sphere} (a b : Sphere → ℝ)
    (h : volume ((fun z => (a z,b z)) '' Gᶜ) = 0) :
    volume ((fun z : ℂ => (a (z : Sphere),b (z : Sphere))) ''
      {z : ℂ | (z : Sphere) ∉ G}) = 0 :=
  measure_mono_null (by rintro _ ⟨z,hz,rfl⟩; exact ⟨(z : Sphere),hz,rfl⟩) h
 theorem sphereFromPlaneFunction_flatten (O : Set ℝ) (u : EuclideanPlane → ℝ) (p : Sphere) :
    sphereFromPlaneFunction (flattenValues O ∘ u) p = flattenValues O (sphereFromPlaneFunction u p) := by
  cases p using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction, flattenValues_zero]
  | coe z => simp only [sphereFromPlaneFunction_coe, Function.comp_apply]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AppendedScalarPairs ===
section
open Set Function MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem trace_pair_null_symm {X : Type*} {S : Set X} {u v : X → ℝ}
    (h : volume ((fun x => (u x, v x)) '' S) = 0) :
    volume ((fun x => (v x, u x)) '' S) = 0 := by
  have he : (fun x : ℝ × ℝ => (x.2,x.1)) = Prod.swap := by
    funext x
    cases x
    rfl
  have hs : LipschitzWith (1 : ℝ≥0) (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    rw [← he]
    simpa only [max_self] using (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).prodMk LipschitzWith.prod_fst
  have hh := lipschitz_plane_image_null hs h
  simpa only [image_image, Function.comp_def, Prod.swap_prod_mk] using hh
 public def appendScalarPair {X : Type*} {m : ℕ} (u : Fin m → X → ℝ) (p q : X → ℝ) :
    Fin (m+2) → X → ℝ := Fin.cases q (Fin.cases p u)
 theorem appendScalarPair_pair_null {X : Type*} {S : Set X} {m : ℕ}
    (u : Fin m → X → ℝ) (p q : X → ℝ)
    (hu : ∀ i j, i ≠ j → volume ((fun x => (u i x,u j x)) '' S) = 0)
    (hp : ∀ i, volume ((fun x => (u i x,p x)) '' S) = 0)
    (hq : ∀ i, volume ((fun x => (u i x,q x)) '' S) = 0)
    (hqp : volume ((fun x => (q x,p x)) '' S) = 0) :
    ∀ i j, i ≠ j → volume ((fun x =>
      (appendScalarPair u p q i x,appendScalarPair u p q j x)) '' S) = 0 := by
  intro i j hij
  refine Fin.cases ?_ (fun a => ?_) i hij
  · refine Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j
    refine Fin.cases ?_ (fun k => ?_) b
    · exact hqp
    · exact trace_pair_null_symm (hq k)
  · refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
    · refine Fin.cases ?_ (fun k => ?_) a
      · exact trace_pair_null_symm hqp
      · exact hq k
    · refine Fin.cases ?_ (fun k => ?_) a hab
      · refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) b
        exact trace_pair_null_symm (hp l)
      · refine Fin.cases (fun _ => ?_) (fun l h => ?_) b
        · exact hp k
        · exact hu k l (fun he => h (congrArg (fun n => n.succ.succ) he))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableConstantPairs ===
section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem pair_null_of_countable_constant_cover
    {X : Type*} {T : Set X} (S : ℕ → Set X) (u v w : X → ℝ)
    (hold : volume ((fun x => (u x, v x)) '' T) = 0)
    (hsame : ∀ x ∈ T, x ∉ ⋃ n, S n → w x = v x)
    (hconstant : ∀ n, ∃ a : ℝ, ∀ x ∈ T ∩ S n, u x = a) :
    volume ((fun x => (u x, w x)) '' T) = 0 := by
  choose a ha using hconstant
  have hline (n : ℕ) : volume (({a n} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    change (volume.prod volume) _ = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hunion : volume (⋃ n, ({a n} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 :=
    measure_iUnion_null hline
  apply measure_mono_null (t := ((fun x => (u x, v x)) '' T) ∪
    ⋃ n, ({a n} : Set ℝ) ×ˢ (univ : Set ℝ)) ?_ (measure_union_null hold hunion)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hs : x ∈ ⋃ n, S n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    exact Or.inr (mem_iUnion.mpr ⟨n, by simp only [mem_prod, mem_singleton_iff, mem_univ, and_true]; exact ha n x ⟨hx, hn⟩⟩)
  · exact Or.inl ⟨x, hx, by simp only [hsame x hx hs]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PriorityTracePairs ===
section
open Set Function MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem priorityInfiniteValue_eq_outside_support
    {X : Type*} (χ : ℕ → X → ℝ) (c : ℕ → ℝ) (v : X → ℝ)
    {x : X} (hx : x ∉ ⋃ n, support (χ n)) :
    priorityInfiniteValue (fun n => χ n x) c (v x) = v x := by
  have hzero (n : ℕ) : χ n x = 0 := by
    by_contra hh
    exact hx (mem_iUnion.mpr ⟨n, hh⟩)
  simp only [priorityInfiniteValue, priorityWeight, hzero, zero_mul, tsum_zero,
    sub_zero, one_mul, add_zero]
 theorem priority_trace_pair_null
    {X : Type*} {T : Set X} (χ : ℕ → X → ℝ) (c : ℕ → ℝ) (u v : X → ℝ)
    (hold : volume ((fun x => (u x, v x)) '' T) = 0)
    (hconstant : ∀ n, ∃ a : ℝ, ∀ x ∈ T ∩ support (χ n), u x = a) :
    volume ((fun x => (u x, priorityInfiniteValue (fun n => χ n x) c (v x))) '' T) = 0 := by
  apply pair_null_of_countable_constant_cover (fun n => support (χ n)) u v
    (fun x => priorityInfiniteValue (fun n => χ n x) c (v x)) hold
    (fun x _ hx => priorityInfiniteValue_eq_outside_support χ c v hx) hconstant
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelPriorityPairs ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem flattened_priority_trace_pairs (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0)
    (O : Fin m → Set ℝ) (hO : ∀ i, MeasurableSet (O i))
    (V : Set ℝ) (hV : MeasurableSet V) (χ : ℕ → ℂ → ℝ) (c : ℕ → ℝ)
    (hOld : ∀ i n, ∃ a : ℝ, ∀ q ∈ {q : ℂ | (q : Sphere) ∉ G} ∩ support (χ n),
      flattenValues (O i) (sphereFromPlaneFunction (u i) (q : Sphere)) = a)
    (hHeight : ∀ n, ∃ a : ℝ, ∀ q ∈ {q : ℂ | (q : Sphere) ∉ G} ∩ support (χ n),
      flattenValues V (M.heightSection H (q : Sphere)) = a) :
    let B := {q : ℂ | (q : Sphere) ∉ G}
    let U := fun (i : Fin m) (q : ℂ) => flattenValues (O i) (sphereFromPlaneFunction (u i) (q : Sphere))
    let Q := fun q : ℂ => flattenValues V (M.heightSection H (q : Sphere))
    let P := fun q : ℂ => priorityInfiniteValue (fun n => χ n q) c (M.horizontalSection (q : Sphere))
    (∀ i, volume ((fun q => (U i q, Q q)) '' B) = 0 ∧
      volume ((fun q => (U i q, P q)) '' B) = 0) ∧
      volume ((fun q => (Q q, P q)) '' B) = 0 := by
  constructor
  · intro i
    obtain ⟨hh, hx⟩ := M.source_height_trace_pairs hsard hsch hcoarea
      hG hconn hinf hTD hu hs H hHz i
    constructor
    · exact coordinate_lipschitz_pair_null hh
        (flattenValues_lipschitz (hO i)) (flattenValues_lipschitz hV)
    · apply priority_trace_pair_null χ c _ _
        (coordinate_lipschitz_pair_null hx (flattenValues_lipschitz (hO i)) LipschitzWith.id)
      exact hOld i
  · apply priority_trace_pair_null χ c _ _
      (coordinate_lipschitz_pair_null
        (M.source_height_horizontal_pair hsard hsch hcoarea hG hconn hinf hTD H hHz)
        (flattenValues_lipschitz hV) LipschitzWith.id)
    exact hHeight
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelAppendedPairs ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public def compactHeightSource (M : CompactScalarModel G u) {R d : ℝ}
    (H : ControlledHeight R d) (T : ℝ → ℝ) (η : EuclideanPlane → ℝ) : EuclideanPlane → ℝ :=
  fun x => sphereFromPlaneFunction (fun y => η y*T (H.height (complexPlaneCoordinates y)))
    (invFun M.projection (planeSphere x))
 public def compactPrioritySource (M : CompactScalarModel G u)
    (χ : ℕ → ℂ → ℝ) (c : ℕ → ℝ) (η : ℂ → ℝ) : EuclideanPlane → ℝ :=
  fun x => η (complexPlaneCoordinates x)*priorityInfiniteValue
    (fun n => χ n (complexPlaneCoordinates x)) c
    (M.horizontalSection (complexPlaneCoordinates x : Sphere))
 theorem compact_appended_trace_pairs (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hpairs : ∀ i j, i ≠ j → volume ((fun p =>
      (sphereFromPlaneFunction (u i) p,sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0)
    (O : Fin m → Set ℝ) (hO : ∀ i, MeasurableSet (O i))
    (V : Set ℝ) (hV : MeasurableSet V) (χ : ℕ → ℂ → ℝ) (c : ℕ → ℝ)
    (hOld : ∀ i n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (χ n),
      flattenValues (O i) (sphereFromPlaneFunction (u i) (z : Sphere)) = a)
    (hHeight : ∀ n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (χ n),
      flattenValues V (M.heightSection H (z : Sphere)) = a)
    (η : ℂ → ℝ) (hη : ∀ z : ℂ, (z : Sphere) ∉ G → η z = 1)
    (θ : EuclideanPlane → ℝ)
    (hθ : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), θ x = 1) :
    let t := appendScalarPair (fun i => flattenValues (O i) ∘ u i)
      (M.compactPrioritySource χ c η) (M.compactHeightSource H (flattenValues V) θ)
    ∀ i j, i ≠ j → volume ((fun p =>
      (sphereFromPlaneFunction (t i) p,sphereFromPlaneFunction (t j) p)) '' Gᶜ) = 0 := by
  dsimp only
  let uf := fun i => flattenValues (O i) ∘ u i
  let p := M.compactPrioritySource χ c η
  let q := M.compactHeightSource H (flattenValues V) θ
  have heq (z : ℂ) (hz : (z : Sphere) ∉ G) :
      sphereFromPlaneFunction q (z : Sphere) = flattenValues V (M.heightSection H (z : Sphere)) := by
    simpa only [q, compactHeightSource, sphereFromPlaneFunction_coe, planeSphere,
      complexPlaneCoordinates.apply_symm_apply] using
      M.compact_height_trace hsard hsch hG hconn hinf hTD H (flattenValues V) θ hθ hz
  have hep (z : ℂ) (hz : (z : Sphere) ∉ G) :
      sphereFromPlaneFunction p (z : Sphere) = priorityInfiniteValue (fun n => χ n z) c
        (M.horizontalSection (z : Sphere)) := by
    simp only [p, compactPrioritySource, sphereFromPlaneFunction_coe,
      complexPlaneCoordinates.apply_symm_apply, hη z hz, one_mul]
  obtain ⟨hnew, hqp⟩ := M.flattened_priority_trace_pairs hsard hsch hcoarea
    hG hconn hinf hTD hu hs H hHz O hO V hV χ c hOld hHeight
  have hold (i j : Fin m) (hij : i ≠ j) : volume ((fun z =>
      (sphereFromPlaneFunction (uf i) z,sphereFromPlaneFunction (uf j) z)) '' Gᶜ) = 0 := by
    simpa only [uf, sphereFromPlaneFunction_flatten] using
      flattened_pair_null (hpairs i j hij) (hO i) (hO j)
  have hq (i : Fin m) : volume ((fun z =>
      (sphereFromPlaneFunction (uf i) z,sphereFromPlaneFunction q z)) '' Gᶜ) = 0 := by
    apply sphere_trace_pair_null_of_plane hinf
    convert (hnew i).1 using 1
    congr 1
    apply image_congr
    intro z hz
    simp only [uf, sphereFromPlaneFunction_flatten, heq z hz]
  have hp (i : Fin m) : volume ((fun z =>
      (sphereFromPlaneFunction (uf i) z,sphereFromPlaneFunction p z)) '' Gᶜ) = 0 := by
    apply sphere_trace_pair_null_of_plane hinf
    convert (hnew i).2 using 1
    congr 1
    apply image_congr
    intro z hz
    simp only [uf, sphereFromPlaneFunction_flatten, hep z hz]
  have hqp' : volume ((fun z => (sphereFromPlaneFunction q z,sphereFromPlaneFunction p z)) '' Gᶜ) = 0 := by
    apply sphere_trace_pair_null_of_plane hinf
    convert hqp using 1
    congr 1
    apply image_congr
    intro z hz
    simp only [heq z hz, hep z hz]
  have ha := appendScalarPair_pair_null (fun i => sphereFromPlaneFunction (uf i))
    (sphereFromPlaneFunction p) (sphereFromPlaneFunction q) hold hp hq hqp'
  intro i j hij
  convert ha i j hij using 1
  congr 1
  apply image_congr
  intro z _
  have hc (k : Fin (m+2)) : sphereFromPlaneFunction (appendScalarPair uf p q k) z =
      appendScalarPair (fun i => sphereFromPlaneFunction (uf i))
        (sphereFromPlaneFunction p) (sphereFromPlaneFunction q) k z := by
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun _ => rfl) l
  exact congrArg₂ Prod.mk (hc i) (hc j)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactCutoffEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem compact_cutoff_energy_bound {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUf : volume U ≠ ∞) {u η : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 u U)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hs : HasCompactSupport η) (hsub : tsupport η ⊆ U)
    {C₀ C₁ e : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (he : 0 ≤ e)
    (hηb : ∀ x, |η x| ≤ C₀) (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hub : ∀ x ∈ U, |u x| ≤ e) :
    ∃ V : DeGiorgi.MemW1pWitness 2 (fun x => η x*u x) univ,
      (∫ x, ‖V.weakGrad x‖^2) ≤
        2*C₀^2*(∫ x in U, ‖W.weakGrad x‖^2)+4*C₁^2*e^2*(volume U).toReal := by
  let J := W.mul_smooth_bounded_p (by norm_num) hU hη hC₀ hC₁ hηb hηd
  obtain ⟨V⟩ := exists_global_compact_cutoff_witness hU W.memW1p hη hs hsub
  have hVG := (V.restrict hU (subset_univ U)).ae_eq hU J
  change V.weakGrad =ᵐ[volume.restrict U] J.weakGrad at hVG
  have hparts (x : EuclideanPlane) (i : Fin 2) :
      J.weakGrad x i = η x*W.weakGrad x i+fderiv ℝ η x (EuclideanSpace.single i 1)*u x := by
    simp only [J, DeGiorgi.MemW1pWitness.mul_smooth_bounded_p, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  have hd (x : EuclideanPlane) (i : Fin 2) :
      |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ C₁ := by
    have hh := (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i 1)
    have hh' : |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ η x‖ := by
      simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] using hh
    exact hh'.trans (hηd x)
  have hbound : ∀ x ∈ U, ‖J.weakGrad x‖^2 ≤
      2*C₀^2*‖W.weakGrad x‖^2+4*C₁^2*e^2 := by
    intro x hx
    rw [plane_norm_sq, hparts x 0, hparts x 1, plane_norm_sq]
    exact cutoff_gradient_square_bound hC₀ hC₁ he (hηb x) (hub x hx) (hd x 0) (hd x 1)
  have hz : ∀ᵐ x ∂volume, x ∉ U → ‖V.weakGrad x‖^2 = 0 := by
    filter_upwards [compact_weakGradient_zero_off V 0, compact_weakGradient_zero_off V 1] with x h0 h1 hx
    have hx' : x ∉ tsupport (fun x => η x*u x) := fun h => hx (hsub (tsupport_mul_subset_left h))
    rw [plane_norm_sq, h0 hx', h1 hx']
    norm_num
  have hJi := J.weakGrad_norm_memLp.integrable_sq
  have hWi := W.weakGrad_norm_memLp.integrable_sq
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf
  have hci : Integrable (fun _ : EuclideanPlane => 4*C₁^2*e^2) (volume.restrict U) := integrable_const _
  refine ⟨V, ?_⟩
  calc
    _ = ∫ x in U, ‖V.weakGrad x‖^2 := (setIntegral_eq_integral_of_ae_compl_eq_zero hz).symm
    _ = ∫ x in U, ‖J.weakGrad x‖^2 := integral_congr_ae (hVG.mono (fun _ hx => congrArg (fun z : EuclideanPlane => ‖z‖^2) hx))
    _ ≤ ∫ x in U, 2*C₀^2*‖W.weakGrad x‖^2+4*C₁^2*e^2 :=
      integral_mono_ae hJi ((hWi.const_mul _).add hci)
        ((ae_restrict_mem hU.measurableSet).mono fun x hx => hbound x hx)
    _ = _ := by
      rw [integral_add (hWi.const_mul _) hci, integral_const_mul, integral_const]
      simp only [Measure.restrict_apply_univ, Measure.real, smul_eq_mul]
      ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalHeightDifference ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def subtractSobolevWitness {U : Set EuclideanPlane} {u v : EuclideanPlane → ℝ}
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U) :
    DeGiorgi.MemW1pWitness 2 (fun x => u x-v x) U :=
  (Wu.add (Wv.smul (-1))).congr_ae (Eventually.of_forall (fun x => by ring))
 theorem subtractSobolevWitness_gradient {U : Set EuclideanPlane} {u v : EuclideanPlane → ℝ}
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U) (x : EuclideanPlane) :
    (subtractSobolevWitness Wu Wv).weakGrad x = Wu.weakGrad x-Wv.weakGrad x := by
  simp only [subtractSobolevWitness, DeGiorgi.MemW1pWitness.congr_ae,
    DeGiorgi.MemW1pWitness.add, DeGiorgi.MemW1pWitness.smul, neg_one_smul, sub_eq_add_neg]
 public def verticalLocalWitness (A : ℝ) :
    DeGiorgi.MemW1pWitness 2 (fun x : EuclideanPlane => x 1) (ball 0 A) where
  memLp := continuous_memLp_ball verticalLinear.continuous A
  weakGrad := fun _ => EuclideanSpace.single (1 : Fin 2) 1
  weakGrad_component_memLp := by
    intro i
    let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) A)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact memLp_const _
  isWeakGrad := by
    intro i
    have h := weakPartial_of_smooth_on (U := ball (0 : EuclideanPlane) A) isOpen_ball verticalLinear.contDiff.contDiffOn i
    convert h using 1
    · funext x
      fin_cases i <;> simp [ContinuousLinearMap.fderiv, verticalLinear_apply]
    · rfl
 theorem ControlledHeight.compact_flattened_error_energy {R d : ℝ} (H : ControlledHeight R d)
    (A : ℝ) (T : ℝ → ℝ)
    (W : DeGiorgi.MemW1pWitness 2 (fun x => T (H.height (complexPlaneCoordinates x))) (ball 0 A))
    {ε δ ζ C₀ C₁ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (he : (∫⁻ x in ball 0 A,
      ENNReal.ofReal (‖W.weakGrad x-heightLimitGradient H.error₀ H.error₁ x‖^2)) < ENNReal.ofReal ε)
    (hT : ∀ t, |T t-t| ≤ ζ)
    (hclose : ∀ x ∈ ball (0 : EuclideanPlane) A,
      |H.height (complexPlaneCoordinates x)-x 1| ≤ δ)
    (η : EuclideanPlane → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : HasCompactSupport η) (hsub : tsupport η ⊆ ball 0 A)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hηb : ∀ x, |η x| ≤ C₀) (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    ∃ V : DeGiorgi.MemW1pWitness 2
        (fun x => η x*(T (H.height (complexPlaneCoordinates x))-x 1)) univ,
      (∫ x, ‖V.weakGrad x‖^2) ≤
        2*C₀^2*(2*ε+4*Real.pi*d)+4*C₁^2*(ζ+δ)^2*(volume (ball (0 : EuclideanPlane) A)).toReal := by
  let E := subtractSobolevWitness W (verticalLocalWitness A)
  have hbound : ∀ x ∈ ball (0 : EuclideanPlane) A,
      |T (H.height (complexPlaneCoordinates x))-x 1| ≤ ζ+δ := by
    intro x hx
    calc
      _ ≤ |T (H.height (complexPlaneCoordinates x))-H.height (complexPlaneCoordinates x)|+
          |H.height (complexPlaneCoordinates x)-x 1| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hT _) (hclose x hx)
  obtain ⟨V, hV⟩ := compact_cutoff_energy_bound isOpen_ball measure_ball_lt_top.ne E hη hs hsub
    hC₀ hC₁ (add_nonneg hζ hδ) hηb hηd hbound
  have hE : (∫ x in ball 0 A, ‖E.weakGrad x‖^2) < 2*ε+4*Real.pi*d := by
    convert H.flattened_energy_error A W hε he using 1
    congr 1
    funext x
    rw [subtractSobolevWitness_gradient]
    rfl
  refine ⟨V, hV.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left hE.le (show 0 ≤ 2*C₀^2 by positivity)
  exact add_le_add hm le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TargetArea ===
section
open MeasureTheory Metric Set Function Bornology
open scoped ENNReal
namespace CircleDomainRigidity
public def ExteriorOmittedAreaBound (f : ℂ → ℂ) (R : ℝ) : Prop :=
  volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi * R ^ 2)
theorem integral_norm_deriv_sq_eq_image_area {f : ℂ → ℂ} {U : Set ℂ}
    (hU : MeasurableSet U) (hf : ∀ z ∈ U, DifferentiableAt ℂ f z)
    (hinj : InjOn f U) :
    (∫ z in U, ‖deriv f z‖ ^ 2) = (volume (f '' U)).toReal := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hL : ∀ z ∈ U, HasFDerivWithinAt f (L z) U z :=
    fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet (z : ℂ) : (L z).det = ‖deriv f z‖ ^ 2 := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hU hL hinj
    (fun _ : ℂ => (1 : ℝ))
  simpa [hdet, measureReal_def] using h.symm
theorem integrable_norm_deriv_sq_of_image_area_finite {f : ℂ → ℂ} {U : Set ℂ}
    (hU : MeasurableSet U) (hf : ∀ z ∈ U, DifferentiableAt ℂ f z)
    (hinj : InjOn f U) (hfinite : volume (f '' U) ≠ ∞) :
    Integrable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict U) := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hL : ∀ z ∈ U, HasFDerivWithinAt f (L z) U z :=
    fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet (z : ℂ) : (L z).det = ‖deriv f z‖ ^ 2 := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  have h1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (f '' U) volume :=
    integrableOn_const hfinite
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hU hL hinj (fun _ : ℂ => (1 : ℝ))).mp h1
  simpa [hdet, IntegrableOn] using h
theorem targetArea_of_exterior_area_bound {ι : Type*} [Countable ι]
    {f : ℂ → ℂ} {D : Set ℂ} (centers : ι → ℂ) (s : ι → ℝ) (R : ℝ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hinj : InjOn f D)
    (hExterior : (closedBall (0 : ℂ) R)ᶜ ⊆ D)
    (hs : ∀ j, 0 ≤ s j)
    (hpair : Pairwise (Disjoint on fun j => ball (centers j) (s j)))
    (hdisj : ∀ j, Disjoint (f '' D) (ball (centers j) (s j)))
    (harea : ExteriorOmittedAreaBound f R) :
    Summable (fun j => s j ^ 2) ∧
    Integrable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict (D ∩ ball 0 R)) ∧
    (∫ z in D ∩ ball 0 R, ‖deriv f z‖ ^ 2) +
      Real.pi * (∑' j, s j ^ 2) ≤ Real.pi * R ^ 2 := by
  let U := D ∩ ball (0 : ℂ) R
  let O := (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ
  have hU : IsOpen U := hD.inter isOpen_ball
  have hUinD : U ⊆ D := inter_subset_left
  have hUO : f '' U ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hwz : w = z := hinj (hExterior hw) hz.1 heq
    exact hw (hwz ▸ ball_subset_closedBall hz.2)
  have hdiskO : ∀ j, ball (centers j) (s j) ⊆ O := by
    intro j z hz ⟨w, hw, heq⟩
    exact Set.disjoint_left.mp (hdisj j) ⟨w, hExterior hw, heq⟩ hz
  have hdisjU : ∀ j, Disjoint (f '' U) (ball (centers j) (s j)) :=
    fun j => (hdisj j).mono_left (image_mono hUinD)
  have hbound : volume (f '' U) + ∑' j, volume (ball (centers j) (s j)) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) :=
    (measure_source_add_disks_le volume (fun j => ball (centers j) (s j))
      (fun _ => measurableSet_ball) hpair hdisjU hUO hdiskO).trans harea
  have htotalFinite : volume (f '' U) + ∑' j, volume (ball (centers j) (s j)) < ∞ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have himageFinite : volume (f '' U) ≠ ∞ :=
    ne_of_lt ((le_add_right le_rfl).trans_lt htotalFinite)
  have hsumFinite : (∑' j, volume (ball (centers j) (s j))) ≠ ∞ :=
    ne_of_lt ((le_add_left le_rfl).trans_lt htotalFinite)
  have hsSum : Summable (fun j => s j ^ 2) := by
    have hsum := (ENNReal.summable_toReal hsumFinite).congr
      (fun j => real_volume_ball (centers j) (hs j))
    exact (summable_mul_left_iff Real.pi_ne_zero).mp hsum
  have hdiff : ∀ z ∈ U, DifferentiableAt ℂ f z :=
    fun z hz => (hf z hz.1).differentiableAt (hD.mem_nhds hz.1)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_add himageFinite hsumFinite,
    ENNReal.tsum_toReal_eq (fun _ => ne_of_lt measure_ball_lt_top),
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg R))] at hreal
  have hsumEq : (∑' j, (volume (ball (centers j) (s j))).toReal) =
      Real.pi * (∑' j, s j ^ 2) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun j => real_volume_ball (centers j) (hs j))
  rw [hsumEq, ← integral_norm_deriv_sq_eq_image_area hU.measurableSet hdiff
    (hinj.mono hUinD)] at hreal
  exact ⟨hsSum, integrable_norm_deriv_sq_of_image_area_finite hU.measurableSet hdiff
    (hinj.mono hUinD) himageFinite, hreal⟩
theorem integrable_norm_deriv_of_sq {f : ℂ → ℂ} {D U : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hU : MeasurableSet U) (hbU : IsBounded U) (hUD : U ⊆ D)
    (hsq : Integrable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict U)) :
    Integrable (fun z => ‖deriv f z‖) (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  have hm : AEStronglyMeasurable (fun z => ‖deriv f z‖) (volume.restrict U) :=
    ((hf.deriv hD).continuousOn.norm.mono hUD).aestronglyMeasurable hU
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((memLp_two_iff_integrable_sq hm).mpr hsq)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelLocalEnergy ===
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
 theorem projection_bounded_lifts (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {S : Set ℂ} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Sphere,
      M.projection p ∈ ((↑) : ℂ → Sphere) '' S → ‖finiteCoord p‖ ≤ K := by
  let C := M.projection ⁻¹' (((↑) : ℂ → Sphere) '' S)
  have hC : IsCompact C :=
    ((hS.image OnePoint.continuous_coe).isClosed.preimage M.projection_continuous).isCompact
  have hno : OnePoint.infty ∉ C := by
    have hi : M.projection OnePoint.infty = OnePoint.infty := by
      simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z (hz.trans hi)
  obtain ⟨K, hK⟩ := (hC.image_of_continuousOn
    (continuousOn_finiteCoord_of_avoids_infty hno)).isBounded.exists_norm_le
  exact ⟨max K 0, le_max_right _ _, fun p hp => (hK _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
 theorem function_bounded_on_source_ball (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, (z : Sphere) ∈ G → z ∈ ball 0 R → ‖M.function z‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := M.projection_bounded_lifts hinf (isCompact_closedBall (0 : ℂ) R)
  refine ⟨K, hK, fun z hzG hz => ?_⟩
  have hp : M.projection ((M.function z : ℂ) : Sphere) ∈
      ((↑) : ℂ → Sphere) '' closedBall 0 R := by
    have hi := M.projection_inverse (z : Sphere) hzG
    simp only [extendAtInfinity_coe] at hi
    rw [hi]
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  simpa only [finiteCoord_coe] using hb (M.function z : Sphere) hp
 theorem derivative_energy_on_source_ball (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    Integrable (fun z => ‖deriv M.function z‖^2)
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) := by
  let U : Set ℂ := {z | (z : Sphere) ∈ G} ∩ ball 0 R
  have hU : IsOpen U := (hG.preimage OnePoint.continuous_coe).inter isOpen_ball
  obtain ⟨K, _, hK⟩ := M.function_bounded_on_source_ball hinf R
  have hsub : M.function '' U ⊆ closedBall 0 K := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using hK z hz.1 hz.2
  apply integrable_norm_deriv_sq_of_image_area_finite hU.measurableSet
    (fun z hz => finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz.1))
    (fun z hz w hw he => ?_)
    (((isBounded_closedBall (x := (0 : ℂ)) (r := K)).subset hsub).measure_lt_top.ne)
  apply OnePoint.coe_injective
  apply M.conformal.bijOn.injOn hz.1 hw.1
  simpa only [extendAtInfinity_coe] using congrArg ((↑) : ℂ → Sphere) he
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ModelCompactTransport ===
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
 theorem source_bounded_over_compact_target (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {K : Set EuclideanPlane} (hK : IsCompact K) :
    ∃ R ≥ 0, ∀ z : ℂ, (z : Sphere) ∈ G →
      complexPlaneCoordinates.symm (M.function z) ∈ K → ‖z‖ ≤ R := by
  let C := M.projection '' (planeSphere '' K)
  have hC : IsCompact C := (hK.image continuous_planeSphere).image M.projection_continuous
  have hno : OnePoint.infty ∉ C := by
    rintro ⟨p, ⟨x, hx, rfl⟩, hp⟩
    have hh : planeSphere x = OnePoint.infty :=
      (inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hinf).mp
        (by simpa only [extendAtInfinity_infty] using hp)
    exact OnePoint.coe_ne_infty (complexPlaneCoordinates x) hh
  obtain ⟨R, hR⟩ := (hC.image_of_continuousOn
    (continuousOn_finiteCoord_of_avoids_infty hno)).isBounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, fun z hz hk => ?_⟩
  apply (hR z ?_).trans (le_max_left _ _)
  refine ⟨(z : Sphere), ?_, by simp only [finiteCoord_coe]⟩
  refine ⟨(M.function z : Sphere), ?_, ?_⟩
  · exact ⟨_, hk, by simp only [planeSphere, complexPlaneCoordinates.apply_symm_apply]⟩
  · simpa only [extendAtInfinity_coe] using M.projection_inverse _ hz
 theorem compact_target_pullback_memLp (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {v : EuclideanPlane → ℝ} (hv : Continuous v) (hs : HasCompactSupport v) :
    MemLp (planeInverseTransport (extendAtInfinity M.function) v) 2
      (volume.restrict (physicalPlaneDomain G)) := by
  let w := planeInverseTransport (extendAtInfinity M.function) v
  have hw (x : EuclideanPlane) : w x = v (complexPlaneCoordinates.symm
      (M.function (complexPlaneCoordinates x))) := by
    change planeInverseTransport (extendAtInfinity M.function) v x = _
    rw [planeInverseTransport_extendAtInfinity]
    simp only [planeSphere, extendAtInfinity_coe, sphereFromPlaneFunction_coe]
  have hD : IsOpen {z : ℂ | (z : Sphere) ∈ G} := hG.preimage OnePoint.continuous_coe
  have hf : ContinuousOn M.function {z : ℂ | (z : Sphere) ∈ G} :=
    (show DifferentiableOn ℂ M.function _ from fun z hz =>
      (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt).continuousOn
  have hc : ContinuousOn w (physicalPlaneDomain G) := by
    have hh := (hv.comp complexPlaneCoordinates.symm.continuous).continuousOn.comp
      (hf.comp complexPlaneCoordinates.continuous.continuousOn (fun _ hx => hx)) (mapsTo_univ _ _)
    exact hh.congr (fun x _ => hw x)
  obtain ⟨R, _, hR⟩ := M.source_bounded_over_compact_target hinf hs.isCompact
  obtain ⟨B, hB⟩ := hv.bounded_above_of_compact_support hs
  have hI : MemLp ((closedBall (0 : EuclideanPlane) R).indicator (fun _ => B)) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall B
      (Or.inr (measure_closedBall_lt_top.ne))
  apply (hI.restrict _).of_le (hc.aestronglyMeasurable (isOpen_physicalPlaneDomain hG).measurableSet)
  filter_upwards [ae_restrict_mem (isOpen_physicalPlaneDomain hG).measurableSet] with x hx
  by_cases hxs : complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x)) ∈ tsupport v
  · have hxR : x ∈ closedBall (0 : EuclideanPlane) R := by
      rw [mem_closedBall_zero_iff]
      simpa only [complexPlaneCoordinates_norm] using hR _ hx hxs
    rw [indicator_of_mem hxR, hw]
    exact (hB _).trans (le_abs_self B)
  · rw [hw, image_eq_zero_of_notMem_tsupport hxs, norm_zero]
    exact norm_nonneg _
 theorem compact_target_pullback_energy (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {v : EuclideanPlane → ℝ} (hv : Continuous v) (hs : HasCompactSupport v)
    (V : DeGiorgi.MemW1pWitness 2 v univ) :
    ∃ W : DeGiorgi.MemW1pWitness 2
        (planeInverseTransport (extendAtInfinity M.function) v) (physicalPlaneDomain G),
      (∫ x in physicalPlaneDomain G, W.weakGrad x 0^2+W.weakGrad x 1^2) ≤
        ∫ x in physicalPlaneDomain (extendAtInfinity M.function '' G),
          V.weakGrad x 0^2+V.weakGrad x 1^2 := by
  obtain ⟨hfc, hmap, fi, hfic, hfimap, hl, hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence fi (extendAtInfinity M.function)
      (extendAtInfinity M.function '' G) G :=
    ⟨fun p hp => hfic.isSmoothSphereAt M.image_open hp, hfimap,
      fun p hp => hfc.isSmoothSphereAt hG hp, hmap, hr, hl⟩
  have hfi : fi OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using hl _ hinf
  exact sobolev_conformal_transport heq M.image_open hG ⟨_, hinf, rfl⟩ hfi hfic hv hs V
    (fun _ _ => rfl) (M.compact_target_pullback_memLp hG hinf hv hs)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelHeightErrorTransport ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_height_error_transport (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d : ℝ} (H : ControlledHeight R d) (A : ℝ) (T : ℝ → ℝ) (hTc : Continuous T)
    (W : DeGiorgi.MemW1pWitness 2 (fun x => T (H.height (complexPlaneCoordinates x))) (ball 0 A))
    {ε δ ζ C₀ C₁ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (he : (∫⁻ x in ball 0 A,
      ENNReal.ofReal (‖W.weakGrad x-heightLimitGradient H.error₀ H.error₁ x‖^2)) < ENNReal.ofReal ε)
    (hT : ∀ t, |T t-t| ≤ ζ)
    (hclose : ∀ x ∈ ball (0 : EuclideanPlane) A,
      |H.height (complexPlaneCoordinates x)-x 1| ≤ δ)
    (η : EuclideanPlane → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : HasCompactSupport η) (hsub : tsupport η ⊆ ball 0 A)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hηb : ∀ x, |η x| ≤ C₀) (hηd : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁) :
    let v := fun x => η x*(T (H.height (complexPlaneCoordinates x))-x 1)
    ∃ E : DeGiorgi.MemW1pWitness 2
        (planeInverseTransport (extendAtInfinity M.function) v) (physicalPlaneDomain G),
      (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) ≤
        2*C₀^2*(2*ε+4*Real.pi*d)+4*C₁^2*(ζ+δ)^2*(volume (ball (0 : EuclideanPlane) A)).toReal := by
  obtain ⟨V, hV⟩ := H.compact_flattened_error_energy A T W hε hδ hζ he hT hclose
    η hη hs hsub hC₀ hC₁ hηb hηd
  have hc : Continuous (fun x => η x*(T (H.height (complexPlaneCoordinates x))-x 1)) :=
    hη.continuous.mul ((hTc.comp (H.height.continuous.comp complexPlaneCoordinates.continuous)).sub
      verticalLinear.continuous)
  obtain ⟨E, hE⟩ := M.compact_target_pullback_energy hG hinf hc hs.mul_right V
  refine ⟨E, hE.trans (le_trans ?_ hV)⟩
  have hi : Integrable (fun x => ‖V.weakGrad x‖^2) volume := by
    simpa only [Measure.restrict_univ] using V.weakGrad_norm_memLp.integrable_sq
  have htarget := setIntegral_le_integral hi (Eventually.of_forall (fun _ => sq_nonneg _))
    (s := physicalPlaneDomain (extendAtInfinity M.function '' G))
  simpa only [plane_norm_sq] using htarget
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelHeightSourceError ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_height_error_on_source (M : CompactScalarModel G u)
    {R d : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ) (η : EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain G)
    (hη : η (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1) :
    planeInverseTransport (extendAtInfinity M.function)
      (fun y => η y*(T (H.height (complexPlaneCoordinates y))-y 1)) x =
    sphereFromPlaneFunction (fun y => η y*T (H.height (complexPlaneCoordinates y)))
      (invFun M.projection (planeSphere x))-(M.function (complexPlaneCoordinates x)).im := by
  rw [M.scalar_section_on_domain _ hx, planeInverseTransport_extendAtInfinity]
  simp only [planeSphere, extendAtInfinity_coe, sphereFromPlaneFunction_coe,
    complexPlaneCoordinates.apply_symm_apply, hη, one_mul]
  rfl
 theorem compact_height_source_error_energy (M : CompactScalarModel G u)
    {R d : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ) (η : EuclideanPlane → ℝ)
    {U : Set EuclideanPlane} (hU : IsOpen U) (hUG : U ⊆ physicalPlaneDomain G)
    (hη : ∀ x ∈ U, η (complexPlaneCoordinates.symm
      (M.function (complexPlaneCoordinates x))) = 1)
    (Q : DeGiorgi.MemW1pWitness 2 (fun x =>
      sphereFromPlaneFunction (fun y => η y*T (H.height (complexPlaneCoordinates y)))
        (invFun M.projection (planeSphere x))) U)
    (Y : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im) U)
    (E : DeGiorgi.MemW1pWitness 2
      (planeInverseTransport (extendAtInfinity M.function)
        (fun y => η y*(T (H.height (complexPlaneCoordinates y))-y 1))) (physicalPlaneDomain G)) :
    (∫ x in U, ‖Q.weakGrad x-Y.weakGrad x‖^2) ≤
      ∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2 := by
  let W := subtractSobolevWitness Q Y
  let E' := (E.restrict hU hUG).congr_ae
    ((ae_restrict_mem hU.measurableSet).mono (fun x hx =>
      M.compact_height_error_on_source H T η (hUG hx) (hη x hx)))
  have he := W.ae_eq hU E'
  have he' : ∀ᵐ x ∂volume.restrict U, Q.weakGrad x-Y.weakGrad x = E.weakGrad x := by
    filter_upwards [he] with x hx
    simpa only [W, subtractSobolevWitness_gradient, E',
      DeGiorgi.MemW1pWitness.congr_ae, DeGiorgi.MemW1pWitness.restrict] using hx
  have hi : Integrable (fun x => ‖E.weakGrad x‖^2) (volume.restrict (physicalPlaneDomain G)) :=
    E.weakGrad_norm_memLp.integrable_sq
  calc
    _ = ∫ x in U, ‖E.weakGrad x‖^2 := integral_congr_ae
      (he'.mono (fun _ hx => congrArg (fun z : EuclideanPlane => ‖z‖^2) hx))
    _ ≤ ∫ x in physicalPlaneDomain G, ‖E.weakGrad x‖^2 :=
      setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall hUG)
    _ = _ := by simp only [plane_norm_sq]
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ComplexSourceWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complex_source_sobolev_witness
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f)
    (hf : ContDiffOn ℝ ∞ f D)
    (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D)) :
    Nonempty (DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates)
      (complexPlaneCoordinates ⁻¹' D)) := by
  let Ω := complexPlaneCoordinates ⁻¹' D
  let F := f ∘ complexPlaneCoordinates
  have hΩ : IsOpen Ω := hD.preimage complexPlaneCoordinates.continuous
  have hF : ContDiffOn ℝ ∞ F Ω :=
    hf.comp complexPlaneCoordinates.contDiff.contDiffOn (fun _ hp => hp)
  have hmajor : MemLp (fun p => ‖fderiv ℝ f (complexPlaneCoordinates p)‖) 2 (volume.restrict Ω) :=
    hE.norm.comp_measurePreserving (complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet)
  have hpartial (i : Fin 2) : MemLp
      (fun p => fderiv ℝ F p (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable (fun p => fderiv ℝ F p (EuclideanSpace.single i 1))
        (volume.restrict Ω) :=
      ((hF.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const).aestronglyMeasurable hΩ.measurableSet
    apply hmajor.of_le hm
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with p hp
    have hd : DifferentiableAt ℝ f (complexPlaneCoordinates p) :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
    change ‖fderiv ℝ (f ∘ complexPlaneCoordinates) p (EuclideanSpace.single i 1)‖ ≤ _
    rw [fderiv_comp p hd complexPlaneCoordinates.differentiableAt, complexPlaneCoordinates.fderiv]
    have haxis : ‖complexPlaneCoordinates (EuclideanSpace.single i 1)‖ = 1 := by
      fin_cases i
      · change ‖complexPlaneCoordinates (EuclideanSpace.single (0 : Fin 2) 1)‖ = 1
        rw [complexPlaneCoordinates_zero, norm_one]
      · change ‖complexPlaneCoordinates (EuclideanSpace.single (1 : Fin 2) 1)‖ = 1
        rw [complexPlaneCoordinates_one, Complex.norm_I]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, haxis, mul_one,
      Real.norm_eq_abs, abs_norm] using
      (fderiv ℝ f (complexPlaneCoordinates p)).le_opNorm (complexPlaneCoordinates (EuclideanSpace.single i 1))
  refine ⟨{
    memLp := ((hc.comp complexPlaneCoordinates.continuous).memLp_of_hasCompactSupport
      (hs.comp_homeomorph complexPlaneCoordinates.toHomeomorph)).restrict Ω
    weakGrad := fun p => WithLp.toLp 2 (fun i => fderiv ℝ F p (EuclideanSpace.single i 1))
    weakGrad_component_memLp := hpartial
    isWeakGrad := fun i => weakPartial_of_smooth_on hΩ (hF.of_le (by simp)) i }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexLocalScalarWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def complexLocalScalarWitness
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hL : MemLp f 2 (volume.restrict D))
    (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D)) :
    DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates)
      (complexPlaneCoordinates ⁻¹' D) := by
  let Ω := complexPlaneCoordinates ⁻¹' D
  let F := f ∘ complexPlaneCoordinates
  have hΩ : IsOpen Ω := hD.preimage complexPlaneCoordinates.continuous
  have hF : ContDiffOn ℝ ∞ F Ω :=
    hf.comp complexPlaneCoordinates.contDiff.contDiffOn (fun _ hp => hp)
  have hmajor : MemLp (fun p => ‖fderiv ℝ f (complexPlaneCoordinates p)‖) 2 (volume.restrict Ω) :=
    hE.norm.comp_measurePreserving (complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet)
  have hpartial (i : Fin 2) : MemLp
      (fun p => fderiv ℝ F p (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable (fun p => fderiv ℝ F p (EuclideanSpace.single i 1))
        (volume.restrict Ω) :=
      ((hF.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const).aestronglyMeasurable hΩ.measurableSet
    apply hmajor.of_le hm
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with p hp
    have hd : DifferentiableAt ℝ f (complexPlaneCoordinates p) :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
    change ‖fderiv ℝ (f ∘ complexPlaneCoordinates) p (EuclideanSpace.single i 1)‖ ≤ _
    rw [fderiv_comp p hd complexPlaneCoordinates.differentiableAt, complexPlaneCoordinates.fderiv]
    have haxis : ‖complexPlaneCoordinates (EuclideanSpace.single i 1)‖ = 1 := by
      fin_cases i
      · change ‖complexPlaneCoordinates (EuclideanSpace.single (0 : Fin 2) 1)‖ = 1
        rw [complexPlaneCoordinates_zero, norm_one]
      · change ‖complexPlaneCoordinates (EuclideanSpace.single (1 : Fin 2) 1)‖ = 1
        rw [complexPlaneCoordinates_one, Complex.norm_I]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, haxis, mul_one,
      Real.norm_eq_abs, abs_norm] using
      (fderiv ℝ f (complexPlaneCoordinates p)).le_opNorm (complexPlaneCoordinates (EuclideanSpace.single i 1))
  exact {
    memLp := hL.comp_measurePreserving (complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet)
    weakGrad := fun p => WithLp.toLp 2 (fun i => fderiv ℝ F p (EuclideanSpace.single i 1))
    weakGrad_component_memLp := hpartial
    isWeakGrad := fun i => weakPartial_of_smooth_on hΩ (hF.of_le (by simp)) i }
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HolomorphicScalarEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem holomorphic_real_fderiv_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖fderiv ℝ (fun w => (f w).re) z‖^2 = ‖deriv f z‖^2 := by
  have h := (Complex.reCLM.hasFDerivAt.comp z
    (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  change ‖fderiv ℝ (Complex.reCLM ∘ f) z‖^2 = _
  rw [h, complexCovector_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  change (1 * deriv f z).re^2+(Complex.I * deriv f z).re^2 = _
  simp only [one_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, neg_sq]
  ring
 theorem holomorphic_imag_fderiv_norm_sq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖fderiv ℝ (fun w => (f w).im) z‖^2 = ‖deriv f z‖^2 := by
  have h := (Complex.imCLM.hasFDerivAt.comp z
    (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  change ‖fderiv ℝ (Complex.imCLM ∘ f) z‖^2 = _
  rw [h, complexCovector_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  change (1 * deriv f z).im^2+(Complex.I * deriv f z).im^2 = _
  simp only [one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add]
  ring
 theorem holomorphic_coordinate_memLp {D U : Set ℂ} (hD : IsOpen D)
    (hU : MeasurableSet U) (hUD : U ⊆ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    (hE : Integrable (fun z => ‖deriv f z‖^2) (volume.restrict U)) :
    MemLp (fderiv ℝ (fun z => (f z).re)) 2 (volume.restrict U) ∧
      MemLp (fderiv ℝ (fun z => (f z).im)) 2 (volume.restrict U) := by
  have hcf : ContDiffOn ℝ ∞ f D := (hf.contDiffOn hD).restrict_scalars ℝ
  have hr : ContDiffOn ℝ ∞ (fun z => (f z).re) D :=
    Complex.reCLM.contDiff.comp_contDiffOn hcf
  have hi : ContDiffOn ℝ ∞ (fun z => (f z).im) D :=
    Complex.imCLM.contDiff.comp_contDiffOn hcf
  have hrm := (hr.continuousOn_fderiv_of_isOpen hD (by simp)).mono hUD
  have him := (hi.continuousOn_fderiv_of_isOpen hD (by simp)).mono hUD
  constructor
  · apply (memLp_norm_iff (hrm.aestronglyMeasurable hU)).mp
    apply (memLp_two_iff_integrable_sq (hrm.norm.aestronglyMeasurable hU)).mpr
    apply hE.congr
    filter_upwards [ae_restrict_mem hU] with z hz
    exact (holomorphic_real_fderiv_norm_sq ((hf z (hUD hz)).differentiableAt (hD.mem_nhds (hUD hz)))).symm
  · apply (memLp_norm_iff (him.aestronglyMeasurable hU)).mp
    apply (memLp_two_iff_integrable_sq (him.norm.aestronglyMeasurable hU)).mpr
    apply hE.congr
    filter_upwards [ae_restrict_mem hU] with z hz
    exact (holomorphic_imag_fderiv_norm_sq ((hf z (hUD hz)).differentiableAt (hD.mem_nhds (hUD hz)))).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelScalarEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem horizontalSection_plane_smooth (M : CompactScalarModel G u) (hG : IsOpen G) :
    ContDiffOn ℝ ∞ (fun z : ℂ => M.horizontalSection (z : Sphere)) {z : ℂ | (z : Sphere) ∈ G} := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hf : DifferentiableOn ℂ M.function D := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt
  have hc : ContDiffOn ℝ ∞ M.function D := (hf.contDiffOn hD).restrict_scalars ℝ
  apply (Complex.reCLM.contDiff.comp_contDiffOn hc).congr
  intro z hz
  simpa only [Function.comp_apply, Complex.reCLM_apply, extendAtInfinity_coe, finiteCoord_coe] using
    M.horizontalSection_on_domain hz
 theorem source_coordinate_memLp (M : CompactScalarModel G u) (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    MemLp (fderiv ℝ (fun z => (M.function z).re)) 2
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) ∧
    MemLp (fderiv ℝ (fun z => (M.function z).im)) 2
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) := by
  have hD : IsOpen {z : ℂ | (z : Sphere) ∈ G} := hG.preimage OnePoint.continuous_coe
  exact holomorphic_coordinate_memLp hD (hD.inter isOpen_ball).measurableSet inter_subset_left
    (fun z hz => (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt)
    (M.derivative_energy_on_source_ball hG hinf R)
 theorem horizontalSection_plane_memLp (M : CompactScalarModel G u) (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    MemLp (fderiv ℝ (fun z : ℂ => M.horizontalSection (z : Sphere))) 2
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) := by
  have hD : IsOpen {z : ℂ | (z : Sphere) ∈ G} := hG.preimage OnePoint.continuous_coe
  apply (M.source_coordinate_memLp hG hinf R).1.ae_eq
  filter_upwards [ae_restrict_mem (hD.inter isOpen_ball).measurableSet] with z hz
  have he : (fun w : ℂ => M.horizontalSection (w : Sphere)) =ᶠ[𝓝 z]
      (fun w => (M.function w).re) := by
    filter_upwards [hD.mem_nhds hz.1] with w hw
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hw
  exact he.fderiv_eq.symm
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelWorkingCoordinates ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem working_coordinate_memLp (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    MemLp (fun z => (M.function z).re) 2
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) ∧
    MemLp (fun z => (M.function z).im) 2
      (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R)) := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  let U := D ∩ ball (0 : ℂ) R
  have hU : IsOpen U := (hG.preimage OnePoint.continuous_coe).inter isOpen_ball
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((measure_mono (inter_subset_right : U ⊆ ball 0 R)).trans_lt measure_ball_lt_top).ne
  have hf : ContinuousOn M.function U :=
    (show DifferentiableOn ℂ M.function D from fun z hz =>
      (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt).continuousOn.mono inter_subset_left
  obtain ⟨K,_,hK⟩ := M.function_bounded_on_source_ball hinf R
  constructor
  · exact MemLp.of_bound ((Complex.continuous_re.comp_continuousOn hf).aestronglyMeasurable hU.measurableSet) K
      ((ae_restrict_mem hU.measurableSet).mono (fun z hz =>
        (Complex.abs_re_le_norm (M.function z)).trans (hK z hz.1 hz.2)))
  · exact MemLp.of_bound ((Complex.continuous_im.comp_continuousOn hf).aestronglyMeasurable hU.measurableSet) K
      ((ae_restrict_mem hU.measurableSet).mono (fun z hz =>
        (Complex.abs_im_le_norm (M.function z)).trans (hK z hz.1 hz.2)))
 theorem working_coordinate_witnesses (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (R : ℝ) :
    Nonempty (DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 R)) ∧
    Nonempty (DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 R)) := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hf : ContDiffOn ℝ ∞ M.function D :=
    ((show DifferentiableOn ℂ M.function D from fun z hz =>
      (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt).contDiffOn hD).restrict_scalars ℝ
  have he : complexPlaneCoordinates ⁻¹' (D ∩ ball 0 R) = physicalPlaneDomain G ∩ ball 0 R := by
    ext x
    simp only [mem_preimage, mem_inter_iff, D, mem_ofPred_eq, mem_ball, dist_zero_right,
      complexPlaneCoordinates_norm]
    rfl
  obtain ⟨hLr,hLi⟩ := M.working_coordinate_memLp hG hinf R
  obtain ⟨hEr,hEi⟩ := M.source_coordinate_memLp hG hinf R
  have Wr := complexLocalScalarWitness (hD.inter isOpen_ball)
    ((Complex.reCLM.contDiff.comp_contDiffOn hf).mono inter_subset_left) hLr hEr
  have Wi := complexLocalScalarWitness (hD.inter isOpen_ball)
    ((Complex.imCLM.contDiff.comp_contDiffOn hf).mono inter_subset_left) hLi hEi
  rw [he] at Wr Wi
  exact ⟨⟨Wr⟩,⟨Wi⟩⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelHeightWorkingError ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_height_uniform_error (M : CompactScalarModel G u)
    {R d ζ δ : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ)
    (hT : ∀ t, |T t-t| ≤ ζ) (η : EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain G)
    (hη : η (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1)
    (hH : |H.height (M.function (complexPlaneCoordinates x))-
      (M.function (complexPlaneCoordinates x)).im| ≤ δ) :
    |sphereFromPlaneFunction (fun y => η y*T (H.height (complexPlaneCoordinates y)))
      (invFun M.projection (planeSphere x))-(M.function (complexPlaneCoordinates x)).im| ≤ ζ+δ := by
  rw [M.scalar_section_on_domain _ hx]
  simp only [planeSphere, extendAtInfinity_coe, sphereFromPlaneFunction_coe, hη,
    complexPlaneCoordinates.apply_symm_apply, one_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hT _) hH)
 theorem compact_height_source_error_L2 (M : CompactScalarModel G u)
    {R d : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ) (η : EuclideanPlane → ℝ)
    {U : Set EuclideanPlane} (hU : IsOpen U) (hUG : U ⊆ physicalPlaneDomain G)
    (hη : ∀ x ∈ U, η (complexPlaneCoordinates.symm
      (M.function (complexPlaneCoordinates x))) = 1)
    (Q : DeGiorgi.MemW1pWitness 2 (fun x =>
      sphereFromPlaneFunction (fun y => η y*T (H.height (complexPlaneCoordinates y)))
        (invFun M.projection (planeSphere x))) U)
    (Y : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im) U)
    (E : DeGiorgi.MemW1pWitness 2
      (planeInverseTransport (extendAtInfinity M.function)
        (fun y => η y*(T (H.height (complexPlaneCoordinates y))-y 1))) (physicalPlaneDomain G))
    {B : ℝ} (hE : (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) ≤ B) :
    (eLpNorm (fun x => Q.weakGrad x-Y.weakGrad x) 2 (volume.restrict U)).toReal^2 ≤ B := by
  have hm := Q.weakGrad_memLp.sub Y.weakGrad_memLp
  have hn := integral_sq_eq_eLpNorm_toReal_sq hm.norm
  rw [eLpNorm_norm] at hn
  change (eLpNorm (Q.weakGrad-Y.weakGrad) 2 (volume.restrict U)).toReal^2 ≤ B
  rw [← hn]
  exact (M.compact_height_source_error_energy H T η hU hUG hη Q Y E).trans hE
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelPairWorkingError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem planePair_same_first_norm (a b c : ℝ) :
    ‖planePair a b-planePair a c‖ = |b-c| := by
  have h : ‖planePair a b-planePair a c‖^2 = (b-c)^2 := by
    rw [plane_norm_sq]
    simp only [PiLp.sub_apply, planePair_zero, planePair_one, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  nlinarith [norm_nonneg (planePair a b-planePair a c), abs_nonneg (b-c), sq_abs (b-c)]
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_pair_error_outside_support (M : CompactScalarModel G u)
    {R d ζ δ : ℝ} (H : ControlledHeight R d) (T : ℝ → ℝ)
    (hT : ∀ t, |T t-t| ≤ ζ) (η : ℂ → ℝ) (θ : EuclideanPlane → ℝ)
    (χ : ℕ → ℂ → ℝ) (c : ℕ → ℝ)
    {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain G)
    (hη : η (complexPlaneCoordinates x) = 1)
    (hθ : θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1)
    (hH : |H.height (M.function (complexPlaneCoordinates x))-
      (M.function (complexPlaneCoordinates x)).im| ≤ δ)
    (hs : complexPlaneCoordinates x ∉ ⋃ n, support (χ n)) :
    ‖planePair (M.compactPrioritySource χ c η x) (M.compactHeightSource H T θ x)-
      planePair ((M.function (complexPlaneCoordinates x)).re) ((M.function (complexPlaneCoordinates x)).im)‖ ≤ ζ+δ := by
  have hp : M.compactPrioritySource χ c η x = (M.function (complexPlaneCoordinates x)).re := by
    simp only [compactPrioritySource, hη, one_mul]
    rw [priorityInfiniteValue_eq_outside_support χ c (fun z : ℂ => M.horizontalSection (z : Sphere)) hs]
    simpa only [planeSphere, extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hx
  rw [hp, planePair_same_first_norm]
  exact M.compact_height_uniform_error H T hT θ hx hθ hH
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactSourceCutoff ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem scalar_times_cutoff_derivative_memLp
    {D : Set ℂ} {f η : ℂ → ℝ} (hc : Continuous f)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    MemLp (fun z => f z • fderiv ℝ η z) 2 (volume.restrict D) := by
  have hdη : HasCompactSupport (fderiv ℝ η) := hs.fderiv (𝕜 := ℝ)
  have hh : HasCompactSupport (f • fderiv ℝ η) := hdη.smul_left (f := f)
  exact ((hc.smul (hη.continuous_fderiv (by simp))).memLp_of_hasCompactSupport hh).restrict D
 theorem cutoff_times_local_derivative_memLp
    {D : Set ℂ} (hD : IsOpen D) {f η : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) {R : ℝ} (hR : tsupport η ⊆ ball 0 R)
    (hE : MemLp (fderiv ℝ f) 2 (volume.restrict (D ∩ ball 0 R))) :
    MemLp (fun z => η z • fderiv ℝ f z) 2 (volume.restrict D) := by
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hs
  have hI : MemLp ((ball (0 : ℂ) R).indicator (fun z => ‖fderiv ℝ f z‖))
      2 (volume.restrict D) := by
    apply (memLp_indicator_iff_restrict (μ := volume.restrict D)
      (p := 2) (f := fun z => ‖fderiv ℝ f z‖) measurableSet_ball).mpr
    simpa only [Measure.restrict_restrict measurableSet_ball, inter_comm] using hE.norm
  let K := max C 0
  have hKn : 0 ≤ K := le_max_right _ _
  have hm : AEStronglyMeasurable (fun z => η z • fderiv ℝ f z) (volume.restrict D) :=
    (hη.continuous.continuousOn.smul
      (hf.continuousOn_fderiv_of_isOpen hD (by simp))).aestronglyMeasurable hD.measurableSet
  apply (hI.const_mul K).of_le hm
  filter_upwards [] with z
  by_cases hz : z ∈ ball (0 : ℂ) R
  · rw [indicator_of_mem hz]
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hKn (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((hC z).trans (le_max_left _ _)) (norm_nonneg _)
  · have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hz (hR ht))
    simp only [hηz, zero_smul, norm_zero]
    exact norm_nonneg _
 theorem compact_source_cutoff_gradient_memLp_on
    {D : Set ℂ} (hD : IsOpen D) {f η : ℂ → ℝ}
    (hc : Continuous f) (hf : ContDiffOn ℝ ∞ f D)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    {R : ℝ} (hR : tsupport η ⊆ ball 0 R)
    (hE : MemLp (fderiv ℝ f) 2 (volume.restrict (D ∩ ball 0 R))) :
    MemLp (fderiv ℝ (fun z => η z*f z)) 2 (volume.restrict D) := by
  have hA := scalar_times_cutoff_derivative_memLp (D := D) hc hη hs
  have hB := cutoff_times_local_derivative_memLp hD hf hη hs hR hE
  have hsum := hA.norm.add hB.norm
  have hp : ContDiffOn ℝ ∞ (fun z => η z*f z) D := hη.contDiffOn.mul hf
  have hm : AEStronglyMeasurable (fderiv ℝ (fun z => η z*f z)) (volume.restrict D) :=
    (hp.continuousOn_fderiv_of_isOpen hD (by simp)).aestronglyMeasurable hD.measurableSet
  apply hsum.of_le hm
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  rw [fderiv_fun_mul (hη.differentiable (by simp) z)
    ((hf.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))]
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), add_comm]
    using norm_add_le (η z • fderiv ℝ f z) (f z • fderiv ℝ η z)
 theorem compact_source_cutoff_gradient_memLp
    {D : Set ℂ} (hD : IsOpen D) {f η : ℂ → ℝ}
    (hc : Continuous f) (hf : ContDiffOn ℝ ∞ f D)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hE : ∀ R : ℝ, MemLp (fderiv ℝ f) 2 (volume.restrict (D ∩ ball 0 R))) :
    MemLp (fderiv ℝ (fun z => η z*f z)) 2 (volume.restrict D) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_ball 0
  exact compact_source_cutoff_gradient_memLp_on hD hc hf hη hs hR (hE R)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.IndicatorL2Energy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem indicator_L2_norm_lt_of_energy_lt
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) {S : Set X} (hS : MeasurableSet S)
    {τ : ℝ} (hτ : 0 < τ)
    (hE : (∫⁻ x in S, ENNReal.ofReal (g x^2) ∂μ) < ENNReal.ofReal (τ^2)) :
    (eLpNorm (S.indicator g) 2 μ).toReal < τ := by
  have hi := (hg.restrict S).integrable_sq
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun x => sq_nonneg (g x)))
  rw [← he] at hE
  have hb : (∫ x in S, g x^2 ∂μ) < τ^2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hE
  have hp : (fun x => (S.indicator g x)^2) = S.indicator (fun x => g x^2) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hn := integral_sq_eq_eLpNorm_toReal_sq (hg.indicator hS)
  rw [hp, integral_indicator hS] at hn
  rw [hn] at hb
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (S.indicator g) 2 μ)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2SummableMajorant ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem l2_tsum_of_summable_norms (g : ℕ → ℂ → ℝ)
    (hg : ∀ n, MemLp (g n) 2 volume)
    (hs : Summable (fun n => (eLpNorm (g n) 2 volume).toReal)) :
    MemLp (fun z => ∑' n, g n z) 2 volume ∧
      (eLpNorm (fun z => ∑' n, g n z) 2 volume).toReal ≤
        ∑' n, (eLpNorm (g n) 2 volume).toReal := by
  let F : ℕ → Lp ℝ 2 volume := fun n => (hg n).toLp (g n)
  have hnorm : Summable (fun n => ‖F n‖) := by
    simpa only [F, Lp.norm_toLp] using hs
  have hfinite : (∑' n, ‖F n‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    have hh := hs.tsum_ofReal_lt_top
    have he (n : ℕ) : ENNReal.ofReal (eLpNorm (g n) 2 volume).toReal = eLpNorm (g n) 2 volume :=
      ENNReal.ofReal_toReal (hg n).eLpNorm_lt_top.ne
    simp_rw [he] at hh
    simpa only [F, Lp.enorm_toLp] using hh.ne
  have hvalues : ∀ᵐ z ∂volume, ∀ n, F n z = g n z :=
    ae_all_iff.mpr (fun n => (hg n).coeFn_toLp)
  have hae : (⇑(∑' n, F n) : ℂ → ℝ) =ᵐ[volume] (fun z => ∑' n, g n z) := by
    filter_upwards [Lp.coeFn_tsum hfinite, hvalues] with z hz hv
    rw [hz]
    exact tsum_congr hv
  refine ⟨(Lp.memLp (∑' n, F n)).ae_eq hae, ?_⟩
  rw [← eLpNorm_congr_ae hae, ← Lp.norm_def]
  simpa only [F, Lp.norm_toLp] using norm_tsum_le_tsum_norm hnorm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2AdditiveMajorant ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem l2_norm_le_of_additive_majorant
    {U : Set ℂ} {D : ℂ → (ℂ →L[ℝ] ℝ)} {g h : ℂ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hD : AEStronglyMeasurable D (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) (hh : MemLp h 2 (volume.restrict U))
    (hg0 : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z)
    (hh0 : ∀ᵐ z ∂volume.restrict U, 0 ≤ h z)
    (hbound : ∀ᵐ z ∂volume.restrict U, ‖D z‖ ≤ a*g z+h z) :
    MemLp D 2 (volume.restrict U) ∧
      (eLpNorm D 2 (volume.restrict U)).toReal ≤
        a*(eLpNorm g 2 (volume.restrict U)).toReal +
          (eLpNorm h 2 (volume.restrict U)).toReal := by
  let v : ℂ → ℝ := fun z => a*g z+h z
  have hv : MemLp v 2 (volume.restrict U) := (hg.const_mul a).add hh
  have hb : ∀ᵐ z ∂volume.restrict U, ‖D z‖ ≤ ‖v z‖ := by
    filter_upwards [hbound, hg0, hh0] with z hz hzg hzh
    simpa only [v, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg ha hzg) hzh)] using hz
  have hd := hv.of_le hD hb
  refine ⟨hd, ?_⟩
  apply (ENNReal.toReal_mono hv.eLpNorm_lt_top.ne (eLpNorm_mono_ae hb)).trans
  have hsum := eLpNorm_add_le (μ := volume.restrict U) (p := 2)
    (f := fun z => a*g z) (g := h) (hg.const_mul a).aestronglyMeasurable hh.aestronglyMeasurable (by norm_num)
  have hh' : eLpNorm (fun z => a*g z) 2 (volume.restrict U) ≠ ∞ := (hg.const_mul a).eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hh', hh.eLpNorm_lt_top.ne⟩) hsum
  rw [ENNReal.toReal_add hh' hh.eLpNorm_lt_top.ne] at hreal
  have he : eLpNorm (fun z => a*g z) 2 (volume.restrict U) =
      ENNReal.ofReal a * eLpNorm g 2 (volume.restrict U) := by
    change eLpNorm (a • g) 2 (volume.restrict U) = _
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg ha] using
      eLpNorm_const_smul a g 2 (volume.restrict U)
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at hreal
  exact hreal
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PriorityFinite ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*}
 theorem priorityBlend_append (L M : List ((E → ℝ) × ℝ)) (X : E → ℝ) :
    priorityBlend (L++M) X = priorityBlend L (priorityBlend M X) := by
  induction L with
  | nil => rfl
  | cons e L ih => simp only [List.cons_append, priorityBlend, ih]
 theorem priorityResidual_append (L M : List ((E → ℝ) × ℝ)) (p : E) :
    priorityResidual (L++M) p = priorityResidual L p*priorityResidual M p := by
  induction L with
  | nil => simp [priorityResidual]
  | cons e L ih => simp only [List.cons_append, priorityResidual, ih]; ring
 theorem priorityBlend_sub (L : List ((E → ℝ) × ℝ)) (X Y : E → ℝ) (p : E) :
    priorityBlend L X p-priorityBlend L Y p = priorityResidual L p*(X p-Y p) := by
  induction L with
  | nil => simp [priorityBlend, priorityResidual]
  | cons e L ih =>
    change e.1 p*e.2+(1-e.1 p)*priorityBlend L X p-
      (e.1 p*e.2+(1-e.1 p)*priorityBlend L Y p) =
      (1-e.1 p)*priorityResidual L p*(X p-Y p)
    calc
      _ = (1-e.1 p)*(priorityBlend L X p-priorityBlend L Y p) := by ring
      _ = _ := by rw [ih]; ring
 public def priorityList (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (n : ℕ) : List ((E → ℝ) × ℝ) :=
  (List.range n).map (fun i => (χ i, c i))
 theorem priorityList_succ (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (n : ℕ) :
    priorityList χ c (n+1) = priorityList χ c n++[(χ n,c n)] := by
  simp [priorityList, List.range_succ]
 theorem priorityList_residual (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (n : ℕ) (p : E) :
    priorityResidual (priorityList χ c n) p = priorityRemainder (fun i => χ i p) n := by
  induction n with
  | zero => simp [priorityList, priorityResidual, priorityRemainder]
  | succ n ih =>
    rw [priorityList_succ, priorityResidual_append, ih, priorityRemainder_succ]
    simp [priorityResidual]
 theorem priorityList_value (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (X : E → ℝ) (n : ℕ) (p : E) :
    priorityBlend (priorityList χ c n) X p =
      priorityRemainder (fun i => χ i p) n*X p +
        ∑ i ∈ Finset.range n, priorityWeight (fun j => χ j p) i*c i := by
  induction n with
  | zero => simp [priorityList, priorityBlend, priorityRemainder]
  | succ n ih =>
    rw [priorityList_succ, priorityBlend_append]
    have h := priorityBlend_sub (priorityList χ c n) (priorityBlend [(χ n,c n)] X) X p
    rw [priorityList_residual, ih] at h
    simp only [priorityBlend] at h
    rw [priorityRemainder_succ, Finset.sum_range_succ]
    dsimp only [priorityBlend, priorityWeight] at h ⊢
    nlinarith only [h]
 theorem priorityInfiniteValue_eq_finite {χ : ℕ → E → ℝ} (c : ℕ → ℝ) (X : E → ℝ)
    {N : ℕ} {p : E} (hz : ∀ n, N ≤ n → χ n p = 0) :
    priorityInfiniteValue (fun n => χ n p) c (X p) = priorityBlend (priorityList χ c N) X p := by
  have hw (n : ℕ) (hn : n ∉ Finset.range N) : priorityWeight (fun i => χ i p) n = 0 := by
    rw [priorityWeight, hz n (by simpa only [Finset.mem_range, not_lt] using hn), zero_mul]
  have hs : (∑' n, priorityWeight (fun i => χ i p) n) =
      ∑ n ∈ Finset.range N, priorityWeight (fun i => χ i p) n := tsum_eq_sum hw
  have hsc : (∑' n, priorityWeight (fun i => χ i p) n*c n) =
      ∑ n ∈ Finset.range N, priorityWeight (fun i => χ i p) n*c n :=
    tsum_eq_sum (fun n hn => by rw [hw n hn, zero_mul])
  rw [priorityInfiniteValue, hs, hsc, priorityWeight_sum, priorityList_value]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorityLocalDerivative ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 theorem priorityList_derivative_cost (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (N : ℕ) (p : E) :
    ((priorityList χ c N).map (fun e => ‖fderiv ℝ e.1 p‖)).sum =
      ∑ n ∈ Finset.range N, ‖fderiv ℝ (χ n) p‖ := by
  induction N with
  | zero => simp [priorityList]
  | succ N ih => simp only [priorityList_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ih, Finset.sum_range_succ]
 theorem priorityInfiniteValue_local_derivative
    (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (X : E → ℝ) {p : E} {B : ℝ}
    (hX : DifferentiableAt ℝ X p) (hXb : ‖X p‖ ≤ B)
    (hχ : ∀ n, DifferentiableAt ℝ (χ n) p ∧ χ n p ∈ Icc (0 : ℝ) 1)
    (hc : ∀ n, ‖c n‖ ≤ B)
    (hs : Summable (fun n => ‖fderiv ℝ (χ n) p‖))
    (hz : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n, N ≤ n → χ n q = 0) :
    DifferentiableAt ℝ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) p ∧
    ‖fderiv ℝ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) p-
        (1-∑' n, priorityWeight (fun j => χ j p) n) • fderiv ℝ X p‖ ≤
      2*B*(∑' n, ‖fderiv ℝ (χ n) p‖) := by
  obtain ⟨N, hz⟩ := hz
  have hpz : ∀ n, N ≤ n → χ n p = 0 := mem_of_mem_nhds hz
  have hlocal : (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) =ᶠ[𝓝 p]
      priorityBlend (priorityList χ c N) X := by
    filter_upwards [hz] with q hq
    exact priorityInfiniteValue_eq_finite c X hq
  have hL (e) (he : e ∈ priorityList χ c N) :
      DifferentiableAt ℝ e.1 p ∧ e.1 p ∈ Icc (0 : ℝ) 1 ∧ ‖e.2‖ ≤ B := by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp he
    exact ⟨(hχ n).1, (hχ n).2, hc n⟩
  have hfd := priorityBlend_differentiableAt hX (fun e he => (hL e he).1)
  refine ⟨hfd.congr_of_eventuallyEq hlocal, ?_⟩
  have hcoef : 1-∑' n, priorityWeight (fun j => χ j p) n =
      priorityResidual (priorityList χ c N) p := by
    have hw : (∑' n, priorityWeight (fun j => χ j p) n) =
        ∑ n ∈ Finset.range N, priorityWeight (fun j => χ j p) n := by
      apply tsum_eq_sum
      intro n hn
      rw [priorityWeight, hpz n (by simpa only [Finset.mem_range, not_lt] using hn), zero_mul]
    rw [hw, priorityWeight_sum, priorityList_residual]
    ring
  rw [hlocal.fderiv_eq, hcoef]
  have hfinite := priorityBlend_derivative_bound hX hXb hL
  rw [priorityList_derivative_cost] at hfinite
  apply hfinite.trans
  apply mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Finset.range N) (fun n _ => norm_nonneg _))
  linarith [norm_nonneg (X p)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorityDerivativeError ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 theorem priorityInfiniteValue_derivative_error
    (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (X : E → ℝ) {p : E} {B : ℝ}
    (hX : DifferentiableAt ℝ X p) (hXb : ‖X p‖ ≤ B)
    (hχ : ∀ n, DifferentiableAt ℝ (χ n) p ∧ χ n p ∈ Icc (0 : ℝ) 1)
    (hc : ∀ n, ‖c n‖ ≤ B)
    (hs : Summable (fun n => ‖fderiv ℝ (χ n) p‖))
    (hz : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n, N ≤ n → χ n q = 0) :
    ‖fderiv ℝ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) p -
      fderiv ℝ X p‖ ≤
      2*B*(∑' n, ‖fderiv ℝ (χ n) p‖) +
        (⋃ n, support (χ n)).indicator (fun q => ‖fderiv ℝ X q‖) p := by
  classical
  let a : ℝ := ∑' n, priorityWeight (fun j => χ j p) n
  have ha := priorityWeight_tsum_mem_unit (fun n => (hχ n).2)
  have hbound := (priorityInfiniteValue_local_derivative χ c X hX hXb hχ hc hs hz).2
  let D := fderiv ℝ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) p
  let V := fderiv ℝ X p
  have he : D-V = (D-(1-a) • V) + (-a) • V := by module
  have hnorm : ‖D-V‖ ≤ ‖D-(1-a) • V‖ + a*‖V‖ := by
    rw [he]
    apply (norm_add_le _ _).trans_eq
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha.1]
  have hrem : a*‖V‖ ≤ (⋃ n, support (χ n)).indicator (fun q => ‖fderiv ℝ X q‖) p := by
    by_cases hp : p ∈ ⋃ n, support (χ n)
    · rw [indicator_of_mem hp]
      exact (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg V)).trans_eq (one_mul _)
    · have hpz (n : ℕ) : χ n p = 0 := by
        by_contra hn
        exact hp (mem_iUnion.mpr ⟨n, hn⟩)
      have haz : a = 0 := by
        simp only [a, priorityWeight, hpz, zero_mul, tsum_zero]
      rw [haz, zero_mul, indicator_of_notMem hp]
  exact hnorm.trans (add_le_add hbound hrem)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrioritySmooth ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 theorem priorityBlend_contDiffAt {L : List ((E → ℝ) × ℝ)} {X : E → ℝ} {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hL : ∀ e ∈ L, ContDiffAt ℝ ∞ e.1 p) :
    ContDiffAt ℝ ∞ (priorityBlend L X) p := by
  induction L with
  | nil => exact hX
  | cons e L ih =>
    have he := hL e (by simp)
    exact (he.mul contDiffAt_const).add ((contDiffAt_const.sub he).mul
      (ih (fun a ha => hL a (by simp [ha]))))
 theorem priorityInfiniteValue_contDiffAt
    (χ : ℕ → E → ℝ) (c : ℕ → ℝ) (X : E → ℝ) {p : E}
    (hX : ContDiffAt ℝ ∞ X p) (hχ : ∀ n, ContDiffAt ℝ ∞ (χ n) p)
    (hz : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n, N ≤ n → χ n q = 0) :
    ContDiffAt ℝ ∞ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) p := by
  obtain ⟨N, hN⟩ := hz
  have hL : ∀ e ∈ priorityList χ c N, ContDiffAt ℝ ∞ e.1 p := by
    intro e he
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp he
    exact hχ n
  apply (priorityBlend_contDiffAt hX hL).congr_of_eventuallyEq
  filter_upwards [hN] with q hq
  exact priorityInfiniteValue_eq_finite c X hq
 theorem priorityInfiniteValue_smooth_off_dust
    {B : Set E} (hB : IsClosed B) (b : ℕ → E) (hb : ∀ n, b n ∈ B)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → E → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (hs : ∀ n, support (χ n) ⊆ Metric.ball (b n) (r n))
    (c : ℕ → ℝ) (X : E → ℝ) (hX : ContDiffOn ℝ ∞ X Bᶜ) :
    ContDiffOn ℝ ∞ (fun q => priorityInfiniteValue (fun n => χ n q) c (X q)) Bᶜ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply priorityInfiniteValue_contDiffAt χ c X
    ((hX p hp).contDiffAt (hB.isOpen_compl.mem_nhds hp)) (fun n => (hχ n).contDiffAt)
  obtain ⟨V, hV, hpV, N, hN⟩ := concentrated_cutoffs_eventually_zero hB b hb r hr χ hs hp
  exact ⟨N, Filter.mem_of_superset (hV.mem_nhds hpV) (fun q hq n hn => hN n hn q hq)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorityL2Error ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem cutoff_gradient_summable_of_local_tail
    {χ : ℕ → ℂ → ℝ} {p : ℂ}
    (hz : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n, N ≤ n → χ n q = 0) :
    Summable (fun n => ‖fderiv ℝ (χ n) p‖) := by
  obtain ⟨N, hN⟩ := hz
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  have he : χ n =ᶠ[𝓝 p] (fun _ => 0) :=
    hN.mono (fun q hq => hq n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)))
  rw [he.fderiv_eq]
  simp
 theorem priority_source_L2_error
    {B U : Set ℂ} (hB : IsClosed B) (hU : IsOpen U) (hUB : U ⊆ Bᶜ)
    (b : ℕ → ℂ) (hb : ∀ n, b n ∈ B) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → ℂ → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (hunit : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (c : ℕ → ℝ) (X : ℂ → ℝ) (hX : ContDiffOn ℝ ∞ X Bᶜ)
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ n, ‖c n‖ ≤ K) (hXb : ∀ z ∈ U, ‖X z‖ ≤ K)
    (hDX : MemLp (fderiv ℝ X) 2 (volume.restrict U))
    (hA : MemLp (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 volume) :
    let P := fun z => priorityInfiniteValue (fun n => χ n z) c (X z)
    let S := ⋃ n, support (χ n)
    MemLp (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U) ∧
      (eLpNorm (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U)).toReal ≤
        2*K*(eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 (volume.restrict U)).toReal +
          (eLpNorm (S.indicator (fun z => ‖fderiv ℝ X z‖)) 2 (volume.restrict U)).toReal := by
  let P := fun z => priorityInfiniteValue (fun n => χ n z) c (X z)
  let S := ⋃ n, support (χ n)
  have hPs : ContDiffOn ℝ ∞ P U :=
    (priorityInfiniteValue_smooth_off_dust hB b hb r hr χ hχ hs c X hX).mono hUB
  have hXs := hX.mono hUB
  have hD : AEStronglyMeasurable (fun z => fderiv ℝ P z-fderiv ℝ X z) (volume.restrict U) :=
    ((hPs.continuousOn_fderiv_of_isOpen hU (by simp)).sub
      (hXs.continuousOn_fderiv_of_isOpen hU (by simp))).aestronglyMeasurable hU.measurableSet
  have hS : MeasurableSet S :=
    MeasurableSet.iUnion (fun n => ((hχ n).continuous.isOpen_preimage _ isOpen_ne).measurableSet)
  apply l2_norm_le_of_additive_majorant (by positivity) hD (hA.restrict U) (hDX.norm.indicator hS)
  · exact Eventually.of_forall (fun z => tsum_nonneg (fun n => norm_nonneg _))
  · exact Eventually.of_forall (fun z => indicator_nonneg (fun _ _ => norm_nonneg _) z)
  · filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    obtain ⟨V, hV, hzV, N, hN⟩ := concentrated_cutoffs_eventually_zero hB b hb r hr χ hs (hUB hz)
    have htail : ∃ N : ℕ, ∀ᶠ q in 𝓝 z, ∀ n, N ≤ n → χ n q = 0 :=
      ⟨N, Filter.mem_of_superset (hV.mem_nhds hzV) (fun q hq n hn => hN n hn q hq)⟩
    exact priorityInfiniteValue_derivative_error χ c X
      ((hXs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hXb z hz)
      (fun n => ⟨(hχ n).differentiable (by simp) z, hunit n z⟩) hc
      (cutoff_gradient_summable_of_local_tail htail) htail
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CountableEnergyNeighborhoods ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_shrinking_energy_balls
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (c : ℕ → ℂ) (O : ℕ → Set ℂ) (hO : ∀ n, O n ∈ 𝓝 (c n))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (c n) (r n) ⊆ O n) ∧ μ (⋃ n, ball (c n) (r n)) < ε := by
  have hcount : (range c).Countable := countable_range c
  obtain ⟨V, hCV, hV, hμV⟩ := (range c).exists_isOpen_lt_of_lt (μ := μ) ε
    (by rw [hcount.measure_zero μ]; exact hε)
  have hballs (n : ℕ) : ∃ s : ℝ, 0 < s ∧ ball (c n) s ⊆ O n ∩ V :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hO n) (hV.mem_nhds (hCV (mem_range_self n))))
  choose s hs hsub using hballs
  let r : ℕ → ℝ := fun n => min (s n) ((n : ℝ)+1)⁻¹
  refine ⟨r, (fun n => lt_min (hs n) (by positivity)), ?_, ?_, ?_⟩
  · apply squeeze_zero (fun n => (le_min (hs n).le (by positivity)))
      (fun n => min_le_right _ _) ?_
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    exact (ball_subset_ball (min_le_left _ _)).trans ((hsub n).trans inter_subset_left)
  · apply (measure_mono (iUnion_subset (fun n => ?_))).trans_lt hμV
    exact (ball_subset_ball (min_le_left _ _)).trans ((hsub n).trans inter_subset_right)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PriorityCutoffSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_priority_cutoffs
    {E : Set ℂ} {g : ℂ → ℝ} (hg : MemLp g 2 (volume.restrict E))
    (c : ℕ → ℂ) (O : ℕ → Set ℂ) (hO : ∀ n, O n ∈ 𝓝 (c n))
    {δ : ℝ≥0∞} (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hsum : Summable ε) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (c n) (r n) ⊆ O n) ∧
      (∫⁻ z in ⋃ n, ball (c n) (r n), ENNReal.ofReal (g z^2) ∂volume.restrict E) < δ ∧
      (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (c n) (r n) ∧ (∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ z in 𝓝 (c n), χ n z = 1)) ∧
      MemLp (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 volume ∧
      (eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 volume).toReal ≤ ∑' n, ε n := by
  let μ := (volume.restrict E).withDensity (fun z => ENNReal.ofReal (g z^2))
  have hfin : (∫⁻ z, ENNReal.ofReal (g z^2) ∂volume.restrict E) < ∞ := by
    simpa only [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal_abs, abs_sq] using
      hg.integrable_sq.hasFiniteIntegral
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfin.ne
  obtain ⟨r, hr, hrt, hsub, hmass⟩ := exists_shrinking_energy_balls μ c O hO hδ
  obtain ⟨χ, hχ, hnorm, hnormsum, _⟩ := exists_summable_energy_cutoffs c r hr ε hε hsum
  have hM (n : ℕ) := (hχ n).2.2.2.2.2.1
  have hnorm' : Summable (fun n => (eLpNorm (fun z => ‖fderiv ℝ (χ n) z‖) 2 volume).toReal) := by
    simpa only [eLpNorm_norm] using hnorm
  obtain ⟨hmajorant, hmajorantNorm⟩ := l2_tsum_of_summable_norms
    (fun n z => ‖fderiv ℝ (χ n) z‖) (fun n => (hM n).norm) hnorm'
  refine ⟨r, χ, hr, hrt, hsub, ?_, ?_, hmajorant, ?_⟩
  · dsimp only [μ] at hmass
    rwa [withDensity_apply _ (isOpen_iUnion (fun _ => isOpen_ball)).measurableSet] at hmass
  · intro n
    exact ⟨(hχ n).1, (hχ n).2.1, (hχ n).2.2.1, (hχ n).2.2.2.1, (hχ n).2.2.2.2.1⟩
  · apply hmajorantNorm.trans
    simpa only [eLpNorm_norm] using hnormsum
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorityL2Approximation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_priority_L2_approximation
    {B U : Set ℂ} (hB : IsClosed B) (hU : IsOpen U) (hUB : U ⊆ Bᶜ)
    (b : ℕ → ℂ) (hb : ∀ n, b n ∈ B)
    (O : ℕ → Set ℂ) (hO : ∀ n, O n ∈ 𝓝 (b n))
    (c : ℕ → ℝ) (X : ℂ → ℝ) (hX : ContDiffOn ℝ ∞ X Bᶜ)
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ n, ‖c n‖ ≤ K) (hXb : ∀ z ∈ U, ‖X z‖ ≤ K)
    (hDX : MemLp (fderiv ℝ X) 2 (volume.restrict U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (b n) (r n) ⊆ O n) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (b n) (r n) ∧ (∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ z in 𝓝 (b n), χ n z = 1)) ∧
      let P := fun z => priorityInfiniteValue (fun n => χ n z) c (X z)
      MemLp (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U) ∧
        (eLpNorm (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U)).toReal < ε := by
  let τ := ε/(2*(2*K+1))
  have hτ : 0 < τ := div_pos hε (by positivity)
  let a : ℕ → ℝ := fun n => τ/2/2^n
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  have has : HasSum a τ := hasSum_geometric_two' τ
  obtain ⟨r, χ, hr, hrt, hrO, hmass, hχ, hA, hAnorm⟩ :=
    exists_priority_cutoffs hDX.norm b O hO
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hτ)) a ha has.summable
  have hs (n : ℕ) : support (χ n) ⊆ ball (b n) (r n) :=
    (subset_tsupport (χ n)).trans (hχ n).2.2.1
  have hχs (n : ℕ) : ContDiff ℝ ∞ (χ n) := (hχ n).1
  have hχu (n : ℕ) (z : ℂ) : χ n z ∈ Icc (0 : ℝ) 1 := (hχ n).2.2.2.1 z
  obtain ⟨hP, hPn⟩ := priority_source_L2_error hB hU hUB b hb r hrt χ hχs hχu hs
    c X hX hK hc hXb hDX hA
  have hAn : (eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 (volume.restrict U)).toReal ≤ τ := by
    apply (ENNReal.toReal_mono hA.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
    simpa only [has.tsum_eq] using hAnorm
  let S := ⋃ n, support (χ n)
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun n =>
    ((hχs n).continuous.isOpen_preimage _ isOpen_ne).measurableSet)
  have hSE : S ⊆ ⋃ n, ball (b n) (r n) := iUnion_mono hs
  have hI : (eLpNorm (S.indicator (fun z => ‖fderiv ℝ X z‖)) 2 (volume.restrict U)).toReal < τ := by
    apply indicator_L2_norm_lt_of_energy_lt hDX.norm hS hτ
    exact (lintegral_mono_set hSE).trans_lt hmass
  refine ⟨r, χ, hr, hrt, hrO, hχ, hP, ?_⟩
  have hnum : (2*K+1)*τ = ε/2 := by
    dsimp [τ]
    have hden : 2*K+1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]
  calc
    _ ≤ 2*K*(eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 (volume.restrict U)).toReal +
        (eLpNorm (S.indicator (fun z => ‖fderiv ℝ X z‖)) 2 (volume.restrict U)).toReal := hPn
    _ < 2*K*τ+τ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hAn (by positivity)) hI
    _ = (2*K+1)*τ := by ring
    _ = ε/2 := hnum
    _ < ε := by linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ChartFiberConcentration ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem concentrated_fiber_values_in_chart
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace Z]
    {P : X → Y} (hP : IsClosedMap P) (e : Z → Y) (he : Continuous e)
    {p : X} {q : Z} (_hpq : P p = e q) (hfiber : P ⁻¹' {e q} = {p})
    {a : X → ℝ} (ha : ContinuousAt a p)
    (z : ℕ → X) (b : ℕ → Z) (hz : ∀ n, P (z n) = e (b n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → Z → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ y in 𝓝 q,
      ∀ n, N ≤ n → χ n y ≠ 0 → ‖a (z n)-a p‖ ≤ ε := by
  intro ε hε
  obtain ⟨U, hUnear, hU, hpU⟩ := mem_nhds_iff.mp
    (ha.preimage_mem_nhds (ball_mem_nhds _ hε))
  have hV : IsOpen (kernImage P U) := isClosedMap_iff_kernImage.mp hP hU
  have hqV : e q ∈ kernImage P U := by
    intro x hx
    have hx' : x ∈ P ⁻¹' {e q} := hx
    rw [hfiber, mem_singleton_iff] at hx'
    exact hx' ▸ hpU
  have hpre : e ⁻¹' kernImage P U ∈ 𝓝 q :=
    (hV.preimage he).mem_nhds hqV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hr.eventually (gt_mem_nhds (show 0 < δ/2 by linarith)))
  refine ⟨N, ?_⟩
  filter_upwards [ball_mem_nhds q (show 0 < δ/2 by linarith)] with y hy
  intro n hn hχ
  have hb : b n ∈ ball q δ := by
    calc
      dist (b n) q ≤ dist (b n) y+dist y q := dist_triangle _ _ _
      _ < δ/2+δ/2 := add_lt_add (by simpa only [dist_comm] using (hs n hχ).trans (hN n hn)) hy
      _ = δ := by ring
  have hzU : z n ∈ U := hball hb (hz n)
  exact (show ‖a (z n)-a p‖ < ε by
    simpa only [mem_preimage, mem_ball, dist_eq_norm] using hUnear hzU).le
 theorem priority_continuousAt_singleton_fiber_in_chart
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetricSpace Z]
    {P : X → Y} (hP : IsClosedMap P) (e : Z → Y) (he : Continuous e)
    {p : X} {q : Z} (hpq : P p = e q) (hfiber : P ⁻¹' {e q} = {p})
    {a : X → ℝ} (ha : ContinuousAt a p)
    (z : ℕ → X) (b : ℕ → Z) (hz : ∀ n, P (z n) = e (b n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → Z → ℝ) (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (hχc : ∀ n, ContinuousAt (χ n) q) (hχ : ∀ y n, χ n y ∈ Icc (0 : ℝ) 1)
    {K : ℝ} (hb : ∀ n, ‖a (z n)‖ ≤ K) {x : Z → ℝ}
    (hx : ContinuousAt x q) (hxq : x q = a p) :
    ContinuousAt (fun y => priorityInfiniteValue (fun n => χ n y) (fun n => a (z n)) (x y)) q := by
  apply priorityInfiniteValue_continuousAt_point_trace χ (fun n => a (z n)) x hχc hχ hb hx
  rw [hxq]
  exact concentrated_fiber_values_in_chart hP e he hpq hfiber ha z b hz r hr χ hs
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelPriorityContinuity ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem priority_horizontal_plane_continuous (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (z : ℕ → Sphere) (b : ℕ → ℂ) (hz : ∀ n, M.projection (z n) = (b n : Sphere))
    (hcover : ∀ q : ℂ, (q : Sphere) ∉ G → (M.projection ⁻¹' {(q : Sphere)}).Nontrivial →
      ∃ n, b n = q)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → ℂ → ℝ) (hχc : ∀ n, Continuous (χ n))
    (hs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (hχ : ∀ q n, χ n q ∈ Icc (0 : ℝ) 1)
    (hone : ∀ n, ∀ᶠ q in 𝓝 (b n), χ n q = 1)
    {K : ℝ} (hb : ∀ n, ‖(finiteCoord (z n)).re‖ ≤ K) :
    Continuous (fun q : ℂ => priorityInfiniteValue (fun n => χ n q)
      (fun n => (finiteCoord (z n)).re) (M.horizontalSection (q : Sphere))) := by
  have hsurj := M.projection_surjective hsard hsch hG hconn hinf hTD
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hnt : (M.projection ⁻¹' {(q : Sphere)}).Nontrivial
  · have hq : (q : Sphere) ∉ G := by
      intro hq
      have hsub : (M.projection ⁻¹' {(q : Sphere)}).Subsingleton := by
        intro x hx y hy
        exact ((inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hx).trans
          ((inverse_projection_fiber_on_domain M.projection_inverse M.projection_outside hq).mp hy).symm
      exact hnt.not_subsingleton hsub
    obtain ⟨n, hn⟩ := hcover q hq hnt
    apply priorityInfiniteValue_continuousAt_of_one (fun n => (hχc n).continuousAt)
      (fun n => (finiteCoord (z n)).re) (fun q => M.horizontalSection (q : Sphere))
    simpa only [hn] using hone n
  · let p := invFun M.projection (q : Sphere)
    have hpq : M.projection p = (q : Sphere) := rightInverse_invFun hsurj _
    have hfiber : M.projection ⁻¹' {(q : Sphere)} = {p} := by
      ext x
      constructor
      · intro hx
        by_contra hxp
        exact hnt ⟨x, hx, p, hpq, hxp⟩
      · rintro rfl
        exact hpq
    have hpinf : p ≠ OnePoint.infty := by
      intro he
      have hi : M.projection OnePoint.infty = OnePoint.infty := by
        simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
      rw [he, hi] at hpq
      exact OnePoint.coe_ne_infty q hpq.symm
    have ha : ContinuousAt (fun p : Sphere => (finiteCoord p).re) p :=
      Complex.continuous_re.continuousAt.comp
        ((continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hpinf))
    have hfp : M.projection ⁻¹' {M.projection p} = {p} := by rwa [hpq]
    have hx : ContinuousAt (fun q : ℂ => M.horizontalSection (q : Sphere)) q := by
      have hh := closed_map_section_value_continuousAt M.projection_closed hfp ha
        (invFun M.projection) (rightInverse_invFun hsurj)
      rw [hpq] at hh
      exact hh.comp OnePoint.continuous_coe.continuousAt
    exact priority_continuousAt_singleton_fiber_in_chart M.projection_closed
      ((↑) : ℂ → Sphere) OnePoint.continuous_coe hpq hfiber ha z b hz r hr χ hs
      (fun n => (hχc n).continuousAt) hχ hb hx rfl
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelHorizontalApproximation ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_horizontal_priority_approximation (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (b : ℕ → ℂ) (hb : ∀ n, (b n : Sphere) ∉ G)
    (z : ℕ → Sphere) (hz : ∀ n, M.projection (z n) = (b n : Sphere))
    (hcover : ∀ q : ℂ, (q : Sphere) ∉ G → (M.projection ⁻¹' {(q : Sphere)}).Nontrivial →
      ∃ n, b n = q)
    {K : ℝ} (hc : ∀ n, ‖(finiteCoord (z n)).re‖ ≤ K)
    (W : ℕ → Set ℂ) (hW : ∀ n, W n ∈ 𝓝 (b n))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (b n) (r n) ⊆ W n) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (b n) (r n) ∧ (∀ q, χ n q ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ q in 𝓝 (b n), χ n q = 1)) ∧
      let X := fun q : ℂ => M.horizontalSection (q : Sphere)
      let P := fun q => priorityInfiniteValue (fun n => χ n q) (fun n => (finiteCoord (z n)).re) (X q)
      Continuous P ∧
      MemLp (fun q => fderiv ℝ P q-fderiv ℝ X q) 2
        (volume.restrict ({q : ℂ | (q : Sphere) ∈ G} ∩ ball 0 R)) ∧
      (eLpNorm (fun q => fderiv ℝ P q-fderiv ℝ X q) 2
        (volume.restrict ({q : ℂ | (q : Sphere) ∈ G} ∩ ball 0 R))).toReal < ε := by
  let D := {q : ℂ | (q : Sphere) ∈ G}
  let B := Dᶜ
  let X := fun q : ℂ => M.horizontalSection (q : Sphere)
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  obtain ⟨A, hA, hbound⟩ := M.function_bounded_on_source_ball hinf R
  let L := max K A
  have hL : 0 ≤ L := hA.trans (le_max_right _ _)
  have hX : ContDiffOn ℝ ∞ X Bᶜ := by
    simpa only [B, compl_compl] using M.horizontalSection_plane_smooth hG
  have hXb : ∀ q ∈ D ∩ ball 0 R, ‖X q‖ ≤ L := by
    intro q hq
    have he : X q = (M.function q).re := by
      simpa only [X, extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hq.1
    rw [he]
    exact (show ‖(M.function q).re‖ ≤ ‖M.function q‖ by
      simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (M.function q)).trans
      ((hbound q hq.1 hq.2).trans (le_max_right _ _))
  obtain ⟨r, χ, hr, hrt, hrW, hχ, hLp, he⟩ := exists_priority_L2_approximation
    hD.isClosed_compl (hD.inter isOpen_ball) (by simpa only [B, compl_compl] using (inter_subset_left : D ∩ ball 0 R ⊆ D))
    b hb W hW (fun n => (finiteCoord (z n)).re) X hX hL
    (fun n => (hc n).trans (le_max_left _ _)) hXb
    (M.horizontalSection_plane_memLp hG hinf R) hε
  refine ⟨r, χ, hr, hrt, hrW, hχ, ?_, hLp, he⟩
  exact M.priority_horizontal_plane_continuous hsard hsch hG hconn hinf hTD z b hz hcover r hrt χ
    (fun n => (hχ n).1.continuous)
    (fun n => (subset_tsupport (χ n)).trans (hχ n).2.2.1)
    (fun q n => (hχ n).2.2.2.1 q) (fun n => (hχ n).2.2.2.2) hc
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPriorityTest ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem fderiv_cutoff_one_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {η f : E → ℝ}
    (hη : EqOn η (fun _ => 1) U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun z => η z*f z) x = fderiv ℝ f x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hx] with z hz
  rw [hη hz, one_mul]
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_priority_test (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (b : ℕ → ℂ) (hb : ∀ n, (b n : Sphere) ∉ G)
    (c : ℕ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → ℂ → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (hχs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η)
    {R : ℝ} (hsR : tsupport η ⊆ ball 0 R)
    (hp : Continuous (fun z : ℂ =>
      priorityInfiniteValue (fun n => χ n z) c (M.horizontalSection (z : Sphere))))
    (he : MemLp (fun z : ℂ => fderiv ℝ
      (fun q : ℂ => priorityInfiniteValue (fun n => χ n q) c (M.horizontalSection (q : Sphere))) z -
      fderiv ℝ (fun q : ℂ => M.horizontalSection (q : Sphere)) z)
      2 (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 R))) :
    let p := fun z : ℂ => η z *
      priorityInfiniteValue (fun n => χ n z) c (M.horizontalSection (z : Sphere))
    Continuous p ∧ HasCompactSupport p ∧
      ContDiffOn ℝ ∞ p {z : ℂ | (z : Sphere) ∈ G} ∧
      Nonempty (DeGiorgi.MemW1pWitness 2 (p ∘ complexPlaneCoordinates) (physicalPlaneDomain G)) := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  let X := fun z : ℂ => M.horizontalSection (z : Sphere)
  let P := fun z : ℂ => priorityInfiniteValue (fun n => χ n z) c (X z)
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hX : ContDiffOn ℝ ∞ X Dᶜᶜ := by
    simpa only [compl_compl] using M.horizontalSection_plane_smooth hG
  have hP : ContDiffOn ℝ ∞ P D := by
    simpa only [compl_compl] using priorityInfiniteValue_smooth_off_dust
      hD.isClosed_compl b hb r hr χ hχ hχs c X hX
  have hPE : MemLp (fderiv ℝ P) 2 (volume.restrict (D ∩ ball 0 R)) := by
    have hm := he.norm.add (M.horizontalSection_plane_memLp hG hinf R).norm
    have hsm : AEStronglyMeasurable (fderiv ℝ P) (volume.restrict (D ∩ ball 0 R)) :=
      ((hP.mono inter_subset_left).continuousOn_fderiv_of_isOpen (hD.inter isOpen_ball)
        (by simp)).aestronglyMeasurable (hD.inter isOpen_ball).measurableSet
    apply hm.of_le hsm
    filter_upwards [] with z
    change ‖fderiv ℝ P z‖ ≤ ‖‖fderiv ℝ P z-fderiv ℝ X z‖+‖fderiv ℝ X z‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ = ‖(fderiv ℝ P z-fderiv ℝ X z)+fderiv ℝ X z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hpc : Continuous (fun z => η z*P z) := hη.continuous.mul hp
  have hps : HasCompactSupport (fun z => η z*P z) := hsη.mul_right
  have hpd : ContDiffOn ℝ ∞ (fun z => η z*P z) D := hη.contDiffOn.mul hP
  have hpe := compact_source_cutoff_gradient_memLp_on hD hp hP hη hsη hsR hPE
  exact ⟨hpc, hps, hpd, complex_source_sobolev_witness hD hpc hps hpd hpe⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelAppendedTests ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem compact_appended_tests (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hpairs : ∀ i j, i ≠ j → volume ((fun p =>
      (sphereFromPlaneFunction (u i) p,sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0)
    (O : Fin m → Set ℝ) (hO : ∀ i, MeasurableSet (O i))
    (WO : ∀ i, DeGiorgi.MemW1pWitness 2 (flattenValues (O i) ∘ u i) (physicalPlaneDomain G))
    (V : Set ℝ) (hV : MeasurableSet V) (A : ℝ)
    (WV : DeGiorgi.MemW1pWitness 2 (flattenValues V ∘ H.height ∘ complexPlaneCoordinates) (ball 0 A))
    (b : ℕ → ℂ) (hb : ∀ n, (b n : Sphere) ∉ G)
    (c : ℕ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (χ : ℕ → ℂ → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n))
    (hχs : ∀ n, support (χ n) ⊆ ball (b n) (r n))
    (hOld : ∀ i n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (χ n),
      flattenValues (O i) (sphereFromPlaneFunction (u i) (z : Sphere)) = a)
    (hHeight : ∀ n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (χ n),
      flattenValues V (M.heightSection H (z : Sphere)) = a)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η)
    (hηB : ∀ z : ℂ, (z : Sphere) ∉ G → η z = 1)
    {L : ℝ} (hsL : tsupport η ⊆ ball 0 L)
    (hp : Continuous (fun z : ℂ =>
      priorityInfiniteValue (fun n => χ n z) c (M.horizontalSection (z : Sphere))))
    (he : MemLp (fun z : ℂ => fderiv ℝ
      (fun w : ℂ => priorityInfiniteValue (fun n => χ n w) c (M.horizontalSection (w : Sphere))) z -
      fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z)
      2 (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L)))
    (θ : EuclideanPlane → ℝ) (hθ : ContDiff ℝ ∞ θ) (hsθ : HasCompactSupport θ)
    (hθA : tsupport θ ⊆ ball 0 A)
    (hθF : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), θ x = 1) :
    let t := appendScalarPair (fun i => flattenValues (O i) ∘ u i)
      (M.compactPrioritySource χ c η) (M.compactHeightSource H (flattenValues V) θ)
    (∀ i, Continuous (t i)) ∧ (∀ i, HasCompactSupport (t i)) ∧
      Nonempty (∀ i, DeGiorgi.MemW1pWitness 2 (t i) (physicalPlaneDomain G)) ∧
      (∀ i j, i ≠ j → volume ((fun p =>
        (sphereFromPlaneFunction (t i) p,sphereFromPlaneFunction (t j) p)) '' Gᶜ) = 0) := by
  obtain ⟨hpc, hps, _, WP⟩ := M.compact_priority_test hG hinf b hb c r hr χ hχ hχs
    η hη hsη hsL hp he
  obtain ⟨hqc, hqs, WQ⟩ := M.compact_flattened_height_pullback hsard hsch
    hG hconn hinf hTD H hHz V hV A WV θ hθ hsθ hθA hθF
  obtain ⟨WP⟩ := WP
  obtain ⟨WQ⟩ := WQ
  refine ⟨?_, ?_, ?_, M.compact_appended_trace_pairs hsard hsch hcoarea
    hG hconn hinf hTD hu hs hpairs H hHz O hO V hV χ c hOld hHeight η hηB θ hθF⟩
  · intro i
    refine Fin.cases hqc (fun j => ?_) i
    refine Fin.cases (hpc.comp complexPlaneCoordinates.continuous) (fun k => ?_) j
    exact (flattenValues_lipschitz (hO k)).continuous.comp (hu k)
  · intro i
    refine Fin.cases hqs (fun j => ?_) i
    refine Fin.cases (hps.comp_homeomorph complexPlaneCoordinates.toHomeomorph) (fun k => ?_) j
    exact (hs k).comp_left (flattenValues_zero (O k))
  · exact ⟨Fin.cases WQ (Fin.cases WP WO)⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FlattenedEndNeighborhoods ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem flattened_coordinates_constant_near
    {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) {p : X} (hf : ∀ i, ContinuousAt (f i) p)
    (O : ι → Set ℝ) (hO : ∀ i, IsOpen (O i)) (hp : ∀ i, f i p ∈ O i) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ i, EqOn (fun x => flattenValues (O i) (f i x))
        (fun _ => flattenValues (O i) (f i p)) V := by
  have hi (i : ι) : ∀ᶠ x in 𝓝 p,
      flattenValues (O i) (f i x) = flattenValues (O i) (f i p) := by
    obtain ⟨W, hW, hconst⟩ := flattenValues_locally_constant (hO i) (hp i)
    exact ((hf i).eventually hW).mono (fun x hx => hconst hx)
  have hall : ∀ᶠ x in 𝓝 p, ∀ i,
      flattenValues (O i) (f i x) = flattenValues (O i) (f i p) :=
    Filter.eventually_all.mpr hi
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp hall
  exact ⟨V, hV, hpV, fun i x hx => hsub hx i⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ModelFlattenedNeighborhoods ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_common_flattened_neighborhoods (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ p = 0)
    (b : ℕ → ℂ) (O : Fin m → Set ℝ) (hO : ∀ i, IsOpen (O i))
    (V : Set ℝ) (hV : IsOpen V)
    (hbO : ∀ n i, sphereFromPlaneFunction (u i) (b n : Sphere) ∈ O i)
    (hbV : ∀ n, M.heightSection H (b n : Sphere) ∈ V) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n) ∧ b n ∈ W n) ∧
      (∀ n i, EqOn (fun q : ℂ => flattenValues (O i) (sphereFromPlaneFunction (u i) (q : Sphere)))
        (fun _ => flattenValues (O i) (sphereFromPlaneFunction (u i) (b n : Sphere))) (W n)) ∧
      ∀ n, EqOn (fun q : ℂ => flattenValues V (M.heightSection H (q : Sphere)))
        (fun _ => flattenValues V (M.heightSection H (b n : Sphere))) (W n) := by
  have hUc (i : Fin m) : Continuous (fun q : ℂ => sphereFromPlaneFunction (u i) (q : Sphere)) := by
    simpa only [sphereFromPlaneFunction_coe, Function.comp_def] using (hu i).comp complexPlaneCoordinates.symm.continuous
  have hHc := M.heightSection_plane_continuous hsard hsch hG hconn hinf hTD H hHz
  have hex (n : ℕ) : ∃ W : Set ℂ, IsOpen W ∧ b n ∈ W ∧
      (∀ i, EqOn (fun q : ℂ => flattenValues (O i) (sphereFromPlaneFunction (u i) (q : Sphere)))
        (fun _ => flattenValues (O i) (sphereFromPlaneFunction (u i) (b n : Sphere))) W) ∧
      EqOn (fun q : ℂ => flattenValues V (M.heightSection H (q : Sphere)))
        (fun _ => flattenValues V (M.heightSection H (b n : Sphere))) W := by
    obtain ⟨A, hA, hbA, hconst⟩ := flattened_coordinates_constant_near
      (fun (i : Fin m) (q : ℂ) => sphereFromPlaneFunction (u i) (q : Sphere))
      (fun i => (hUc i).continuousAt) O hO (hbO n)
    obtain ⟨J, hJ, hflat⟩ := flattenValues_locally_constant hV (hbV n)
    have hev : Filter.Eventually (fun q : ℂ => flattenValues V (M.heightSection H (q : Sphere)) =
        flattenValues V (M.heightSection H (b n : Sphere))) (𝓝 (b n)) :=
      (hHc.continuousAt.eventually hJ).mono (fun q hq => hflat hq)
    obtain ⟨C, hCsub, hC, hbC⟩ := mem_nhds_iff.mp hev
    exact ⟨A ∩ C, hA.inter hC, ⟨hbA, hbC⟩,
      fun i q hq => hconst i hq.1, fun q hq => hCsub hq.2⟩
  choose W hW using hex
  exact ⟨W, fun n => ⟨(hW n).1, (hW n).2.1⟩,
    fun n => (hW n).2.2.1, fun n => (hW n).2.2.2⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.NonpointModelEnds ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem nonpoint_component_interior (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {p : Sphere} (hp : p ∉ extendAtInfinity M.function '' G)
    (hnt : (connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p).Nontrivial) :
    (interior (connectedComponentIn (extendAtInfinity M.function '' G)ᶜ p)).Nonempty := by
  let Ω := extendAtInfinity M.function '' G
  let e := M.deformation.onePointCongr
  have he : e '' M.roundDomain = Ω := M.image_eq.symm
  have hec : e '' M.roundDomainᶜ = Ωᶜ := by rw [e.image_compl, he]
  have hq : e.symm p ∈ M.roundDomainᶜ := by
    intro hh
    apply hp
    change p ∈ Ω
    rw [← he]
    exact ⟨_, hh, e.apply_symm_apply _⟩
  let K := connectedComponentIn M.roundDomainᶜ (e.symm p)
  have hKi : e '' K = connectedComponentIn Ωᶜ p := by
    simpa only [hec, e.apply_symm_apply] using e.image_connectedComponentIn hq
  rcases M.round_circle.2.2 (e.symm p) hq with hsingle | hround
  · obtain ⟨a, ha⟩ := hsingle
    change K = {a} at ha
    have hh : (connectedComponentIn Ωᶜ p).Subsingleton := by
      rw [← hKi, ha, image_singleton]
      exact subsingleton_singleton
    exact (hnt.not_subsingleton hh).elim
  · change IsRoundClosedDisk K at hround
    have hiΩ : OnePoint.infty ∈ Ω := ⟨_, hinf, rfl⟩
    have hiround : OnePoint.infty ∈ M.roundDomain := by
      rw [← he] at hiΩ
      obtain ⟨a, ha, hai⟩ := hiΩ
      have haInf : a = OnePoint.infty := by
        apply e.injective
        exact hai
      rwa [haInf] at ha
    have hiK : OnePoint.infty ∉ K := by
      intro hh
      exact (connectedComponentIn_subset _ _ hh) hiround
    obtain ⟨c, r, hr, hK⟩ := isRoundClosedDisk_eq_euclidean hround hiK
    let V := e '' (((↑) : ℂ → Sphere) '' Metric.ball c r)
    have hV : IsOpen V := e.isOpenMap _ (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball)
    have hsub : V ⊆ connectedComponentIn Ωᶜ p := by
      rw [← hKi, hK]
      exact image_mono (image_mono Metric.ball_subset_closedBall)
    exact ⟨e (c : Sphere), interior_maximal hsub hV
      ⟨(c : Sphere), ⟨c, Metric.mem_ball_self hr, rfl⟩, rfl⟩⟩
 theorem countable_nonpoint_source_ends (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ) :
    {q : Sphere | q ∈ Gᶜ ∧ (M.projection ⁻¹' {q}).Nontrivial}.Countable := by
  classical
  let Ω := extendAtInfinity M.function '' G
  let value : Set Sphere → Sphere := fun K =>
    if h : K.Nonempty then M.projection h.choose else OnePoint.infty
  apply ((countable_complementaryComponents_with_interior Ω).image value).mono
  intro q hq
  obtain ⟨p, hp⟩ := hq.2.nonempty
  have hpq : M.projection p = q := hp
  have hpOut : p ∉ Ω := by
    rintro ⟨x, hx, rfl⟩
    exact hq.1 (by rw [← hpq, M.projection_inverse x hx]; exact hx)
  let K := connectedComponentIn Ωᶜ p
  have hK : K.Nonempty := ⟨p, mem_connectedComponentIn hpOut⟩
  have hfiber : M.projection ⁻¹' {q} = K := by
    rw [← hpq]
    exact M.projection_fiber hsard hsch hG hconn hinf hTD hpOut
  have hnt : K.Nontrivial := hfiber ▸ hq.2
  refine ⟨K, ⟨⟨p, hpOut, rfl⟩, M.nonpoint_component_interior hinf hpOut hnt⟩, ?_⟩
  change (if h : K.Nonempty then M.projection h.choose else OnePoint.infty) = q
  rw [dif_pos hK]
  have hh : hK.choose ∈ M.projection ⁻¹' {q} := hfiber.symm ▸ hK.choose_spec
  exact hh
 theorem exists_enumerated_source_ends (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hne : {q : ℂ | (q : Sphere) ∉ G}.Nonempty) :
    ∃ b : ℕ → ℂ, (∀ n, (b n : Sphere) ∉ G) ∧
      ∀ q : ℂ, (q : Sphere) ∉ G → (M.projection ⁻¹' {(q : Sphere)}).Nontrivial →
        ∃ n, b n = q := by
  let S := {q : ℂ | (q : Sphere) ∉ G ∧ (M.projection ⁻¹' {(q : Sphere)}).Nontrivial}
  have hS : S.Countable := by
    apply ((M.countable_nonpoint_source_ends hsard hsch hG hconn hinf hTD).image finiteCoord).mono
    intro q hq
    exact ⟨(q : Sphere), hq, finiteCoord_coe q⟩
  obtain ⟨q₀, hq₀⟩ := hne
  let b := enumerateCountable hS q₀
  refine ⟨b, ?_, ?_⟩
  · intro n
    have hb := range_enumerateCountable_subset hS q₀ (mem_range_self n)
    rcases hb with he | he
    · simpa only [b, he, mem_ofPred_eq] using hq₀
    · exact he.1
  · intro q hq hnt
    exact subset_range_enumerate hS q₀ ⟨hq, hnt⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelPriorityData ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_priority_source_data (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hB : IsCompact {q : ℂ | (q : Sphere) ∉ G})
    (hne : {q : ℂ | (q : Sphere) ∉ G}.Nonempty) :
    ∃ (b : ℕ → ℂ) (z : ℕ → Sphere) (K : ℝ),
      0 ≤ K ∧ (∀ n, (b n : Sphere) ∉ G) ∧
      (∀ n, M.projection (z n) = (b n : Sphere)) ∧
      (∀ n, ‖(finiteCoord (z n)).re‖ ≤ K) ∧
      (∀ q : ℂ, (q : Sphere) ∉ G → (M.projection ⁻¹' {(q : Sphere)}).Nontrivial →
        ∃ n, b n = q) := by
  obtain ⟨b, hb, hc⟩ := M.exists_enumerated_source_ends hsard hsch hG hconn hinf hTD hne
  let z := fun n => invFun M.projection (b n : Sphere)
  have hz (n : ℕ) : M.projection (z n) = (b n : Sphere) :=
    rightInverse_invFun (M.projection_surjective hsard hsch hG hconn hinf hTD) _
  obtain ⟨K, hK, hbound⟩ := M.projection_bounded_lifts hinf hB
  refine ⟨b, z, K, hK, hb, hz, ?_, hc⟩
  intro n
  apply (show ‖(finiteCoord (z n)).re‖ ≤ ‖finiteCoord (z n)‖ by
    simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (finiteCoord (z n))).trans
  apply hbound
  rw [hz n]
  exact ⟨b n, hb n, rfl⟩
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PrioritySupportEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_priority_L2_approximation_with_support
    {B U : Set ℂ} (hB : IsClosed B) (hU : IsOpen U) (hUB : U ⊆ Bᶜ)
    (b : ℕ → ℂ) (hb : ∀ n, b n ∈ B)
    (O : ℕ → Set ℂ) (hO : ∀ n, O n ∈ 𝓝 (b n))
    (c : ℕ → ℝ) (X : ℂ → ℝ) (hX : ContDiffOn ℝ ∞ X Bᶜ)
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ n, ‖c n‖ ≤ K) (hXb : ∀ z ∈ U, ‖X z‖ ≤ K)
    (hDX : MemLp (fderiv ℝ X) 2 (volume.restrict U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (b n) (r n) ⊆ O n) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (b n) (r n) ∧ (∀ z, χ n z ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ z in 𝓝 (b n), χ n z = 1)) ∧
      let P := fun z => priorityInfiniteValue (fun n => χ n z) c (X z)
      MemLp (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U) ∧
        (eLpNorm (fun z => fderiv ℝ P z-fderiv ℝ X z) 2 (volume.restrict U)).toReal < ε ∧
        (eLpNorm ((⋃ n, support (χ n)).indicator (fun z => ‖fderiv ℝ X z‖))
          2 (volume.restrict U)).toReal < ε := by
  let τ := ε/(2*(2*K+1))
  have hτ : 0 < τ := div_pos hε (by positivity)
  let a : ℕ → ℝ := fun n => τ/2/2^n
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  have has : HasSum a τ := hasSum_geometric_two' τ
  obtain ⟨r, χ, hr, hrt, hrO, hmass, hχ, hA, hAnorm⟩ :=
    exists_priority_cutoffs hDX.norm b O hO
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hτ)) a ha has.summable
  have hs (n : ℕ) : support (χ n) ⊆ ball (b n) (r n) :=
    (subset_tsupport (χ n)).trans (hχ n).2.2.1
  have hχs (n : ℕ) : ContDiff ℝ ∞ (χ n) := (hχ n).1
  have hχu (n : ℕ) (z : ℂ) : χ n z ∈ Icc (0 : ℝ) 1 := (hχ n).2.2.2.1 z
  obtain ⟨hP, hPn⟩ := priority_source_L2_error hB hU hUB b hb r hrt χ hχs hχu hs
    c X hX hK hc hXb hDX hA
  have hAn : (eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 (volume.restrict U)).toReal ≤ τ := by
    apply (ENNReal.toReal_mono hA.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
    simpa only [has.tsum_eq] using hAnorm
  let S := ⋃ n, support (χ n)
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun n =>
    ((hχs n).continuous.isOpen_preimage _ isOpen_ne).measurableSet)
  have hSE : S ⊆ ⋃ n, ball (b n) (r n) := iUnion_mono hs
  have hI : (eLpNorm (S.indicator (fun z => ‖fderiv ℝ X z‖)) 2 (volume.restrict U)).toReal < τ := by
    apply indicator_L2_norm_lt_of_energy_lt hDX.norm hS hτ
    exact (lintegral_mono_set hSE).trans_lt hmass
  refine ⟨r, χ, hr, hrt, hrO, hχ, hP, ?_, ?_⟩
  swap
  · exact hI.trans_le (div_le_self hε.le (by nlinarith))
  have hnum : (2*K+1)*τ = ε/2 := by
    dsimp [τ]
    have hden : 2*K+1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]
  calc
    _ ≤ 2*K*(eLpNorm (fun z => ∑' n, ‖fderiv ℝ (χ n) z‖) 2 (volume.restrict U)).toReal +
        (eLpNorm (S.indicator (fun z => ‖fderiv ℝ X z‖)) 2 (volume.restrict U)).toReal := hPn
    _ < 2*K*τ+τ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hAn (by positivity)) hI
    _ = (2*K+1)*τ := by ring
    _ = ε/2 := hnum
    _ < ε := by linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelPrioritySupport ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_horizontal_priority_with_support (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (b : ℕ → ℂ) (hb : ∀ n, (b n : Sphere) ∉ G)
    (z : ℕ → Sphere) (hz : ∀ n, M.projection (z n) = (b n : Sphere))
    (hcover : ∀ q : ℂ, (q : Sphere) ∉ G → (M.projection ⁻¹' {(q : Sphere)}).Nontrivial →
      ∃ n, b n = q)
    {K : ℝ} (hc : ∀ n, ‖(finiteCoord (z n)).re‖ ≤ K)
    (W : ℕ → Set ℂ) (hW : ∀ n, W n ∈ 𝓝 (b n))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ball (b n) (r n) ⊆ W n) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ ball (b n) (r n) ∧ (∀ q, χ n q ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ q in 𝓝 (b n), χ n q = 1)) ∧
      let X := fun q : ℂ => M.horizontalSection (q : Sphere)
      let P := fun q => priorityInfiniteValue (fun n => χ n q) (fun n => (finiteCoord (z n)).re) (X q)
      Continuous P ∧
      MemLp (fun q => fderiv ℝ P q-fderiv ℝ X q) 2
        (volume.restrict ({q : ℂ | (q : Sphere) ∈ G} ∩ ball 0 R)) ∧
      (eLpNorm (fun q => fderiv ℝ P q-fderiv ℝ X q) 2
        (volume.restrict ({q : ℂ | (q : Sphere) ∈ G} ∩ ball 0 R))).toReal < ε ∧
      (eLpNorm ((⋃ n, support (χ n)).indicator (fun q => ‖fderiv ℝ X q‖)) 2
        (volume.restrict ({q : ℂ | (q : Sphere) ∈ G} ∩ ball 0 R))).toReal < ε := by
  let D := {q : ℂ | (q : Sphere) ∈ G}
  let B := Dᶜ
  let X := fun q : ℂ => M.horizontalSection (q : Sphere)
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  obtain ⟨A, hA, hbound⟩ := M.function_bounded_on_source_ball hinf R
  let L := max K A
  have hL : 0 ≤ L := hA.trans (le_max_right _ _)
  have hX : ContDiffOn ℝ ∞ X Bᶜ := by
    simpa only [B, compl_compl] using M.horizontalSection_plane_smooth hG
  have hXb : ∀ q ∈ D ∩ ball 0 R, ‖X q‖ ≤ L := by
    intro q hq
    have he : X q = (M.function q).re := by
      simpa only [X, extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hq.1
    rw [he]
    exact (show ‖(M.function q).re‖ ≤ ‖M.function q‖ by
      simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (M.function q)).trans
      ((hbound q hq.1 hq.2).trans (le_max_right _ _))
  obtain ⟨r, χ, hr, hrt, hrW, hχ, hLp, he, hsupport⟩ := exists_priority_L2_approximation_with_support
    hD.isClosed_compl (hD.inter isOpen_ball) (by simpa only [B, compl_compl] using (inter_subset_left : D ∩ ball 0 R ⊆ D))
    b hb W hW (fun n => (finiteCoord (z n)).re) X hX hL
    (fun n => (hc n).trans (le_max_left _ _)) hXb
    (M.horizontalSection_plane_memLp hG hinf R) hε
  refine ⟨r, χ, hr, hrt, hrW, hχ, ?_, hLp, he, hsupport⟩
  exact M.priority_horizontal_plane_continuous hsard hsch hG hconn hinf hTD z b hz hcover r hrt χ
    (fun n => (hχ n).1.continuous)
    (fun n => (subset_tsupport (χ n)).trans (hχ n).2.2.1)
    (fun q n => (hχ n).2.2.2.1 q) (fun n => (hχ n).2.2.2.2) hc
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelFlattenedSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public structure FlattenedSourceSelection (M : CompactScalarModel G u) {R d : ℝ}
    (H : ControlledHeight R d)
    (W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (A L δ ε : ℝ) where
  oldValues : Fin m → Set ℝ
  old_open : ∀ i, IsOpen (oldValues i)
  oldWitness : ∀ i, DeGiorgi.MemW1pWitness 2 (flattenValues (oldValues i) ∘ u i) (physicalPlaneDomain G)
  old_close : ∀ i t, |flattenValues (oldValues i) t-t| < δ
  old_error : ∀ i, (∫⁻ x in physicalPlaneDomain G,
    ENNReal.ofReal (‖(oldWitness i).weakGrad x-(W i).weakGrad x‖^2)) < ENNReal.ofReal ε
  heightValues : Set ℝ
  height_open : IsOpen heightValues
  heightWitness : DeGiorgi.MemW1pWitness 2
    (flattenValues heightValues ∘ H.height ∘ complexPlaneCoordinates) (ball 0 A)
  height_close : ∀ t, |flattenValues heightValues t-t| < δ
  height_error : (∫⁻ x in ball 0 A,
    ENNReal.ofReal (‖heightWitness.weakGrad x-heightLimitGradient H.error₀ H.error₁ x‖^2)) < ENNReal.ofReal ε
  center : ℕ → ℂ
  center_outside : ∀ n, (center n : Sphere) ∉ G
  target : ℕ → Sphere
  target_projection : ∀ n, M.projection (target n) = (center n : Sphere)
  radius : ℕ → ℝ
  radius_pos : ∀ n, 0 < radius n
  radius_tendsto : Tendsto radius atTop (𝓝 0)
  cutoff : ℕ → ℂ → ℝ
  cutoff_smooth : ∀ n, ContDiff ℝ ∞ (cutoff n)
  cutoff_support : ∀ n, support (cutoff n) ⊆ ball (center n) (radius n)
  cutoff_unit : ∀ n z, cutoff n z ∈ Icc (0 : ℝ) 1
  value : ℕ → ℝ
  value_eq : ∀ n, value n = (finiteCoord (target n)).re
  priority_continuous : Continuous (fun z : ℂ => priorityInfiniteValue
    (fun n => cutoff n z) value (M.horizontalSection (z : Sphere)))
  priority_error_memLp : MemLp (fun z : ℂ => fderiv ℝ
    (fun w : ℂ => priorityInfiniteValue (fun n => cutoff n w) value (M.horizontalSection (w : Sphere))) z-
    fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z)
    2 (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L))
  priority_error : (eLpNorm (fun z : ℂ => fderiv ℝ
    (fun w : ℂ => priorityInfiniteValue (fun n => cutoff n w) value (M.horizontalSection (w : Sphere))) z-
    fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z)
    2 (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L))).toReal < ε
  support_error : (eLpNorm ((⋃ n, support (cutoff n)).indicator
    (fun z => ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖))
    2 (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L))).toReal < ε
  old_constant : ∀ i n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (cutoff n),
    flattenValues (oldValues i) (sphereFromPlaneFunction (u i) (z : Sphere)) = a
  height_constant : ∀ n, ∃ a : ℝ, ∀ z ∈ {z : ℂ | (z : Sphere) ∉ G} ∩ support (cutoff n),
    flattenValues heightValues (M.heightSection H (z : Sphere)) = a
 theorem exists_flattened_source_selection (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hB : IsCompact {z : ℂ | (z : Sphere) ∉ G})
    (hne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    (A L : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    Nonempty (FlattenedSourceSelection M H W A L δ ε) := by
  classical
  obtain ⟨b,z,K,_,hb,hz,hK,hcover⟩ := M.exists_priority_source_data hsard hsch hG hconn hinf hTD hB hne
  have hex (i : Fin m) := exists_compact_value_flattening hcoarea
    (isOpen_physicalPlaneDomain hG) (hu i) (hs i) (W i)
    (C := range (fun n => sphereFromPlaneFunction (u i) (b n : Sphere))) (countable_range _) hδ hε
  choose O WO hO hCO hOc hOs hOclose hOerror hOzero using hex
  obtain ⟨V,WV,hV,hCV,_,hVclose,hVerror,_,_⟩ := H.exists_local_value_flattening hcoarea A
    (C := range (fun n => M.heightSection H (b n : Sphere))) (countable_range _) hδ hε
  obtain ⟨N,hN,hOld,hHeight⟩ := M.exists_common_flattened_neighborhoods hsard hsch
    hG hconn hinf hTD hu H hHz b O hO V hV
    (fun n i => hCO i (mem_range_self n)) (fun n => hCV (mem_range_self n))
  obtain ⟨r,χ,hr,hrt,hrN,hχ,hPc,hPe,hPerror,hSerror⟩ :=
    M.exists_horizontal_priority_with_support hsard hsch hG hconn hinf hTD
      b hb z hz hcover hK N (fun n => (hN n).1.mem_nhds (hN n).2) L hε
  refine ⟨{
    oldValues := O, old_open := hO, oldWitness := WO, old_close := hOclose, old_error := hOerror
    heightValues := V, height_open := hV, heightWitness := WV, height_close := hVclose
    height_error := hVerror
    center := b, center_outside := hb, target := z, target_projection := hz, radius := r, radius_pos := hr, radius_tendsto := hrt
    cutoff := χ, cutoff_smooth := fun n => (hχ n).1
    cutoff_support := fun n => (subset_tsupport _).trans (hχ n).2.2.1
    cutoff_unit := fun n => (hχ n).2.2.2.1
    value := fun n => (finiteCoord (z n)).re, value_eq := fun _ => rfl
    priority_continuous := hPc, priority_error_memLp := hPe
    priority_error := hPerror, support_error := hSerror
    old_constant := ?_, height_constant := ?_ }⟩
  · intro i n
    refine ⟨flattenValues (O i) (sphereFromPlaneFunction (u i) (b n : Sphere)), ?_⟩
    intro x hx
    exact hOld n i (hrN n ((hχ n).2.2.1 (subset_tsupport _ hx.2)))
  · intro n
    refine ⟨flattenValues V (M.heightSection H (b n : Sphere)), ?_⟩
    intro x hx
    exact hHeight n (hrN n ((hχ n).2.2.1 (subset_tsupport _ hx.2)))
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelSelectedTests ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem FlattenedSourceSelection.compact_tests (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hpairs : ∀ i j, i ≠ j → volume ((fun p =>
      (sphereFromPlaneFunction (u i) p,sphereFromPlaneFunction (u j) p)) '' Gᶜ) = 0)
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    (W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    {A L δ ε : ℝ} (S : FlattenedSourceSelection M H W A L δ ε)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η)
    (hηB : ∀ z : ℂ, (z : Sphere) ∉ G → η z = 1) (hsL : tsupport η ⊆ ball 0 L)
    (θ : EuclideanPlane → ℝ) (hθ : ContDiff ℝ ∞ θ) (hsθ : HasCompactSupport θ)
    (hθA : tsupport θ ⊆ ball 0 A)
    (hθF : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), θ x = 1) :
    let t := appendScalarPair (fun i => flattenValues (S.oldValues i) ∘ u i)
      (M.compactPrioritySource S.cutoff S.value η)
      (M.compactHeightSource H (flattenValues S.heightValues) θ)
    (∀ i, Continuous (t i)) ∧ (∀ i, HasCompactSupport (t i)) ∧
      Nonempty (∀ i, DeGiorgi.MemW1pWitness 2 (t i) (physicalPlaneDomain G)) ∧
      (∀ i j, i ≠ j → volume ((fun p =>
        (sphereFromPlaneFunction (t i) p,sphereFromPlaneFunction (t j) p)) '' Gᶜ) = 0) :=
  M.compact_appended_tests hsard hsch hcoarea hG hconn hinf hTD hu hs hpairs H hHz
    S.oldValues (fun i => (S.old_open i).measurableSet) S.oldWitness
    S.heightValues S.height_open.measurableSet A S.heightWitness
    S.center S.center_outside S.value S.radius S.radius_tendsto S.cutoff S.cutoff_smooth S.cutoff_support
    S.old_constant S.height_constant η hη hsη hηB hsL S.priority_continuous S.priority_error_memLp
    θ hθ hsθ hθA hθF
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ModelUniformBounds ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem uniform_omitted_and_image_bound (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G)
    {R : ℝ} (hR : 0 < R)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G) :
    (∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ 3*R) ∧
      ∀ z : ℂ, (z : Sphere) ∈ G → ‖z‖ ≤ 4*R → ‖M.function z‖ ≤ 5*R := by
  obtain ⟨hfc,hmap,fi,hfic,hfimap,hl,hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence (extendAtInfinity M.function) fi G
      (extendAtInfinity M.function '' G) :=
    ⟨fun p hp => hfc.isSmoothSphereAt hG hp, hmap,
      fun p hp => hfic.isSmoothSphereAt M.image_open hp, hfimap, hl, hr⟩
  have hc : IsConformalOn (extendAtInfinity M.function)
      ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ) := by
    intro p hp
    exact hfc p (hsource ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)) hp))
  obtain ⟨hF,hbound⟩ := normalized_model_uniform_bound harea heq M.image_open hR hsource hc M.normalized
  constructor
  · intro z hz
    obtain ⟨w,hw,he⟩ := hF (z : Sphere) hz
    have hzw : w = z := OnePoint.coe_injective he
    simpa only [hzw, mem_closedBall, dist_zero_right] using hw
  · intro z hz hzr
    obtain ⟨w,hw,he⟩ := hbound z hz hzr
    have hzw : w = M.function z := OnePoint.coe_injective (by simpa only [extendAtInfinity_coe] using he)
    simpa only [hzw, mem_closedBall, dist_zero_right] using hw
end CompactScalarModel
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m20 : Prop := ∀ (O : Set ℝ), OAI.CircleDomainRigidity.flattenValues O 0 = 0
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m20
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
