import OMAStatements.S_wpc_local_smoothing_conjecture
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 25d68c071b4859f800ddbe07a3d51f37830104d2, license Apache-2.0),
paths under lean/OAI/Analysis/Fourier/{LocalSmoothing,Wave,WavePackets,
BochnerRiesz,Restriction,SquareFunction,Radial}, lean/OAI/MeasureTheory/Kakeya,
lean/OAI/Analysis/Calculus/{Quaternion,Current,SmoothExtension,Coefficients,
FiniteExtension}, lean/OAI/LinearAlgebra/Moore, lean/OAI/Analysis/Normed/Function/
{Holder,Sobolev}, and lean/OAI/Analysis/PDE/{Concentration,Green,Elliptic,Weak,
Variational,Schauder,Nonlinear,Dirichlet}.

Closed atomic 22-reduction (45-file) tree proving
`OMA.S_wpc_local_smoothing_conjecture.main` (Sogge's local smoothing conjecture)
via `OAI.Analysis.Fourier.LocalSmoothing.euclideanLocalSmoothing_negative` applied
to `OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing`.

Modifications from upstream: Lean 4.33.1 compatibility patches (`OAI.QCompat`
helper namespace in chunk 02 for `Quaternion ℝ`, `eLpNorm`/`MemLp` signature
updates, `Units.oneSub` replacements for `IsInvertible.eventually_nhds`,
`contDiffAt_clm_apply_fd1` via `ContinuousLinearEquiv.ofFinrankEq`, explicit
`WithTop.coe_le_coe.mpr le_top` bounds on `ContDiff.of_le`/`fderiv_right`,
restored `module` tactic lines and local normed-space instances, `public`
modifiers on non-theorem declarations, 3 numeric `set_option maxHeartbeats <N> in`
annotations), and packing into 22 chunks <= 500 KB/file.
-/
-- === MOD: OAI.Analysis.Fourier.Wave.Basic ===
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave
public abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
public abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2
public def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]
theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop
private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
public def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _
theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _
@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by simp
public def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]
theorem halfWaveL2_time_energy {n : ℕ} (f : WaveL2 n) :
    (∫ t : ℝ in (1 : ℝ)..2, ‖halfWaveL2 t f‖ ^ 2) = ‖f‖ ^ 2 := by
  simp only [norm_halfWaveL2, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]
theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]
@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ
theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]
theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring
public def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t
public def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)
@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl
@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]
theorem halfWaveL2_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    halfWaveL2 (s + t) f = halfWaveL2 s (halfWaveL2 t f) := by
  simp [halfWaveL2, phaseMultiply_add]
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Definitions ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
public def criticalExponent (n : ℕ) : ℝ := 2 * n / (n - 1)
public def smoothingOrder (n : ℕ) (p : ℝ) : ℝ := max 0 (((n : ℝ) - 1) / 2 - n / p)
public def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x
public def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ
public def halfWaveIntegral {n : ℕ} (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    angularFourier f ξ)
public def besselPotential {n : ℕ} (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • angularFourier f ξ)
public def logBesselPotential {n : ℕ} (s B : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦
    ((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
      Real.log (2 + Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ B : ℝ) • angularFourier f ξ)
public def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)
public def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))
public def EuclideanLocalSmoothing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential (smoothingOrder n p + ε) f) (ENNReal.ofReal p) volume
public def LogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : Space n → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ frequencyHalfWave φ h z.2 f z.1)
        (ENNReal.ofReal (criticalExponent n)) (observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm f (ENNReal.ofReal (criticalExponent n)) volume
public def LogarithmicSobolev : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p B : ℝ, 2 < p → 2 * n + 6 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (logBesselPotential (smoothingOrder n p) B f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (logBesselPotential (smoothingOrder n p) B f) (ENNReal.ofReal p) volume
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.Wave.AngularTransform ===
section
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave
theorem angularFourier_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, smul_eq_mul]
    congr 2
    push_cast
    ring
theorem angularInverse_eq_fourierInv_scaled {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi) (hR := hπ)
  calc
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x =
      ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ)) *
        g ((2 * Real.pi) • ξ) := by
      simpa [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Space] using hchange.symm
    _ = 𝓕⁻ (fun ξ ↦ g ((2 * Real.pi) • ξ)) x := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        simp only [inner_smul_right, real_inner_comm x ξ, Complex.ofReal_mul, smul_eq_mul]
        congr 2
        push_cast
        ring
theorem halfWaveIntegral_eq_fourierInv {n : ℕ} (t : ℝ) (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f = 𝓕⁻ (fun ξ ↦ wavePhase t ξ * 𝓕 f ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, angularInverse_eq_fourierInv_scaled]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    have hphase : Complex.exp (-Complex.I * (t * ‖(2 * Real.pi) • ξ‖ : ℝ)) =
        wavePhase t ξ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      unfold wavePhase
      congr 1
      push_cast
      ring
    dsimp only
    rw [hphase, angularFourier_scaled]
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Dilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem angularFourier_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun y ↦ Complex.exp (-Complex.I * ((inner ℝ y (r⁻¹ • ξ) : ℝ) : ℂ)) * f y)
    r (hR := hr.le)
  have hid (x : Space n) : inner ℝ (r • x) (r⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simpa only [OAI.Analysis.Fourier.LocalSmoothing.angularFourier, hid, Space, finrank_euclideanSpace_fin] using hchange
theorem angularInverse_dilate {n : ℕ} (g : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (r • ξ)) x = (r ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (r⁻¹ • x) := by
  have hchange := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun ξ ↦ Complex.exp (Complex.I * ((inner ℝ (r⁻¹ • x) ξ : ℝ) : ℂ)) * g ξ)
    r (hR := hr.le)
  have hid (ξ : Space n) : inner ℝ (r⁻¹ • x) (r • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  simp only [hid, Space, finrank_euclideanSpace_fin] at hchange
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse]
  rw [hchange]
  exact smul_comm _ _ _
theorem angularInverse_smul_real {n : ℕ} (c : ℝ) (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ c • g ξ) x = c • OAI.Analysis.Fourier.LocalSmoothing.angularInverse g x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, mul_smul_comm, integral_smul]
  exact smul_comm _ _ _
theorem halfWaveIntegral_dilate {n : ℕ} (f : Space n → ℂ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ f (r • y)) x = OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * t) f (r • x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((r * t) * ‖ξ‖ : ℝ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have hphase (ξ : Space n) : (r * t) * ‖r⁻¹ • ξ‖ = t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    field_simp
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ f (r • y)) ξ) =
      (fun ξ ↦ (r ^ n)⁻¹ • g (r⁻¹ • ξ)) := by
    funext ξ
    rw [angularFourier_dilate f hr ξ]
    dsimp only [g]
    rw [hphase, mul_smul_comm]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_smul_real,
    angularInverse_dilate g (inv_pos.mpr hr)]
  simp only [inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl
public def realDilationEquiv (n : ℕ) (r : ℝ) (hr : r ≠ 0) : Space n ≃L[ℝ] Space n where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by simp [smul_smul, hr]
  right_inv x := by simp [smul_smul, hr]
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
public def schwartzDilate {n : ℕ} (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realDilationEquiv n r hr) f
@[simp] theorem schwartzDilate_apply {n : ℕ} (r : ℝ) (hr : r ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : schwartzDilate r hr f x = f (r • x) := rfl
theorem eLpNorm_dilate {n : ℕ} (f : Space n → ℂ) (hf : Measurable f) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h
theorem eLpNorm_schwartzDilate {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (schwartzDilate r hr.ne' f) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) :=
  eLpNorm_dilate f f.continuous.measurable p hr
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Oscillatory ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
theorem hasLineDerivAt_euclidean_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ v : E) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (fun y : E => ‖y‖) (⟪ξ, v⟫ / ‖ξ‖) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hnorm := hline.norm_sq
  have hsqrt := hnorm.sqrt (by simp [hξ])
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0
  convert hsqrt using 1
  · ext t
    simp
  · simp
    ring
public noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖
theorem hasLineDerivAt_euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) (T : ℝ) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (euclideanWavePhase X T)
      (⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hi := (innerSL ℝ X).hasFDerivAt.comp_hasDerivAt 0 hline
  have hn := hasLineDerivAt_euclidean_norm ξ v hξ
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0 at hn
  change HasDerivAt (fun t : ℝ => ⟪X, ξ + t • v⟫ - T * ‖ξ + t • v‖) _ 0
  exact hi.sub (hn.const_mul T)
theorem euclideanWavePhase_slope_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) {T : ℝ} (hξ : ξ ≠ 0)
    (hv : ‖v‖ = 1) (halign : ⟪X, v⟫ = ‖X‖)
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2) (hX : 3 ≤ ‖X‖) :
    ‖X‖ / 3 ≤ ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) := by
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hinner : ⟪ξ, v⟫ ≤ ‖ξ‖ := by
    simpa only [hv, mul_one] using real_inner_le_norm ξ v
  have hdiv : ⟪ξ, v⟫ / ‖ξ‖ ≤ 1 := (div_le_one hξp).mpr hinner
  have hmul := mul_le_mul_of_nonneg_left hdiv hT₀
  rw [halign]
  linarith
theorem exists_off_cone_direction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (hX : 3 ≤ ‖X‖) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪X, v⟫ = ‖X‖ ∧ ∀ (ξ : E) (T : ℝ), ξ ≠ 0 → 0 ≤ T → T ≤ 2 →
      ‖X‖ / 3 ≤ ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) := by
  have hx : 0 < ‖X‖ := by linarith
  let v : E := ‖X‖⁻¹ • X
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  have ha : ⟪X, v⟫ = ‖X‖ := by
    simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨v, hv, ha, ?_⟩
  intro ξ T hξ hT₀ hT₁
  exact euclideanWavePhase_slope_lower_bound X ξ v hξ hv ha hT₀ hT₁ hX
public noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)
theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop
theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]
theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)
theorem norm_wave_integral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X v : E) (T : ℝ) {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hsupp : ∀ k < N, (0 : E) ∉ tsupport (b k))
    (hb : ∀ k < N, ∀ ξ, HasLineDerivAt ℝ (b k) (a (k + 1) ξ) ξ v)
    (ha : ∀ k < N, ∀ ξ,
      a k ξ = ((⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) : ℝ) : ℂ) * b k ξ)
    (hinta : ∀ k ≤ N, Integrable
      (fun ξ => oscillation (euclideanWavePhase X T) h ξ * a k ξ) μ)
    (hintb : ∀ k < N, Integrable
      (fun ξ => oscillation (euclideanWavePhase X T) h ξ * b k ξ) μ) :
    ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a 0 ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖a N ξ‖ ∂μ := by
  apply norm_integral_oscillation_mul_le hh v N ?_ hb ha hinta hintb
  intro k hk ξ hξ
  apply hasLineDerivAt_euclideanWavePhase
  intro hzero
  apply hsupp k hk
  simpa only [hzero] using hξ
theorem norm_wave_integral_le_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X v : E) (T : ℝ) {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hsupp : ∀ k < N, (0 : E) ∉ tsupport (b k))
    (hb : ∀ k < N, ∀ ξ, HasLineDerivAt ℝ (b k) (a (k + 1) ξ) ξ v)
    (ha : ∀ k < N, ∀ ξ,
      a k ξ = ((⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖) : ℝ) : ℂ) * b k ξ)
    (hca : ∀ k ≤ N, Continuous (a k)) (hsa : ∀ k ≤ N, HasCompactSupport (a k))
    (hcb : ∀ k < N, Continuous (b k)) (hsb : ∀ k < N, HasCompactSupport (b k)) :
    ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a 0 ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖a N ξ‖ ∂μ := by
  have hc : Continuous (oscillation (euclideanWavePhase X T) h) := by
    apply continuous_oscillation
    unfold euclideanWavePhase
    fun_prop
  apply norm_wave_integral_le X v T hh N hsupp hb ha
  · intro k hk
    exact (hc.mul (hca k hk)).integrable_of_hasCompactSupport (hsa k hk).mul_left
  · intro k hk
    exact (hc.mul (hcb k hk)).integrable_of_hasCompactSupport (hsb k hk).mul_left
public noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ
theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left
theorem hasCompactSupport_quotientAmplitude {E : Type*} [TopologicalSpace E]
    (d : E → ℂ) {a : E → ℂ} (ha : HasCompactSupport a) :
    HasCompactSupport (quotientAmplitude d a) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (tsupport_quotientAmplitude_subset d a)
theorem contDiff_quotientAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    ContDiff ℝ ∞ (quotientAmplitude d a) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : E) ∉ tsupport (quotientAmplitude d a) :=
      fun h => hzero (tsupport_quotientAmplitude_subset d a h)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  · unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact ha.contDiffAt.mul ((hd ξ hξ).inv (hd₀ ξ))
public noncomputable def differentiateAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : E → ℂ :=
  fun ξ => fderiv ℝ (quotientAmplitude d a) ξ v
theorem differentiateAmplitude_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ} (v : E)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) :
    ContDiff ℝ ∞ (differentiateAmplitude d v a) ∧
      (0 : E) ∉ tsupport (differentiateAmplitude d v a) ∧
      HasCompactSupport (differentiateAmplitude d v a) := by
  have hq := contDiff_quotientAmplitude ha hzero hd hd₀
  have ht : tsupport (differentiateAmplitude d v a) ⊆ tsupport a :=
    (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_quotientAmplitude_subset d a)
  refine ⟨?_, fun hz => hzero (ht hz), ?_⟩
  · exact (hq.fderiv_right (by simp)).clm_apply contDiff_const
  · exact (hasCompactSupport_quotientAmplitude d hs).fderiv_apply ℝ v
public noncomputable def iteratedAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : ℕ → E → ℂ
  | 0 => a
  | k + 1 => differentiateAmplitude d v (iteratedAmplitude d v a k)
theorem iteratedAmplitude_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d a : E → ℂ} (v : E)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ d ξ) (hd₀ : ∀ ξ, d ξ ≠ 0) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedAmplitude d v a k) ∧
      (0 : E) ∉ tsupport (iteratedAmplitude d v a k) ∧
      HasCompactSupport (iteratedAmplitude d v a k) := by
  induction k with
  | zero => exact ⟨ha, hzero, hs⟩
  | succ k ih => exact differentiateAmplitude_regular v ih.1 ih.2.1 ih.2.2 hd hd₀
theorem rapid_decay_of_nonstationary_phase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a : E → ℂ} (v : E)
    (hφc : Continuous φ)
    (hφ : ∀ ξ ≠ 0, HasLineDerivAt ℝ φ (d ξ) ξ v)
    (hd : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (fun ξ => (d ξ : ℂ)) ξ)
    (hd₀ : ∀ ξ, d ξ ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation φ h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := iteratedAmplitude (fun ξ => (d ξ : ℂ)) v a
  let B := fun k => quotientAmplitude (fun ξ => (d ξ : ℂ)) (A k)
  have hdn : ∀ ξ, (d ξ : ℂ) ≠ 0 := by intro ξ; exact_mod_cast hd₀ ξ
  have hA (k : ℕ) := iteratedAmplitude_regular v ha hzero hs hd hdn k
  have hBc (k : ℕ) : ContDiff ℝ ∞ (B k) :=
    contDiff_quotientAmplitude (hA k).1 (hA k).2.1 hd hdn
  have hBs (k : ℕ) : HasCompactSupport (B k) :=
    hasCompactSupport_quotientAmplitude _ (hA k).2.2
  refine ⟨∫ ξ, ‖A N ξ‖ ∂μ, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro h hh
  apply norm_integral_oscillation_mul_le (a := A) (b := B) hh v N
  · intro k _ ξ hξ
    apply hφ ξ
    intro hz
    have hξA := tsupport_quotientAmplitude_subset (fun ξ => (d ξ : ℂ)) (A k) hξ
    exact (hA k).2.1 (hz ▸ hξA)
  · intro k _ ξ
    exact ((hBc k).differentiable (by simp) ξ).hasFDerivAt.hasLineDerivAt v
  · intro k _ ξ
    dsimp [B, quotientAmplitude]
    field_simp [hdn ξ]
  · intro k _
    exact ((continuous_oscillation hφc h).mul (hA k).1.continuous).integrable_of_hasCompactSupport
      (hA k).2.2.mul_left
  · intro k _
    exact ((continuous_oscillation hφc h).mul (hBc k).continuous).integrable_of_hasCompactSupport
      (hBs k).mul_left
theorem rapid_decay_euclidean_wave_off_cone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    (X : E) (T : ℝ) {a : E → ℂ}
    (hX : 3 ≤ ‖X‖) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a) (hs : HasCompactSupport a)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  obtain ⟨v, hv, halign, hbound⟩ := exists_off_cone_direction X hX
  let d : E → ℝ := fun ξ => ⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)
  have hd₀ : ∀ ξ, d ξ ≠ 0 := by
    intro ξ
    apply ne_of_gt
    by_cases hξ : ξ = 0
    · subst ξ
      simp only [d, inner_zero_left, norm_zero, div_zero, mul_zero, sub_zero, halign]
      linarith
    · have hb := hbound ξ T hξ hT₀ hT₁
      dsimp [d]
      linarith
  apply rapid_decay_of_nonstationary_phase (d := d) v ?_ ?_ ?_ hd₀ ha hzero hs N
  · unfold euclideanWavePhase
    fun_prop
  · intro ξ hξ
    exact hasLineDerivAt_euclideanWavePhase X ξ v T hξ
  · intro ξ hξ
    have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) ξ := contDiffAt_norm ℝ hξ
    have hi : ContDiffAt ℝ ∞ (fun y : E => ⟪y, v⟫) ξ := by
      simpa only [coe_innerSL_apply, real_inner_comm] using (innerSL ℝ v).contDiff.contDiffAt
    have hreal : ContDiffAt ℝ ∞ d ξ :=
      contDiffAt_const.sub (contDiffAt_const.mul (hi.div hn (norm_ne_zero_iff.mpr hξ)))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hreal
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Uniform ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
section JointAmplitudes
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)
theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])
theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)
theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn
public noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)
theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩
theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)
omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2
end JointAmplitudes
theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb
theorem uniform_rapid_decay_of_nonstationary_phase
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := jointAmplitude (fun q => (d q : ℂ)) v (fun q : P × E => a q.2)
  let B := fun k => quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hstart : tsupport (fun q : P × E => a q.2) ⊆ Set.univ ×ˢ S := by
    intro q hq
    exact ⟨trivial, hs (tsupport_comp_subset_preimage a continuous_snd hq)⟩
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S :=
    jointAmplitude_regular hU (ha.comp contDiff_snd).contDiffOn hv hstart hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, jointAmplitude, jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩
section WaveParameters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def waveParameterDomain : Set (E × ℝ) :=
  {p | (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10}
public def waveParameterCompact : Set (E × ℝ) :=
  Metric.sphere 0 1 ×ˢ Set.Icc 0 ((2 : ℝ) / 3)
public noncomputable def jointWaveSlope (q : (E × ℝ) × E) : ℝ :=
  ‖q.1.1‖ ^ 2 - q.1.2 * (⟪q.2, q.1.1⟫ / ‖q.2‖)
omit [InnerProductSpace ℝ E] in
theorem isOpen_waveParameterDomain : IsOpen (waveParameterDomain (E := E)) := by
  apply (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
  exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
omit [InnerProductSpace ℝ E] in
theorem waveParameterCompact_subset_domain :
    waveParameterCompact (E := E) ⊆ waveParameterDomain := by
  intro p hp
  have hn : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  change (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10
  rw [hn, abs_of_nonneg hp.2.1]
  constructor <;> linarith [hp.2.2]
theorem jointWaveSlope_pos {p : E × ℝ} (hp : p ∈ waveParameterDomain) (ξ : E) :
    0 < jointWaveSlope (p, ξ) := by
  have hr : |⟪ξ, p.1⟫ / ‖ξ‖| ≤ ‖p.1‖ := by
    by_cases hz : ξ = 0
    · simp [hz]
    · rw [abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
      apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      simpa only [mul_comm] using abs_real_inner_le_norm ξ p.1
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg p.2)
  have ht : p.2 * (⟪ξ, p.1⟫ / ‖ξ‖) ≤ |p.2| * ‖p.1‖ := by
    calc
      _ ≤ |p.2 * (⟪ξ, p.1⟫ / ‖ξ‖)| := le_abs_self _
      _ ≤ _ := by simpa only [abs_mul] using hm
  have hn : 0 < ‖p.1‖ := by have := hp.1; linarith
  have hd : |p.2| < ‖p.1‖ := by have := hp.1; have := hp.2; linarith
  have hprod := mul_lt_mul_of_pos_right hd hn
  dsimp [jointWaveSlope]
  nlinarith
theorem jointWaveSlope_contDiffAt {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (jointWaveSlope q : ℂ)) q := by
  have hw : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.1) q := contDiffAt_fst.fst
  have ht : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.2) q := contDiffAt_fst.snd
  have hξ : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.2) q := contDiffAt_snd
  have hn := (contDiffAt_norm ℝ hq).comp q hξ
  have hs : ContDiffAt ℝ ∞ jointWaveSlope q :=
    (hw.norm_sq ℝ).sub (ht.mul ((hξ.inner ℝ hw).div hn (norm_ne_zero_iff.mpr hq)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp q hs
theorem uniform_normalized_wave_decay [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (omega : E) (t : ℝ), ‖omega‖ = 1 → 0 ≤ t → t ≤ (2 : ℝ) / 3 →
      ∀ h : ℝ, 0 < h →
        ‖∫ ξ, oscillation (euclideanWavePhase omega t) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  have hk : IsCompact (waveParameterCompact (E := E)) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_of_nonstationary_phase
    (μ := μ) (φ := fun p => euclideanWavePhase p.1 p.2) (d := jointWaveSlope)
    (v := fun p : E × ℝ => p.1) isOpen_waveParameterDomain hk
    waveParameterCompact_subset_domain hs
    (by intro p _; unfold euclideanWavePhase; fun_prop) contDiff_fst
    (by
      intro p _ ξ hξ
      have hξ₀ : ξ ≠ 0 := by intro hz; exact hzero (hz ▸ hξ)
      simpa only [jointWaveSlope, real_inner_self_eq_norm_sq] using
        hasLineDerivAt_euclideanWavePhase p.1 ξ p.1 p.2 hξ₀)
    (by
      intro q hq
      apply jointWaveSlope_contDiffAt
      intro hz
      exact hzero (hz ▸ hq.2))
    (by intro q hq; exact (jointWaveSlope_pos hq.1 q.2).ne') ha (Set.Subset.refl _) N
  refine ⟨C, hC, ?_⟩
  intro omega t homega ht₀ ht₁ h hh
  apply hb (omega, t) ?_ h hh
  exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using homega, ht₀, ht₁⟩
theorem uniform_wave_integral_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ (h / ‖X‖) ^ N * C := by
  obtain ⟨C, hC, hb⟩ := uniform_normalized_wave_decay (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  let omega : E := ‖X‖⁻¹ • X
  let t : ℝ := T / ‖X‖
  have homega : ‖omega‖ = 1 := by
    simp only [omega, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have ht₀ : 0 ≤ t := div_nonneg hT₀ hr.le
  have ht₁ : t ≤ (2 : ℝ) / 3 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  have heq (ξ : E) : oscillation (euclideanWavePhase omega t) (h / ‖X‖) ξ =
      oscillation (euclideanWavePhase X T) h ξ := by
    have hp : euclideanWavePhase omega t ξ / (h / ‖X‖) = euclideanWavePhase X T ξ / h := by
      simp only [euclideanWavePhase, omega, t, real_inner_smul_left]
      field_simp
    simp only [oscillation, hp]
  simpa only [heq] using hb omega t homega ht₀ ht₁ (h / ‖X‖) (div_pos hh hr)
public noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ
theorem semiclassicalWaveKernel_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ N / (1 + ‖X‖) ^ N := by
  let n := Module.finrank ℝ E
  obtain ⟨C, hC, hb⟩ := uniform_wave_integral_off_cone (μ := μ) ha hzero hs (N + n)
  refine ⟨C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  have hr₁ : 1 ≤ ‖X‖ := by linarith
  have hbase : 1 + ‖X‖ ≤ 2 * ‖X‖ := by linarith
  have hpowers : (1 + ‖X‖) ^ N ≤ 2 ^ N * ‖X‖ ^ (N + n) := by
    calc
      _ ≤ (2 * ‖X‖) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = 2 ^ N * ‖X‖ ^ N := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (Nat.le_add_right N n)) (by positivity)
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ =
        (h ^ n)⁻¹ * ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ := by
      simp only [semiclassicalWaveKernel, n, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ (h ^ n)⁻¹ * ((h / ‖X‖) ^ (N + n) * C) :=
      mul_le_mul_of_nonneg_left (hb X T h hX hT₀ hT₁ hh) (by positivity)
    _ = C * h ^ N / ‖X‖ ^ (N + n) := by
      rw [div_pow, pow_add h]
      field_simp
    _ ≤ C * 2 ^ N * h ^ N / (1 + ‖X‖) ^ N := by
      apply (div_le_div_iff₀ (pow_pos hr _) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_left hpowers (mul_nonneg hC (pow_nonneg hh.le N)) using 1
      ring
theorem semiclassicalWaveKernel_off_cone_rpow [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 1 ≤ T → T ≤ 2 →
      0 < h → h ≤ 1 → ‖semiclassicalWaveKernel μ a h T X‖ ≤
        C * h ^ N * (Real.sqrt (1 + ‖X‖ ^ 2)) ^ (-N) := by
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs ⌈N⌉₊
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh hh₁
  have hr : 0 < 1 + ‖X‖ := by positivity
  have hq : 0 < h / (1 + ‖X‖) := div_pos hh hr
  have hq₁ : h / (1 + ‖X‖) ≤ 1 := by
    apply (div_le_one hr).mpr
    linarith [norm_nonneg X]
  have hpower : (h / (1 + ‖X‖)) ^ ⌈N⌉₊ ≤ (h / (1 + ‖X‖)) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq₁ (Nat.le_ceil N)
  have hsqrt : 0 < Real.sqrt (1 + ‖X‖ ^ 2) := by positivity
  have hsqrtle : Real.sqrt (1 + ‖X‖ ^ 2) ≤ 1 + ‖X‖ := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg X]
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ ⌈N⌉₊ / (1 + ‖X‖) ^ ⌈N⌉₊ :=
      hb X T h hX (by linarith) hT₁ hh
    _ = C * (h / (1 + ‖X‖)) ^ ⌈N⌉₊ := by rw [div_pow]; ring
    _ ≤ C * (h / (1 + ‖X‖)) ^ N := mul_le_mul_of_nonneg_left hpower hC
    _ = C * h ^ N / (1 + ‖X‖) ^ N := by rw [Real.div_rpow hh.le hr.le]; ring
    _ ≤ C * h ^ N / (Real.sqrt (1 + ‖X‖ ^ 2)) ^ N :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hh.le _))
        (Real.rpow_pos_of_pos hsqrt _) (Real.rpow_le_rpow hsqrt.le hsqrtle hN.le)
    _ = C * h ^ N * (Real.sqrt (1 + ‖X‖ ^ 2)) ^ (-N) := by
      rw [Real.rpow_neg hsqrt.le, div_eq_mul_inv]
end WaveParameters
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Kernel ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
open OAI.Analysis.Fourier.WavePackets
theorem uniform_rapid_decay_joint_amplitude
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : P × E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, OAI.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤ h ^ N * C := by
  let A := OAI.Analysis.Fourier.WavePackets.jointAmplitude (fun q => (d q : ℂ)) v a
  let B := fun k => OAI.Analysis.Fourier.WavePackets.quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S := OAI.Analysis.Fourier.WavePackets.jointAmplitude_regular hU ha hv hs hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨OAI.Analysis.Fourier.WavePackets.joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (OAI.Analysis.Fourier.WavePackets.tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, OAI.Analysis.Fourier.WavePackets.oscillation (φ p) h ξ * a (p, ξ) ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply OAI.Analysis.Fourier.WavePackets.norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, OAI.Analysis.Fourier.WavePackets.jointAmplitude, OAI.Analysis.Fourier.WavePackets.jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, OAI.Analysis.Fourier.WavePackets.quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((OAI.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (OAI.Analysis.Fourier.WavePackets.contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((OAI.Analysis.Fourier.WavePackets.continuous_oscillation (hφc p hpU) h).mul
        (OAI.Analysis.Fourier.WavePackets.contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply OAI.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩
theorem uniform_fourier_integral_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E, x ≠ 0 →
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        (‖x‖⁻¹) ^ N * C := by
  let U : Set (E × Q) := {p | 0 < ‖p.1‖}
  let K' : Set (E × Q) := Metric.sphere (0 : E) 1 ×ˢ K
  let a' : (E × Q) × E → ℂ := fun z ↦ a (z.1.2, z.2)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hK' : IsCompact K' := (isCompact_sphere (0 : E) 1).prod hK
  have hKU : K' ⊆ U := by
    intro p hp
    have hu : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
    change 0 < ‖p.1‖
    rw [hu]
    norm_num
  have ha' : ContDiff ℝ ∞ a' := ha.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hs' : tsupport a' ⊆ Set.univ ×ˢ S := by
    intro z hz
    refine ⟨trivial, ?_⟩
    exact (hs (tsupport_comp_subset_preimage a (continuous_fst.snd.prodMk continuous_snd) hz)).2
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_joint_amplitude (μ := μ) hU hK' hKU hS
    (φ := fun p ξ ↦ inner ℝ p.1 ξ) (d := fun z ↦ inner ℝ z.1.1 z.1.1)
    (v := fun p ↦ p.1) (a := a')
    (fun _ _ ↦ continuous_const.inner continuous_id) contDiff_fst
    (fun p _ ξ _ ↦ (innerSL ℝ p.1).hasFDerivAt.hasLineDerivAt p.1)
    (by
      intro z _
      have hdreal : ContDiff ℝ ∞ (fun z : (E × Q) × E ↦ inner ℝ z.1.1 z.1.1) :=
        ContDiff.inner (𝕜 := ℝ) contDiff_fst.fst contDiff_fst.fst
      exact (Complex.ofRealCLM.contDiff.comp hdreal).contDiffAt)
    (by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (ne_of_gt hz.1))
    ha'.contDiffOn hs' N
  refine ⟨C, hC, ?_⟩
  intro q hq x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm.ne']
  have hp : (u, q) ∈ K' := ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu, hq⟩
  have hbound := hb (u, q) hp (‖x‖⁻¹) (inv_pos.mpr hnorm)
  have heq (ξ : E) : OAI.Analysis.Fourier.WavePackets.oscillation (fun ξ ↦ inner ℝ u ξ) (‖x‖⁻¹) ξ =
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) := by
    have hreal : inner ℝ u ξ / ‖x‖⁻¹ = inner ℝ x ξ := by
      dsimp only [u]
      rw [real_inner_smul_left]
      field_simp
    unfold OAI.Analysis.Fourier.WavePackets.oscillation
    rw [hreal]
    congr 1
    ring
  simpa only [heq, a'] using hbound
theorem bounded_and_power_decay {a F B D : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ F)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (N : ℕ) (hsmall : F ≤ B)
    (hlarge : 0 < a → F ≤ (a⁻¹) ^ N * D) :
    F ≤ (2 ^ N * (B + D)) * (1 + a) ^ (-(N : ℝ)) := by
  have htwo : 0 ≤ (2 : ℝ) ^ N := by positivity
  have hmul : F * (1 + a) ^ N ≤ 2 ^ N * (B + D) := by
    by_cases haone : a ≤ 1
    · calc
        F * (1 + a) ^ N ≤ B * 2 ^ N :=
          mul_le_mul hsmall (pow_le_pow_left₀ (by linarith) (by linarith) N) (by positivity) hB
        _ ≤ 2 ^ N * (B + D) := by nlinarith
    · have hapos : 0 < a := by linarith
      calc
        F * (1 + a) ^ N ≤ ((a⁻¹) ^ N * D) * (2 * a) ^ N :=
          mul_le_mul (hlarge hapos) (pow_le_pow_left₀ (by linarith) (by linarith) N)
            (by positivity) (by positivity)
        _ = 2 ^ N * D := by rw [mul_pow, inv_pow]; field_simp
        _ ≤ 2 ^ N * (B + D) := by nlinarith
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + a), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (by linarith) N)).mpr hmul
theorem uniform_fourier_integral_bound
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : Continuous a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := ((hK.prod hS).image ha).isBounded.exists_pos_norm_le
  refine ⟨B * μ.real S, mul_nonneg hB.le ENNReal.toReal_nonneg, ?_⟩
  intro q hq x
  calc
    _ ≤ ∫ ξ, ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖a (q, ξ)‖ ∂μ := by
      congr 1
      ext ξ
      simp [Complex.norm_exp]
    _ ≤ B * μ.real S := by
      apply OAI.Analysis.Fourier.WavePackets.integral_norm_le_of_compact_support_bound hS
        ((subset_tsupport _).trans (OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q))
      intro ξ hξ
      exact hb _ ⟨(q, ξ), ⟨hq, hξ⟩, rfl⟩
theorem uniform_fourier_integral_polynomial_decay
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {K : Set Q} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × E → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x : E,
      ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ) ∂μ‖ ≤
        C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_bound (μ := μ) hK hS ha.continuous hs
  obtain ⟨D, hD, hd⟩ := uniform_fourier_integral_decay (μ := μ) hK hS ha hs N
  refine ⟨2 ^ N * (B + D), by positivity, ?_⟩
  intro q hq x
  exact bounded_and_power_decay (norm_nonneg _) (norm_nonneg _) hB hD N (hb q hq x)
    (fun hx ↦ hd q hq x (norm_pos_iff.mp hx))
theorem continuous_positive_fourier_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {g : E → ℂ}
    (hg : Integrable g μ) :
    Continuous (fun x : E ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ ∂μ) := by
  have hnorm (x ξ : E) : ‖Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ‖ = ‖g ξ‖ := by
    simp [Complex.norm_exp]
  have hi (x : E) : Integrable (fun ξ ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ) μ := by
    have hc : Continuous (fun ξ : E ↦ Complex.exp (Complex.I * (inner ℝ x ξ : ℂ))) := by fun_prop
    exact hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ (hnorm x ξ).le)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
  · exact Filter.Eventually.of_forall fun z ↦ (hi z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun ξ ↦ (hnorm z ξ).le
  · exact hg.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ Continuous.tendsto (by fun_prop) x
theorem uniform_fourier_integral_L1
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
    {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)‖) ≤ C := by
  obtain ⟨D, hD, hb⟩ := uniform_fourier_integral_polynomial_decay (μ := (volume : Measure (Space n)))
    hK hS ha hs (n + 1)
  let w : Space n → ℝ := fun x ↦ D * (1 + ‖x‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw : Integrable w := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    simp [Space]
  refine ⟨∫ x, w x, integral_nonneg (fun x ↦ mul_nonneg hD (Real.rpow_nonneg (by positivity) _)), ?_⟩
  intro q hq
  have hslice : HasCompactSupport (fun ξ ↦ a (q, ξ)) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (OAI.Analysis.Fourier.WavePackets.tsupport_slice_subset hS.isClosed hs q)
  have hqa : Integrable (fun ξ ↦ a (q, ξ)) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hslice
  have hi : Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ)) :=
    hw.mono' (continuous_positive_fourier_integral hqa).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ hb q hq x)
  exact ⟨hi, integral_mono_ae hi.norm hw (Filter.Eventually.of_forall fun x ↦ hb q hq x)⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Tail ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h T : ℝ) :
    Continuous (semiclassicalWaveKernel μ a h T) := by
  apply continuous_const.mul
  apply continuous_of_dominated
    (bound := fun ξ => ‖a ξ‖)
  · intro X
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro X
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop
public noncomputable def waveTail (μ : Measure E) (a : E → ℂ) (h T : ℝ) : E → ℂ :=
  {X : E | 3 ≤ ‖X‖}.indicator (semiclassicalWaveKernel μ a h T)
omit [FiniteDimensional ℝ E] in
theorem stronglyMeasurable_waveTail {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h T : ℝ) :
    StronglyMeasurable (waveTail μ a h T) := by
  apply (continuous_semiclassicalWaveKernel ha hs h T).stronglyMeasurable.indicator
  exact measurableSet_le measurable_const measurable_norm
theorem waveTail_uniform_majorant {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ X, ‖waveTail μ a h T X‖ ≤
        C * h ^ N * (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  let d := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs (N + d)
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ X
  by_cases hX : 3 ≤ ‖X‖
  · rw [waveTail, Set.indicator_of_mem (show X ∈ {X : E | 3 ≤ ‖X‖} from hX)]
    have hw : 1 ≤ 1 + ‖X‖ := by linarith [norm_nonneg X]
    have hp : h ^ (N + d) ≤ h ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
    have hwp : (1 + ‖X‖) ^ d ≤ (1 + ‖X‖) ^ (N + d) :=
      pow_le_pow_right₀ hw (Nat.le_add_left d N)
    calc
      _ ≤ C * h ^ (N + d) / (1 + ‖X‖) ^ (N + d) := hb X T h hX hT₀ hT₁ hh
      _ ≤ C * h ^ N / (1 + ‖X‖) ^ d := by
        apply div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le _))
          (mul_le_mul_of_nonneg_left hp hC) (by positivity) hwp
      _ = _ := by
        rw [Real.rpow_neg (by positivity), ← Nat.cast_one, ← Nat.cast_add,
          Real.rpow_natCast]
        rfl
  · simp only [waveTail, Set.indicator_of_notMem (show X ∉ {X : E | 3 ≤ ‖X‖} from hX), norm_zero]
    positivity
theorem waveTail_integrable_and_L1_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Integrable (waveTail μ a h T) μ ∧
      (∫ X, ‖waveTail μ a h T X‖ ∂μ) ≤ C * h ^ N := by
  let w : E → ℝ := fun X => (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ))
  have hi : Integrable w μ := integrable_one_add_norm (by linarith)
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := μ) ha hzero hs N
  refine ⟨C * ∫ X, w X ∂μ, mul_nonneg hC (integral_nonneg fun X => by positivity), ?_⟩
  intro T h hT₀ hT₁ hh hh₁
  have hbound := hb T h hT₀ hT₁ hh hh₁
  have hint : Integrable (waveTail μ a h T) μ :=
    (hi.const_mul (C * h ^ N)).mono'
      (stronglyMeasurable_waveTail ha.continuous hs h T).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ X, C * h ^ N * w X ∂μ := integral_mono hint.norm (hi.const_mul _) hbound
    _ = _ := by rw [integral_const_mul]; ring
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Young ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal NNReal
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb
section Convolution
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring
public noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ
theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (complexConvolution k f μ) μ := by
  have hsub : Measure.QuasiMeasurePreserving (fun p : G × G => p.1 - p.2) (μ.prod μ) μ := by
    refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
    have hsec (y : G) : μ ((fun x => x - y) ⁻¹' s) = 0 := by
      rw [show (fun x => x - y) = (· + (-y)) by funext x; rw [sub_eq_add_neg],
        ← Measure.map_apply (measurable_add_const (-y)) hs, map_add_right_eq_self]
      exact h0
    change (∫⁻ y, μ ((fun x => x - y) ⁻¹' s) ∂μ) = 0
    exact (lintegral_eq_zero_iff' (by measurability)).mpr (Filter.Eventually.of_forall hsec)
  have hprod : AEStronglyMeasurable (fun p : G × G => k p.2 * f (p.1 - p.2)) (μ.prod μ) :=
    (hk.comp_snd (μ := μ)).mul (hf.comp_quasiMeasurePreserving hsub)
  exact hprod.integral_prod_right'
theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb
theorem eLpNorm_complexConvolution_le {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have heq : complexConvolution k f μ = complexConvolution (hk.mk k) (hf.mk f) μ :=
    (by
    funext x
    apply integral_congr_ae
    have hshift : (fun y => f (x - y)) =ᵐ[μ] (fun y => hf.mk f (x - y)) := by
      have hqm : Measure.QuasiMeasurePreserving (fun y => x - y) μ μ := by
        refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
        have hcomp : (fun y : G => x - y) ⁻¹' s = Neg.neg ⁻¹' ((fun y : G => x + y) ⁻¹' s) := by
          ext y; simp [sub_eq_add_neg]
        rw [Measure.map_apply (by fun_prop) hs, hcomp,
          ← Measure.map_apply measurable_neg (hs.preimage (measurable_const_add x)),
          Measure.map_neg_eq_self,
          ← Measure.map_apply (measurable_const_add x) hs,
          show (fun y : G => x + y) = (· + x) by funext y; exact add_comm x y,
          map_add_right_eq_self]
        exact h0
      exact hqm.ae_eq hf.ae_eq_mk
    filter_upwards [hk.ae_eq_mk, hshift] with y hy1 hy2
    rw [hy1, hy2])
  rw [heq, eLpNorm_congr_ae hk.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_complexConvolution_le_of_measurable hk.stronglyMeasurable_mk.measurable
    hf.stronglyMeasurable_mk.measurable hp hp_top
theorem memLp_complexConvolution {k f : G → ℂ}
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    MemLp (complexConvolution k f μ) p μ :=
  ⟨aestronglyMeasurable_complexConvolution hk.aestronglyMeasurable hf.aestronglyMeasurable,
    (eLpNorm_complexConvolution_le hk.aestronglyMeasurable hf.aestronglyMeasurable hp hp_top).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hk).eLpNorm_lt_top hf.eLpNorm_lt_top)⟩
theorem complexConvolution_integrable_ae_of_measurable {k f : G → ℂ}
    (hkm : Measurable k) (hfm : Measurable f)
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => k y * f (x - y)) μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  let F : G → ℝ≥0∞ := fun x => ∫⁻ y, ‖k y‖ₑ * ‖f (x - y)‖ₑ ∂μ
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hfinite : (∫⁻ x, F x ^ p.toReal ∂μ) < ⊤ := by
    apply (lintegral_convolution_rpow_le hkm.enorm hfm.enorm hpr).trans_lt
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hpr₀.le
        (by simpa only [hasFiniteIntegral_iff_enorm] using hk.hasFiniteIntegral.ne))
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀ hp_top hf.eLpNorm_lt_top)
  filter_upwards [ae_lt_top (hFm.pow_const p.toReal) hfinite.ne] with x hx
  refine ⟨(hkm.mul (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [enorm_mul] using (ENNReal.rpow_lt_top_iff_of_pos hpr₀).mp hx
theorem complexConvolution_integrable_ae {k f : G → ℂ}
    (hk : Integrable k μ) {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => k y * f (x - y)) μ := by
  let hkm := hk.aestronglyMeasurable
  let hfm := hf.aestronglyMeasurable
  have hki : Integrable (hkm.mk k) μ := hk.congr hkm.ae_eq_mk
  have hfi : MemLp (hfm.mk f) p μ := hf.ae_eq hfm.ae_eq_mk
  filter_upwards [complexConvolution_integrable_ae_of_measurable
    hkm.stronglyMeasurable_mk.measurable hfm.stronglyMeasurable_mk.measurable
    hki hfi hp hp_top] with x hx
  apply hx.congr
  filter_upwards [hkm.ae_eq_mk,
    hfm.ae_eq_mk.comp_tendsto
      (quasiMeasurePreserving_sub_left_of_right_invariant μ x).tendsto_ae] with y hy hz
  change f (x - y) = hfm.mk f (x - y) at hz
  simp only [hy, hz]
end Convolution
section WaveTail
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
theorem waveTail_convolution_integrable_ae {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) {T h : ℝ}
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2) (hh : 0 < h) (hh₁ : h ≤ 1)
    {f : E → ℂ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => waveTail μ a h T y * f (x - y)) μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_integrable_and_L1_bound (μ := μ) ha hzero hs 0
  exact complexConvolution_integrable_ae (hb T h hT₀ hT₁ hh hh₁).1 hf hp hp_top
theorem waveTail_convolution_eLpNorm_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ (f : E → ℂ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → MemLp f p μ →
        MemLp (complexConvolution (waveTail μ a h T) f μ) p μ ∧
        eLpNorm (complexConvolution (waveTail μ a h T) f μ) p μ ≤
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_integrable_and_L1_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ f p hp hp_top hf
  obtain ⟨hint, hnorm⟩ := hb T h hT₀ hT₁ hh hh₁
  refine ⟨memLp_complexConvolution hint hf hp hp_top, ?_⟩
  apply (eLpNorm_complexConvolution_le hint.aestronglyMeasurable
    hf.aestronglyMeasurable hp hp_top).trans
  apply mul_le_mul' ?_ le_rfl
  have heq := (memLp_one_iff_integrable.mpr hint).eLpNorm_eq_integral_rpow_norm
    one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one] at heq
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hnorm
end WaveTail
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Spacetime ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
theorem eLpNorm_prod_le_of_slice_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [SFinite ν] [SFinite μ]
    (hmass : ν Set.univ = 1) {F : A × B → ℂ}
    (hF : AEStronglyMeasurable F (ν.prod μ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤) {C : ℝ≥0∞}
    (hb : ∀ᵐ t ∂ν, eLpNorm (fun x => F (t, x)) p μ ≤ C) :
    eLpNorm F p (ν.prod μ) ≤ C := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    lintegral_prod _ (hF.enorm.pow_const p.toReal)]
  have hs : (∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ p.toReal ∂μ ∂ν) ≤ C ^ p.toReal := by
    calc
      _ ≤ ∫⁻ _t, C ^ p.toReal ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb, hF.prodMk_left] with t ht htm
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top] at ht
        have htp := ENNReal.rpow_le_rpow ht hpr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] using htp
      _ = _ := by rw [lintegral_const, hmass, mul_one]
  have hsp := ENNReal.rpow_le_rpow hs (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one] using hsp
section WaveTail
open scoped ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop
omit [FiniteDimensional ℝ E] in
theorem measurable_waveTail_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × E => waveTail μ a h q.1 q.2) := by
  have heq : (fun q : ℝ × E => waveTail μ a h q.1 q.2) =
      {q : ℝ × E | 3 ≤ ‖q.2‖}.indicator
        (fun q => semiclassicalWaveKernel μ a h q.1 q.2) := by
    funext q
    by_cases hq : 3 ≤ ‖q.2‖ <;> simp [waveTail, Set.indicator, hq]
  rw [heq]
  apply (continuous_semiclassicalWaveKernel_spacetime ha hs h).measurable.indicator
  exact measurableSet_le measurable_const (measurable_norm.comp measurable_snd)
theorem stronglyMeasurable_waveTail_convolution_spacetime_of_measurable {a f : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) (hf : Measurable f) :
    StronglyMeasurable (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × E) × E =>
      waveTail μ a h q.1.1 q.2 * f (q.1.2 - q.2)) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_waveTail_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact hm.integral_prod_right'
theorem stronglyMeasurable_waveTail_convolution_spacetime {a f : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) := by
  have heq : (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2) =
      (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) (hf.mk f) μ q.2) := by
    funext q
    exact congrFun (convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      (Filter.EventuallyEq.rfl : waveTail μ a h q.1 =ᵐ[μ] waveTail μ a h q.1) hf.ae_eq_mk) q.2
  rw [heq]
  exact stronglyMeasurable_waveTail_convolution_spacetime_of_measurable ha hs h
    hf.stronglyMeasurable_mk.measurable
theorem waveTail_convolution_spacetime_bound {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : E → ℂ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → MemLp f p μ →
        MemLp (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
          p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ∧
        eLpNorm (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
          p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ≤
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
  obtain ⟨C, hC, hb⟩ := waveTail_convolution_eLpNorm_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ f p hp hp_top hf
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hbound : eLpNorm (fun q : ℝ × E => complexConvolution (waveTail μ a h q.1) f μ q.2)
      p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod μ) ≤
      ENNReal.ofReal (C * h ^ N) * eLpNorm f p μ := by
    apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc])
      (stronglyMeasurable_waveTail_convolution_spacetime ha.continuous hs h
        hf.aestronglyMeasurable).aestronglyMeasurable hp₀ hp_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
    exact (hb T h (by linarith [hT.1]) hT.2 hh hh₁ f p hp hp_top hf).2
  exact ⟨⟨(stronglyMeasurable_waveTail_convolution_spacetime ha.continuous hs h hf.aestronglyMeasurable).aestronglyMeasurable, hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hbound⟩
end WaveTail
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Periodization ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
public noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
public instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance
public instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance
theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi
theorem integerLattice_norm_ge_one {n : ℕ} {k : integerLattice n} (hk : k ≠ 0) :
    1 ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
  have hex : ∃ i, (k : EuclideanSpace ℝ (Fin n)) i ≠ 0 := by
    by_contra! h
    apply hk
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm⟩ := integerLattice_coordinate k i
  have hm₀ : m ≠ 0 := by intro hz; apply hi; simpa [hz] using hm.symm
  have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : 0 < |m| := abs_pos.mpr hm₀
    exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
  calc
    (1 : ℝ) ≤ |(k : EuclideanSpace ℝ (Fin n)) i| := hm ▸ hm₁
    _ ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (k : EuclideanSpace ℝ (Fin n)) i
theorem euclidean_norm_le_of_coordinate_abs_le {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).mpr (h i)
theorem periodization_separation {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) (k : integerLattice n) :
    (189 : ℝ) / 2 * ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have hc : ∀ i, |(((189 : ℝ) / 2) • (k : EuclideanSpace ℝ (Fin n))) i| ≤
      |(z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))) i| := by
    intro i
    obtain ⟨m, hm⟩ := integerLattice_coordinate k i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ← hm, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)]
    by_cases hm₀ : m = 0
    · simp [hm₀]
    · have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : 0 < |m| := abs_pos.mpr hm₀
        exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
      have ht : 100 * |(m : ℝ)| ≤ |z i + 100 * (m : ℝ)| + |z i| := by
        calc
          _ = |(z i + 100 * (m : ℝ)) - z i| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          _ ≤ _ := abs_sub _ _
      linarith [hz i]
  have hb := euclidean_norm_le_of_coordinate_abs_le hc
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)] using hb
theorem periodization_off_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) {k : integerLattice n} (hk : k ≠ 0) :
    3 ≤ ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have h₁ := integerLattice_norm_ge_one hk
  have h₂ := periodization_separation z hz k
  linarith
public noncomputable def periodizationRemainderTerm {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : integerLattice n) : ℂ :=
  if k = 0 then 0 else semiclassicalWaveKernel μ a h T (z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))
public noncomputable def periodizationRemainder {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : integerLattice n, periodizationRemainderTerm μ a h T z k
theorem periodizationRemainder_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
      (∀ i, |z i| ≤ (11 : ℝ) / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) ∧
      ‖periodizationRemainder μ a h T z‖ ≤ C * h ^ N := by
  let d := Module.finrank ℤ (integerLattice n) + 1
  let M := N + d
  let w : integerLattice n → ℝ := fun k => ‖k‖⁻¹ ^ M
  have hw : Summable w := ZLattice.summable_norm_pow_inv (integerLattice n) M (by dsimp [M, d]; omega)
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs M
  refine ⟨C * ∑' k, w k, mul_nonneg hC (tsum_nonneg fun k => by positivity), ?_⟩
  intro z T h hz hT₀ hT₁ hh hh₁
  have hbound (k : integerLattice n) :
      ‖periodizationRemainderTerm μ a h T z k‖ ≤ (C * h ^ N) * w k := by
    by_cases hk : k = 0
    · simp only [periodizationRemainderTerm, if_pos hk, norm_zero]
      positivity
    · simp only [periodizationRemainderTerm, if_neg hk]
      have hk₁ := integerLattice_norm_ge_one hk
      have hk₀ : 0 < ‖(k : EuclideanSpace ℝ (Fin n))‖ := lt_of_lt_of_le zero_lt_one hk₁
      have hr := periodization_separation z hz k
      have hr' : ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
          1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by linarith
      have hp : h ^ M ≤ h ^ N := by
        dsimp [M]
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
      calc
        _ ≤ C * h ^ M / (1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖) ^ M :=
          hb _ T h (periodization_off_cone z hz hk) hT₀ hT₁ hh
        _ ≤ C * h ^ N / ‖(k : EuclideanSpace ℝ (Fin n))‖ ^ M :=
          div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le N))
            (mul_le_mul_of_nonneg_left hp hC) (pow_pos hk₀ M)
            (pow_le_pow_left₀ hk₀.le hr' M)
        _ = _ := by simp only [w, div_eq_mul_inv, inv_pow, Submodule.norm_coe]
  have hsbound := hw.mul_left (C * h ^ N)
  have hsnorm : Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) :=
    hsbound.of_nonneg_of_le (fun k => norm_nonneg _) hbound
  refine ⟨hsnorm, ?_⟩
  have hsum := hsnorm.of_norm.hasSum.norm_le_of_bounded hsbound.hasSum hbound
  simpa only [periodizationRemainder, tsum_mul_left, mul_assoc, mul_left_comm, mul_comm] using hsum
theorem measurable_periodizationRemainder_spacetime {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationRemainder μ a h q.1 q.2) := by
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp only [periodizationRemainderTerm, if_pos hk]
    fun_prop
  · simp only [periodizationRemainderTerm, if_neg hk]
    apply Continuous.measurable
    have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (q.1, q.2 + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        semiclassicalWaveKernel μ a h q.1 q.2) :=
      continuous_semiclassicalWaveKernel_spacetime (E := EuclideanSpace ℝ (Fin n))
        (μ := μ) ha hs h
    convert hc.comp hmap using 1
    rfl
public def coordinateCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ r}
theorem coordinateCube_displacement {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n)}
    (hX : X ∈ coordinateCube n (1 / 2)) (hY : Y ∈ coordinateCube n 5) :
    ∀ i, |(X - Y) i| ≤ (11 : ℝ) / 2 := by
  intro i
  calc
    _ ≤ |X i| + |Y i| := abs_sub _ _
    _ ≤ _ := by linarith [hX i, hY i]
public noncomputable def periodizationError {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a f : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ Y, periodizationRemainder μ a h T (X - Y) * f Y ∂μ
theorem periodizationError_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (X : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
        X ∈ coordinateCube n (1 / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
        Integrable (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ ∧
        ‖periodizationError μ a f h T X‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := periodizationRemainder_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport X T h hX hT₀ hT₁ hh hh₁
  have hpoint : ∀ᵐ Y ∂μ, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ≤
      C * h ^ N * ‖f Y‖ := by
    filter_upwards [hsupport] with Y hY
    by_cases hfY : f Y = 0
    · simp [hfY]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hb (X - Y) T h (coordinateCube_displacement hX (hY hfY)) hT₀ hT₁ hh hh₁).2
        (norm_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ :=
    (((measurable_periodizationRemainder_spacetime ha.continuous hs h).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hint := (hf.norm.const_mul (C * h ^ N)).mono' hmeas hpoint
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ Y, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ Y, C * h ^ N * ‖f Y‖ ∂μ := integral_mono_ae hint.norm (hf.norm.const_mul _) hpoint
    _ = _ := integral_const_mul _ _
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Local ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff ENNReal
theorem isCompact_coordinateCube (n : ℕ) (r : ℝ) : IsCompact (coordinateCube n r) := by
  have heq : coordinateCube n r =
      WithLp.toLp 2 '' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, rfl⟩
      · intro i; exact (abs_le.mp (hx i)).1
      · intro i; exact (abs_le.mp (hx i)).2
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
theorem measurableSet_coordinateCube (n : ℕ) (r : ℝ) : MeasurableSet (coordinateCube n r) :=
  (isCompact_coordinateCube n r).isClosed.measurableSet
theorem volume_coordinateCube (n : ℕ) (r : ℝ) :
    volume (coordinateCube n r) = ENNReal.ofReal (2 * r) ^ n := by
  have heq : coordinateCube n r =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    simp only [coordinateCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, abs_le, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi, sub_neg_eq_add, two_mul]
theorem one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 - 1 / p.toReal := by
  by_cases hp_top : p = ⊤
  · simp [hp_top]
  · have hpr : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpr)
theorem eLpNorm_eq_restrict_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · have hz : f x = 0 := by by_contra h; exact hxs (hx h)
    simp [hxs, hz]
theorem integrable_of_memLp_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p μ) (hsupport : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) :
    Integrable f μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_restrict_of_ae_support hs hsupport 1]
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict).trans_lt
  apply ENNReal.mul_lt_top (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  apply ENNReal.rpow_lt_top_of_nonneg
  · simpa using one_sub_inv_toReal_nonneg hp
  · simpa using hμs.ne
section Periodization
variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
theorem stronglyMeasurable_periodizationError_spacetime
    {a f : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      periodizationRemainder μ a h q.1.1 (q.1.2 - q.2) * hf.mk f q.2) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_periodizationRemainder_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        ∫ Y, periodizationRemainder μ a h q.1 (q.2 - Y) * hf.mk f Y ∂μ) := by
    funext q
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with Y hY
    rw [hY]
  rw [heq]
  exact hm.integral_prod_right'
public noncomputable def localSpacetimeMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (μ.restrict (coordinateCube n (1 / 2)))
theorem periodizationError_local_eLpNorm_bound
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ h : ℝ, 0 < h → h ≤ 1 →
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError μ a f h q.1 q.2)
          p (localSpacetimeMeasure μ) ≤
          μ (coordinateCube n (1 / 2)) ^ p.toReal⁻¹ *
            ENNReal.ofReal (C * h ^ N) *
            (eLpNorm f p μ * μ (coordinateCube n 5) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport p hp h hh hh₁
  have hpoint : ∀ᵐ q ∂localSpacetimeMeasure μ,
      ‖periodizationError μ a f h q.1 q.2‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
    have ht := ae_restrict_mem (μ := volume) (s := Set.Icc (1 : ℝ) 2) measurableSet_Icc
    have hx := ae_restrict_mem (μ := μ) (s := coordinateCube n (1 / 2)) (measurableSet_coordinateCube _ _)
    have hboth : ∀ᵐ q ∂localSpacetimeMeasure μ,
        q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
        (ht.mono fun T hT => hx.mono fun X hX => ⟨hT, hX⟩)
    filter_upwards [hboth] with q hq
    exact (hb f hf hsupport q.2 q.1 h hq.2 (by linarith [hq.1.1]) hq.1.2 hh hh₁).2
  have he := eLpNorm_le_of_ae_bound (p := p) hpoint
  have hm : localSpacetimeMeasure μ Set.univ = μ (coordinateCube n (1 / 2)) := by
    rw [localSpacetimeMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  rw [hm, ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have hnorm : ENNReal.ofReal (∫ Y, ‖f Y‖ ∂μ) = eLpNorm f 1 μ := by
    have heq := (memLp_one_iff_integrable.mpr hf).eLpNorm_eq_integral_rpow_norm
      one_ne_zero ENNReal.one_ne_top
    simpa using heq.symm
  rw [hnorm] at he
  apply he.trans
  rw [← mul_assoc]
  apply mul_le_mul' le_rfl
  rw [eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport 1,
    eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport p]
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict
end Periodization
theorem periodizationError_local_bound {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ≥0∞),
      1 ≤ p → MemLp f p volume →
      (∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ∧
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ≤ ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := periodizationError_local_eLpNorm_bound (μ := volume) ha hzero hs N
  refine ⟨C * 10 ^ n, mul_nonneg hC (by positivity), ?_⟩
  intro f p hp hf hsupport h hh hh₁
  have hfi : Integrable f volume := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsupport
  have he := hb f hfi hsupport p hp h hh hh₁
  norm_num [volume_coordinateCube] at he
  have hfac : ((10 : ℝ≥0∞) ^ n) ^ (1 - 1 / p.toReal) ≤ (10 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((10 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ 1 / p.toReal := by positivity
          linarith
      _ = _ := ENNReal.rpow_one _
  have hbound : eLpNorm
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
      p (localSpacetimeMeasure volume) ≤
      ENNReal.ofReal (C * 10 ^ n * h ^ N) * eLpNorm f p volume := by
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal (C * h ^ N) * (eLpNorm f p volume * (10 : ℝ≥0∞) ^ n) := by
        gcongr
        simpa only [one_div] using hfac
      _ = _ := by
        rw [show C * 10 ^ n * h ^ N = (C * h ^ N) * 10 ^ n by ring,
          ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ENNReal.ofReal_pow (by norm_num)]
        norm_num [mul_assoc, mul_comm, mul_left_comm]
  exact ⟨⟨(stronglyMeasurable_periodizationError_spacetime ha.continuous hs h hf.aestronglyMeasurable).aestronglyMeasurable, hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hbound⟩
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Periodic ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))
theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi
theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩
public noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2
public noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k
public noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)
theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]
public noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x
public noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x
theorem summable_periodicHalfWave {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    Summable (fun k : Fin n → ℤ => periodicSymbol φ h T k *
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) := by
  apply summable_of_hasFiniteSupport
  apply (finite_support_periodicSymbol hs hh T).subset
  intro k hk
  contrapose! hk
  simp only [Function.mem_support, not_not] at *
  simp [hk]
theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]
theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]
theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)
theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Poisson ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
public def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)
theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)
theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]
theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm
theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm
theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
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
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl
public noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x
theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm
theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i
theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap
theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]
theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]
theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩
theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Summable.of_finite
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hfin : Module.finrank ℤ (integerLattice n) = n := by
    let e : (Fin n → ℤ) ≃ₗ[ℤ] integerLattice n :=
      { toEquiv := integerLatticeEquiv n
        map_add' := fun a b => Subtype.ext (by
          ext i; change (((a i + b i : ℤ) : ℝ)) = (a i : ℝ) + (b i : ℝ); push_cast; rfl)
        map_smul' := fun r a => Subtype.ext (by
          ext i; change (((r * a i : ℤ) : ℝ)) = r • (a i : ℝ); simp [zsmul_eq_mul]) }
    rw [← e.finrank_eq, Module.finrank_pi]
    simp
  have hnM : n < M := hfin ▸ hM
  let s : ℝ := (M : ℝ) / n
  have hs : 1 < s := by
    rw [one_lt_div (by exact_mod_cast hn)]
    exact_mod_cast hnM
  have h1d : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ s)⁻¹) := by
    have hnat : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ s)⁻¹) := by
      have h0 : Summable (fun m : ℕ => ((m : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
      exact (summable_nat_add_iff 1).mpr h0 |>.congr fun m => by simp [add_comm]
    exact Summable.of_nat_of_neg (hnat.congr fun m => by simp) (hnat.congr fun m => by simp)
  have hprod : ∀ m : ℕ, Summable (fun k : Fin m → ℤ => ∏ i : Fin m, ((1 + |(k i : ℝ)|) ^ s)⁻¹) := by
    intro m
    induction m with
    | zero => exact Summable.of_finite
    | succ m ih =>
      have hmul := h1d.mul_of_nonneg ih (fun a => by positivity)
        (fun k => Finset.prod_nonneg fun _ _ => by positivity)
      let e : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) := (Fin.snocEquiv (fun _ => ℤ)).symm
      refine (hmul.comp_injective e.injective).congr fun k => ?_
      simp only [Function.comp_def, e, Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc, mul_comm]
      rfl
  refine (hprod n).of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hle_i (i : Fin n) : (1 + |(k i : ℝ)|) ^ s ≤ (1 + ‖integerVector k‖) ^ s := by
    have hci : |(k i : ℝ)| ≤ ‖integerVector k‖ := by
      simpa only [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin n => (k j : ℝ))) i
    exact Real.rpow_le_rpow (by positivity) (add_le_add_right hci 1) (by linarith)
  have hprod_le : (∏ i : Fin n, (1 + |(k i : ℝ)|) ^ s) ≤ (1 + ‖integerVector k‖) ^ M := by
    calc
      _ ≤ ∏ _i : Fin n, (1 + ‖integerVector k‖) ^ s :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hle_i i
      _ = ((1 + ‖integerVector k‖) ^ s) ^ n := by simp
      _ = (1 + ‖integerVector k‖) ^ (s * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = (1 + ‖integerVector k‖) ^ M := by
        rw [show s * (n : ℝ) = (M : ℝ) from div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),
          Real.rpow_natCast]
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun _ _ => by positivity) hprod_le
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x
theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring
theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring
theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  exact ((by
    have heq : (fun b : Fin n → ℤ => (ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n)))
        (f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector b)))) = fun k => f (integerVector k) := by
      funext k; simp; rfl
    rw [heq] at ha; exact ha) : Summable (fun k : Fin n → ℤ => f (integerVector k)))
theorem summable_norm_schwartz_lattice_add {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Fin n → ℤ => ‖f (integerVector k + x)‖) := by
  let K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨{x}, isCompact_singleton⟩
  apply (schwartz_lattice_locally_summable f K).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  exact ((f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K).norm_coe_le_norm
    ⟨x, rfl⟩
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.KernelIdentity ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform
public noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ
theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left
theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)
public noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))
theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl
theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]
theorem waveFourier_integrand_identity {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {h : ℝ} (hh : h ≠ 0) (T : ℝ)
    (X ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.exp (((2 * Real.pi * ⟪ξ, (1 / 100 : ℝ) • X⟫ : ℝ) : ℂ) * Complex.I) *
        waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) =
      oscillation (euclideanWavePhase X T) h ((h * (2 * Real.pi / 100)) • ξ) *
        φ ((h * (2 * Real.pi / 100)) • ξ) := by
  unfold waveAmplitude oscillation euclideanWavePhase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_smul_right, real_inner_comm ξ X]
  push_cast
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp [hh']
  ring
theorem inverseSymbol_eq_semiclassicalKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    ((100 : ℂ) ^ n)⁻¹ * (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T))
      ((1 / 100 : ℝ) • X) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * semiclassicalWaveKernel volume φ h T X := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [smul_eq_mul, periodicSchwartzSymbol_apply]
  simp_rw [waveFourier_integrand_identity φ hh.ne' T X]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ)
    (h * (2 * Real.pi / 100)) (hR := by positivity)]
  simp only [semiclassicalWaveKernel, finrank_euclideanSpace, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hh', hpi]
  have hfactor : (1 / 50 : ℂ) ^ n * (100 : ℂ) ^ n = (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  linear_combination -(∫ ξ, oscillation (euclideanWavePhase X T) h ξ * φ ξ) *
    (Real.pi : ℂ) ^ n * (h : ℂ) ^ n * hfactor
theorem periodicKernel_eq_lattice_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      ∑' k : Fin n → ℤ, (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k) := by
  rw [periodicKernel_eq_inverseSymbol_sum hs hφ hzero hh]
  apply tsum_congr
  intro k
  have hx : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
theorem periodicKernel_eq_kernel_add_remainder {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        (semiclassicalWaveKernel volume φ h T X + periodizationRemainder volume φ h T X) := by
  classical
  have hx (k : Fin n → ℤ) : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  have hsum : Summable (fun k : Fin n → ℤ => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) := by
    apply ((summable_norm_schwartz_lattice_add
      (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) ((1 / 100 : ℝ) • X)).of_norm.mul_left
        (((100 : ℂ) ^ n)⁻¹)).congr
    intro k
    rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
  have hzeroEq : integerLatticeEquiv n 0 = 0 := by
    apply Subtype.ext
    ext i
    simp [integerLatticeEquiv, integerVector]
  have hz (k : Fin n → ℤ) : integerLatticeEquiv n k = 0 ↔ k = 0 := by
    rw [← hzeroEq]
    exact (integerLatticeEquiv n).injective.eq_iff
  have htail : (∑' k : Fin n → ℤ,
      if k = 0 then 0 else semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) =
      periodizationRemainder volume φ h T X := by
    have he := (integerLatticeEquiv n).tsum_eq (periodizationRemainderTerm volume φ h T X)
    unfold periodizationRemainder
    convert he using 1
    congr 1
    funext k
    simp only [periodizationRemainderTerm, hz]
    rfl
  rw [periodicKernel_eq_lattice_sum hs hφ hzero hh, hsum.tsum_eq_add_tsum_ite 0]
  have hvec : integerVector (0 : Fin n → ℤ) = 0 := by ext i; simp [integerVector]
  simp only [hvec, smul_zero, add_zero]
  rw [mul_add]
  congr 1
  rw [← htail, ← tsum_mul_left]
  apply tsum_congr
  intro k
  split_ifs <;> simp
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.ConvolutionIdentity ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace
theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y
theorem frequencyHalfWave_eq_complexConvolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X = (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      complexConvolution (semiclassicalWaveKernel volume φ h T) f volume X := by
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hf X).2]
  congr 1
  simpa only [complexConvolution, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) volume X).symm
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Multiplier ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_normalized_dilate_one {n : ℕ} (K : Space n → ℂ) (hK : Measurable K)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (fun x ↦ (h ^ n)⁻¹ • K (h⁻¹ • x)) 1 volume = eLpNorm K 1 volume := by
  change eLpNorm ((h ^ n)⁻¹ • (fun x ↦ K (h⁻¹ • x))) 1 volume = _
  rw [eLpNorm_const_smul, eLpNorm_dilate K hK 1 (inv_pos.mpr hh)]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_pow, inv_inv]
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hh.le n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le n))]
  simp [hh.ne']
theorem continuous_angularInverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) := by
  change Continuous ((((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ))
  exact (continuous_positive_fourier_integral hg).const_smul _
theorem angularInverse_scaled_eq_waveKernel {n : ℕ} (φ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) x =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h 0 x := by
  rw [← OAI.Analysis.Fourier.WavePackets.scaled_wave_integral φ hh 0 x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [OAI.Analysis.Fourier.WavePackets.oscillation, OAI.Analysis.Fourier.WavePackets.euclideanWavePhase, zero_mul, sub_zero, div_one]
  rw [mul_comm (inner ℝ x ξ : ℂ) Complex.I]
theorem frequencyHalfWave_zero_eq_convolution {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f x = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume x := by
  rw [OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_complexConvolution hφ hc hh 0 hf]
  simp only [OAI.Analysis.Fourier.WavePackets.complexConvolution, angularInverse_scaled_eq_waveKernel φ hh,
    mul_assoc, integral_const_mul]
theorem eLpNorm_angularInverse_dilate_one {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) {h : ℝ} (hh : 0 < h) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) 1 volume =
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) =
      fun x ↦ (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) :=
    funext (angularInverse_dilate φ hh)
  rw [heq]
  exact eLpNorm_normalized_dilate_one _ (continuous_angularInverse hφ).measurable hh
theorem eLpNorm_frequencyHalfWave_zero_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  have hφint : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ ↦ φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have heq : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume := by
    funext x
    exact frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [heq, ← eLpNorm_angularInverse_dilate_one hφint hh]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable hp hp_top
theorem uniform_angularInverse_L1 {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) ∧
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_L1 hK hS ha hs
  let κ : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, ?_⟩
  intro q hq
  obtain ⟨hi, hn⟩ := hb q hq
  refine ⟨hi.smul κ, ?_⟩
  change eLpNorm (κ • (fun x : Space n ↦ ∫ ξ,
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ))) 1 volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hκ,
    eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul hκ]
  gcongr
theorem uniform_frequencyHalfWave_zero_bound {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : ℕ} {K : Set Q} {S : Set (Space n)}
    (hK : IsCompact K) (hS : IsCompact S) {a : Q × Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ,
      Integrable f → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ a (q, ξ)) h 0 f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hc⟩ := uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq h hh f hf p hp hptop
  have hcont : Continuous (fun ξ ↦ a (q, ξ)) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (fun ξ ↦ a (q, ξ)) := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a
      (continuous_const.prodMk continuous_id) hξ)).2
  exact (eLpNorm_frequencyHalfWave_zero_le hcont hcompact hh hf hp hptop).trans
    (mul_le_mul' (hc q hq).2 le_rfl)
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Annular ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) (z : ℝ × Space n) : ℂ :=
  ((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) * χ z.2
theorem tsupport_annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) :
    tsupport (annularSobolevSymbol χ σ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      (((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) hz)
theorem contDiff_annularSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ContDiff ℝ ∞ (annularSobolevSymbol χ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hpos : 0 < z.1 ^ 2 + ‖z.2‖ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ z.1 ^ 2 + ‖z.2‖ ^ 2) z :=
      (contDiffAt_fst.pow 2).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hp := hb.rpow_const_of_ne (p := σ / 2) hpos.ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hp).mul (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : annularSobolevSymbol χ σ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [annularSobolevSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem annularSobolevSymbol_kernel_L1_uniform {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        annularSobolevSymbol χ σ (τ, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        annularSobolevSymbol χ σ (τ, ξ)‖) ≤ C :=
  uniform_fourier_integral_L1 isCompact_Icc hc (contDiff_annularSobolevSymbol hχ hzero σ)
    (tsupport_annularSobolevSymbol χ σ)
theorem annularSobolevSymbol_scaling {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularSobolevSymbol χ σ (h, h • ξ) =
      (h ^ σ : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) * χ (h • ξ) := by
  have hs : h ^ 2 + ‖h • ξ‖ ^ 2 = h ^ 2 * (1 + ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  have hp : (h ^ 2 : ℝ) ^ (σ / 2) = h ^ σ := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  simp only [annularSobolevSymbol, hs,
    Real.mul_rpow (sq_nonneg h) (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity), hp,
    Complex.ofReal_mul]
theorem besselPotential_eq_annular_multiplier {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f x = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.besselPotential, OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  rw [← angularInverse_smul_real]
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  rw [annularSobolevSymbol_scaling χ σ hh, hcut ξ hz, mul_one]
  simp only [Complex.real_smul]
  rw [Real.rpow_neg hh.le]
  have hn : h ^ σ ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  simp only [Complex.ofReal_inv]
  field_simp [hn]
theorem annular_besselPotential_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
      Integrable f → (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume ≤
        ENNReal.ofReal (C * h ^ (-σ)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_annularSobolevSymbol hχ hzero σ) (tsupport_annularSobolevSymbol χ σ)
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hf hcut p hp hptop
  have heq : OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f :=
    funext (besselPotential_eq_annular_multiplier χ σ hh f hcut)
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h ^ (-σ)) * (ENNReal.ofReal C * eLpNorm f p volume) :=
      mul_le_mul' le_rfl (hb h ⟨hh.le, hone⟩ h hh f hf p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.TimeDilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def timeSlabMeasure (n : ℕ) (r : ℝ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc r (2 * r)))
theorem map_time_interval_dilate {r : ℝ} (hr : 0 < r) :
    Measure.map (fun t : ℝ ↦ r * t) (volume.restrict (Set.Icc 1 2)) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Set.Icc r (2 * r)) := by
  have hpre : (fun t : ℝ ↦ r * t) ⁻¹' Set.Icc r (2 * r) = Set.Icc 1 2 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Icc]
  have hm : Measure.map (fun t : ℝ ↦ r * t) volume = ENNReal.ofReal r⁻¹ • volume := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hr)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  rw [hm, Measure.restrict_smul]
theorem map_observation_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • timeSlabMeasure n r := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r * t))
    (volume.prod (volume.restrict (Set.Icc 1 2))) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_time_interval_dilate hr]
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf
theorem eLpNorm_spacetime_dilate {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (timeSlabMeasure n r) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_observation_dilate hr,
    eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h
theorem spacetime_dilation_factor {n : ℕ} {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ q * ENNReal.ofReal (r ^ q) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ q := by
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) _),
    ← Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hr.le _)) hr.le]
  have hid : (r ^ (n + 1))⁻¹ * r = (r ^ n)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
    field_simp
  rw [hid, ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr _))]
theorem map_spacetime_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Space n × ℝ ↦ (r • z.1, r * z.2)) (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) • (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  change Measure.map (Prod.map (fun x : Space n ↦ r • x) (fun t : ℝ ↦ r • t))
    (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne',
    Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne']
  simp only [Space, finrank_euclideanSpace_fin, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr (pow_pos hr n)), abs_of_pos (inv_pos.mpr hr)]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  congr 1
  rw [pow_succ, mul_inv_rev]
  ring_nf
theorem eLpNorm_spacetime_dilate_univ {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F)
    (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : Space n × ℝ ↦ F (r • z.1, r * z.2)) p (volume.prod volume) =
      ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p.toReal) *
        eLpNorm F p (volume.prod volume) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))
      (volume.prod volume) := (by fun_prop : Measurable
        (fun z : Space n × ℝ ↦ (r • z.1, r * z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_spacetime_dilate hr, eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at H
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.Wave.Compatibility ===
section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Wave
theorem inverseFourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕⁻ φ) ξ * g ξ) = ∫ x, φ x * (𝓕⁻ g) x := by
  have hL : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ (Space n)))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar
    (by
      change Continuous (fun z : Space n × Space n ↦ -(inner ℝ z.1 z.2))
      exact continuous_inner.neg)
    φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕⁻ φ) ξ = (𝓕⁻ (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourierInv_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (-(innerₗ (Space n))) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (-(innerₗ (Space n))) g x
  simpa only [smul_eq_mul] using h
theorem inverseFourierL2_integral_pairing {n : ℕ} (g : WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =
      ∫ ξ, (𝓕⁻ φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  change (∫ ξ, (𝓕⁻ φ) ξ * g ξ) =
    ∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x at h
  exact h.symm
theorem inverseFourierL2_coe {n : ℕ} (g : WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x) =ᵐ[volume]
      𝓕⁻ (g : Space n → ℂ) := by
  have hc : Continuous (𝓕⁻ (g : Space n → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (inverseFourierL2_integral_pairing g φ).trans
    (inverseFourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.Wave.Continuity ===
section
open _root_.MeasureTheory
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Wave
theorem waveL2_norm_sq_integral {n : ℕ} (f : WaveL2 n) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ ξ, inner ℝ (f ξ) (f ξ) := rfl
    _ = _ := by simp_rw [real_inner_self_eq_norm_sq]
private theorem continuous_wavePhase_time {n : ℕ} (ξ : Space n) :
    Continuous (fun t : ℝ ↦ wavePhase t ξ) := by
  unfold wavePhase
  fun_prop
theorem continuous_phaseMultiply {n : ℕ} (f : WaveL2 n) :
    Continuous (fun t : ℝ ↦ phaseMultiply t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hi : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hc : Continuous (fun t : ℝ ↦
      ∫ ξ, ‖wavePhase t ξ * f ξ - wavePhase s ξ * f ξ‖ ^ 2) := by
    apply continuous_of_dominated (bound := fun ξ ↦ 4 * ‖f ξ‖ ^ 2)
    · intro t
      exact (((continuous_wavePhase t).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).sub
        ((continuous_wavePhase s).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))).norm.aemeasurable.pow_const 2 |>.aestronglyMeasurable
    · intro t
      exact Filter.Eventually.of_forall fun ξ ↦ by
        have hb := norm_sub_le (wavePhase t ξ * f ξ) (wavePhase s ξ * f ξ)
        simp only [norm_mul, norm_wavePhase, one_mul] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (wavePhase t ξ * f ξ - wavePhase s ξ * f ξ)]
    · exact hi.const_mul 4
    · exact Filter.Eventually.of_forall fun ξ ↦
        (((continuous_wavePhase_time ξ).mul continuous_const).sub
          continuous_const).norm.pow 2
  have heq : ∀ t : ℝ, ‖phaseMultiply t f - phaseMultiply s f‖ ^ 2 =
      ∫ ξ, ‖wavePhase t ξ * f ξ - wavePhase s ξ * f ξ‖ ^ 2 := by
    intro t
    rw [waveL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phaseMultiply t f) (phaseMultiply s f),
      phaseMultiply_coe t f, phaseMultiply_coe s f] with ξ h h₁ h₂
    simp only [h, Pi.sub_apply, h₁, h₂]
  have hnorm : Continuous (fun t : ℝ ↦ ‖phaseMultiply t f - phaseMultiply s f‖) := by
    have hh := Real.continuous_sqrt.comp hc
    convert hh using 1
    funext t
    simp only [Function.comp_apply, ← heq, Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_self, norm_zero] using hnorm.tendsto s
theorem continuous_halfWaveL2 {n : ℕ} (f : WaveL2 n) :
    Continuous (fun t : ℝ ↦ halfWaveL2 t f) :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm.continuous.comp
    (continuous_phaseMultiply ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.Wave.Schwartz ===
section
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.Wave
theorem integrable_wavePhase_mul {n : ℕ} (t : ℝ) (g : Space n → ℂ)
    (hg : Integrable g) : Integrable (fun ξ ↦ wavePhase t ξ * g ξ) := by
  have hm : AEStronglyMeasurable (fun ξ : Space n ↦ wavePhase t ξ * g ξ)
      (volume : Measure (Space n)) :=
    (continuous_wavePhase t).aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← integrable_norm_iff hm]
  simpa only [norm_mul, norm_wavePhase, one_mul] using hg.norm
theorem halfWaveL2_schwartz_coe {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (fun x ↦ halfWaveL2 t (f.toLp 2) x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f := by
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  let g : WaveL2 n := phaseMultiply t ((𝓕 f).toLp 2)
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      fun ξ ↦ wavePhase t ξ * (𝓕 f) ξ := by
    filter_upwards [phaseMultiply_coe t ((𝓕 f).toLp 2),
      (𝓕 f).coeFn_toLp 2 volume] with ξ h₁ h₂
    dsimp only [g]
    rw [h₁, h₂]
  have hg : Integrable (g : Space n → ℂ) :=
    (integrable_wavePhase_mul t (⇑(𝓕 f : SchwartzMap (Space n) ℂ))
      (𝓕 f).integrable).congr hcoe.symm
  have hInv := inverseFourierL2_coe g hg
  have heq : halfWaveL2 t (f.toLp 2) =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm g := by
    simp only [halfWaveL2, hF, g]
  rw [heq, halfWaveIntegral_eq_fourierInv]
  filter_upwards [hInv] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  simp only [SchwartzMap.fourier_coe]
theorem memLp_halfWaveIntegral_two {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    MemLp (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f) 2 := by
  let u : WaveL2 n := halfWaveL2 t (f.toLp 2 volume)
  have hcoe : (u : Space n → ℂ) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  exact (memLp_congr_ae (p := (2 : ENNReal)) hcoe).mp (Lp.memLp u)
theorem halfWaveIntegral_energy {n : ℕ} (t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let f₂ : WaveL2 n := f.toLp 2 volume
  let u₂ : WaveL2 n := halfWaveL2 t f₂
  have hcoe : (fun x : Space n ↦ u₂ x) =ᵐ[volume] OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f :=
    halfWaveL2_schwartz_coe t f
  calc
    (∫ x, ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ^ 2) =
        ∫ x, ‖u₂ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      rw [hx]
    _ = ‖u₂‖ ^ 2 := (waveL2_norm_sq_integral u₂).symm
    _ = ‖f₂‖ ^ 2 := by simp only [u₂, norm_halfWaveL2]
    _ = ∫ x, ‖f₂ x‖ ^ 2 := waveL2_norm_sq_integral f₂
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.L2 ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
@[simp] theorem smoothingOrder_two (n : ℕ) : smoothingOrder n 2 = 0 := by
  unfold smoothingOrder
  have h : ((n : ℝ) - 1) / 2 - n / 2 = -(1 / 2 : ℝ) := by ring
  rw [h]
  norm_num
@[simp] theorem besselPotential_zero {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    besselPotential 0 f = f := by
  have hF : Integrable (𝓕 (f : Space n → ℂ)) := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable
  funext x
  simp only [besselPotential, zero_div, Real.rpow_zero, one_smul]
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp_rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  exact f.integrable.fourierInv_fourier_eq hF f.continuous.continuousAt
theorem continuous_halfWaveIntegral {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    Continuous (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) := by
  let F : (Space n × ℝ) → Space n → ℂ := fun z ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
      OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ * (𝓕 f) ξ
  have hrep : (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) =
      fun z ↦ ∫ ξ, F z ξ := by
    funext z
    rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp only [F, smul_eq_mul, mul_assoc, SchwartzMap.fourier_coe]
  rw [hrep]
  apply continuous_of_dominated (bound := fun ξ ↦ ‖(𝓕 f) ξ‖)
  · intro z
    have hleft : Continuous (fun ξ : Space n ↦
        Complex.exp (((2 * Real.pi * inner ℝ ξ z.1 : ℝ) : ℂ) * Complex.I) *
          OAI.Analysis.Fourier.Wave.wavePhase z.2 ξ) := by
      unfold OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop
    exact (hleft.mul (𝓕 f).continuous).aestronglyMeasurable
  · intro z
    exact Filter.Eventually.of_forall fun ξ ↦ by
      simp [F, Complex.norm_exp]
  · exact (𝓕 f).integrable.norm
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      unfold F OAI.Analysis.Fourier.Wave.wavePhase
      fun_prop
theorem memLp_halfWaveIntegral_spacetime_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2
      (observationMeasure n) := by
  have hm : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) (observationMeasure n) :=
    (continuous_halfWaveIntegral f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hsq : AEStronglyMeasurable
      (fun z : Space n × ℝ ↦ ‖halfWaveIntegral z.2 f z.1‖ ^ 2) (observationMeasure n) :=
    ((continuous_halfWaveIntegral f).norm.pow 2).aestronglyMeasurable
  apply (integrable_prod_iff' hsq).mpr
  constructor
  · exact Filter.Eventually.of_forall fun t ↦
      (memLp_two_iff_integrable_sq_norm
        ((continuous_halfWaveIntegral f).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mp
        (OAI.Analysis.Fourier.Wave.memLp_halfWaveIntegral_two t f)
  · simp only [norm_pow, norm_norm, OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy]
    exact integrable_const _
theorem halfWaveIntegral_spacetime_energy {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    (∫ z : Space n × ℝ, ‖halfWaveIntegral z.2 f z.1‖ ^ 2 ∂observationMeasure n) =
      ∫ x, ‖f x‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm
    ((continuous_halfWaveIntegral f).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
        (observationMeasure n))).mp (memLp_halfWaveIntegral_spacetime_two f)
  rw [observationMeasure, integral_prod_symm _ hsq]
  simp only [OAI.Analysis.Fourier.Wave.halfWaveIntegral_energy, integral_const]
  norm_num [Measure.real, Real.volume_Icc]
theorem halfWaveIntegral_spacetime_eLpNorm_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) =
      eLpNorm f 2 volume := by
  rw [(memLp_halfWaveIntegral_spacetime_two f).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num),
    (f.memLp 2 volume).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [halfWaveIntegral_spacetime_energy]
theorem localSmoothing_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    MemLp (besselPotential (smoothingOrder n 2) f) 2 volume ∧
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1) 2 (observationMeasure n) ≤
      eLpNorm (besselPotential (smoothingOrder n 2) f) 2 volume := by
  simp only [smoothingOrder_two, besselPotential_zero]
  exact ⟨f.memLp 2 volume, memLp_halfWaveIntegral_spacetime_two f,
    (halfWaveIntegral_spacetime_eLpNorm_two f).le⟩
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LocalSmoothing ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_annular_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := hls n hn p ε hp (Or.inl hε)
  obtain ⟨B, hB, hb⟩ := annular_besselPotential_bound hχ hc hzero (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)
  refine ⟨A * (B + 1), mul_pos hA (by linarith), ?_⟩
  intro h hh hone f hcut
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) f)
        (ENNReal.ofReal p) volume := (ha f).2.2
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume) :=
      mul_le_mul' le_rfl (hb h hh hone f f.integrable hcut _ hpone ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA.le hB),
        ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hA.le]
      ac_rfl
    _ ≤ _ := by gcongr; linarith
theorem localSmoothing_annular_slab (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p) * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_annular_unit hls hn hχ hc hzero hp hε
  refine ⟨C, hC, ?_⟩
  intro h r hh hhr f hcut
  have hr : 0 < r := lt_of_lt_of_le hh hhr
  let g := schwartzDilate r hr.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / r) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = 0
      rw [angularFourier_dilate f hr, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (r⁻¹ • ξ) hnz
  have hg := hb (h / r) (div_pos hh hr) ((div_le_one hr).mpr hhr) g hcutg
  have heq : (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * z.2) f (r • z.1)) := by
    funext z
    exact halfWaveIntegral_dilate f hr z.2 z.1
  rw [heq, eLpNorm_spacetime_dilate _ (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ hr,
    eLpNorm_schwartzDilate f _ hr] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
  calc
    _ ≤ ENNReal.ofReal (C * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
      rw [← spacetime_dilation_factor hr (1 / p)]
      dsimp [D]
      ac_rfl
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.ShortTime ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) (z : ℝ × Space n) : ℂ :=
  Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ)) * χ z.2
theorem tsupport_shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) :
    tsupport (shortTimeWaveSymbol χ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ))) hz)
theorem contDiff_shortTimeWaveSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (shortTimeWaveSymbol χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hn : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ ‖z.2‖) z :=
      ContDiffAt.norm (𝕜 := ℝ) contDiffAt_snd hx
    have hr := contDiffAt_fst.mul hn
    have hp : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦
        -Complex.I * (z.1 * ‖z.2‖ : ℝ)) z :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr)
    exact (Complex.contDiff_exp.contDiffAt.comp z hp).mul
      (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : shortTimeWaveSymbol χ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [shortTimeWaveSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem halfWave_eq_shortTime_multiplier {n : ℕ} (χ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (τ : ℝ) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ shortTimeWaveSymbol χ (τ, ξ)) h 0 f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  have he : τ * ‖h • ξ‖ = τ * h * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  simp [shortTimeWaveSymbol, he, hcut ξ hz]
theorem shortTime_annular_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      ∀ f : Space n → ℂ, Integrable f →
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_shortTimeWaveSymbol hχ hzero) (tsupport_shortTimeWaveSymbol χ)
  refine ⟨C, hC, ?_⟩
  intro h hh τ hτ f hf hcut p hp hptop
  rw [halfWave_eq_shortTime_multiplier χ hh τ f hcut]
  exact hb τ hτ h hh f hf p hp hptop
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Product ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem lintegral_enorm_rpow_eq_eLpNorm_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
theorem eLpNorm_prod_le_of_section_bound {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (hb : ∀ᵐ t ∂ν, eLpNorm (fun x ↦ F (x, t)) (ENNReal.ofReal p) volume ≤ B) :
    eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ≤ ν Set.univ ^ (1 / p) * B := by
  have hmeas : AEMeasurable (fun z ↦ ‖F z‖ₑ ^ p) (volume.prod ν) :=
    hF.measurable.enorm.aemeasurable.pow_const p
  have hi : (∫⁻ z, ‖F z‖ₑ ^ p ∂volume.prod ν) ≤ ν Set.univ * B ^ p := by
    rw [lintegral_prod_symm _ hmeas]
    calc
      _ ≤ ∫⁻ t, B ^ p ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb] with t ht
        have hm : AEStronglyMeasurable (fun x : Space n ↦ F (x, t)) volume :=
          (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        rw [lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow ht hp.le
      _ = _ := by simp [mul_comm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (ν Set.univ * B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
theorem shortTime_annular_slab {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h r : ℝ, 0 < r → r ≤ h →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := shortTime_annular_bound hχ hc hzero
  refine ⟨C, hC, ?_⟩
  intro h r hr hrh f hcut
  have hh : 0 < h := lt_of_lt_of_le hr hrh
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hb' : ∀ᵐ t ∂volume.restrict (Set.Icc r (2 * r)),
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' : t / h ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hh).mpr
        nlinarith [ht.1]
      · apply (div_le_iff₀ hh).mpr
        nlinarith [ht.2]
    simpa only [div_mul_cancel₀ _ hh.ne'] using
      hb h hh (t / h) ht' f f.integrable hcut _ hpone ENNReal.ofReal_ne_top
  have H := eLpNorm_prod_le_of_section_bound (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f) hp0 hb'
  have hv : volume.restrict (Set.Icc r (2 * r)) Set.univ = ENNReal.ofReal r := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1
    ring
  rw [hv, ENNReal.ofReal_rpow_of_pos hr] at H
  simpa only [timeSlabMeasure, ENNReal.ofReal_mul hC, mul_assoc, mul_comm, mul_left_comm] using H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Weighted ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def weightedTimeFunction {n : ℕ} (M : ℝ) (F : Space n × ℝ → ℂ) (z : Space n × ℝ) : ℂ :=
  (1 + |z.2|) ^ (-M) • F z
theorem continuous_weightedTimeFunction {n : ℕ} (M : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (weightedTimeFunction M F) := by
  unfold weightedTimeFunction
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)
theorem weightedTimeFunction_slab_bound {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Continuous F)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((1 + r) ^ (-M)) * eLpNorm F p (timeSlabMeasure n r) := by
  have hmem : ∀ᵐ z : Space n × ℝ ∂timeSlabMeasure n r, z.2 ∈ Set.Icc r (2 * r) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hcomp : eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      eLpNorm (((1 + r) ^ (-M)) • F) p (timeSlabMeasure n r) := by
    apply eLpNorm_mono_ae
    filter_upwards [hmem] with z hz
    have hbase : 1 + r ≤ 1 + |z.2| := add_le_add le_rfl (hz.1.trans (le_abs_self _))
    have hb := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 + r) hbase (neg_nonpos.mpr hM)
    simp only [weightedTimeFunction, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |z.2|) (-M)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  simpa only [eLpNorm_const_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))] using hcomp
theorem weighted_small_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hrone : r ≤ 1) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q) * B := by
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_left hrone, Real.one_rpow, mul_one] at hb
  exact (weightedTimeFunction_slab_bound F hF hM hr p).trans
    (by simpa only [one_mul] using mul_le_mul' hw hb)
theorem weighted_large_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hrone : 1 ≤ r) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (q + σ - M)) * B := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hrone
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ ENNReal.ofReal (r ^ (-M)) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos hr (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_right hrone, ← Real.rpow_add hr] at hb
  refine (weightedTimeFunction_slab_bound F hF hM hr p).trans ((mul_le_mul' hw hb).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 3
  ring
theorem localSmoothing_all_positive_slabs (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((C * r ^ (1 / p) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_annular_slab hls hn hχ hc hzero hp hε
  obtain ⟨B, hB, hb⟩ := shortTime_annular_slab hχ hc hzero (show 1 ≤ p by linarith)
  refine ⟨A + B + 1, by linarith, ?_⟩
  intro h r hh hone hr f hcut
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  have hσ : 0 ≤ σ := add_nonneg (le_max_left _ _) hε.le
  by_cases hhr : h ≤ r
  · refine (ha h r hh hhr f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    change A * r ^ (1 / p) * (h / r) ^ (-σ) ≤
      (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [Real.div_rpow hh.le hr.le, Real.rpow_neg hr.le, div_inv_eq_mul]
    calc
      _ = A * r ^ (1 / p) * h ^ (-σ) * r ^ σ := by ring
      _ ≤ _ := by gcongr; linarith; exact le_max_right 1 r
  · refine (hb h r hr (le_of_not_ge hhr) f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hrone : r ≤ 1 := (le_of_not_ge hhr).trans hone
    have hpow : 1 ≤ h ^ (-σ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hone (neg_nonpos.mpr hσ)
    change B * r ^ (1 / p) ≤ (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [max_eq_left hrone, Real.one_rpow, mul_one]
    calc
      _ ≤ (A + B + 1) * r ^ (1 / p) := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.DyadicTime ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def smallTimeRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
public def largeTimeRadius (k : ℕ) : ℝ := (2 : ℝ) ^ k
theorem positive_time_dyadic_cover :
    Ioi (0 : ℝ) ⊆ (⋃ k : ℕ, Icc (smallTimeRadius k) (2 * smallTimeRadius k)) ∪
      (⋃ k : ℕ, Icc (largeTimeRadius k) (2 * largeTimeRadius k)) := by
  intro t ht
  by_cases hone : t ≤ 1
  · obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one ht hone
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    apply Or.inl
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hid : 2 * smallTimeRadius k = (1 / 2 : ℝ) ^ k := by
      simp only [smallTimeRadius, pow_succ]
      ring
    rw [hid]
    exact ⟨hk.1.le, hk.2⟩
  · obtain ⟨k, hk⟩ := exists_nat_pow_near (le_of_not_ge hone) (show (1 : ℝ) < 2 by norm_num)
    apply Or.inr
    refine mem_iUnion.mpr ⟨k, ?_⟩
    exact ⟨hk.1, by simpa [largeTimeRadius, pow_succ, mul_comm] using hk.2.le⟩
theorem lintegral_positive_le_dyadic (G : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      (∑' k : ℕ, ∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) +
      (∑' k : ℕ, ∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) := by
  exact (lintegral_mono_set positive_time_dyadic_cover).trans
    ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)))
theorem dyadic_time_moment_bound (G : ℝ → ℝ≥0∞) (B a : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, (∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) ≤
      B * (1 / 2 : ℝ≥0∞) ^ (k + 1))
    (hlarge : ∀ k : ℕ, (∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) ≤ B * a ^ k) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      B * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)) := by
  refine (lintegral_positive_le_dyadic G).trans ?_
  calc
    _ ≤ (∑' k : ℕ, B * (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, B * a ^ k) :=
      add_le_add (ENNReal.tsum_le_tsum hsmall) (ENNReal.tsum_le_tsum hlarge)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]
theorem time_section_moment_eq {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p) :
    (∫⁻ t, ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p ∂volume ∂ν) =
      eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ^ p := by
  rw [← lintegral_prod_symm _ (hF.measurable.enorm.aemeasurable.pow_const p)]
  exact lintegral_enorm_rpow_eq_eLpNorm_pow hF.aestronglyMeasurable hp
theorem slab_moment_of_norm_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {p r e : ℝ} (hp : 0 < p) (hr : 0 < r) {B : ℝ≥0∞}
    (hb : eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ e) * B) :
    (∫⁻ t in Icc r (2 * r), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      ENNReal.ofReal (r ^ (e * p)) * B ^ p := by
  rw [time_section_moment_eq hF hp]
  calc
    _ ≤ (ENNReal.ofReal (r ^ e) * B) ^ p := ENNReal.rpow_le_rpow hb hp.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr e), ← Real.rpow_mul hr.le]
theorem dyadic_norm_bounds_imply_positive_moment {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {p : ℝ} (hp : 0 < p) (e : ℝ) (B : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (smallTimeRadius k)) ≤
      ENNReal.ofReal ((smallTimeRadius k) ^ (1 / p)) * B)
    (hlarge : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (largeTimeRadius k)) ≤
      ENNReal.ofReal ((largeTimeRadius k) ^ e) * B) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      B ^ p * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) +
        (∑' k : ℕ, (ENNReal.ofReal (2 ^ (e * p))) ^ k)) := by
  apply dyadic_time_moment_bound
  · intro k
    have hr : 0 < smallTimeRadius k := by unfold smallTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hsmall k)
    rw [one_div_mul_cancel hp.ne', Real.rpow_one] at H
    have hc : ENNReal.ofReal (smallTimeRadius k) = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
      rw [smallTimeRadius, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hc] at H
    simpa only [mul_comm] using H
  · intro k
    have hr : 0 < largeTimeRadius k := by unfold largeTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hlarge k)
    have heq : (largeTimeRadius k) ^ (e * p) = (2 ^ (e * p) : ℝ) ^ k := by
      rw [largeTimeRadius, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 ^ (e * p))] at H
    simpa only [mul_comm] using H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.PositiveTime ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def positiveTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioi 0))
theorem positive_weighted_bound_from_slabs {p σ M : ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hM : 1 / p + σ < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ F : Space n × ℝ → ℂ, Continuous F → ∀ B : ℝ≥0∞,
      (∀ r : ℝ, 0 < r → eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
        ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ σ) * B) →
      eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
        ENNReal.ofReal C * B := by
  let e : ℝ := 1 / p + σ - M
  have he : e < 0 := sub_neg.mpr hM
  have hM0 : 0 ≤ M := by have := one_div_pos.mpr hp; linarith
  let a : ℝ≥0∞ := ENNReal.ofReal (2 ^ (e * p))
  have ha : a < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos he hp)
  let D : ℝ≥0∞ := (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)
  have hsmall : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) < ⊤ := by
    simp only [pow_succ, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (by norm_num)) (by norm_num)
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr ⟨hsmall, tsum_geometric_lt_top.mpr ha⟩
  let S : ℝ≥0∞ := D ^ (1 / p)
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hD.ne).ne
  have hSb : S ≤ ENNReal.ofReal (S.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hS]
    exact ENNReal.ofReal_le_ofReal (by simp)
  refine ⟨S.toReal + 1, by positivity, ?_⟩
  intro n F hF B hb
  have hWF := continuous_weightedTimeFunction M hF
  have H := dyadic_norm_bounds_imply_positive_moment hWF hp e B
    (fun k ↦ weighted_small_slab_bound hF hM0
      (by unfold smallTimeRadius; positivity)
      (by unfold smallTimeRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
      (hb _ (by unfold smallTimeRadius; positivity)))
    (fun k ↦ weighted_large_slab_bound hF hM0
      (by unfold largeTimeRadius; exact one_le_pow₀ (by norm_num))
      (hb _ (by unfold largeTimeRadius; positivity)))
  rw [time_section_moment_eq hWF hp] at H
  have Hn := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at Hn
  change eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤ B * S at Hn
  exact Hn.trans ((mul_le_mul' (le_refl B) hSb).trans_eq (mul_comm B _))
theorem localSmoothing_positive_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_all_positive_slabs hls hn hχ hc hzero hp hε
  have hp0 : 0 < p := by linarith
  have hσ : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε := add_nonneg (le_max_left _ _) hε.le
  obtain ⟨D, hD, hd⟩ := positive_weighted_bound_from_slabs hp0 hσ hM
  refine ⟨D * A, mul_pos hD hA, ?_⟩
  intro h hh hone f hcut
  have hf := OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f
  have HB := hd n _ hf
    (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume)
  have HS : ∀ r : ℝ, 0 < r →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) *
        (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) := by
    intro r hr
    convert ha h r hh hone hr f hcut using 1
    simp only [ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hh.le _)), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    ac_rfl
  have H := HB HS
  convert H using 1
  rw [ENNReal.ofReal_mul (mul_nonneg hD.le hA.le), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul hA.le]
  ac_rfl
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.TimeReversal ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem angularFourier_conj {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = conj (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]
theorem angularInverse_conj {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ conj (g ξ)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp [← Complex.exp_conj]
theorem angularInverse_neg {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (-ξ)) x = OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  have h := integral_neg_eq_self (fun ξ : Space n ↦
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g (-ξ)) volume
  simpa only [neg_neg, inner_neg_right, inner_neg_left] using h.symm
theorem halfWaveIntegral_conj {n : ℕ} (f : Space n → ℂ) (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ conj (f y)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (-t) f x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((-t) * ‖ξ‖ : ℝ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ conj (f y)) ξ) = (fun ξ ↦ conj (g (-ξ))) := by
    funext ξ
    rw [angularFourier_conj]
    simp [g, ← Complex.exp_conj]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_conj, angularInverse_neg, neg_neg]
  rfl
public def schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
@[simp] theorem schwartzConj_apply {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    schwartzConj f x = conj (f x) := rfl
theorem eLpNorm_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (schwartzConj f) p volume = eLpNorm f p volume :=
  eLpNorm_conj (f : Space n → ℂ) p volume
public def negativeTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Iio 0))
theorem map_positive_time_neg :
    Measure.map (fun t : ℝ ↦ -t) (volume.restrict (Set.Ioi 0)) = volume.restrict (Set.Iio 0) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext t; simp
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Iio]
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)]
theorem map_positiveTimeMeasure_reflect (n : ℕ) :
    Measure.map (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) =
      negativeTimeMeasure n := by
  change Measure.map (Prod.map id (fun t : ℝ ↦ -t))
    (volume.prod (volume.restrict (Set.Ioi 0))) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
    map_positive_time_neg]
  rfl
theorem eLpNorm_time_reflect {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (fun z : Space n × ℝ ↦ F (z.1, -z.2)) p (positiveTimeMeasure n) =
      eLpNorm F p (negativeTimeMeasure n) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) :=
    (by fun_prop : Measurable (fun z : Space n × ℝ ↦ (z.1, -z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_positiveTimeMeasure_reflect] at H
  exact H
theorem eLpNorm_weighted_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (M : ℝ) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1))
      p (positiveTimeMeasure n) =
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      p (negativeTimeMeasure n) := by
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1) =
      conj (fun z : Space n × ℝ ↦ weightedTimeFunction M
        (fun q : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral q.2 f q.1) (z.1, -z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun y ↦ conj (f y)) z.1 = _
    rw [halfWaveIntegral_conj]
    simp [weightedTimeFunction, Complex.real_smul]
  rw [heq, eLpNorm_conj, eLpNorm_time_reflect _
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable]
theorem localSmoothing_negative_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (negativeTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hχ' : ContDiff ℝ ∞ (fun ξ : Space n ↦ χ (-ξ)) := hχ.comp contDiff_neg
  have hc' : HasCompactSupport (fun ξ : Space n ↦ χ (-ξ)) := by
    simpa only [neg_one_smul] using hc.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  have hz' : (0 : Space n) ∉ tsupport (fun ξ : Space n ↦ χ (-ξ)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have H := (notMem_tsupport_iff_eventuallyEq.mp hzero).comp_tendsto
      (show Filter.Tendsto (fun ξ : Space n ↦ -ξ) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using continuous_neg.tendsto (0 : Space n))
    exact H
  obtain ⟨C, hC, hb⟩ := localSmoothing_positive_weighted hls hn hχ' hc' hz' hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hcut
  have hcut' : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (schwartzConj f) ξ ≠ 0 → χ (-(h • ξ)) = 1 := by
    intro ξ hξ
    have hfξ : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = 0
      rw [angularFourier_conj, hz, map_zero]
    simpa only [smul_neg] using hcut (-ξ) hfξ
  have H := hb h hh hone (schwartzConj f) hcut'
  rwa [eLpNorm_weighted_schwartzConj, eLpNorm_schwartzConj] at H
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.AllTime ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_add_measure_le_real {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f (μ + ν))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) (μ + ν) ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm f (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm := hf.mono_measure (Measure.le_add_right (le_refl μ))
  have hn := hf.mono_measure (Measure.le_add_left (le_refl ν))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp0).mpr hp)
theorem positiveTimeMeasure_add_negativeTimeMeasure (n : ℕ) :
    positiveTimeMeasure n + negativeTimeMeasure n =
      (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  unfold positiveTimeMeasure negativeTimeMeasure
  rw [← Measure.prod_add, restrict_Iio_eq_restrict_Iic]
  simpa only [Set.compl_Ioi] using congrArg ((volume : Measure (Space n)).prod)
    (Measure.restrict_add_restrict_compl (μ := (volume : Measure ℝ)) measurableSet_Ioi)
theorem localSmoothing_weighted_all_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_positive_weighted hls hn hχ hc hzero hp hε hM
  obtain ⟨B, hB, hb⟩ := localSmoothing_negative_weighted hls hn hχ hc hzero hp hε hM
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro h hh hone f hcut
  have hF := continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have H : eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal ((A + B) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    rw [← positiveTimeMeasure_add_negativeTimeMeasure n]
    refine (eLpNorm_add_measure_le_real hF.aestronglyMeasurable (by linarith : 1 ≤ p)).trans ?_
    refine (add_le_add (ha h hh hone f hcut) (hb h hh hone f hcut)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hA.le (Real.rpow_nonneg hh.le _))
      (mul_nonneg hB.le (Real.rpow_nonneg hh.le _)), ← add_mul]
  exact ⟨⟨hF.aestronglyMeasurable, H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, H⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.FourierL2 ===
section
open _root_.MeasureTheory FourierTransform
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction
public abbrev LineL2 := Lp (α := ℝ) ℂ 2
private theorem fourier_line_pairing (g : ℝ → ℂ) (hg : Integrable g)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : ℝ) : (𝓕 φ) ξ = (𝓕 (φ : ℝ → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ ℝ) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g x
  simpa only [smul_eq_mul] using h
private theorem fourier_lineL2_pairing (g : LineL2) (φ : SchwartzMap ℝ ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) = ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at h
  exact h.symm
theorem fourier_lineL2_coe (g : LineL2) (hg : Integrable (g : ℝ → ℂ)) :
    (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g) x) =ᵐ[volume] 𝓕 (g : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (g : ℝ → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourier_lineL2_pairing g φ).trans (fourier_line_pairing g hg φ)
  simpa [φ, Complex.real_smul] using h
theorem eLpNorm_fourier_line {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
  let g₂ : LineL2 := hg₂.toLp g
  have hcoe : (g₂ : ℝ → ℂ) =ᵐ[volume] g := hg₂.coeFn_toLp
  have hfg : (fun x => ((Lp.fourierTransformₗᵢ ℝ ℂ) g₂) x) =ᵐ[volume] 𝓕 g := by
    filter_upwards [fourier_lineL2_coe g₂ (hg.congr hcoe.symm)] with x hx
    exact hx.trans (Real.fourier_congr_ae hcoe x)
  rw [← eLpNorm_congr_ae hfg, ← Lp.enorm_def, ← ofReal_norm,
    LinearIsometryEquiv.norm_map, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae hcoe]
end OAI.Analysis.Fourier.SquareFunction
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Definitions ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ
public def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)
public def bochnerRieszMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ R : ℝ, ⨆ (_ : 0 < R), ‖bochnerRiesz δ R f x‖ₑ
public def bochnerRieszIndex (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0
public def BochnerRieszConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
    bochnerRieszIndex n p < δ → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (bochnerRiesz δ R f) p ∧
      eLpNorm (bochnerRiesz δ R f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume
public def MaximalBochnerRieszConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 2 ≤ p → OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (bochnerRieszMaximal δ f) (ENNReal.ofReal p) ∧
      eLpNorm (bochnerRieszMaximal δ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.Restriction.Definitions ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction
public def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val
public def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n
public def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)
public def SphericalRestrictionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < b →
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
    ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
      MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
      eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
        ENNReal.ofReal C * eLpNorm g a (sphereMeasure n)
end OAI.Analysis.Fourier.Restriction
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Definitions ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction
public def radiusDerivativeSymbol {n : ℕ} (α r : ℝ) (ξ : Space n) : ℝ :=
  if ‖ξ‖ < r then
    2 * α * (‖ξ‖ ^ 2 / r ^ 2) * (1 - ‖ξ‖ ^ 2 / r ^ 2) ^ (α - 1)
  else 0
public def radiusDerivative {n : ℕ} (α r : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ radiusDerivativeSymbol α r ξ • OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)
public def steinSquareFunction {n : ℕ} (α : ℝ) (f : Space n → ℂ) (x : Space n) : ℝ≥0∞ :=
  (∫⁻ r in Set.Ioi (0 : ℝ), ‖radiusDerivative α r f x‖ₑ ^ 2 /
    ENNReal.ofReal r) ^ (1 / 2 : ℝ)
public def SteinSquareConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 ≤ p →
    max (1 / 2) ((n : ℝ) * (1 / 2 - 1 / p)) < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (steinSquareFunction α f) (ENNReal.ofReal p) ∧
      eLpNorm (steinSquareFunction α f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume
end OAI.Analysis.Fourier.SquareFunction
end
end

-- === MOD: OAI.MeasureTheory.Kakeya.Definitions ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace OAI.MeasureTheory.Kakeya
public def unitSegment {n : ℕ} (ω x : Space n) : Set (Space n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}
public def tube {n : ℕ} (δ : ℝ) (ω x : Space n) : Set (Space n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ
public def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (ω : Space n) : ℝ≥0∞ :=
  ⨆ x : Space n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)
public def KakeyaMaximalConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : Space n → ℂ, MemLp f n →
    MemLp (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ∧
    eLpNorm (kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f n volume
public def IsKakeyaSet {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ ω : Space n, ‖ω‖ = 1 → ∃ x, unitSegment ω x ⊆ F
public def KakeyaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : Set (Space n), IsKakeyaSet F →
    dimH F = n
end OAI.MeasureTheory.Kakeya
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Basic ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory intervalIntegral
theorem beta_integral {a : ℝ} (ha : -1 < a) :
    (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      1 / ((a + 1) * (a + 2)) := by
  have hs : (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      (integral_comp_sub_left (fun u : ℝ => u * (1 - u) ^ a) 1
        (a := (0 : ℝ)) (b := 1)).symm
  rw [hs]
  have he : (∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (u ^ a - u ^ (a + 1)) := by
    apply integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp
    rw [Real.rpow_add_one (ne_of_gt hu.1)]
    ring
  rw [he, integral_sub (intervalIntegrable_rpow' ha)
    (intervalIntegrable_rpow' (by linarith : -1 < a + 1)),
    integral_rpow (Or.inl ha),
    integral_rpow (Or.inl (by linarith : -1 < a + 1))]
  have h1 : a + 1 ≠ 0 := by linarith
  have h2 : a + 1 + 1 ≠ 0 := by linarith
  simp only [Real.one_rpow, Real.zero_rpow h1, Real.zero_rpow h2, sub_zero]
  have h3 : a + 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ; ring
theorem square_function_constant {α : ℝ} (hα : 1 / 2 < α) :
    2 * α ^ 2 * (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ (2 * α - 2)) =
      α / (2 * α - 1) := by
  rw [beta_integral (by linarith : -1 < 2 * α - 2)]
  have h1 : 2 * α - 1 ≠ 0 := by linarith
  have h2 : 2 * α - 2 + 1 ≠ 0 := by linarith
  have h3 : 2 * α - 2 + 2 ≠ 0 := by linarith
  rw [mul_one_div]
  apply (div_eq_div_iff (mul_ne_zero h2 h3) h1).2
  ring
theorem threshold_identity (n p : ℝ) :
    1 / 2 + max (n * (1 / 2 - 1 / p) - 1 / 2) 0 =
      max (1 / 2) (n * (1 / 2 - 1 / p)) := by
  rw [add_max, max_comm]
  congr 1 <;> ring
theorem shell_decay_positive_iff (n p α : ℝ) :
    0 < α - 1 / 2 - max (n * (1 / 2 - 1 / p) - 1 / 2) 0 ↔
      max (1 / 2) (n * (1 / 2 - 1 / p)) < α := by
  rw [← threshold_identity]
  constructor <;> intro h <;> linarith
theorem summable_shell_weights {d : ℝ} (hd : 0 < d) (A : ℝ) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) * d) * (1 + (j : ℝ)) ^ A) := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  let r : ℝ := 2 ^ (-d)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (r := r) hr
  have hsum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1)) :=
    (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ k * r ^ j) 1).2 hbase
  have hmajor : Summable (fun j : ℕ => (1 + (j : ℝ)) ^ k * r ^ j) := by
    have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1) * r⁻¹) = fun j : ℕ => (1 + (j : ℝ)) ^ k * r ^ j := by
      funext j; rw [Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hrpos.ne']; ring
    exact heq ▸ hsum.mul_right r⁻¹
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ hmajor
  intro j
  have he : (2 : ℝ) ^ (-(j : ℝ) * d) = r ^ j := by
    rw [show -(j : ℝ) * d = (-d) * (j : ℝ) by ring]
    exact Real.rpow_mul_natCast (by norm_num) (-d) j
  rw [he, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hrpos) j)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hk.le
theorem summable_stein_shell_weights {n p α : ℝ}
    (hα : max (1 / 2) (n * (1 / 2 - 1 / p)) < α) (A : ℝ) :
    Summable (fun j : ℕ =>
      (2 : ℝ) ^ (-(j : ℝ) *
        (α - 1 / 2 - max (n * (1 / 2 - 1 / p) - 1 / 2) 0)) *
        (1 + (j : ℝ)) ^ A) :=
  summable_shell_weights ((shell_decay_positive_iff n p α).2 hα) A
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Multiplier ===
section
namespace OAI.Analysis.Fourier.SquareFunction
theorem radius_derivative {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) (α : ℝ) :
    r * deriv (fun s : ℝ => (1 - ρ ^ 2 / s ^ 2) ^ α) r =
      2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1) := by
  have hrpos : 0 < r := lt_of_le_of_lt hρ hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hbase : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have : ρ ^ 2 / r ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hrpos)).2 (by nlinarith)
    linarith
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hquot := (hasDerivAt_const r (ρ ^ 2)).div hpow hr2
  have hdiff := (hasDerivAt_const r (1 : ℝ)).sub hquot
  have hder := hdiff.rpow_const (p := α) (Or.inl (ne_of_gt hbase))
  simp only [Pi.sub_apply, Pi.div_apply] at hder
  rw [hder.deriv]
  field_simp
  ; ring
theorem shell_factorization {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) (α : ℝ) :
    2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1) =
      2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) *
        (r - ρ) ^ (α - 1) := by
  have hrpos : 0 < r := lt_of_le_of_lt hρ hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hplus : 0 < r + ρ := by linarith
  have hminus : 0 < r - ρ := by linarith
  have hratio : 1 - ρ ^ 2 / r ^ 2 = (r + ρ) * (r - ρ) / r ^ 2 := by
    field_simp
    ; ring
  rw [hratio, Real.div_rpow (mul_nonneg hplus.le hminus.le) (sq_nonneg r),
    Real.mul_rpow hplus.le hminus.le,
    ← Real.rpow_natCast_mul hrpos.le]
  have hpower : r ^ 2 * r ^ ((2 : ℝ) * (α - 1)) = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hrpos]
    congr 1
    ring
  rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg hrpos.le]
  rw [← hpower]
  simp only [Nat.cast_ofNat, mul_inv_rev]
  ring
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Square.L2 ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open Set _root_.MeasureTheory
open scoped ENNReal
lemma radius_substitution_image {ρ : ℝ} (hρ : 0 < ρ) :
    (fun r : ℝ => ρ ^ 2 / r ^ 2) '' Ioi ρ = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    change ρ < r at hr
    have hrpos : 0 < r := hρ.trans hr
    refine ⟨div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hrpos), ?_⟩
    apply (div_lt_one (sq_pos_of_pos hrpos)).2
    nlinarith
  · intro hu
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
    have hs1 : Real.sqrt u < 1 := by
      nlinarith [Real.sq_sqrt hu.1.le, hu.2]
    refine ⟨ρ / Real.sqrt u, ?_, ?_⟩
    · apply (lt_div_iff₀ hs).2
      nlinarith
    · dsimp
      rw [div_pow]
      field_simp
      nlinarith [Real.sq_sqrt hu.1.le]
lemma radius_substitution_injective {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (fun r : ℝ => ρ ^ 2 / r ^ 2) (Ioi ρ) := by
  intro r hr s hs heq
  have hrpos : 0 < r := hρ.trans hr
  have hspos : 0 < s := hρ.trans hs
  have hsq : r ^ 2 = s ^ 2 := by
    have hcross := (div_eq_div_iff (ne_of_gt (sq_pos_of_pos hrpos))
      (ne_of_gt (sq_pos_of_pos hspos))).1 heq
    nlinarith [sq_pos_of_pos hρ]
  nlinarith
lemma hasDerivAt_radius_substitution {ρ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => ρ ^ 2 / s ^ 2) (-2 * ρ ^ 2 / r ^ 3) r := by
  have h := (hasDerivAt_const r (ρ ^ 2)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
  have heq : (0 * r ^ 2 - ρ ^ 2 * (2 * r ^ (2 - 1))) / (r ^ 2) ^ 2 = -2 * ρ ^ 2 / r ^ 3 := by field_simp [hr]; ring
  exact heq ▸ h
theorem radius_integral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫ r in Ioi ρ,
      (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r) =
      α / (2 * α - 1) := by
  let g : ℝ → ℝ := fun u => 2 * α ^ 2 * (u * (1 - u) ^ (2 * α - 2))
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r (hr : r ∈ Ioi ρ) =>
      (hasDerivAt_radius_substitution (ne_of_gt (hρ.trans hr))).hasDerivWithinAt)
    (radius_substitution_injective hρ) g
  rw [radius_substitution_image hρ] at hchange
  have hscalar : (∫ u in Ioo 0 1, g u) = α / (2 * α - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
    exact square_function_constant hα
  rw [← hscalar, hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ρ < r at hr
  have hrpos : 0 < r := hρ.trans hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hb : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have : ρ ^ 2 / r ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hrpos)).2 (by nlinarith)
    linarith
  have hp : ((1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ (2 : ℕ) =
      (1 - ρ ^ 2 / r ^ 2) ^ (2 * α - 2) := by
    rw [← Real.rpow_mul_natCast hb.le]
    congr 1
    ring
  have hneg : -2 * ρ ^ 2 / r ^ 3 < 0 := div_neg_of_neg_of_pos
    (by nlinarith [sq_pos_of_pos hρ]) (pow_pos hrpos 3)
  simp only [g, smul_eq_mul, abs_of_neg hneg]
  rw [mul_pow, hp]
  field_simp
public noncomputable def radiusMultiplier (α ρ r : ℝ) : ℝ :=
  if ρ < r then 2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)
  else 0
theorem measurable_radiusMultiplier (α : ℝ) :
    Measurable (fun x : ℝ × ℝ => radiusMultiplier α x.1 x.2) := by
  unfold radiusMultiplier
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
  · fun_prop
  · exact measurable_const
theorem radius_lintegral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1)) := by
  let f : ℝ → ℝ := fun r =>
    (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r
  have hi : IntegrableOn f (Ioi ρ) := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ r in Ioi ρ, f r) = α / (2 * α - 1) from radius_integral hρ hα]
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi ρ)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) (le_of_lt (hρ.trans hr))
  have he : (fun r => ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      (Ioi ρ).indicator (fun r => ENNReal.ofReal (f r)) := by
    ext r
    by_cases hr : ρ < r
    · simp [radiusMultiplier, hr, f]
    · simp [radiusMultiplier, hr]
  rw [he, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hρ.le)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, radius_integral hρ hα]
theorem spectral_energy_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {α : ℝ} (hα : 1 / 2 < α)
    (R : X → ℝ) (hR : Measurable R) (hpos : ∀ᵐ x ∂μ, 0 < R x)
    (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioi 0, ∫⁻ x,
      ENNReal.ofReal ((radiusMultiplier α (R x) r) ^ 2 / r) * F x ∂μ) =
      ENNReal.ofReal (α / (2 * α - 1)) * ∫⁻ x, F x ∂μ := by
  have hm : Measurable (fun z : ℝ × X => radiusMultiplier α (R z.2) z.1) :=
    (measurable_radiusMultiplier α).comp ((hR.comp measurable_snd).prodMk measurable_fst)
  have he : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1)) := by
    fun_prop
  have hmeas : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1) * F z.2) :=
    he.mul (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (α / (2 * α - 1)) * F x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      have hmx : Measurable (fun r : ℝ => radiusMultiplier α (R x) r) :=
        (measurable_radiusMultiplier α).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const (F x) (by fun_prop), radius_lintegral hx hα]
    _ = _ := lintegral_const_mul _ hF
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.Wave.Multiplier ===
section
open _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Wave
public def fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hmf.toLp _)
theorem norm_sq_fourierMultiplierL2 {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ‖fourierMultiplierL2 m f hmf‖ ^ 2 =
      ∫ ξ, ‖m ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
  unfold fourierMultiplierL2
  rw [LinearIsometryEquiv.norm_map, waveL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hmf.coeFn_toLp] with ξ hξ
  simp only [hξ, norm_mul, mul_pow]
theorem memLp_mul_bounded_symbol {n : ℕ} (m : Space n → ℂ)
    (hm : AEStronglyMeasurable m volume) (M : ℝ)
    (hM : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) (g : WaveL2 n) :
    MemLp (fun ξ ↦ m ξ * g ξ) 2 := by
  apply (Lp.memLp g).of_le_mul (c := M) (hm.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hM] with ξ hξ
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (g ξ))
theorem norm_fourierMultiplierL2_le {n : ℕ} (m : Space n → ℂ) (f : WaveL2 n)
    (hm : AEStronglyMeasurable m volume) (M : ℝ) (hM₀ : 0 ≤ M)
    (hM : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ M) :
    ‖fourierMultiplierL2 m f
      (memLp_mul_bounded_symbol m hm M hM ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))‖
      ≤ M * ‖f‖ := by
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hb : ∀ᵐ ξ ∂volume, ‖m ξ * g ξ‖ ≤ M * ‖g ξ‖ := by
    filter_upwards [hM] with ξ hξ
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (g ξ))
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2
  unfold fourierMultiplierL2
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  have ht := ENNReal.toReal_mono (by finiteness) he
  simpa only [Pi.mul_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀, ← Lp.norm_def,
    g, LinearIsometryEquiv.norm_map] using ht
end OAI.Analysis.Fourier.Wave
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Plancherel ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open Set _root_.MeasureTheory
open scoped ENNReal
private theorem weighted_symbol_energy (m r : ℝ) (z : ℂ) (hr : 0 < r) :
    ENNReal.ofReal (m ^ 2 / r) * ENNReal.ofReal (‖z‖ ^ 2) =
      ENNReal.ofReal (‖(m : ℂ) * z‖ ^ 2 / r) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg m) hr.le)]
  congr 1
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring
theorem measurable_fourier_energy {n : ℕ} (α : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    Measurable (fun z : ℝ × Space n =>
      ENNReal.ofReal ((radiusMultiplier α ‖z.2‖ z.1) ^ 2 / z.1) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) z.2‖ ^ 2)) := by
  have hm : Measurable (fun z : ℝ × Space n => radiusMultiplier α ‖z.2‖ z.1) :=
    (measurable_radiusMultiplier α).comp ((continuous_norm.measurable.comp measurable_snd).prodMk
      measurable_fst)
  have hg := (Lp.stronglyMeasurable ((Lp.fourierTransformₗᵢ (Space n) ℂ) f)).measurable
  fun_prop
theorem measurable_radius_symbol {n : ℕ} (α r : ℝ) :
    Measurable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ)) := by
  have hm : Measurable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ r) :=
    (measurable_radiusMultiplier α).comp
    (continuous_norm.measurable.prodMk (measurable_const (a := r)))
  exact Complex.measurable_ofReal.comp hm
theorem fourier_spectral_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hpos : ∀ᵐ ξ : Space n ∂volume, 0 < ‖ξ‖ := by
    simp only [norm_pos_iff, ae_iff, not_not]
    exact measure_singleton (0 : Space n)
  have hF : Measurable (fun ξ : Space n => ENNReal.ofReal (‖g ξ‖ ^ 2)) := by
    have hg := (Lp.stronglyMeasurable g).measurable
    fun_prop
  rw [spectral_energy_identity volume hα (fun ξ : Space n => ‖ξ‖)
    continuous_norm.measurable hpos (fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2)) hF]
  have hi : Integrable (fun ξ => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun ξ => sq_nonneg ‖g ξ‖)), ← OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral]
  dsimp [g]
  rw [LinearIsometryEquiv.norm_map,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
theorem ae_memLp_radius_symbol {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 := by
  have hfinite := ae_lt_top (measurable_fourier_energy α f).lintegral_prod_right'
    (μ := volume.restrict (Ioi 0))
    (show (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) ≠ ∞ by
      rw [fourier_spectral_energy hα f]
      exact ENNReal.ofReal_ne_top)
  filter_upwards [hfinite, ae_restrict_mem measurableSet_Ioi] with r hfin hr
  change 0 < r at hr
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hm : AEStronglyMeasurable (fun ξ : Space n =>
      (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) volume :=
    (measurable_radius_symbol α r).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ‖ ^ 2 / r) := by
    refine ⟨by simpa only [pow_two, div_eq_mul_inv, Pi.mul_apply] using
      (hm.norm.mul hm.norm).mul_const (r⁻¹),
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun ξ => div_nonneg (sq_nonneg _) hr.le))).2 ?_⟩
    simpa only [weighted_symbol_energy _ _ _ hr] using hfin
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have heq : (fun ξ : Space n => ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ‖ ^ 2 / r * r) =
      fun ξ : Space n => ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ‖ ^ 2 :=
    funext fun ξ => div_mul_cancel₀ _ hr.ne'
  rw [← heq]
  exact hi.mul_const r
public noncomputable def differentiatedBochnerRieszL2 {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    OAI.Analysis.Fourier.Wave.WaveL2 n := by
  classical
  exact if h : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 then
    OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ)) f h else 0
theorem differentiatedBochnerRieszL2_energy {n : ℕ} (α r : ℝ)
    (hr : 0 < r) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) =
      ∫⁻ ξ : Space n, ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) := by
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdom.aestronglyMeasurable).1 hdom
  have he : ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 =
      ∫ ξ : Space n, ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
    rw [differentiatedBochnerRieszL2, dif_pos hdom,
      OAI.Analysis.Fourier.Wave.norm_sq_fourierMultiplierL2]
    simp only [norm_mul, mul_pow]
  rw [he, ← integral_div]
  rw [ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
    (Filter.Eventually.of_forall (fun ξ => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr
  intro ξ
  exact (weighted_symbol_energy _ _ _ hr).symm
theorem stein_square_function_L2 {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  rw [← fourier_spectral_energy hα f]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_radius_symbol hα f, ae_restrict_mem measurableSet_Ioi]
    with r hr hpos
  exact differentiatedBochnerRieszL2_energy α r hpos f hr
theorem integrable_stein_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    IntegrableOn (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) (Ioi 0) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) hr.le
  have he : (fun r => ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r))
      =ᵐ[volume.restrict (Ioi 0)] (fun r => ∫⁻ ξ : Space n,
        ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
          ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) := by
    filter_upwards [ae_memLp_radius_symbol hα f, ae_restrict_mem measurableSet_Ioi]
      with r hr hpos
    exact differentiatedBochnerRieszL2_energy α r hpos f hr
  have hm : AEMeasurable (fun r => ENNReal.ofReal
      (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)) (volume.restrict (Ioi 0)) :=
    (measurable_fourier_energy α f).lintegral_prod_right'.aemeasurable.congr he.symm
  have hreal : AEStronglyMeasurable
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)
      (volume.restrict (Ioi 0)) := by
    apply hm.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [hn] with r hr
    exact ENNReal.toReal_ofReal hr
  refine ⟨hreal, (hasFiniteIntegral_iff_ofReal hn).2 ?_⟩
  rw [stein_square_function_L2 hα f]
  exact ENNReal.ofReal_lt_top
theorem stein_square_function_L2_real {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫ r in Ioi 0, ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) =
      α / (2 * α - 1) * ‖f‖ ^ 2 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) hr.le
  have hc : 0 ≤ α / (2 * α - 1) * ‖f‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h := congrArg ENNReal.toReal (stein_square_function_L2 hα f)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stein_energy hα f) hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_ofReal hc] at h
  exact h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Pointwise ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction
public def radiusDerivativeCycles {n : ℕ} (α r : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Space n → ℂ :=
  𝓕⁻ (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ)
theorem integrable_radius_symbol {n : ℕ} (α r : ℝ) (g : Space n → ℂ)
    (hg : MemLp (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) 2) :
    Integrable (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) := by
  have hs : Function.support (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) ⊆
      Metric.closedBall (0 : Space n) r := by
    intro ξ hξ
    by_contra hn
    have hgt : r < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hnr : ¬ ‖ξ‖ < r := by
      exact not_lt_of_ge hgt.le
    exact hξ (by simp [radiusMultiplier, hnr])
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall 0 r))
private theorem classical_multiplier_coe {n : ℕ} (m : Space n → ℂ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2)
    (hi : Integrable (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ)) :
    (fun x => OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m f hdom x) =ᵐ[volume]
      𝓕⁻ (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hdom.toLp _
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) :=
    hdom.coeFn_toLp
  have hg : Integrable (g : Space n → ℂ) := hi.congr hcoe.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg
  filter_upwards [hInv] with x hx
  change ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x = _
  rw [hx, Real.fourierInv_congr_ae hcoe x]
theorem differentiatedBochnerRieszL2_classical_coe {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r f x) =ᵐ[volume]
      𝓕⁻ (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  simp only [differentiatedBochnerRieszL2, dif_pos hdom]
  exact classical_multiplier_coe (n := n) (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ))
    f hdom (integrable_radius_symbol (n := n) α r
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) hdom)
theorem differentiatedBochnerRieszL2_schwartz_coe {n : ℕ} (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r (f.toLp 2) x) =ᵐ[volume]
      radiusDerivativeCycles α r f := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  change MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
    ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) 2 at hdom
  change (fun x => differentiatedBochnerRieszL2 α r f₂ x) =ᵐ[volume] _
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) f₂ = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  have hbase := differentiatedBochnerRieszL2_classical_coe (n := n) α r f₂ hdom
  have hcoe : (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) =ᵐ[volume]
      (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
    rw [hF]
    filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ]
  filter_upwards [hbase] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  rfl
theorem measurable_radiusDerivativeCycles {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun z : ℝ × Space n => radiusDerivativeCycles α z.1 f z.2) := by
  have hm : Measurable (fun z : (ℝ × Space n) × Space n =>
      radiusMultiplier α ‖z.2‖ z.1.1) :=
    (measurable_radiusMultiplier α).comp
      ((continuous_norm.measurable.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
  have hi : StronglyMeasurable (fun z : (ℝ × Space n) × Space n =>
      Complex.exp ((2 * Real.pi * (inner ℝ z.1.2 z.2) : ℝ) * Complex.I) *
        ((radiusMultiplier α ‖z.2‖ z.1.1 : ℂ) * (𝓕 f) z.2)) := by
    apply Measurable.stronglyMeasurable
    have hf := (𝓕 f).continuous.measurable
    fun_prop
  have h := (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable
  simpa only [radiusDerivativeCycles, Real.fourierInv_eq', smul_eq_mul,
    real_inner_comm] using h
theorem radiusDerivativeCycles_energy {n : ℕ} (α r : ℝ) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := differentiatedBochnerRieszL2 α r f₂
  have hcoe : (fun x => g x) =ᵐ[volume] radiusDerivativeCycles α r f :=
    differentiatedBochnerRieszL2_schwartz_coe α r f hdom
  have hi : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  change _ = ENNReal.ofReal (‖g‖ ^ 2 / r)
  rw [OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
      (Filter.Eventually.of_forall (fun x => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr_ae
  filter_upwards [hcoe] with x hx
  rw [← hx, ENNReal.ofReal_div_of_pos hr,
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
theorem radiusDerivativeCycles_ae_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
        ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  have hdom := ae_memLp_radius_symbol hα f₂
  filter_upwards [hdom, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  exact radiusDerivativeCycles_energy α r hpos f hr
private theorem complex_energy_comm {n : ℕ}
    (G : ℝ × Space n → ℂ) (hG : Measurable G) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) := by
  have hm : Measurable (fun z : ℝ × Space n =>
      ‖G z‖ₑ ^ 2 / ENNReal.ofReal z.1) := by
    exact (hG.enorm.pow_const (2 : ℕ)).div
      (ENNReal.measurable_ofReal.comp measurable_fst)
  have hm' : Measurable (fun z : Space n × ℝ =>
      ‖G (z.2, z.1)‖ₑ ^ 2 / ENNReal.ofReal z.2) :=
    hm.comp measurable_swap
  exact lintegral_lintegral_swap (μ := (volume : Measure (Space n)))
    (ν := volume.restrict (Ioi 0))
    (f := fun x r => ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) hm'.aemeasurable
theorem radiusDerivativeCycles_energy_comm {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) :=
  complex_energy_comm (fun z => radiusDerivativeCycles α z.1 f z.2)
    (measurable_radiusDerivativeCycles α f)
theorem radiusDerivativeCycles_total_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f.toLp 2 volume‖ ^ 2) := by
  rw [radiusDerivativeCycles_energy_comm]
  have h := radiusDerivativeCycles_ae_energy hα f
  generalize hf₂ : f.toLp 2 volume = f₂ at h ⊢
  exact (lintegral_congr_ae h).trans (stein_square_function_L2 hα f₂)
end OAI.Analysis.Fourier.SquareFunction
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Radius.Fourier ===
section
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction
public def radiusPhase (t s : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * s * t : ℝ) * Complex.I)
@[simp] theorem norm_radiusPhase (t s : ℝ) : ‖radiusPhase t s‖ = 1 := by
  simp [radiusPhase, Complex.norm_exp]
theorem measurable_radiusPhase (t : ℝ) : Measurable (radiusPhase t) := by
  unfold radiusPhase
  fun_prop
theorem radiusPhase_add (t a b : ℝ) :
    radiusPhase t (a + b) = radiusPhase t a * radiusPhase t b := by
  rw [radiusPhase, radiusPhase, radiusPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem radiusPhase_mul (t a b : ℝ) : radiusPhase t (a * b) = radiusPhase (a * t) b := by
  unfold radiusPhase
  congr 1
  push_cast
  ring
theorem fourier_eq_radiusPhase (φ : ℝ → ℂ) (t : ℝ) :
    𝓕 φ t = ∫ s, radiusPhase t s * φ s := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl
theorem integral_radius_shift_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (b δ : ℝ) :
    (∫ s, φ ((s - b) / δ)) = |δ| • ∫ s, φ s := by
  rw [integral_sub_right_eq_self (fun s => φ (s / δ)) b, Measure.integral_comp_div]
theorem integrable_radius_shift_dilate {φ : ℝ → ℂ} (hφ : Integrable φ)
    (b : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable (fun s => φ ((s - b) / δ)) :=
  (hφ.comp_div hδ).comp_sub_right b
theorem fourier_radius_shift_dilate (φ : ℝ → ℂ) (b t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    𝓕 (fun s => φ ((s - b) / δ)) t =
      (δ : ℂ) * radiusPhase t b * 𝓕 φ (δ * t) := by
  rw [fourier_eq_radiusPhase, fourier_eq_radiusPhase]
  have he (s : ℝ) : radiusPhase t s * φ ((s - b) / δ) =
      radiusPhase t b * (radiusPhase (δ * t) ((s - b) / δ) * φ ((s - b) / δ)) := by
    have hp : radiusPhase t s = radiusPhase t b * radiusPhase (δ * t) ((s - b) / δ) := by
      rw [← radiusPhase_mul, mul_div_cancel₀ _ hδ.ne', ← radiusPhase_add]
      congr 1
      ring
    rw [hp, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,
    integral_radius_shift_dilate (fun s => radiusPhase (δ * t) s * φ s) b δ, abs_of_pos hδ,
    Complex.real_smul]
  ring
section Superposition
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
theorem fourier_integral_swap {G : ℝ × X → ℂ} (hG : Integrable G (volume.prod μ))
    (t : ℝ) :
    𝓕 (fun s => ∫ ξ, G (s, ξ) ∂μ) t = ∫ ξ, 𝓕 (fun s => G (s, ξ)) t ∂μ := by
  have ht : Integrable (fun z : ℝ × X => radiusPhase t z.1 * G z) (volume.prod μ) := by
    apply hG.mono
      (((measurable_radiusPhase t).comp measurable_fst).aestronglyMeasurable.mul
        hG.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by simp
  simp_rw [fourier_eq_radiusPhase, ← integral_const_mul]
  exact integral_integral_swap ht
public def radiusSuperposition (φ : ℝ → ℂ) (δ : ℝ) (R : X → ℝ) (a : X → ℂ) (s : ℝ) : ℂ :=
  ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ
omit [SFinite μ] in
theorem integrable_radiusSuperposition_kernel (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) (μ.prod volume) := by
  have hm : Measurable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) :=
    (φ.continuous.measurable.comp
      ((measurable_snd.sub (hR.comp measurable_fst)).div_const δ)).mul
        (ham.comp measurable_fst)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · exact Filter.Eventually.of_forall fun ξ =>
      (integrable_radius_shift_dilate (φ.integrable) (R ξ) hδ.ne').mul_const (a ξ)
  · have he (ξ : X) : (∫ s : ℝ, ‖φ ((s - R ξ) / δ) * a ξ‖) =
        (δ * ∫ s : ℝ, ‖φ s‖) * ‖a ξ‖ := by
      simp_rw [norm_mul]
      rw [integral_mul_const,
        integral_radius_shift_dilate (fun s : ℝ => ‖φ s‖) (R ξ) δ,
        abs_of_pos hδ, smul_eq_mul]
    simpa only [he] using ha.norm.const_mul (δ * ∫ s : ℝ, ‖φ s‖)
theorem integrable_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (radiusSuperposition μ φ δ R a) :=
  (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).integral_prod_right
omit [SFinite μ] in
theorem norm_radiusSuperposition_le (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (R : X → ℝ)
    {a : X → ℂ} (ha : Integrable a μ) (s : ℝ) :
    ‖radiusSuperposition μ φ δ R a s‖ ≤
      SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ := by
  unfold radiusSuperposition
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.norm.const_mul _)
  exact Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
theorem memLp_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    MemLp (radiusSuperposition μ φ δ R a) 2 := by
  have hi := integrable_radiusSuperposition μ φ hδ hR ham ha
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun s => ‖radiusSuperposition μ φ δ R a s‖ ^ 2) volume := by
    simp_rw [pow_two]
    exact hi.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable.norm
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ)).mono'
    hm
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (norm_radiusSuperposition_le μ φ δ R ha s) (norm_nonneg _)
theorem fourier_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) (t : ℝ) :
    𝓕 (radiusSuperposition μ φ δ R a) t =
      (δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t) *
        ∫ ξ, radiusPhase t (R ξ) * a ξ ∂μ := by
  have hk : Integrable (fun z : ℝ × X => φ ((z.1 - R z.2) / δ) * a z.2)
      (volume.prod μ) :=
    (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).swap
  change 𝓕 (fun s => ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ) t = _
  rw [fourier_integral_swap μ hk]
  have he (ξ : X) : 𝓕 (fun s => φ ((s - R ξ) / δ) * a ξ) t =
      ((δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t)) * (radiusPhase t (R ξ) * a ξ) := by
    rw [fourier_eq_radiusPhase]
    simp_rw [← mul_assoc]
    rw [integral_mul_const, ← fourier_eq_radiusPhase,
      fourier_radius_shift_dilate (φ : ℝ → ℂ) (R ξ) t hδ]
    ring
  simp_rw [he]
  exact integral_const_mul _ _
end Superposition
end OAI.Analysis.Fourier.SquareFunction
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Shell ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction
public def spatialPhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)
@[simp] theorem norm_spatialPhase {n : ℕ} (x ξ : Space n) : ‖spatialPhase x ξ‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]
theorem continuous_spatialPhase {n : ℕ} (x : Space n) : Continuous (spatialPhase x) := by
  unfold spatialPhase
  fun_prop
theorem integrable_spatialPhase_mul {n : ℕ} (x : Space n) {a : Space n → ℂ}
    (ha : Integrable a) : Integrable (fun ξ => spatialPhase x ξ * a ξ) := by
  apply ha.mono ((continuous_spatialPhase x).aestronglyMeasurable.mul ha.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by simp
public def thinShellCycles {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) (s : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : Space n => φ ((s - ‖ξ‖) / δ) * (𝓕 f) ξ) x
theorem thinShellCycles_eq_radiusSuperposition {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    thinShellCycles φ δ f x =
      radiusSuperposition volume φ δ (fun ξ : Space n => ‖ξ‖)
        (fun ξ => spatialPhase x ξ * (𝓕 f) ξ) := by
  funext s
  rw [thinShellCycles, Real.fourierInv_eq', radiusSuperposition]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [spatialPhase, smul_eq_mul]
    ring
theorem radiusPhase_norm_eq_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    radiusPhase t ‖ξ‖ = OAI.Analysis.Fourier.Wave.wavePhase t ξ := by
  unfold radiusPhase OAI.Analysis.Fourier.Wave.wavePhase
  congr 1
  push_cast
  ring
theorem halfWaveIntegral_eq_spatialPhase {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x =
      ∫ ξ : Space n, radiusPhase t ‖ξ‖ * (spatialPhase x ξ * (𝓕 f) ξ) := by
  rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [radiusPhase_norm_eq_wavePhase]
    simp only [spatialPhase, smul_eq_mul]
    change spatialPhase x ξ * (OAI.Analysis.Fourier.Wave.wavePhase t ξ * (𝓕 f) ξ) =
      OAI.Analysis.Fourier.Wave.wavePhase t ξ * (spatialPhase x ξ * (𝓕 f) ξ)
    ring
theorem fourier_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (t : ℝ) :
    𝓕 (thinShellCycles φ δ f x) t =
      (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x := by
  rw [thinShellCycles_eq_radiusSuperposition]
  have ham : Measurable (fun ξ : Space n => spatialPhase x ξ * (𝓕 f) ξ) :=
    (continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable
  rw [fourier_radiusSuperposition volume φ hδ continuous_norm.measurable ham
    (integrable_spatialPhase_mul x (𝓕 f).integrable) t,
    ← halfWaveIntegral_eq_spatialPhase]
  rfl
theorem integrable_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (thinShellCycles φ δ f x) := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact integrable_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)
theorem memLp_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    MemLp (thinShellCycles φ δ f x) 2 := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact memLp_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)
theorem thinShellCycles_radius_L2_identity {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    eLpNorm (thinShellCycles φ δ f x) 2 volume =
      ENNReal.ofReal δ *
        eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume := by
  rw [← eLpNorm_fourier_line (integrable_thinShellCycles φ hδ f x)
    (memLp_thinShellCycles φ hδ f x)]
  have he : 𝓕 (thinShellCycles φ δ f x) = (δ : ℂ) •
      (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
    funext t
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      fourier_thinShellCycles φ hδ f x t
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ]
end OAI.Analysis.Fourier.SquareFunction
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Formula ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem continuous_radiusSuperposition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {R : X → ℝ}
    (hR : Measurable R) {a : X → ℂ} (ha : Integrable a μ) :
    Continuous (OAI.Analysis.Fourier.SquareFunction.radiusSuperposition μ φ δ R a) := by
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  have hm (s : ℝ) : AEStronglyMeasurable (fun ξ ↦ φ ((s - R ξ) / δ) * a ξ) μ :=
    (φ.continuous.measurable.comp ((measurable_const.sub hR).div_const δ)).aestronglyMeasurable.mul
      ha.aestronglyMeasurable
  have hb (s : ℝ) (ξ : X) : ‖φ ((s - R ξ) / δ) * a ξ‖ ≤ B * ‖a ξ‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ B * ‖a ξ‖)
  · exact Filter.Eventually.of_forall hm
  · exact Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall (hb t)
  · exact ha.norm.const_mul B
  · exact Filter.Eventually.of_forall fun ξ ↦
      ((φ.continuous.comp ((continuous_id.sub continuous_const).div_const δ)).mul
        continuous_const).tendsto s
theorem norm_halfWaveIntegral_le_fourierL1 {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    (t : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ≤ ∫ ξ : Space n, ‖(𝓕 f) ξ‖ := by
  rw [OAI.Analysis.Fourier.SquareFunction.halfWaveIntegral_eq_spatialPhase]
  apply norm_integral_le_of_norm_le (𝓕 f).integrable.norm
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simp [OAI.Analysis.Fourier.SquareFunction.radiusPhase, OAI.Analysis.Fourier.SquareFunction.spatialPhase, Complex.norm_exp]
theorem integrable_fourierCutoff_dilate (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)) := by
  simpa only [sub_zero, div_inv_eq_mul, mul_comm] using
    OAI.Analysis.Fourier.SquareFunction.integrable_radius_shift_dilate (𝓕 φ : SchwartzMap ℝ ℂ).integrable 0 (inv_ne_zero hδ.ne')
theorem continuous_time_halfWave {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (fun t : ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H
theorem integrable_time_weight_mul_halfWave {n : ℕ} {a : ℝ → ℂ} (ha : Integrable a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) volume :=
    ha.aestronglyMeasurable.mul (continuous_time_halfWave f x).aestronglyMeasurable
  apply (ha.norm.mul_const (∫ ξ : Space n, ‖(𝓕 f : SchwartzMap (Space n) ℂ) ξ‖)).mono' hm
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_halfWaveIntegral_le_fourierL1 (n := n) f t x) (norm_nonneg _)
theorem integrable_fourierCutoff_mul_halfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) :=
  integrable_time_weight_mul_halfWave (integrable_fourierCutoff_dilate φ hδ) f x
theorem continuous_fourierInv_of_integrable {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have he : 𝓕⁻ g = (fun x : Space n ↦ 𝓕 g (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg g)
  rw [he]
  have H := hc.comp (continuous_neg : Continuous (fun x : Space n ↦ -x))
  simpa only [Function.comp_def] using H
theorem integrable_thinShellCycles_symbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Integrable (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  have hc : Continuous (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
    fun_prop
  apply ((𝓕 f : SchwartzMap (Space n) ℂ).integrable.norm.const_mul
    (SchwartzMap.seminorm ℝ 0 0 φ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
theorem continuous_thinShellCycles_space {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Continuous (fun x : Space n ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s) :=
  continuous_fourierInv_of_integrable (integrable_thinShellCycles_symbol φ δ f s)
theorem thinShellCycles_eq_wave_integral {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (s : ℝ) :
    OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) := by
    rw [OAI.Analysis.Fourier.SquareFunction.thinShellCycles_eq_radiusSuperposition]
    exact continuous_radiusSuperposition volume φ δ continuous_norm.measurable
      (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_mul x (𝓕 f).integrable)
  have hfour : 𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) =
      fun t : ℝ ↦ (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x :=
    funext (OAI.Analysis.Fourier.SquareFunction.fourier_thinShellCycles φ hδ f x)
  have hi : Integrable (𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x)) := by
    rw [hfour]
    simpa only [mul_assoc] using
      (integrable_fourierCutoff_mul_halfWave φ hδ f x).const_mul (δ : ℂ)
  rw [← (OAI.Analysis.Fourier.SquareFunction.integrable_thinShellCycles φ hδ f x).fourierInv_fourier_eq hi hc.continuousAt,
    hfour, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.TimeHolder ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_of_weighted_time_domination {E : Type*} [TopologicalSpace E] [ENorm E]
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → E}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ≤ A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ ((p - 1) / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ ≤ (A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow (hdom x) hp0.le
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p - 1) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          (hF.comp (measurable_const.prodMk measurable_id)).enorm hp
      _ = _ := (mul_assoc _ _ _).symm
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ p := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul' (hκone t) (le_refl (‖F (x, t)‖ₑ ^ p))
      _ = _ := by rw [lintegral_prod _ (hF.enorm.pow_const p).aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      simp only [div_eq_mul_inv, one_mul]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.TimeDecay ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def timeDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |t|) ^ (-2 : ℝ))
theorem measurable_timeDensity : Measurable timeDensity := by
  unfold timeDensity
  fun_prop
theorem timeDensity_le_one (t : ℝ) : timeDensity t ≤ 1 := by
  change ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)
theorem lintegral_timeDensity_lt_top : (∫⁻ t : ℝ, timeDensity t) < ⊤ := by
  have hi : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-2 : ℝ)) := by
    apply integrable_one_add_norm
    norm_num
  have hn : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-2 : ℝ) := by intro t; positivity
  have hi' : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using hi
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mp hi'.hasFiniteIntegral
theorem schwartz_time_decay (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ‖φ t‖ ≤ A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro t
  have hb : (1 + |t|) ^ N * ‖φ t‖ ≤ B := by
    simpa [B] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl φ t
  have ht : 0 < 1 + |t| := by positivity
  have hb' : ‖φ t‖ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos ht N)).mpr
    nlinarith
  calc
    _ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := hb'
    _ ≤ (B + 1) * (1 + |t|) ^ ((-2 : ℝ) + (-M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    _ = _ := by rw [Real.rpow_add ht]; ring
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Domination ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem schwartz_time_decay_enorm (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ‖φ t‖ₑ ≤ ENNReal.ofReal A * timeDensity t * ENNReal.ofReal ((1 + |t|) ^ (-M)) := by
  obtain ⟨A, hA, hb⟩ := schwartz_time_decay φ M
  refine ⟨A, hA, ?_⟩
  intro t
  rw [← ofReal_norm]
  calc
    _ ≤ ENNReal.ofReal (A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M)) :=
      ENNReal.ofReal_le_ofReal (hb t)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA.le]
      rfl
theorem measurable_weightedTime_slice {n : ℕ} (f : SchwartzMap (Space n) ℂ) (M : ℝ)
    (x : Space n) : Measurable (fun t : ℝ ↦
      weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)) := by
  have hc := continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f)
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H.measurable
theorem enorm_thinShellCycles_le_time {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ 1 f x s‖ₑ ≤
      ∫⁻ t : ℝ, ‖(𝓕 φ : SchwartzMap ℝ ℂ) t‖ₑ * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ := by
  rw [thinShellCycles_eq_wave_integral φ zero_lt_one f x s]
  simp only [Complex.ofReal_one, one_mul]
  calc
    _ ≤ ∫⁻ t : ℝ, ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((𝓕 φ : SchwartzMap ℝ ℂ) t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = _ := by
      apply lintegral_congr
      intro t
      have he : ‖Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I)‖ₑ = 1 := by
        rw [← ofReal_norm]
        simp [Complex.norm_exp]
      rw [enorm_mul, he, one_mul, enorm_mul]
theorem enorm_weightedTimeFunction {n : ℕ} (M : ℝ) (F : Space n × ℝ → ℂ)
    (x : Space n) (t : ℝ) :
    ‖weightedTimeFunction M F (x, t)‖ₑ =
      ENNReal.ofReal ((1 + |t|) ^ (-M)) * ‖F (x, t)‖ₑ := by
  have hw : 0 ≤ (1 + |t|) ^ (-M) := Real.rpow_nonneg (by positivity) _
  simp only [weightedTimeFunction, enorm_smul, Real.enorm_eq_ofReal hw]
theorem thinShellCycles_weighted_domination (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (f : SchwartzMap (Space n) ℂ) (s : ℝ) (x : Space n),
      ‖OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ 1 f x s‖ₑ ≤ ENNReal.ofReal A *
        ∫⁻ t : ℝ, timeDensity t *
          ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ := by
  obtain ⟨A, hA, hb⟩ := schwartz_time_decay_enorm (𝓕 φ : SchwartzMap ℝ ℂ) M
  refine ⟨A, hA, ?_⟩
  intro n f s x
  calc
    _ ≤ ∫⁻ t : ℝ, ‖(𝓕 φ : SchwartzMap ℝ ℂ) t‖ₑ * ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ :=
      enorm_thinShellCycles_le_time φ f s x
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal A * (timeDensity t *
        ‖weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) (x, t)‖ₑ) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [enorm_weightedTimeFunction]
      simpa only [mul_assoc] using mul_le_mul' (hb t) (le_refl ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ₑ)
    _ = _ := by
      apply lintegral_const_mul''
      apply measurable_timeDensity.aemeasurable.mul
      exact (measurable_weightedTime_slice f M x).enorm.aemeasurable
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Shell.Bound ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem localSmoothing_thinShellCycles (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) → ∀ s : ℝ,
      MemLp (fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ 1 f x s) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ 1 f x s) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  let M := 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) + 1
  have hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M := by dsimp [M]; linarith
  obtain ⟨B, hB, hb⟩ := localSmoothing_weighted_all_time hls hn hχ hc hzero hp hε hM
  obtain ⟨A, hA, ha⟩ := thinShellCycles_weighted_domination φ M
  let D : ℝ≥0∞ := ENNReal.ofReal A * (∫⁻ t : ℝ, timeDensity t) ^ ((p - 1) / p)
  have hpexp : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hD : D ≠ ⊤ := by
    apply ne_of_lt
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg hpexp lintegral_timeDensity_lt_top.ne
  have hDle : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ ENNReal.ofReal (D.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(D.toReal + 1) * B, mul_pos (by positivity) hB, ?_⟩
  intro h hh hhone f hcut s
  have hp1 : 1 ≤ p := by linarith
  have H := eLpNorm_of_weighted_time_domination hp1 measurable_timeDensity timeDensity_le_one
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable
    (continuous_thinShellCycles_space φ 1 f s).aestronglyMeasurable (ha n f s)
  have HL := (hb h hh hhone f hcut).2
  have HF : eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ 1 f x s) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((D.toReal + 1) * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ D * eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
          (ENNReal.ofReal p) (volume.prod volume) := H
      _ ≤ ENNReal.ofReal (D.toReal + 1) *
          (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) :=
        mul_le_mul' hDle HL
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨⟨(continuous_thinShellCycles_space φ 1 f s).aestronglyMeasurable, HF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)⟩, HF⟩
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Projection ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def annularProject {n : ℕ} (χ : Space n → ℂ) (h : ℝ) (f : SchwartzMap (Space n) ℂ) :
    SchwartzMap (Space n) ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) f
theorem annularProject_symbol_temperate {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h) :
    Function.HasTemperateGrowth (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ))) := by
  have hs : HasCompactSupport (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hc.comp_smul (mul_ne_zero hh.ne' (by positivity))
  have hd : ContDiff ℝ ∞ (fun ξ ↦ χ ((h * (2 * Real.pi)) • ξ)) :=
    hχ.comp (by fun_prop)
  simpa only [smul_smul] using hs.hasTemperateGrowth hd
theorem fourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ξ =
      χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
  rfl
theorem angularFourier_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (annularProject χ h f) ξ = χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  conv_lhs => rw [← he]
  rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  change (𝓕 (annularProject χ h f) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [fourier_annularProject hχ hc hh f, he]
  congr 1
  rw [SchwartzMap.fourier_coe, ← OAI.Analysis.Fourier.Wave.angularFourier_scaled, he]
theorem annularProject_eq_frequencyHalfWave {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    annularProject χ h f x = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x := by
  rw [annularProject, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  rw [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (annularProject_symbol_temperate hχ hc hh)]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      OAI.Analysis.Fourier.Wave.angularFourier_scaled, smul_eq_mul, SchwartzMap.fourier_coe]
theorem eLpNorm_annularProject_le {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    eLpNorm (annularProject χ h f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume * eLpNorm f p volume := by
  have he : (annularProject χ h f : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f :=
    funext (annularProject_eq_frequencyHalfWave hχ hc hh f)
  rw [he]
  exact eLpNorm_frequencyHalfWave_zero_le hχ.continuous hc hh f.integrable hp hptop
theorem integrable_angularInverse_cutoff {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) : Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ = (𝓕⁻ g : SchwartzMap (Space n) ℂ) := by
    funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  rw [he]
  exact (𝓕⁻ g : SchwartzMap (Space n) ℂ).integrable
theorem annularProject_uniform_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (annularProject χ h f) p volume ≤ ENNReal.ofReal A * eLpNorm f p volume := by
  let D := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  have hd : D ≤ ENNReal.ofReal (D.toReal + 1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro h hh f p hp hptop
  exact (eLpNorm_annularProject_le hχ hc hh f hp hptop).trans (mul_le_mul' hd le_rfl)
theorem annularProject_support_cutoff {n : ℕ} {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (hψ : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1) :
    ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (annularProject χ h f) ξ ≠ 0 → ψ (h • ξ) = 1 := by
  intro ξ hξ
  rw [angularFourier_annularProject hχ hc hh f] at hξ
  exact hψ (h • ξ) (mul_ne_zero_iff.mp hξ).1
theorem thinShellCycles_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : ℝ → ℂ) (δ s : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ξ : Space n, φ ((s - ‖ξ‖) / δ) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1)
    (x : Space n) :
    OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ (annularProject χ h f) x s = OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s := by
  unfold OAI.Analysis.Fourier.SquareFunction.thinShellCycles
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [fourier_annularProject hχ hc hh f]
    by_cases hz : φ ((s - ‖ξ‖) / δ) = 0
    · simp only [hz, zero_mul]
    · rw [hcut ξ hz, one_mul]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.DyadicCutoff ===
section
open OAI.Analysis.Fourier.Wave
open Set Metric Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
public def smoothingLowBump (n : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 8
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public def smoothingLowCutoff {n : ℕ} (ξ : Space n) : ℂ := smoothingLowBump n ξ
public def smoothingAnnularCutoff {n : ℕ} (ξ : Space n) : ℂ :=
  smoothingLowCutoff ((1 / 2 : ℝ) • ξ) - smoothingLowCutoff ξ
public def smoothingDyadicScale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j
theorem smoothingDyadicScale_pos (j : ℕ) : 0 < smoothingDyadicScale j := by
  unfold smoothingDyadicScale
  positivity
theorem smoothingDyadicScale_le_one (j : ℕ) : smoothingDyadicScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
theorem smoothingDyadicScale_succ (j : ℕ) :
    smoothingDyadicScale (j + 1) = (1 / 2 : ℝ) * smoothingDyadicScale j := by
  simp only [smoothingDyadicScale, pow_succ]
  ring
theorem contDiff_smoothingLowCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingLowCutoff n) :=
  Complex.ofRealCLM.contDiff.comp (smoothingLowBump n).contDiff
theorem hasCompactSupport_smoothingLowCutoff (n : ℕ) :
    HasCompactSupport (@smoothingLowCutoff n) := by
  exact (smoothingLowBump n).hasCompactSupport.comp_left rfl
theorem smoothingLowCutoff_eq_one {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingLowCutoff ξ = 1 := by
  have hξ' : ‖ξ‖ ≤ 8 := hξ.trans (by norm_num)
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ')
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]
theorem norm_smoothingLowCutoff_le_one {n : ℕ} (ξ : Space n) :
    ‖smoothingLowCutoff ξ‖ ≤ 1 := by
  simpa only [smoothingLowCutoff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (smoothingLowBump n).nonneg] using
    (smoothingLowBump n).le_one (x := ξ)
theorem contDiff_smoothingAnnularCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingAnnularCutoff n) := by
  have hd : ContDiff ℝ ∞ (fun ξ : Space n ↦ (1 / 2 : ℝ) • ξ) :=
    contDiff_id.const_smul _
  exact ((contDiff_smoothingLowCutoff n).comp hd).sub (contDiff_smoothingLowCutoff n)
theorem hasCompactSupport_smoothingAnnularCutoff (n : ℕ) :
    HasCompactSupport (@smoothingAnnularCutoff n) :=
  ((hasCompactSupport_smoothingLowCutoff n).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).sub
    (hasCompactSupport_smoothingLowCutoff n)
theorem smoothingAnnularCutoff_eq_zero {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one hh,
    smoothingLowCutoff_eq_one hξ, sub_self]
theorem zero_notMem_tsupport_smoothingAnnularCutoff (n : ℕ) :
    (0 : Space n) ∉ tsupport smoothingAnnularCutoff := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1)] with ξ hξ
  exact smoothingAnnularCutoff_eq_zero (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hξ))
theorem smoothing_dyadic_partition {n : ℕ} (N : ℕ) (ξ : Space n) :
    smoothingLowCutoff ξ +
      ∑ j ∈ Finset.range N, smoothingAnnularCutoff (smoothingDyadicScale j • ξ) =
        smoothingLowCutoff (smoothingDyadicScale N • ξ) := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN]
    simp only [smoothingAnnularCutoff, smul_smul, smoothingDyadicScale_succ]
    ring
theorem eventually_smoothingLowCutoff_dyadic_eq_one {n : ℕ} (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, smoothingLowCutoff (smoothingDyadicScale N • ξ) = 1 := by
  have hscale : Tendsto smoothingDyadicScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun N ↦ smoothingDyadicScale N • ξ) atTop (𝓝 (0 : Space n)) := by
    simpa only [zero_smul] using hscale.smul_const ξ
  filter_upwards [hz.eventually (Metric.ball_mem_nhds (0 : Space n)
    (by norm_num : (0 : ℝ) < 1))] with N hN
  exact smoothingLowCutoff_eq_one (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hN))
theorem tendsto_smoothing_dyadic_partition {n : ℕ} (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ smoothingLowCutoff ξ +
      ∑ j ∈ Finset.range N, smoothingAnnularCutoff (smoothingDyadicScale j • ξ))
      atTop (𝓝 1) := by
  simp only [smoothing_dyadic_partition]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
  exact hN.symm
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.Cutoff ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem exists_annular_cutoff {n : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, b ≤ ‖ξ‖ → ‖ξ‖ ≤ c → χ ξ = 1) ∧
      (∀ ξ, χ ξ ≠ 0 → a < ‖ξ‖ ∧ ‖ξ‖ < d) := by
  let inner : ContDiffBump (0 : Space n) := ⟨a, b, ha, hab⟩
  let outer : ContDiffBump (0 : Space n) := ⟨c, d, lt_of_lt_of_le (ha.trans hab) hbc, hcd⟩
  let χ : Space n → ℂ := fun ξ ↦ ((1 - inner ξ) * outer ξ : ℝ)
  have hsm : ContDiff ℝ ∞ χ := by
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub inner.contDiff).mul outer.contDiff)
  have hband (ξ : Space n) (hξ : χ ξ ≠ 0) : a < ‖ξ‖ ∧ ‖ξ‖ < d := by
    constructor
    · by_contra! hsmall
      have hi : inner ξ = 1 := inner.one_of_mem_closedBall (by
        simpa only [mem_closedBall, dist_zero_right] using hsmall)
      exact hξ (by simp [χ, hi])
    · have ho : outer ξ ≠ 0 := by
        intro hz
        exact hξ (by simp [χ, hz])
      have hm : ξ ∈ Function.support outer := ho
      rw [outer.support_eq] at hm
      simpa only [mem_ball, dist_zero_right] using hm
  have hs : tsupport χ ⊆ closedBall (0 : Space n) d := by
    apply closure_minimal _ isClosed_closedBall
    intro ξ hξ
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using (hband ξ hξ).2.le)
  have hlow : tsupport χ ⊆ {ξ : Space n | a ≤ ‖ξ‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro ξ hξ
    exact (hband ξ hξ).1.le
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space n) d).of_isClosed_subset isClosed_closure hs
  refine ⟨χ, hsm, hc, ?_, ?_, hband⟩
  · intro hz
    have h := hlow hz
    simp only [Set.mem_ofPred_eq, norm_zero, not_le.mpr ha] at h
  · intro ξ hb' hc'
    have hi : inner ξ = 0 := inner.zero_of_le_dist (by
      simpa only [dist_zero_right] using hb')
    have ho : outer ξ = 1 := outer.one_of_mem_closedBall (by
      simpa only [mem_closedBall, dist_zero_right] using hc')
    simp [χ, hi, ho]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Maximal ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set intervalIntegral
open scoped ENNReal
private theorem primitive_power {p : ℝ} (hp : 0 < p) (b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..b, p * t ^ (p - 1)) = b ^ p := by
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp only [sub_add_cancel, Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp
theorem lintegral_power_layercake {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
  have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hfn) hf.aemeasurable
    (g := fun t : ℝ => p * t ^ (p - 1))
    (fun t ht => (intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
  simp_rw [primitive_power hp] at h
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ := by
      apply lintegral_congr; intro x
      exact ENNReal.ofReal_rpow_of_nonneg (hfn x) hp.le
    _ = _ := h.trans (lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_rpow_of_pos ht]
      exact (mul_assoc _ _ _).symm))
theorem lintegral_power_Ioo {b q : ℝ} (hb : 0 ≤ b) (hq : -1 < q) :
    (∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (b ^ (q + 1) / (q + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ q) (Ioo 0 b) :=
    (intervalIntegrable_rpow' hq (a := 0) (b := b)).1.mono_set Ioo_subset_Ioc_self
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 b), 0 ≤ t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    _ = ∫⁻ t : ℝ in Ioo 0 b, ENNReal.ofReal (t ^ q) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t : ℝ in Ioo 0 b, t ^ q) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
        integral_rpow (Or.inl hq)]
      simp [Real.zero_rpow (by linarith : q + 1 ≠ 0)]
theorem lintegral_weighted_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {q : ℝ} (hq : -1 < q) :
    (∫⁻ t in Ioi (0 : ℝ),
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q) =
      ENNReal.ofReal (1 / (q + 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ (q + 2) ∂μ := by
  let F : X × ℝ → ℝ≥0∞ := {z | z.2 < f z.1}.indicator
    (fun z => ENNReal.ofReal (f z.1) * ENNReal.ofReal z.2 ^ q)
  have hF : Measurable F :=
    ((hf.comp measurable_fst).ennreal_ofReal.mul
      (measurable_snd.ennreal_ofReal.pow_const q)).indicator
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hleft (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) =
      (∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) * ENNReal.ofReal t ^ q := by
    change (∫⁻ x, {x | t < f x}.indicator
      (fun x => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const hf),
      lintegral_mul_const _ hf.ennreal_ofReal]
  have hright (x : X) : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
      ENNReal.ofReal (1 / (q + 1)) * ENNReal.ofReal (f x) ^ (q + 2) := by
    change (∫⁻ t in Ioi (0 : ℝ), (Iio (f x)).indicator
      (fun t => ENNReal.ofReal (f x) * ENNReal.ofReal t ^ q) t) = _
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iio (f x)), Ioi_inter_Iio,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_power_Ioo (hfn x) hq]
    have hq1 : 0 < q + 1 := by linarith
    have hq2 : 0 ≤ q + 2 := by linarith
    rw [ENNReal.ofReal_div_of_pos hq1, ← ENNReal.ofReal_rpow_of_nonneg (hfn x) hq1.le,
      ENNReal.ofReal_div_of_pos hq1, ENNReal.ofReal_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have he : ENNReal.ofReal (f x) ^ (q + 2) =
        ENNReal.ofReal (f x) ^ (q + 1) * ENNReal.ofReal (f x) := by
      simpa only [show q + 1 + 1 = q + 2 by ring, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (f x))
          (q + 1) 1 hq1.le zero_le_one)
    rw [he, one_mul]
    ac_rfl
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (x, t) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (x, t)) ∂μ :=
      (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x t => F (x, t)) hF.aemeasurable).symm
    _ = _ := by
      simp_rw [hright]
      exact lintegral_const_mul _ (hf.ennreal_ofReal.pow_const _)
theorem power_moment_le_of_truncated_weak_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {u f : X → ℝ} (hu : Measurable u) (hf : Measurable f)
    (hun : ∀ x, 0 ≤ u x) (hfn : ∀ x, 0 ≤ f x)
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hweak : ∀ t > 0, μ {x | t < u x} ≤
      ENNReal.ofReal C / ENNReal.ofReal t *
        ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (C * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
      lintegral_power_layercake μ hu hun hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal C * ENNReal.ofReal p) *
        ((∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
          ENNReal.ofReal t ^ (p - 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have he : ENNReal.ofReal t ^ (p - 2) =
          ENNReal.ofReal t ^ (p - 1) / ENNReal.ofReal t := by
        simpa only [show p - 1 - 1 = p - 2 by ring, ENNReal.rpow_one] using
          ENNReal.rpow_sub (x := ENNReal.ofReal t) (p - 1) 1
            (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
      calc
        _ ≤ (ENNReal.ofReal C / ENNReal.ofReal t *
              ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ) *
              ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) :=
          by gcongr; exact hweak t ht
        _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ac_rfl
    _ = (ENNReal.ofReal C * ENNReal.ofReal p) *
        (ENNReal.ofReal (1 / (p - 1)) *
          ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_weighted_tail μ hf hfn (by linarith : -1 < p - 2)]
      simp only [show p - 2 + 1 = p - 1 by ring, show p - 2 + 2 = p by ring]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (mul_nonneg hC hp0.le)]
      congr 2
      ring
theorem measure_ball_union_le_of_integral
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (R : ℝ) (hr0 : ∀ i ∈ s, 0 < r i) (hrR : ∀ i ∈ s, r i ≤ R)
    {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      s c r R hrR 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen
    (fun i hi => Metric.isOpen_ball)
    (fun i hi => ⟨c i, Metric.mem_ball_self (hr0 i (hus hi))⟩)
  let : Countable u := huc.to_subtype
  have hsub : (⋃ i ∈ s, Metric.ball (c i) (r i)) ⊆
      ⋃ i : u, Metric.ball (c i) (5 * r i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hij hxi⟩
  calc
    _ ≤ μ (⋃ i : u, Metric.ball (c i) (5 * r i)) := measure_mono hsub
    _ ≤ ∑' i : u, μ (Metric.ball (c i) (5 * r i)) := measure_iUnion_le _
    _ ≤ ∑' i : u, D * (a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply (hdbl i (hus i.property)).trans
      gcongr
      exact havg i (hus i.property)
    _ = D * a * (∑' i : u, ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) := by
      simp_rw [← mul_assoc]
      exact ENNReal.tsum_mul_left
    _ = D * a * ∫⁻ x in ⋃ i : u, Metric.ball (c i) (r i), f x ∂μ := by
      rw [lintegral_iUnion (fun i => Metric.isOpen_ball.measurableSet) (hdisj.subtype _ _) f]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self
theorem measure_ball_union_le_of_integral_unbounded
    {X I : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (s : Set I) (c : I → X) (r : I → ℝ)
    (hr0 : ∀ i ∈ s, 0 < r i) {D a : ℝ≥0∞}
    (hdbl : ∀ i ∈ s, μ (Metric.ball (c i) (5 * r i)) ≤ D * μ (Metric.ball (c i) (r i)))
    (havg : ∀ i ∈ s, μ (Metric.ball (c i) (r i)) ≤
      a * ∫⁻ x in Metric.ball (c i) (r i), f x ∂μ) :
    μ (⋃ i ∈ s, Metric.ball (c i) (r i)) ≤ D * a * ∫⁻ x, f x ∂μ := by
  let U : ℕ → Set X := fun N => ⋃ i ∈ {i ∈ s | r i ≤ (N : ℝ)}, Metric.ball (c i) (r i)
  have hmono : Monotone U := by
    intro N M hNM
    apply iUnion₂_mono'
    intro i hi
    exact ⟨i, ⟨hi.1, hi.2.trans (by exact_mod_cast hNM)⟩, Subset.rfl⟩
  have hU : (⋃ i ∈ s, Metric.ball (c i) (r i)) = ⋃ N, U N := by
    ext x
    simp only [U, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (r i)
      exact ⟨N, i, ⟨hi, hN⟩, hxi⟩
    · rintro ⟨N, i, ⟨hi, hN⟩, hxi⟩
      exact ⟨i, hi, hxi⟩
  rw [hU, hmono.measure_iUnion]
  apply iSup_le
  intro N
  exact measure_ball_union_le_of_integral μ f {i ∈ s | r i ≤ (N : ℝ)} c r N
    (fun i hi => hr0 i hi.1) (fun i hi => hi.2)
    (fun i hi => hdbl i hi.1) (fun i hi => havg i hi.1)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.HardyLittlewood ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
public noncomputable def ballAverage (μ : Measure X) (f : X → ℝ≥0∞) (z : X × ℝ) : ℝ≥0∞ :=
  (∫⁻ y in ball z.1 z.2, f y ∂μ) / μ (ball z.1 z.2)
public noncomputable def ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ z : X × ℝ, ⨆ (_ : x ∈ ball z.1 z.2), ballAverage μ f z
omit [BorelSpace X] in
theorem ballMaximal_superlevel (μ : Measure X) (f : X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < ballMaximal μ f x} =
      ⋃ z ∈ {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z}, ball z.1 z.2 := by
  ext x
  simp only [Set.mem_ofPred_eq, ballMaximal, lt_iSup_iff, mem_iUnion]
  constructor
  · rintro ⟨z, hx, hz⟩
    exact ⟨z, ⟨nonempty_ball.mp ⟨x, hx⟩, hz⟩, hx⟩
  · rintro ⟨z, ⟨hr, hz⟩, hx⟩
    exact ⟨z, hx, hz⟩
theorem measurable_ballMaximal (μ : Measure X) (f : X → ℝ≥0∞) :
    Measurable (ballMaximal μ f) := by
  apply measurable_of_Ioi
  intro t
  change MeasurableSet {x | t < ballMaximal μ f x}
  rw [ballMaximal_superlevel]
  exact (isOpen_iUnion fun z => isOpen_iUnion fun hz => isOpen_ball).measurableSet
theorem ballMaximal_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t < ballMaximal μ f x} ≤ D * t⁻¹ * ∫⁻ x, f x ∂μ := by
  rw [ballMaximal_superlevel]
  apply measure_ball_union_le_of_integral_unbounded μ f
    {z : X × ℝ | 0 < z.2 ∧ t < ballAverage μ f z} Prod.fst Prod.snd
    (fun z hz => hz.1) (fun z hz => hdbl z.1 z.2 hz.1)
  intro z hz
  have hb := hball z.1 z.2 hz.1
  have hi : t * μ (ball z.1 z.2) < ∫⁻ y in ball z.1 z.2, f y ∂μ :=
    (ENNReal.lt_div_iff_mul_lt (.inl hb.1) (.inl hb.2)).mp hz.2
  rw [mul_comm t⁻¹, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl ht0) (.inl httop)).mpr
  simpa only [mul_comm] using hi.le
omit [BorelSpace X] in
theorem ballMaximal_mono (μ : Measure X) {f g : X → ℝ≥0∞} (hfg : f ≤ g) :
    ballMaximal μ f ≤ ballMaximal μ g := by
  intro x
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  apply le_iSup_of_le z
  apply le_iSup_of_le hx
  exact ENNReal.div_le_div_right (lintegral_mono hfg) _
omit [BorelSpace X] in
theorem ballMaximal_add_le (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (_ : Measurable g) (x : X) :
    ballMaximal μ (fun y => f y + g y) x ≤ ballMaximal μ f x + ballMaximal μ g x := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  change ((∫⁻ y in ball z.1 z.2, f y + g y ∂μ) / μ (ball z.1 z.2)) ≤ _
  rw [lintegral_add_left hf, ENNReal.add_div]
  exact add_le_add (le_iSup_of_le z (le_iSup_of_le hx le_rfl))
    (le_iSup_of_le z (le_iSup_of_le hx le_rfl))
omit [BorelSpace X] in
theorem ballMaximal_const_le (μ : Measure X) (a : ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    ballMaximal μ (fun _ => a) x ≤ a := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hx
  have hb := hball z.1 z.2 (nonempty_ball.mp ⟨x, hx⟩)
  simp only [ballAverage, setLIntegral_const]
  rw [mul_div_assoc, ENNReal.div_self hb.1 hb.2, mul_one]
theorem ballMaximal_truncated_weak [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {D : ℝ≥0∞}
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ D * μ (ball x r))
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) :
    μ {x | t + t < ballMaximal μ f x} ≤
      D * t⁻¹ * ∫⁻ x in {x | t < f x}, f x ∂μ := by
  let g := {x | t < f x}.indicator f
  have hg : Measurable g := hf.indicator (measurableSet_lt measurable_const hf)
  have hfg : f ≤ fun x => t + g x := by
    intro x
    by_cases hx : t < f x
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, if_pos hx]
      exact le_add_left le_rfl
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, if_neg hx, add_zero]
      exact le_of_not_gt hx
  have hsub : {x | t + t < ballMaximal μ f x} ⊆ {x | t < ballMaximal μ g x} := by
    intro x hx
    have h := (ballMaximal_mono μ hfg x).trans
      (ballMaximal_add_le μ measurable_const hg x)
    have hbound : ballMaximal μ f x ≤ t + ballMaximal μ g x :=
      h.trans (add_le_add (ballMaximal_const_le μ t hball x) le_rfl)
    by_contra hnot
    exact (not_lt_of_ge (hbound.trans (add_le_add le_rfl (le_of_not_gt hnot)))) hx
  have hw := (measure_mono hsub).trans (ballMaximal_weak μ g hball hdbl ht0 httop)
  simpa only [g, lintegral_indicator (measurableSet_lt measurable_const hf)] using hw
theorem ballMaximal_strong_scaled [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, (ballMaximal μ (fun y => ENNReal.ofReal (f y)) x / 2) ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  let M := ballMaximal μ (fun y => ENNReal.ofReal (f y))
  let U : ℕ → X → ℝ≥0∞ := fun N x => min (M x / 2) N
  have hp0 : 0 < p := by linarith
  have hM : Measurable M := measurable_ballMaximal μ _
  have hU (N : ℕ) : Measurable (U N) := (hM.div_const 2).min measurable_const
  have hUtop (N : ℕ) (x : X) : U N x ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp))
  have hN (N : ℕ) : (∫⁻ x, U N x ^ p ∂μ) ≤
      ENNReal.ofReal (D * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
    have hu : Measurable (fun x => (U N x).toReal) := (hU N).ennreal_toReal
    have hw (t : ℝ) (ht : 0 < t) : μ {x | t < (U N x).toReal} ≤
        ENNReal.ofReal D / ENNReal.ofReal t *
          ∫⁻ x in {x | t < f x}, ENNReal.ofReal (f x) ∂μ := by
      have hsub : {x | t < (U N x).toReal} ⊆
          {x | ENNReal.ofReal t + ENNReal.ofReal t < M x} := by
        intro x hx
        have htU : ENNReal.ofReal t < U N x := by
          rw [← ENNReal.ofReal_toReal (hUtop N x)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hx
        have htM := htU.trans_le (min_le_left (M x / 2) (N : ℝ≥0∞))
        have htM' := (ENNReal.lt_div_iff_mul_lt
          (b := (2 : ℝ≥0∞)) (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp htM
        change ENNReal.ofReal t + ENNReal.ofReal t < M x
        simpa only [mul_two] using htM'
      have hw' := (measure_mono hsub).trans
        (ballMaximal_truncated_weak μ hf.ennreal_ofReal hball hdbl
          (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top)
      have hs : {x | ENNReal.ofReal t < ENNReal.ofReal (f x)} = {x | t < f x} := by
        ext x
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
      simpa only [hs, div_eq_mul_inv] using hw'
    have h := power_moment_le_of_truncated_weak_bound μ hu hf
      (fun x => ENNReal.toReal_nonneg) hfn hp hD hw
    simpa only [ENNReal.ofReal_toReal (hUtop N _)] using h
  have hlim (x : X) : (⨆ N, U N x ^ p) = (M x / 2) ^ p := by
    have hh := (ENNReal.orderIsoRpow p hp0).map_iSup (fun N => U N x)
    change (⨆ N, U N x) ^ p = ⨆ N, U N x ^ p at hh
    rw [← hh]
    change (⨆ N : ℕ, (M x / 2) ⊓ (N : ℝ≥0∞)) ^ p = _
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ N, U N x ^ p ∂μ := by simp_rw [hlim]; rfl
    _ = ⨆ N, ∫⁻ x, U N x ^ p ∂μ := by
      apply lintegral_iSup (fun N => (hU N).pow_const p)
      intro N K hNK x
      apply ENNReal.rpow_le_rpow _ hp0.le
      exact min_le_min le_rfl (by exact_mod_cast hNK)
    _ ≤ _ := iSup_le hN
theorem ballMaximal_strong_moment [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    (∫⁻ x, ballMaximal μ (fun y => ENNReal.ofReal (f y)) x ^ p ∂μ) ≤
      (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  have he (a : ℝ≥0∞) : a ^ p = (2 : ℝ≥0∞) ^ p * (a / 2) ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  conv_lhs => arg 2; ext x; rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num))]
  have h := ballMaximal_strong_scaled μ hf hfn hp hD hball hdbl
  calc
    _ ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (D * p / (p - 1)) *
        ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm
theorem eLpNorm_ballMaximal_le [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r)) :
    eLpNorm (ballMaximal μ (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) μ ≤
      (2 * ENNReal.ofReal (D * p / (p - 1)) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  simp_rw [Real.enorm_eq_ofReal (hfn _)]
  have h := ENNReal.rpow_le_rpow (ballMaximal_strong_moment μ hf hfn hp hD hball hdbl) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one] at h
  exact h
theorem memLp_ballMaximal [TopologicalSpace.SeparableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ} (hf : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) {p D : ℝ} (hp : 1 < p) (hD : 0 ≤ D)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (hdbl : ∀ x r, 0 < r → μ (ball x (5 * r)) ≤ ENNReal.ofReal D * μ (ball x r))
    (hfp : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (ballMaximal μ (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) μ := by
  refine ⟨(measurable_ballMaximal μ _).aestronglyMeasurable, ?_⟩
  apply (eLpNorm_ballMaximal_le μ hf hfn hp hD hball hdbl).trans_lt
  apply ENNReal.mul_lt_top _ hfp.eLpNorm_lt_top
  have hq : 0 ≤ 1 / p := by positivity
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.EuclideanMaximal ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Metric
open scoped ENNReal
theorem euclidean_ball_finite_pos {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) ≠ 0 ∧ volume (ball x r) ≠ ∞ :=
  ⟨(measure_ball_pos volume x hr).ne', measure_ball_lt_top.ne⟩
theorem euclidean_ball_five {n : ℕ} (x : Space n) (r : ℝ) :
    volume (ball x (5 * r)) = ENNReal.ofReal ((5 : ℝ) ^ n) * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x (by norm_num : (0 : ℝ) < 5) r,
    Measure.addHaar_ball_center volume x r]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
theorem eLpNorm_euclidean_ballMaximal_le {n : ℕ} {f : Space n → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p) :
    eLpNorm (ballMaximal volume (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) volume ≤
      (2 * ENNReal.ofReal ((5 : ℝ) ^ n * p / (p - 1)) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  exact eLpNorm_ballMaximal_le volume hf hfn hp (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)
theorem memLp_euclidean_ballMaximal {n : ℕ} {f : Space n → ℝ}
    (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 1 < p)
    (hfp : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (ballMaximal volume (fun y => ENNReal.ofReal (f y))) (ENNReal.ofReal p) volume := by
  exact memLp_ballMaximal volume hf hfn hp (D := (5 : ℝ) ^ n) (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le) hfp
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.Radial.Kernel ===
section
namespace OAI.Analysis.Fourier.Radial
open _root_.MeasureTheory Set Metric
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
omit [BorelSpace X] in
theorem ball_integral_le_maximal_mul_measure (μ : Measure X) (f : X → ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (x : X) (r : ℝ) :
    (∫⁻ y in ball x r, f y ∂μ) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r) := by
  by_cases hr : 0 < r
  · have h : OAI.Analysis.Fourier.SquareFunction.ballAverage μ f (x, r) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x :=
      le_iSup_of_le (x, r) (le_iSup_of_le (mem_ball_self hr) le_rfl)
    exact (ENNReal.div_le_iff_le_mul (.inl (hball x r hr).1) (.inl (hball x r hr).2)).mp h
  · simp [ball_eq_empty.mpr (le_of_not_gt hr)]
theorem integral_radial_tail_eq_ball_integrals
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) =
      ∫⁻ r : ℝ, k r * (∫⁻ y in ball x r, f y ∂μ) := by
  let F : X × ℝ → ℝ≥0∞ := {z | dist z.1 x < z.2}.indicator (fun z => f z.1 * k z.2)
  have hF : Measurable F := ((hf.comp measurable_fst).mul (hk.comp measurable_snd)).indicator
    (measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_fst)
      measurable_snd)
  have hleft (y : X) : (∫⁻ r : ℝ, F (y, r)) = f y * ∫⁻ r in Ioi (dist y x), k r := by
    change (∫⁻ r : ℝ, (Ioi (dist y x)).indicator (fun r => f y * k r) r) = _
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hk]
  have hright (r : ℝ) : (∫⁻ y, F (y, r) ∂μ) = k r * ∫⁻ y in ball x r, f y ∂μ := by
    change (∫⁻ y, (ball x r).indicator (fun y => f y * k r) y ∂μ) = _
    rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hf, mul_comm]
  calc
    _ = ∫⁻ y, (∫⁻ r : ℝ, F (y, r)) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ r : ℝ, ∫⁻ y, F (y, r) ∂μ :=
      lintegral_lintegral_swap (μ := μ) (ν := volume) (f := fun y r => F (y, r)) hF.aemeasurable
    _ = _ := by simp_rw [hright]
theorem integral_radial_tail_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ r : ℝ, k r * μ (ball x r) := by
  rw [integral_radial_tail_eq_ball_integrals μ hf hk x]
  have hm : Measurable (fun r : ℝ => μ (ball x r)) :=
    (show Monotone (fun r : ℝ => μ (ball x r)) from
      fun r s hrs => measure_mono (ball_subset_ball hrs)).measurable
  calc
    _ ≤ ∫⁻ r : ℝ, k r * (OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r)) := by
      apply lintegral_mono
      intro r
      exact mul_le_mul_right (ball_integral_le_maximal_mul_measure μ f hball x r) _
    _ = ∫⁻ r : ℝ, OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * (k r * μ (ball x r)) := by
      apply lintegral_congr
      intro r
      ac_rfl
    _ = _ := lintegral_const_mul _ (hk.mul hm)
theorem integral_radial_tail_le_maximal_mul_mass
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, (∫⁻ r in Ioi (dist y x), k r) ∂μ := by
  have he := integral_radial_tail_eq_ball_integrals μ (f := fun _ => 1) measurable_const hk x
  simp only [one_mul, setLIntegral_one] at he
  rw [he]
  exact integral_radial_tail_le_maximal μ hf hk hball x
theorem polynomial_radial_tail {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (q * (r + 1) ^ (-q - 1))) =
      ENNReal.ofReal ((d + 1) ^ (-q)) := by
  have hi : IntegrableOn (fun r : ℝ => q * (r + 1) ^ (-q - 1)) (Ioi d) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith : -q - 1 < -1)
      (by linarith : -(1 : ℝ) < d)).const_mul q
  have hn : ∀ᵐ r : ℝ ∂volume.restrict (Ioi d), 0 ≤ q * (r + 1) ^ (-q - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : d < r := hr
    exact mul_nonneg hq.le (Real.rpow_nonneg (by linarith : 0 ≤ r + 1) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  have hder : ∀ r ∈ Ici d, HasDerivAt (fun t : ℝ => -(t + 1) ^ (-q))
      (q * (r + 1) ^ (-q - 1)) r := by
    intro r hr
    have hr' : d ≤ r := hr
    convert! (((hasDerivAt_id r).add_const 1).rpow_const
      (p := -q) (Or.inl (by linarith : r + 1 ≠ 0))).neg using 1 ;
      simp only [id_eq] ; ring
  have ht : Filter.Tendsto (fun t : ℝ => -(t + 1) ^ (-q)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using ((tendsto_rpow_neg_atTop hq).comp
      (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)).neg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi ht
  simpa only [zero_sub, neg_neg] using congrArg ENNReal.ofReal he
theorem integral_polynomial_kernel_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    {q : ℝ} (hq : 0 < q) (x : X) :
    (∫⁻ y, f y * ENNReal.ofReal ((dist y x + 1) ^ (-q)) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, ENNReal.ofReal ((dist y x + 1) ^ (-q)) ∂μ := by
  have hk : Measurable (fun r : ℝ => ENNReal.ofReal (q * (r + 1) ^ (-q - 1))) :=
    (measurable_const.mul ((measurable_id.add_const 1).pow_const _)).ennreal_ofReal
  have h := integral_radial_tail_le_maximal_mul_mass μ hf hk hball x
  simpa only [polynomial_radial_tail hq dist_nonneg] using h
theorem polynomial_radial_tail_scaled {q d a : ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (ha : 0 < a) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) =
      ENNReal.ofReal ((a * d + 1) ^ (-q)) := by
  have hder : ∀ r ∈ Ici d, HasDerivAt (fun t : ℝ => -(a * t + 1) ^ (-q))
      (a * q * (a * r + 1) ^ (-q - 1)) r := by
    intro r hr
    have hr' : d ≤ r := hr
    have hbase : a * r + 1 ≠ 0 := ne_of_gt (by nlinarith : 0 < a * r + 1)
    convert! (((hasDerivAt_id r).const_mul a |>.add_const 1).rpow_const
      (p := -q) (Or.inl hbase)).neg using 1 ; simp only [id_eq] ; ring
  have ht : Filter.Tendsto (fun t : ℝ => -(a * t + 1) ^ (-q)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using ((tendsto_rpow_neg_atTop hq).comp
      (Filter.tendsto_atTop_add_const_right _ 1 (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id))).neg
  have hn : ∀ r ∈ Ioi d, 0 ≤ a * q * (a * r + 1) ^ (-q - 1) := by
    intro r hr
    have hr' : d < r := hr
    exact mul_nonneg (mul_nonneg ha.le hq.le) (Real.rpow_nonneg (by nlinarith) _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hn ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hn r hr)]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi ht
  simpa only [zero_sub, neg_neg] using congrArg ENNReal.ofReal he
theorem integral_scaled_polynomial_kernel_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (x : X) :
    (∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ := by
  have hk : Measurable (fun r : ℝ => ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) :=
    (measurable_const.mul (((measurable_const.mul measurable_id).add_const 1).pow_const _)).ennreal_ofReal
  have h := integral_radial_tail_le_maximal_mul_mass μ hf hk hball x
  simpa only [polynomial_radial_tail_scaled hq dist_nonneg ha] using h
end OAI.Analysis.Fourier.Radial
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.EuclideanKernel ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
public noncomputable def polynomialKernelMass (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Space n, ENNReal.ofReal ((‖z‖ + 1) ^ (-q))
theorem polynomialKernelMass_lt_top {n : ℕ} {q : ℝ} (hq : (n : ℝ) < q) :
    polynomialKernelMass n q < ∞ := by
  have hi : Integrable (fun z : Space n => (‖z‖ + 1) ^ (-q)) := by
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin, add_comm] using
      (integrable_one_add_norm (E := Space n) (r := q) (by simpa [Space] using hq))
  have h := hi.hasFiniteIntegral
  change (∫⁻ z : Space n, ‖(‖z‖ + 1) ^ (-q)‖ₑ) < ∞ at h
  simpa only [polynomialKernelMass, Real.enorm_eq_ofReal
    (Real.rpow_nonneg (by positivity : 0 ≤ ‖(_ : Space n)‖ + 1) (-q))] using h
theorem polynomial_kernel_mass_scaling {n : ℕ} {a : ℝ} (ha : 0 < a)
    (q : ℝ) (x : Space n) :
    (∫⁻ y : Space n, ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) =
      ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q := by
  let F : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal ((‖z‖ + 1) ^ (-q))
  have hF : Measurable F :=
    ((continuous_norm.measurable.add_const 1).pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ z : Space n, ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)) := by
      simpa only [dist_eq_norm] using
        lintegral_sub_right_eq_self (μ := volume)
          (fun z : Space n => ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q))) x
    _ = ∫⁻ z : Space n, F (a • z) := by
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    _ = ∫⁻ z : Space n, F z ∂Measure.map (fun z : Space n => a • z) volume :=
      (lintegral_map hF (measurable_const_smul a)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure]
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos ha n)), smul_eq_mul]
      rfl
theorem normalized_polynomial_kernel_le_maximal {n : ℕ} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : Space n → ℝ≥0∞} (hf : Measurable f) (x : Space n) :
    (∫⁻ y, f y * (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) ≤
      polynomialKernelMass n q * ballMaximal volume f x := by
  have h := OAI.Analysis.Fourier.Radial.integral_scaled_polynomial_kernel_le_maximal volume hf
    (fun x r hr => euclidean_ball_finite_pos x hr) hq ha x
  rw [polynomial_kernel_mass_scaling ha q x] at h
  calc
    _ = ENNReal.ofReal (a ^ n) *
        ∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ac_rfl
    _ ≤ ENNReal.ofReal (a ^ n) *
        (ballMaximal volume f x * (ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q)) :=
      mul_le_mul_right h _
    _ = _ := by
      have h0 : ENNReal.ofReal (a ^ n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)
      rw [ENNReal.ofReal_inv_of_pos (pow_pos ha n)]
      calc
        _ = (ENNReal.ofReal (a ^ n) * (ENNReal.ofReal (a ^ n))⁻¹) *
            (polynomialKernelMass n q * ballMaximal volume f x) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
theorem enorm_kernel_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q)
    {K : Space n → H} {f : Space n → ℂ} (hf : Measurable f)
    (hK : ∀ z, ‖K z‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)))) (x : Space n) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal C * (polynomialKernelMass n q *
        ballMaximal volume (fun y => ‖f y‖ₑ) x) := by
  calc
    _ ≤ ∫⁻ y, ‖f y • K (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
      apply lintegral_congr
      intro y
      exact enorm_smul _ _
    _ ≤ ∫⁻ y, ENNReal.ofReal C * (‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) := by
      apply lintegral_mono
      intro y
      calc
        _ ≤ ‖f y‖ₑ * (ENNReal.ofReal C *
            (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖x - y‖ + 1) ^ (-q)))) :=
          mul_le_mul_right (hK (x - y)) _
        _ = _ := by rw [norm_sub_rev x y, ← dist_eq_norm]; ac_rfl
    _ = ENNReal.ofReal C * (∫⁻ y, ‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (normalized_polynomial_kernel_le_maximal ha hq hf.enorm x) _
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Cover ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public def IsLaminar {X : Type*} (s : Finset (Set X)) : Prop :=
  ∀ A ∈ s, ∀ B ∈ s, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
public noncomputable def maximalSets {X : Type*} (s : Finset (Set X)) : Finset (Set X) := by
  classical
  exact s.filter (fun A => Maximal (· ∈ s) A)
theorem mem_maximalSets {X : Type*} {s : Finset (Set X)} {A : Set X} :
    A ∈ maximalSets s ↔ Maximal (· ∈ s) A := by
  classical
  simp only [maximalSets, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
theorem maximalSets_subset {X : Type*} (s : Finset (Set X)) : maximalSets s ⊆ s := by
  intro A hA
  exact (mem_maximalSets.mp hA).1
theorem iUnion_maximalSets {X : Type*} (s : Finset (Set X)) :
    (⋃ A ∈ maximalSets s, A) = ⋃ A ∈ s, A := by
  apply Subset.antisymm
  · exact iUnion₂_mono' (fun A hA => ⟨A, maximalSets_subset s hA, Subset.rfl⟩)
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨A, hA, hxA⟩
    obtain ⟨B, hAB, hB⟩ := s.exists_le_maximal hA
    exact mem_iUnion₂.mpr ⟨B, mem_maximalSets.mpr hB, hAB hxA⟩
theorem maximalSets_pairwiseDisjoint {X : Type*} {s : Finset (Set X)}
    (hs : IsLaminar s) : (maximalSets s : Set (Set X)).PairwiseDisjoint id := by
  intro A hA B hB hne
  have hA' := mem_maximalSets.mp hA
  have hB' := mem_maximalSets.mp hB
  rcases hs A hA'.1 B hB'.1 with hAB | hBA | hd
  · exact (hne (Subset.antisymm hAB (hA'.2 hB'.1 hAB))).elim
  · exact (hne (Subset.antisymm (hB'.2 hA'.1 hBA) hBA)).elim
  · exact hd
theorem IsLaminar.mono {X : Type*} {s t : Finset (Set X)}
    (hs : IsLaminar s) (ht : t ⊆ s) : IsLaminar t :=
  fun A hA B hB => hs A (ht hA) B (ht hB)
theorem laminar_weak_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ A ∈ s, MeasurableSet A) (f : X → ℝ≥0∞) (t : ℝ≥0∞)
    (hhigh : ∀ A ∈ s, t * μ A ≤ ∫⁻ x in A, f x ∂μ) :
    t * μ (⋃ A ∈ s, A) ≤ ∫⁻ x in ⋃ A ∈ s, A, f x ∂μ := by
  let u := maximalSets s
  have hu : (u : Set (Set X)).PairwiseDisjoint id := maximalSets_pairwiseDisjoint hs
  have hum : ∀ A ∈ u, MeasurableSet A := fun A hA => hm A (maximalSets_subset s hA)
  rw [← iUnion_maximalSets s]
  change t * μ (⋃ A ∈ u, A) ≤ ∫⁻ x in ⋃ A ∈ u, A, f x ∂μ
  have hmeasure : μ (⋃ A ∈ u, A) = ∑ A ∈ u, μ A := by
    simpa only [id_eq] using measure_biUnion_finset (μ := μ) hu hum
  have hintegral : (∫⁻ x in ⋃ A ∈ u, A, f x ∂μ) = ∑ A ∈ u, ∫⁻ x in A, f x ∂μ := by
    simpa only [id_eq] using lintegral_biUnion_finset (μ := μ) hu hum f
  rw [hmeasure, hintegral, Finset.mul_sum]
  exact Finset.sum_le_sum (fun A hA => hhigh A (maximalSets_subset s hA))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Average ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
public noncomputable def positiveSetMean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ) / μ Q
public noncomputable def setOscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) : ℝ≥0∞ :=
  (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) / μ Q
public noncomputable def familySup {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ Q : s, Q.val.indicator (fun _ => a Q.val) x
theorem familySup_superlevel {X : Type*} (s : Finset (Set X))
    (a : Set X → ℝ≥0∞) (t : ℝ≥0∞) :
    {x | t < familySup s a x} = ⋃ Q ∈ s.filter (fun Q => t < a Q), Q := by
  classical
  ext x
  simp only [familySup, Set.mem_ofPred_eq, lt_iSup_iff, mem_iUnion, Finset.mem_filter]
  constructor
  · rintro ⟨Q, hQ⟩
    have hx : x ∈ Q.val := by
      by_contra h
      simp [Set.indicator_of_notMem h] at hQ
    exact ⟨Q.val, ⟨Q.property, by simpa [Set.indicator_of_mem hx] using hQ⟩, hx⟩
  · rintro ⟨Q, ⟨hQ, ht⟩, hx⟩
    exact ⟨⟨Q, hQ⟩, by simpa [Set.indicator_of_mem hx] using ht⟩
theorem measurable_familySup {X : Type*} [MeasurableSpace X]
    (s : Finset (Set X)) (hm : ∀ Q ∈ s, MeasurableSet Q)
    (a : Set X → ℝ≥0∞) : Measurable (familySup s a) := by
  classical
  exact Measurable.iSup fun Q : s => measurable_const.indicator (hm Q.val Q.property)
theorem le_familySup_of_mem {X : Type*} {s : Finset (Set X)} {a : Set X → ℝ≥0∞}
    {Q : Set X} (hQ : Q ∈ s) {x : X} (hx : x ∈ Q) : a Q ≤ familySup s a x := by
  classical
  exact (by simpa only [familySup, Set.indicator_of_mem hx] using
    (le_iSup (fun R : s => R.val.indicator (fun _ => a R.val) x) ⟨Q, hQ⟩))
theorem familySup_le_sum {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (x : X) : familySup s a x ≤ ∑ Q ∈ s, a Q := by
  classical
  apply iSup_le
  intro Q
  exact (Set.indicator_le_self Q.val (fun _ => a Q.val) x).trans
    (Finset.single_le_sum (fun R _ => bot_le) Q.property)
theorem familySup_mono {X : Type*} {s t : Finset (Set X)} (hst : s ⊆ t)
    (a : Set X → ℝ≥0∞) (x : X) : familySup s a x ≤ familySup t a x := by
  apply iSup_le
  intro Q
  exact le_iSup (fun R : t => R.val.indicator (fun _ => a R.val) x) ⟨Q.val, hst Q.property⟩
theorem familySup_ne_top {X : Type*} (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) (x : X) : familySup s a x ≠ ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  exact ne_top_of_le_ne_top hsum (familySup_le_sum s a x)
theorem familySup_power_integral_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset (Set X)) (a : Set X → ℝ≥0∞)
    (ha : ∀ Q ∈ s, a Q ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, familySup s a x ^ p ∂μ) < ∞ := by
  classical
  have hsum : (∑ Q ∈ s, a Q) ≠ ∞ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert Q s hQ ih =>
      rw [Finset.sum_insert hQ]
      exact ENNReal.add_ne_top.mpr ⟨ha Q (Finset.mem_insert_self Q s),
        ih (fun R hR => ha R (Finset.mem_insert_of_mem hR))⟩
  have hb : (∫⁻ x, familySup s a x ^ p ∂μ) ≤
      (∑ Q ∈ s, a Q) ^ p * μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (∑ Q ∈ s, a Q) ^ p ∂μ :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (familySup_le_sum s a x) hp)
      _ = _ := lintegral_const _
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp hsum)
    (measure_lt_top μ univ))
theorem positiveSetMean_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) : positiveSetMean μ f Q ≠ ∞ := by
  have hi := hf.hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x‖ₑ ∂μ) < ∞ at hi
  simp only [Real.enorm_eq_ofReal (hfn _)] at hi
  exact ENNReal.div_ne_top hi.ne hQ0
theorem setOscillation_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q ≠ ∞ := by
  have hc : IntegrableOn (fun _ : X => (positiveSetMean μ f Q).toReal) Q μ :=
    integrableOn_const (by simpa using hQtop)
  have hi := (hf.sub hc).hasFiniteIntegral
  change (∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ) < ∞ at hi
  exact ENNReal.div_ne_top hi.ne hQ0
theorem positiveSetMean_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    positiveSetMean μ f Q * μ Q = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ := by
  rw [positiveSetMean, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]
theorem setOscillation_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    setOscillation μ f Q * μ Q =
      ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ := by
  rw [setOscillation, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one]
theorem lintegral_le_oscillation_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (∫⁻ x in R, ENNReal.ofReal (f x) ∂μ) ≤
      (∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ) + c * μ R := by
  calc
    _ ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ + c ∂μ := by
      apply lintegral_mono
      intro x
      have h := enorm_add_le (f x - c.toReal) c.toReal
      simpa only [sub_add_cancel, Real.enorm_eq_ofReal (hfn x),
        Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc] using h
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]
theorem mean_gap_le_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (R : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hR0 : μ R ≠ 0) (hRtop : μ R ≠ ∞)
    {c t : ℝ≥0∞} (hc : c ≠ ∞) (hgap : c + t ≤ positiveSetMean μ f R) :
    t * μ R ≤ ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
  have h : c * μ R + t * μ R ≤
      c * μ R + ∫⁻ x in R, ‖f x - c.toReal‖ₑ ∂μ := by
    calc
      _ = (c + t) * μ R := (add_mul _ _ _).symm
      _ ≤ positiveSetMean μ f R * μ R := mul_le_mul_left hgap _
      _ = _ := positiveSetMean_mul_measure μ f R hR0 hRtop
      _ ≤ _ := by simpa only [add_comm] using lintegral_le_oscillation_add μ f R hfn hc
  exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top hc hRtop) h
theorem laminar_mean_gap_weak {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    {s : Finset (Set X)} (hs : IsLaminar s)
    (hm : ∀ R ∈ s, MeasurableSet R) (hR0 : ∀ R ∈ s, μ R ≠ 0)
    (hRtop : ∀ R ∈ s, μ R ≠ ∞) {Q : Set X} (hsub : ∀ R ∈ s, R ⊆ Q)
    {c t : ℝ≥0∞} (hc : c ≠ ∞)
    (hgap : ∀ R ∈ s, c + t ≤ positiveSetMean μ f R) :
    t * μ (⋃ R ∈ s, R) ≤ ∫⁻ x in Q, ‖f x - c.toReal‖ₑ ∂μ := by
  refine (laminar_weak_bound μ hs hm (fun x => ‖f x - c.toReal‖ₑ) t
    (fun R hR => mean_gap_le_oscillation μ f R hfn (hR0 R hR) (hRtop R hR) hc
      (hgap R hR))).trans ?_
  exact lintegral_mono_set (iUnion₂_subset hsub)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Boxes ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal
public noncomputable def dyadicBox {ι : Type*} (I : Box ι) : List (Set ι) → Box ι
  | [] => I
  | s :: l => dyadicBox (I.splitCenterBox s) l
theorem dyadicBox_le {ι : Type*} (I : Box ι) (l : List (Set ι)) : dyadicBox I l ≤ I := by
  induction l generalizing I with
  | nil => exact le_rfl
  | cons s l ih => exact (ih (I.splitCenterBox s)).trans (I.splitCenterBox_le s)
theorem dyadicBox_append {ι : Type*} (I : Box ι) (l m : List (Set ι)) :
    dyadicBox I (l ++ m) = dyadicBox (dyadicBox I l) m := by
  induction l generalizing I with
  | nil => rfl
  | cons s l ih => exact ih (I.splitCenterBox s)
theorem dyadicBox_laminar {ι : Type*} (I : Box ι) (l m : List (Set ι)) :
    (dyadicBox I l : Set (ι → ℝ)) ⊆ dyadicBox I m ∨
      (dyadicBox I m : Set (ι → ℝ)) ⊆ dyadicBox I l ∨
        Disjoint (dyadicBox I l : Set (ι → ℝ)) (dyadicBox I m) := by
  induction l generalizing I m with
  | nil => exact Or.inr (Or.inl (dyadicBox_le I m))
  | cons s l ih =>
    cases m with
    | nil => exact Or.inl (dyadicBox_le I (s :: l))
    | cons t m =>
      by_cases h : s = t
      · subst t
        exact ih (I.splitCenterBox s) m
      · exact Or.inr (Or.inr ((I.disjoint_splitCenterBox h).mono
          (dyadicBox_le (I.splitCenterBox s) l) (dyadicBox_le (I.splitCenterBox t) m)))
public noncomputable def dyadicFamily {ι : Type*} [Fintype ι] (I : Box ι) : ℕ → Finset (Set (ι → ℝ)) := by
  classical
  exact fun N => match N with
    | 0 => {(I : Set (ι → ℝ))}
    | N + 1 => insert (I : Set (ι → ℝ))
        (Finset.univ.biUnion fun s : Set ι => dyadicFamily (I.splitCenterBox s) N)
theorem exists_word_of_mem_dyadicFamily {ι : Type*} [Fintype ι]
    (I : Box ι) {N : ℕ} {A : Set (ι → ℝ)} (hA : A ∈ dyadicFamily I N) :
    ∃ l : List (Set ι), l.length ≤ N ∧ A = (dyadicBox I l : Set (ι → ℝ)) := by
  classical
  induction N generalizing I with
  | zero =>
    have h : A = (I : Set (ι → ℝ)) := by simpa [dyadicFamily] using hA
    exact ⟨[], by simp, h⟩
  | succ N ih =>
    simp only [dyadicFamily, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hA
    rcases hA with h | ⟨s, hs⟩
    · exact ⟨[], by simp, h⟩
    · obtain ⟨l, hl, rfl⟩ := ih (I.splitCenterBox s) hs
      exact ⟨s :: l, by simpa using Nat.succ_le_succ hl, rfl⟩
theorem dyadicBox_mem_dyadicFamily {ι : Type*} [Fintype ι]
    (I : Box ι) (l : List (Set ι)) {N : ℕ} (hl : l.length ≤ N) :
    (dyadicBox I l : Set (ι → ℝ)) ∈ dyadicFamily I N := by
  classical
  induction N generalizing I l with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [dyadicBox, dyadicFamily]
  | succ N ih =>
    cases l with
    | nil => simp [dyadicBox, dyadicFamily]
    | cons s l =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨s, Finset.mem_univ s, ih (I.splitCenterBox s) l (Nat.succ_le_succ_iff.mp hl)⟩
theorem dyadicFamily_laminar {ι : Type*} [Fintype ι] (I : Box ι) (N : ℕ) :
    IsLaminar (dyadicFamily I N) := by
  intro A hA B hB
  obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hA
  obtain ⟨m, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hB
  exact dyadicBox_laminar I l m
theorem dyadicFamily_mono {ι : Type*} [Fintype ι] (I : Box ι) : Monotone (dyadicFamily I) := by
  intro N M hNM Q hQ
  obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
  exact dyadicBox_mem_dyadicFamily I l (hl.trans hNM)
theorem dyadicFamily_measurable {ι : Type*} [Fintype ι] (I : Box ι) (N : ℕ)
    {A : Set (ι → ℝ)} (hA : A ∈ dyadicFamily I N) : MeasurableSet A := by
  obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hA
  exact (dyadicBox I l).measurableSet_coe
theorem volume_splitCenterBox {ι : Type*} [Fintype ι] (I : Box ι) (s : Set ι) :
    volume (I.splitCenterBox s : Set (ι → ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ * volume (I : Set (ι → ℝ)) := by
  simp only [Box.coe_eq_pi, Real.volume_pi_Ioc, Box.upper_sub_lower_splitCenterBox]
  simp_rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, ← inv_pow]
  simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  exact mul_comm _ _
theorem volume_box_ne_zero {ι : Type*} [Fintype ι] (I : Box ι) :
    volume (I : Set (ι → ℝ)) ≠ 0 := by
  rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (I.lower_lt_upper i))
theorem volume_parent_eq_mul_child {ι : Type*} [Fintype ι] (I : Box ι) (s : Set ι) :
    volume (I : Set (ι → ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
      volume (I.splitCenterBox s : Set (ι → ℝ)) := by
  rw [volume_splitCenterBox, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ (2 : ℝ) ^ Fintype.card ι), mul_inv_cancel₀ (by positivity :
    (2 : ℝ) ^ Fintype.card ι ≠ 0), ENNReal.ofReal_one, one_mul]
theorem splitCenterBox_ssubset {ι : Type*} [Nonempty ι] (I : Box ι) (s : Set ι) :
    (I.splitCenterBox s : Set (ι → ℝ)) ⊂ (I : Set (ι → ℝ)) := by
  classical
  have hs : s ≠ sᶜ := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    by_cases hi : i ∈ s
    · exact (h ▸ hi : i ∈ sᶜ) hi
    · exact hi (h.symm ▸ (hi : i ∈ sᶜ))
  refine ⟨I.splitCenterBox_le s, ?_⟩
  intro hback
  obtain ⟨x, hx⟩ := (I.splitCenterBox sᶜ).nonempty_coe
  exact Set.disjoint_left.mp (I.disjoint_splitCenterBox hs)
    (hback (I.splitCenterBox_le sᶜ hx)) hx
theorem dyadicFamily_parent {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (N : ℕ) {Q : Set (ι → ℝ)} (hQ : Q ∈ dyadicFamily I N)
    (hroot : Q ≠ (I : Set (ι → ℝ))) :
    ∃ P ∈ dyadicFamily I N, Q ⊂ P ∧
      volume P = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * volume Q := by
  obtain ⟨l, hl, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
  have hl0 : l ≠ [] := by
    intro h
    subst l
    exact hroot rfl
  have he : l = l.dropLast ++ [l.getLast hl0] := (List.dropLast_append_getLast hl0).symm
  have hb : dyadicBox I l = (dyadicBox I l.dropLast).splitCenterBox (l.getLast hl0) := by
    calc
      _ = dyadicBox I (l.dropLast ++ [l.getLast hl0]) := congrArg (dyadicBox I) he
      _ = _ := dyadicBox_append I l.dropLast [l.getLast hl0]
  refine ⟨(dyadicBox I l.dropLast : Set (ι → ℝ)),
    dyadicBox_mem_dyadicFamily I l.dropLast ?_, ?_, ?_⟩
  · simp only [List.length_dropLast]
    omega
  · rw [hb]
    exact splitCenterBox_ssubset (dyadicBox I l.dropLast) (l.getLast hl0)
  · rw [hb]
    exact volume_parent_eq_mul_child (dyadicBox I l.dropLast) (l.getLast hl0)
public def euclideanBox {n : ℕ} (I : Box (Fin n)) : Set (Space n) :=
  WithLp.ofLp ⁻¹' (I : Set (Fin n → ℝ))
theorem measurable_euclideanBox {n : ℕ} (I : Box (Fin n)) : MeasurableSet (euclideanBox I) :=
  I.measurableSet_coe.preimage (PiLp.volume_preserving_ofLp (Fin n)).measurable
theorem volume_euclideanBox {n : ℕ} (I : Box (Fin n)) :
    volume (euclideanBox I) = volume (I : Set (Fin n → ℝ)) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage I.measurableSet_coe.nullMeasurableSet
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Differentiation ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology
theorem dyadicBox_edge {ι : Type*} (I : Box ι) (l : List (Set ι)) (i : ι) :
    (dyadicBox I l).upper i - (dyadicBox I l).lower i =
      (I.upper i - I.lower i) * (1 / 2 : ℝ) ^ l.length := by
  induction l generalizing I with
  | nil => simp [dyadicBox]
  | cons s l ih =>
    change (dyadicBox (I.splitCenterBox s) l).upper i -
      (dyadicBox (I.splitCenterBox s) l).lower i = _
    rw [ih, I.upper_sub_lower_splitCenterBox]
    simp only [List.length_cons, pow_succ]
    ring
theorem exists_dyadic_word_containing {ι : Type*} (I : Box ι) {x : ι → ℝ}
    (hx : x ∈ I) (N : ℕ) :
    ∃ l : List (Set ι), l.length = N ∧ x ∈ dyadicBox I l := by
  induction N generalizing I with
  | zero => exact ⟨[], rfl, hx⟩
  | succ N ih =>
    obtain ⟨s, hs⟩ := I.exists_mem_splitCenterBox.mpr hx
    obtain ⟨l, hl, hx⟩ := ih (I.splitCenterBox s) hs
    exact ⟨s :: l, by simp [hl], hx⟩
theorem dist_le_dyadic_mesh {ι : Type*} [Fintype ι] (I : Box ι)
    (l : List (Set ι)) {x y : ι → ℝ} (hx : x ∈ dyadicBox I l) (hy : y ∈ dyadicBox I l) :
    dist x y ≤ dist I.upper I.lower * (1 / 2 : ℝ) ^ l.length := by
  apply (dist_pi_le_iff (mul_nonneg dist_nonneg (pow_nonneg (by norm_num) _))).mpr
  intro i
  have hxi := (dyadicBox I l).mem_def.mp hx i
  have hyi := (dyadicBox I l).mem_def.mp hy i
  have hcoord : dist (x i) (y i) ≤
      (dyadicBox I l).upper i - (dyadicBox I l).lower i := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hxi.1, hxi.2, hyi.1, hyi.2],
      by linarith [hxi.1, hxi.2, hyi.1, hyi.2]⟩
  have hwidth : I.upper i - I.lower i ≤ dist I.upper I.lower := by
    simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr (I.lower_lt_upper i))] using
      dist_le_pi_dist I.upper I.lower i
  exact hcoord.trans (by rw [dyadicBox_edge]; exact mul_le_mul_of_nonneg_right hwidth (by positivity))
theorem exists_dyadic_subbox_in_ball {ι : Type*} [Fintype ι] (I : Box ι)
    {x : ι → ℝ} (hx : x ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Q : Set (ι → ℝ)), Q ∈ dyadicFamily I N ∧ x ∈ Q ∧ Q ⊆ Metric.ball x ε := by
  have ht : Tendsto (fun N : ℕ => dist I.upper I.lower * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1))
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨l, hl, hxl⟩ := exists_dyadic_word_containing I hx N
  refine ⟨N, (dyadicBox I l : Set (ι → ℝ)), dyadicBox_mem_dyadicFamily I l hl.le, hxl, ?_⟩
  intro y hy
  exact (dist_le_dyadic_mesh I l hy hxl).trans_lt (by simpa [hl] using hN)
theorem le_positiveSetMean_of_pointwise {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hQm : MeasurableSet Q)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞)
    {c : ℝ} (hc : ∀ x ∈ Q, c ≤ f x) : ENNReal.ofReal c ≤ positiveSetMean μ f Q := by
  have hmul : ENNReal.ofReal c * μ Q ≤ positiveSetMean μ f Q * μ Q := by
    rw [positiveSetMean_mul_measure μ f Q hQ0 hQtop]
    calc
      _ = ∫⁻ _ in Q, ENNReal.ofReal c ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' hQm (fun x hx => ENNReal.ofReal_le_ofReal (hc x hx))
  calc
    _ = (ENNReal.ofReal c * μ Q) * (μ Q)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]
    _ ≤ (positiveSetMean μ f Q * μ Q) * (μ Q)⁻¹ := mul_le_mul_left hmul _
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]
theorem continuousAt_le_iSup_dyadic_means {ι : Type*} [Fintype ι]
    (I : Box ι) (μ : Measure (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    {x : ι → ℝ} (hx : x ∈ I) (hf : ContinuousAt f x) (hfx : 0 ≤ f x)
    (hQ0 : ∀ N Q, Q ∈ dyadicFamily I N → μ Q ≠ 0)
    (hQtop : ∀ N Q, Q ∈ dyadicFamily I N → μ Q ≠ ∞) :
    ENNReal.ofReal (f x) ≤ ⨆ N : ℕ, familySup (dyadicFamily I N) (positiveSetMean μ f) x := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  have hbfin : b ≠ ∞ := (hb.trans ENNReal.ofReal_lt_top).ne
  have hbf : b.toReal < f x := by
    simpa only [ENNReal.toReal_ofReal hfx] using
      (ENNReal.toReal_lt_toReal hbfin ENNReal.ofReal_ne_top).mpr hb
  have hnb : {y | b.toReal < f y} ∈ 𝓝 x := hf.preimage_mem_nhds (Ioi_mem_nhds hbf)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨N, Q, hQ, hxQ, hQball⟩ := exists_dyadic_subbox_in_ball I hx hε
  have hm := le_positiveSetMean_of_pointwise μ f Q (dyadicFamily_measurable I N hQ)
    (hQ0 N Q hQ) (hQtop N Q hQ) (fun y hy => (hball (hQball hy)).le)
  rw [ENNReal.ofReal_toReal hbfin] at hm
  exact hm.trans ((le_familySup_of_mem hQ hxQ).trans (le_iSup
    (fun N : ℕ => familySup (dyadicFamily I N) (positiveSetMean μ f) x) N))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.GoodLambda ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
theorem power_moment_le_of_superlevel_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v w : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x) (hwn : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞)
    (h : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} + c * μ {x | t < w x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ) +
        c * ∫⁻ x, ENNReal.ofReal (w x) ^ p ∂μ := by
  have hm (f : X → ℝ) : Measurable (fun t : ℝ => μ {x | t < f x} *
      ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
    have hmono : Antitone (fun t : ℝ => μ {x | t < f x}) :=
      fun _ _ hst => measure_mono (fun _ hx => lt_of_le_of_lt hst hx)
    exact (hmono.measurable.mul measurable_const).mul
      (measurable_id.ennreal_ofReal.pow_const _)
  rw [lintegral_power_layercake μ hu hun hp,
    lintegral_power_layercake μ hv hvn hp, lintegral_power_layercake μ hw hwn hp]
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < v x} * ENNReal.ofReal p *
        ENNReal.ofReal t ^ (p - 1)) + c *
        (μ {x | t < w x} * ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        _ ≤ (μ {x | t < v x} + c * μ {x | t < w x}) *
            ENNReal.ofReal p * ENNReal.ofReal t ^ (p - 1) := by
          gcongr
          exact h t ht
        _ = _ := by ring
    _ = _ := by rw [lintegral_add_left (hm v), lintegral_const_mul c (hm w)]
theorem ennreal_absorb {U V : ℝ≥0∞} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hU : U < ∞)
    (h : U ≤ V + ENNReal.ofReal θ * U) :
    U ≤ ENNReal.ofReal (1 / (1 - θ)) * V := by
  have hs : 0 < 1 - θ := sub_pos.mpr hθ1
  have hc : 0 < (1 : ℝ) / (1 - θ) := div_pos zero_lt_one hs
  by_cases hV : V = ∞
  · rw [hV, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  have hmul : ENNReal.ofReal θ * U ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne
  have hr := (ENNReal.toReal_le_toReal hU.ne (ENNReal.add_ne_top.mpr ⟨hV, hmul⟩)).mpr h
  rw [ENNReal.toReal_add hV hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ] at hr
  apply (ENNReal.toReal_le_toReal hU.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  calc
    U.toReal ≤ V.toReal / (1 - θ) := (le_div_iff₀ hs).mpr (by nlinarith)
    _ = (1 / (1 - θ)) * V.toReal := by ring
theorem power_moment_le_of_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x)
    {p a η : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hsmall : η * a ^ p < 1)
    (hfin : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) < ∞)
    (hgood : ∀ t > 0, μ {x | t < u x} ≤ μ {x | t < v x} +
      ENNReal.ofReal η * μ {x | t < a * u x}) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - η * a ^ p)) *
        ∫⁻ x, ENNReal.ofReal (v x) ^ p ∂μ := by
  have hscale : (∫⁻ x, ENNReal.ofReal (a * u x) ^ p ∂μ) =
      ENNReal.ofReal (a ^ p) * ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ := by
    simp_rw [ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg ha hp.le]
    exact lintegral_const_mul _ (hu.ennreal_ofReal.pow_const p)
  have h := power_moment_le_of_superlevel_add μ hu hv (hu.const_mul a)
    hun hvn (fun x => mul_nonneg ha (hun x)) hp (ENNReal.ofReal η) hgood
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hη] at h
  exact ennreal_absorb (mul_nonneg hη (Real.rpow_nonneg ha _)) hsmall hfin h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.GoodLambda ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
theorem stoppingMean_le_of_parent {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (s : Finset (Set X)) (root : Set X)
    (hQ0 : ∀ Q ∈ s, μ Q ≠ 0) (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    {D t : ℝ≥0∞} (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q)
    {Q : Set X} (hQ : Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q))) :
    positiveSetMean μ f Q ≤ D * t := by
  classical
  have hmax := mem_maximalSets.mp hQ
  obtain ⟨hQs, hQhigh⟩ := Finset.mem_filter.mp hmax.1
  have hQroot : Q ≠ root := by
    intro he
    subst Q
    exact (not_lt_of_ge hroot) hQhigh
  obtain ⟨P, hPs, hQP, hvol⟩ := hparent Q hQs hQroot
  have hPmean : positiveSetMean μ f P ≤ t := by
    by_contra! hP
    have hPQ := hmax.2 (Finset.mem_filter.mpr ⟨hPs, hP⟩) hQP.1
    exact hQP.2 hPQ
  have hbound : positiveSetMean μ f Q * μ Q ≤ (D * t) * μ Q := by
    calc
      _ = ∫⁻ x in Q, ENNReal.ofReal (f x) ∂μ :=
        positiveSetMean_mul_measure μ f Q (hQ0 Q hQs) (hQtop Q hQs)
      _ ≤ ∫⁻ x in P, ENNReal.ofReal (f x) ∂μ := lintegral_mono_set hQP.1
      _ = positiveSetMean μ f P * μ P :=
        (positiveSetMean_mul_measure μ f P (hQ0 P hPs) (hQtop P hPs)).symm
      _ ≤ t * (D * μ Q) := mul_le_mul hPmean hvol bot_le bot_le
      _ = _ := by ac_rfl
  calc
    _ = (positiveSetMean μ f Q * μ Q) * (μ Q)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]
    _ ≤ ((D * t) * μ Q) * (μ Q)⁻¹ := mul_le_mul_left hbound _
    _ = D * t := by rw [mul_assoc, ENNReal.mul_inv_cancel (hQ0 Q hQs) (hQtop Q hQs), mul_one]
theorem finite_family_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    {t β γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞) (htβ : t ≤ β)
    (hstop : ∀ Q ∈ maximalSets (s.filter (fun Q => t < positiveSetMean μ f Q)),
      positiveSetMean μ f Q + t ≤ β) :
    μ {x | β < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  classical
  let low := s.filter (fun Q => t < positiveSetMean μ f Q)
  let stop := maximalSets low
  let E := {x | β < familySup s (positiveSetMean μ f) x ∧
    familySup s (setOscillation μ f) x ≤ γ * t}
  have hlow : low ⊆ s := Finset.filter_subset _ _
  have hstopS : stop ⊆ s := (maximalSets_subset low).trans hlow
  have hcover : E ⊆ ⋃ Q ∈ stop, E ∩ Q := by
    intro x hx
    have hxlow : x ∈ {x | t < familySup s (positiveSetMean μ f) x} :=
      htβ.trans_lt hx.1
    rw [familySup_superlevel, ← iUnion_maximalSets] at hxlow
    rcases mem_iUnion₂.mp hxlow with ⟨Q, hQ, hxQ⟩
    exact mem_iUnion₂.mpr ⟨Q, hQ, hx, hxQ⟩
  have hlocal (Q : Set X) (hQ : Q ∈ stop) : μ (E ∩ Q) ≤ γ * μ Q := by
    by_cases hE : (E ∩ Q).Nonempty
    · obtain ⟨z, hzE, hzQ⟩ := hE
      let r := s.filter (fun R => R ⊆ Q ∧ β < positiveSetMean μ f R)
      have hrs : r ⊆ s := Finset.filter_subset _ _
      have hQr : E ∩ Q ⊆ ⋃ R ∈ r, R := by
        intro x hx
        have hxhigh : x ∈ {x | β < familySup s (positiveSetMean μ f) x} := hx.1.1
        rw [familySup_superlevel] at hxhigh
        rcases mem_iUnion₂.mp hxhigh with ⟨R, hR, hxR⟩
        obtain ⟨hRs, hRhigh⟩ := Finset.mem_filter.mp hR
        have hRlow : R ∈ low := Finset.mem_filter.mpr ⟨hRs, htβ.trans_lt hRhigh⟩
        have hRQ : R ⊆ Q := by
          rcases hs R hRs Q (hstopS hQ) with h | h | h
          · exact h
          · exact (mem_maximalSets.mp hQ).2 hRlow h
          · exact (Set.disjoint_left.mp h hxR hx.2).elim
        exact mem_iUnion₂.mpr ⟨R, Finset.mem_filter.mpr ⟨hRs, hRQ, hRhigh⟩, hxR⟩
      have hweak : t * μ (⋃ R ∈ r, R) ≤
          ∫⁻ x in Q, ‖f x - (positiveSetMean μ f Q).toReal‖ₑ ∂μ :=
        laminar_mean_gap_weak μ f hfn (hs.mono hrs)
          (fun R hR => hm R (hrs hR)) (fun R hR => hQ0 R (hrs hR))
          (fun R hR => hQtop R (hrs hR))
          (fun R hR => (Finset.mem_filter.mp hR).2.1) (hmean Q (hstopS hQ))
          (fun R hR => (hstop Q hQ).trans (Finset.mem_filter.mp hR).2.2.le)
      have hsharp : setOscillation μ f Q ≤ γ * t :=
        (le_familySup_of_mem (hstopS hQ) hzQ).trans hzE.2
      have hbound : t * μ (E ∩ Q) ≤ t * (γ * μ Q) := by
        calc
          _ ≤ t * μ (⋃ R ∈ r, R) := mul_le_mul_right (measure_mono hQr) _
          _ ≤ _ := hweak
          _ = setOscillation μ f Q * μ Q :=
            (setOscillation_mul_measure μ f Q (hQ0 Q (hstopS hQ)) (hQtop Q (hstopS hQ))).symm
          _ ≤ (γ * t) * μ Q := mul_le_mul_left hsharp _
          _ = _ := by ac_rfl
      calc
        μ (E ∩ Q) = t⁻¹ * (t * μ (E ∩ Q)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
        _ ≤ t⁻¹ * (t * (γ * μ Q)) := mul_le_mul_right hbound _
        _ = γ * μ Q := by rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
    · simp [Set.not_nonempty_iff_eq_empty.mp hE]
  have hdisj := maximalSets_pairwiseDisjoint (hs.mono hlow)
  have hmeas (Q : Set X) (hQ : Q ∈ stop) := hm Q (hstopS hQ)
  have hsum : (∑ Q ∈ stop, μ Q) = μ (⋃ Q ∈ stop, Q) := by
    simpa only [id_eq] using (measure_biUnion_finset (μ := μ) hdisj hmeas).symm
  change μ E ≤ _
  calc
    μ E ≤ μ (⋃ Q ∈ stop, E ∩ Q) := measure_mono hcover
    _ ≤ ∑ Q ∈ stop, μ (E ∩ Q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ Q ∈ stop, γ * μ Q := Finset.sum_le_sum hlocal
    _ = γ * μ (⋃ Q ∈ stop, Q) := by rw [← Finset.mul_sum, hsum]
    _ = _ := by rw [iUnion_maximalSets, ← familySup_superlevel]
theorem finite_dyadic_good_lambda {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
      familySup s (setOscillation μ f) x ≤ γ * t} ≤
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  apply finite_family_good_lambda μ f hfn s hs hm hQ0 hQtop hmean ht0 httop
  · exact (zero_add t).symm.trans_le (add_le_add bot_le le_rfl)
  · intro Q hQ
    exact add_le_add (stoppingMean_le_of_parent μ f s root hQ0 hQtop hroot hparent hQ) le_rfl
theorem finite_dyadic_distribution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hQtop : ∀ Q ∈ s, μ Q ≠ ∞)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (root : Set X) {D t γ : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ∞)
    (hroot : positiveSetMean μ f root ≤ t)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ D * μ Q) :
    μ {x | D * t + t < familySup s (positiveSetMean μ f) x} ≤
      μ {x | γ * t < familySup s (setOscillation μ f) x} +
        γ * μ {x | t < familySup s (positiveSetMean μ f) x} := by
  have hsub : {x | D * t + t < familySup s (positiveSetMean μ f) x} ⊆
      {x | γ * t < familySup s (setOscillation μ f) x} ∪
        {x | D * t + t < familySup s (positiveSetMean μ f) x ∧
          familySup s (setOscillation μ f) x ≤ γ * t} := by
    intro x hx
    by_cases hh : γ * t < familySup s (setOscillation μ f) x
    · exact Or.inl hh
    · exact Or.inr ⟨hx, le_of_not_gt hh⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add le_rfl (finite_dyadic_good_lambda μ f hfn s hs hm hQ0 hQtop hmean
    root ht0 httop hroot hparent)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Sharp ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal
private theorem ofReal_lt_finite_iff {r : ℝ} (hr : 0 ≤ r) {a : ℝ≥0∞} (ha : a ≠ ∞) :
    ENNReal.ofReal r < a ↔ r < a.toReal := by
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha, ENNReal.toReal_ofReal hr]
theorem finite_dyadic_sharp_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (s : Finset (Set X)) (hs : IsLaminar s)
    (hm : ∀ Q ∈ s, MeasurableSet Q) (hQ0 : ∀ Q ∈ s, μ Q ≠ 0)
    (hmean : ∀ Q ∈ s, positiveSetMean μ f Q ≠ ∞)
    (hosc : ∀ Q ∈ s, setOscillation μ f Q ≠ ∞)
    (root : Set X) (hrootfin : positiveSetMean μ f root ≠ ∞)
    {D p γ : ℝ} (hD : 0 ≤ D) (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * (D + 1) ^ p < 1)
    (hparent : ∀ Q ∈ s, Q ≠ root → ∃ P ∈ s, Q ⊂ P ∧ μ P ≤ ENNReal.ofReal D * μ Q) :
    (∫⁻ x, familySup s (positiveSetMean μ f) x ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * (D + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          ((D + 1) * ((familySup s (setOscillation μ f) x).toReal / γ))
          ((D + 1) * (positiveSetMean μ f root).toReal)) ^ p ∂μ := by
  let A := D + 1
  have hA : 0 < A := by dsimp [A]; linarith
  let M := familySup s (positiveSetMean μ f)
  let S := familySup s (setOscillation μ f)
  let u : X → ℝ := fun x => (M x).toReal
  let v : X → ℝ := fun x => max (A * ((S x).toReal / γ))
    (A * (positiveSetMean μ f root).toReal)
  have hMfin : ∀ x, M x ≠ ∞ := familySup_ne_top s _ hmean
  have hSfin : ∀ x, S x ≠ ∞ := familySup_ne_top s _ hosc
  have hu : Measurable u := (measurable_familySup s hm _).ennreal_toReal
  have hv : Measurable v :=
    (measurable_const.mul ((measurable_familySup s hm _).ennreal_toReal.div_const γ)).max
      measurable_const
  have hun : ∀ x, 0 ≤ u x := fun _ => ENNReal.toReal_nonneg
  have hvn : ∀ x, 0 ≤ v x := fun x => (mul_nonneg hA.le
    (div_nonneg ENNReal.toReal_nonneg hγ.le)).trans (le_max_left _ _)
  have hgood (t : ℝ) (ht : 0 < t) : μ {x | t < u x} ≤
      μ {x | t < v x} + ENNReal.ofReal γ * μ {x | t < A * u x} := by
    let r := t / A
    have hr : 0 < r := div_pos ht hA
    have htr : A * r = t := mul_div_cancel₀ t hA.ne'
    by_cases hroot : positiveSetMean μ f root ≤ ENNReal.ofReal r
    · have hd := finite_dyadic_distribution μ f hfn s hs hm hQ0
        (fun Q _ => measure_ne_top μ Q) hmean root
        (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hroot hparent
        (γ := ENNReal.ofReal γ)
      have hβ : ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r =
          ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_add (mul_nonneg hD hr.le) hr.le]
        congr 1
        dsimp [A] at htr
        nlinarith
      have hhigh : {x | ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r < M x} =
          {x | t < u x} := by
        ext x
        rw [hβ]
        exact ofReal_lt_finite_iff ht.le (hMfin x)
      have hlow : {x | ENNReal.ofReal r < M x} = {x | t < A * u x} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ofReal_lt_finite_iff hr.le (hMfin x)]
        change r < u x ↔ t < A * u x
        rw [← htr, mul_lt_mul_iff_right₀ hA]
      have hsharp : {x | ENNReal.ofReal γ * ENNReal.ofReal r < S x} ⊆
          {x | t < v x} := by
        intro x hx
        rw [← ENNReal.ofReal_mul hγ.le] at hx
        have hx' := (ofReal_lt_finite_iff (mul_nonneg hγ.le hr.le) (hSfin x)).mp hx
        have hdiv : r < (S x).toReal / γ := (lt_div_iff₀ hγ).mpr (by simpa [mul_comm] using hx')
        have hh : t < A * ((S x).toReal / γ) := by
          rw [← htr]
          exact mul_lt_mul_of_pos_left hdiv hA
        exact hh.trans_le (le_max_left _ _)
      change μ {x | ENNReal.ofReal D * ENNReal.ofReal r + ENNReal.ofReal r < M x} ≤
        μ {x | ENNReal.ofReal γ * ENNReal.ofReal r < S x} +
          ENNReal.ofReal γ * μ {x | ENNReal.ofReal r < M x} at hd
      rw [hhigh, hlow] at hd
      exact hd.trans (add_le_add (measure_mono hsharp) le_rfl)
    · have hh : r < (positiveSetMean μ f root).toReal :=
        (ofReal_lt_finite_iff hr.le hrootfin).mp (lt_of_not_ge hroot)
      have htroot : t < A * (positiveSetMean μ f root).toReal := by
        rw [← htr]
        exact mul_lt_mul_of_pos_left hh hA
      have hsub : {x | t < u x} ⊆ {x | t < v x} :=
        fun _ _ => htroot.trans_le (le_max_right _ _)
      exact (measure_mono hsub).trans (le_add_of_nonneg_right bot_le)
  have hfin : (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) < ∞ := by
    simp_rw [show ∀ x, ENNReal.ofReal (u x) = M x from fun x => ENNReal.ofReal_toReal (hMfin x)]
    exact familySup_power_integral_lt_top μ s _ hmean hp.le
  have h := power_moment_le_of_good_lambda μ hu hv hun hvn hp hA.le hγ.le hsmall hfin hgood
  simpa only [show ∀ x, ENNReal.ofReal (u x) = M x from fun x => ENNReal.ofReal_toReal (hMfin x)] using h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Local ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal
theorem dyadic_box_sharp_moment {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (N : ℕ) (f : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (I : Set (ι → ℝ)))
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1) :
    let μ := volume.restrict (I : Set (ι → ℝ))
    let s := dyadicFamily I N
    (∫⁻ x, familySup s (positiveSetMean μ f) x ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          (((2 : ℝ) ^ Fintype.card ι + 1) * ((familySup s (setOscillation μ f) x).toReal / γ))
          (((2 : ℝ) ^ Fintype.card ι + 1) * (positiveSetMean μ f I).toReal)) ^ p ∂μ := by
  let μ := volume.restrict (I : Set (ι → ℝ))
  let s := dyadicFamily I N
  have : IsFiniteMeasure μ := ⟨by
    change volume.restrict (I : Set (ι → ℝ)) univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact I.measure_coe_lt_top volume⟩
  have hmeas (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : MeasurableSet Q :=
    dyadicFamily_measurable I N hQ
  have hμQ (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : μ Q = volume Q := by
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    change volume.restrict (I : Set (ι → ℝ)) (dyadicBox I l : Set (ι → ℝ)) = _
    rw [Measure.restrict_apply (dyadicBox I l).measurableSet_coe]
    exact congrArg volume (inter_eq_left.mpr (dyadicBox_le I l))
  have hQ0 (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : μ Q ≠ 0 := by
    rw [hμQ Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact volume_box_ne_zero _
  have hfi : Integrable f μ := hf
  have hmean (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : positiveSetMean μ f Q ≠ ∞ :=
    positiveSetMean_ne_top μ f Q hfn hfi.integrableOn (hQ0 Q hQ)
  have hosc (Q : Set (ι → ℝ)) (hQ : Q ∈ s) : setOscillation μ f Q ≠ ∞ :=
    setOscillation_ne_top μ f Q hfi.integrableOn (hQ0 Q hQ) (measure_ne_top μ Q)
  have hI : (I : Set (ι → ℝ)) ∈ s := dyadicBox_mem_dyadicFamily I [] (by simp)
  apply finite_dyadic_sharp_moment μ f hfn s (dyadicFamily_laminar I N) hmeas hQ0
    hmean hosc (I : Set (ι → ℝ)) (hmean _ hI) (by positivity) hp hγ hsmall
  intro Q hQ hroot
  obtain ⟨P, hP, hQP, hvol⟩ := dyadicFamily_parent I N hQ hroot
  refine ⟨P, hP, hQP, ?_⟩
  rw [hμQ P hP, hμQ Q hQ]
  exact hvol.le
theorem local_oscillation_moment_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Box ι) (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : IntegrableOn f (I : Set (ι → ℝ)))
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ N Q, Q ∈ dyadicFamily I N → ∀ x ∈ Q,
      setOscillation (volume.restrict (I : Set (ι → ℝ))) f Q ≤ ENNReal.ofReal (G x)) :
    let μ := volume.restrict (I : Set (ι → ℝ))
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        ∫⁻ x, ENNReal.ofReal (max
          (((2 : ℝ) ^ Fintype.card ι + 1) * (G x / γ))
          (((2 : ℝ) ^ Fintype.card ι + 1) * (positiveSetMean μ f I).toReal)) ^ p ∂μ := by
  let μ := volume.restrict (I : Set (ι → ℝ))
  let A : ℝ := (2 : ℝ) ^ Fintype.card ι + 1
  let C := ENNReal.ofReal (1 / (1 - γ * A ^ p))
  let M : ℕ → (ι → ℝ) → ℝ≥0∞ := fun N => familySup (dyadicFamily I N) (positiveSetMean μ f)
  let V : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal
    (max (A * (G x / γ)) (A * (positiveSetMean μ f I).toReal)) ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hμQ (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q = volume Q := by
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    change volume.restrict (I : Set (ι → ℝ)) (dyadicBox I l : Set (ι → ℝ)) = _
    rw [Measure.restrict_apply (dyadicBox I l).measurableSet_coe]
    exact congrArg volume (inter_eq_left.mpr (dyadicBox_le I l))
  have hQ0 (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q ≠ 0 := by
    rw [hμQ N Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact volume_box_ne_zero _
  have hQtop (N : ℕ) (Q : Set (ι → ℝ)) (hQ : Q ∈ dyadicFamily I N) : μ Q ≠ ∞ := by
    rw [hμQ N Q hQ]
    obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
    exact (dyadicBox I l).measure_coe_lt_top volume |>.ne
  have hN (N : ℕ) : (∫⁻ x, M N x ^ p ∂μ) ≤ C * ∫⁻ x, V x ∂μ := by
    have h := dyadic_box_sharp_moment I N f hfn hf hp hγ hsmall
    refine h.trans (mul_le_mul_right (lintegral_mono (fun x => ?_)) C)
    have hS : familySup (dyadicFamily I N) (setOscillation μ f) x ≤ ENNReal.ofReal (G x) := by
      apply iSup_le
      intro Q
      by_cases hx : x ∈ Q.val
      · simpa only [Set.indicator_of_mem hx] using hosc N Q.val Q.property x hx
      · simp only [Set.indicator_of_notMem hx]
        exact bot_le
    have hSr : (familySup (dyadicFamily I N) (setOscillation μ f) x).toReal ≤ G x := by
      simpa only [ENNReal.toReal_ofReal (hGn x)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    apply ENNReal.rpow_le_rpow _ hp.le
    apply ENNReal.ofReal_le_ofReal
    exact max_le_max (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSr hγ.le) hA) le_rfl
  have hmeas (N : ℕ) : Measurable (M N) :=
    measurable_familySup _ (fun Q hQ => dyadicFamily_measurable I N hQ) _
  have hmono : Monotone M := fun N K hNK x =>
    familySup_mono (dyadicFamily_mono I hNK) _ x
  change (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ≤ C * ∫⁻ x, V x ∂μ
  calc
    _ ≤ ∫⁻ x, (⨆ N, M N x) ^ p ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem I.measurableSet_coe] with x hx
      exact ENNReal.rpow_le_rpow
        (continuousAt_le_iSup_dyadic_means I μ f hx hfc.continuousAt (hfn x) hQ0 hQtop) hp.le
    _ = ∫⁻ x, ⨆ N, M N x ^ p ∂μ := by
      apply lintegral_congr
      intro x
      exact (ENNReal.orderIsoRpow p hp).map_iSup (fun N => M N x)
    _ = ⨆ N, ∫⁻ x, M N x ^ p ∂μ :=
      lintegral_iSup (fun N => (hmeas N).pow_const p)
        (fun N K hNK x => ENNReal.rpow_le_rpow (hmono hNK x) hp.le)
    _ ≤ _ := iSup_le hN
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Dyadic.Root ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal
theorem positiveSetMean_restrict_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {Q I : Set X} (hQ : MeasurableSet Q) (hQI : Q ⊆ I) :
    positiveSetMean (μ.restrict I) f Q = positiveSetMean μ f Q := by
  simp only [positiveSetMean, Measure.restrict_restrict_of_subset hQI,
    Measure.restrict_apply hQ, inter_eq_left.mpr hQI]
theorem setOscillation_restrict_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {Q I : Set X} (hQ : MeasurableSet Q) (hQI : Q ⊆ I) :
    setOscillation (μ.restrict I) f Q = setOscillation μ f Q := by
  simp only [setOscillation, positiveSetMean_restrict_of_subset μ f hQ hQI,
    Measure.restrict_restrict_of_subset hQI, Measure.restrict_apply hQ,
    inter_eq_left.mpr hQI]
theorem positiveSetMean_root_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) {p : ℝ} (hp : 0 ≤ p) :
    positiveSetMean μ f Q ^ p * μ Q ≤
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ p * μ Q ^ (1 - p) := by
  calc
    _ ≤ ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) / μ Q) ^ p * μ Q := by
      apply mul_le_mul_left
      apply ENNReal.rpow_le_rpow _ hp
      exact ENNReal.div_le_div_right (setLIntegral_le_lintegral Q _) (μ Q)
    _ = _ := by
      rw [ENNReal.div_rpow_of_nonneg _ _ hp, ENNReal.rpow_sub _ _ hQ0 hQtop,
        ENNReal.rpow_one]
      simp only [div_eq_mul_inv]
      ac_rfl
theorem lintegral_max_scaled {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : X → ℝ) (_ : ∀ x, 0 ≤ G x)
    {A b γ p : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ b) (hγ : 0 < γ) (hp : 0 ≤ p) :
    (∫⁻ x, ENNReal.ofReal (max (A * (G x / γ)) (A * b)) ^ p ∂μ) ≤
      ENNReal.ofReal (A / γ) ^ p * (∫⁻ x, ENNReal.ofReal (G x) ^ p ∂μ) +
        (ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p) * μ univ := by
  have hc (x : X) : ENNReal.ofReal (A * (G x / γ)) ^ p =
      ENNReal.ofReal (A / γ) ^ p * ENNReal.ofReal (G x) ^ p := by
    rw [show A * (G x / γ) = (A / γ) * G x by ring,
      ENNReal.ofReal_mul (div_nonneg hA hγ.le), ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hb' : ENNReal.ofReal (A * b) ^ p =
      ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p := by
    rw [ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hp]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal (A / γ) ^ p * ENNReal.ofReal (G x) ^ p) +
        (ENNReal.ofReal A ^ p * ENNReal.ofReal b ^ p) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rcases le_total (A * (G x / γ)) (A * b) with h | h
      · rw [max_eq_right h, hb']
        exact le_add_of_nonneg_left bot_le
      · rw [max_eq_left h, hc]
        exact le_add_of_nonneg_right bot_le
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top),
        lintegral_const]
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ExpandingCubes ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology
public def IsCubeBox {ι : Type*} (I : Box ι) : Prop :=
  ∀ i j, I.upper i - I.lower i = I.upper j - I.lower j
theorem IsCubeBox.dyadicBox {ι : Type*} {I : Box ι} (hI : IsCubeBox I)
    (l : List (Set ι)) : IsCubeBox (dyadicBox I l) := by
  intro i j
  rw [dyadicBox_edge, dyadicBox_edge, hI i j]
public def expandingCube (ι : Type*) (N : ℕ) : Box ι where
  lower := fun _ => -((N : ℝ) + 1)
  upper := fun _ => (N : ℝ) + 1
  lower_lt_upper := fun _ => by linarith [Nat.cast_nonneg (α := ℝ) N]
theorem expandingCube_isCube (ι : Type*) (N : ℕ) : IsCubeBox (expandingCube ι N) :=
  fun _ _ => rfl
theorem expandingCube_mono (ι : Type*) : Monotone (fun N => (expandingCube ι N : Set (ι → ℝ))) := by
  intro N M hNM x hx i
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hi := hx i
  change -((N : ℝ) + 1) < x i ∧ x i ≤ (N : ℝ) + 1 at hi
  change -((M : ℝ) + 1) < x i ∧ x i ≤ (M : ℝ) + 1
  constructor <;> linarith [hi.1, hi.2]
theorem iUnion_expandingCube (ι : Type*) [Fintype ι] :
    (⋃ N, (expandingCube ι N : Set (ι → ℝ))) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  apply mem_iUnion.mpr
  refine ⟨N, ?_⟩
  intro i
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  change -((N : ℝ) + 1) < x i ∧ x i ≤ (N : ℝ) + 1
  constructor <;> linarith [neg_abs_le (x i), le_abs_self (x i)]
theorem volume_univ_pi_real (ι : Type*) [Fintype ι] [Nonempty ι] :
    volume (univ : Set (ι → ℝ)) = ∞ := by
  simp [volume_pi]
theorem tendsto_volume_expandingCube (ι : Type*) [Fintype ι] [Nonempty ι] :
    Tendsto (fun N => volume (expandingCube ι N : Set (ι → ℝ))) atTop (𝓝 ∞) := by
  simpa only [Function.comp_def, iUnion_expandingCube, volume_univ_pi_real] using
    (tendsto_measure_iUnion_atTop (μ := volume) (expandingCube_mono ι))
theorem tendsto_volume_expandingCube_rpow (ι : Type*) [Fintype ι] [Nonempty ι]
    {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N => volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)) atTop (𝓝 0) := by
  simpa only [ENNReal.top_rpow_of_neg (sub_neg.mpr hp)] using
    (tendsto_volume_expandingCube ι).ennrpow_const (1 - p)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.GlobalSharp ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology
theorem global_oscillation_moment_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ Q : Box ι, IsCubeBox Q → ∀ x ∈ Q,
      setOscillation volume f Q ≤ ENNReal.ofReal (G x)) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p) ≤
      ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p)) *
        (ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι + 1) / γ) ^ p *
          ∫⁻ x, ENNReal.ofReal (G x) ^ p) := by
  let A : ℝ := (2 : ℝ) ^ Fintype.card ι + 1
  let C : ℝ≥0∞ := ENNReal.ofReal (1 / (1 - γ * A ^ p))
  let B : ℝ≥0∞ := ENNReal.ofReal (A / γ) ^ p
  let F : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f x)
  let V : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (G x) ^ p
  let E : ℝ≥0∞ := ENNReal.ofReal A ^ p * F ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : F ≠ ∞ := by
    have hi := hf.hasFiniteIntegral
    change (∫⁻ x, ‖f x‖ₑ) < ∞ at hi
    simpa only [Real.enorm_eq_ofReal (hfn _)] using hi.ne
  have hE : E ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hF)
  have hlocal (I : Box ι) (hI : IsCubeBox I) :
      (∫⁻ x in (I : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p) ≤
        C * (B * V + E * volume (I : Set (ι → ℝ)) ^ (1 - p)) := by
    let μ := volume.restrict (I : Set (ι → ℝ))
    have hoscl : ∀ N Q, Q ∈ dyadicFamily I N → ∀ x ∈ Q,
        setOscillation μ f Q ≤ ENNReal.ofReal (G x) := by
      intro N Q hQ x hx
      obtain ⟨l, -, rfl⟩ := exists_word_of_mem_dyadicFamily I hQ
      exact (setOscillation_restrict_of_subset volume f (dyadicBox I l).measurableSet_coe
        (dyadicBox_le I l)).trans_le (hosc (dyadicBox I l) (hI.dyadicBox l) x hx)
    have hi := local_oscillation_moment_bound I f G hfn hGn hfc hf.integrableOn
      hp0 hγ hsmall hoscl
    have hsplit := lintegral_max_scaled μ G hGn hA
      (ENNReal.toReal_nonneg : 0 ≤ (positiveSetMean μ f I).toReal) hγ hp0.le
    have hmean : positiveSetMean volume f I ≠ ∞ :=
      positiveSetMean_ne_top volume f I hfn hf.integrableOn (volume_box_ne_zero I)
    have hr : positiveSetMean μ f I = positiveSetMean volume f I :=
      positiveSetMean_restrict_of_subset volume f I.measurableSet_coe le_rfl
    have hμ : μ univ = volume (I : Set (ι → ℝ)) := by simp [μ]
    conv at hsplit => rhs; rw [hr, ENNReal.ofReal_toReal hmean, hμ]
    refine hi.trans ((mul_le_mul_right hsplit C).trans ?_)
    apply mul_le_mul_right
    apply add_le_add
    · exact mul_le_mul_right (setLIntegral_le_lintegral (I : Set (ι → ℝ)) _) B
    · change (ENNReal.ofReal A ^ p * positiveSetMean volume f I ^ p) * volume (I : Set (ι → ℝ)) ≤
        (ENNReal.ofReal A ^ p * F ^ p) * volume (I : Set (ι → ℝ)) ^ (1 - p)
      simpa only [mul_assoc] using mul_le_mul_right
        (positiveSetMean_root_error volume f I (volume_box_ne_zero I)
          (I.measure_coe_lt_top volume).ne hp0.le) (ENNReal.ofReal A ^ p)
  have hsup : (⨆ N, ∫⁻ x in (expandingCube ι N : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p) =
      ∫⁻ x, ENNReal.ofReal (f x) ^ p := by
    rw [← setLIntegral_iUnion_of_directed _ (expandingCube_mono ι).directed_le,
      iUnion_expandingCube, Measure.restrict_univ]
  have hlimLeft : Tendsto
      (fun N => ∫⁻ x in (expandingCube ι N : Set (ι → ℝ)), ENNReal.ofReal (f x) ^ p)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ^ p)) := by
    rw [← hsup]
    apply tendsto_atTop_iSup
    intro N M hNM
    exact lintegral_mono' (Measure.restrict_mono_set volume ((expandingCube_mono ι) hNM)) le_rfl
  have hlimError : Tendsto
      (fun N => E * volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_volume_expandingCube_rpow ι hp) (Or.inr hE)
  have hlimRight : Tendsto
      (fun N => C * (B * V + E * volume (expandingCube ι N : Set (ι → ℝ)) ^ (1 - p)))
      atTop (𝓝 (C * (B * V))) := by
    simpa only [add_zero] using ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add hlimError) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' hlimLeft hlimRight
    (fun N => hlocal (expandingCube ι N) (expandingCube_isCube ι N))
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.Oscillation ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral Filter
open scoped ENNReal Topology
theorem positiveSetMean_toReal_eq_setAverage {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) :
    (positiveSetMean μ f Q).toReal = ⨍ x in Q, f x ∂μ := by
  rw [positiveSetMean, ← ofReal_setAverage hf (Eventually.of_forall hfn),
    ENNReal.toReal_ofReal (by simp only [average_eq, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hfn))]
theorem enorm_setAverage_le {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure X) (f : X → H) (Q : Set X) :
    ‖⨍ x in Q, f x ∂μ‖ₑ ≤ (∫⁻ x in Q, ‖f x‖ₑ ∂μ) / μ Q := by
  rw [← setLAverage_eq]
  exact enorm_integral_le_lintegral_enorm f
theorem setOscillation_le_twice_centered {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (Q : Set X) (hfn : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f Q μ) (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) (c : ℝ) :
    setOscillation μ f Q ≤ 2 * ((∫⁻ x in Q, ‖f x - c‖ₑ ∂μ) / μ Q) := by
  let a : ℝ := ⨍ x in Q, f x ∂μ
  let E : ℝ≥0∞ := ∫⁻ x in Q, ‖f x - c‖ₑ ∂μ
  have hc : IntegrableOn (fun _ : X => c) Q μ := integrableOn_const hQtop
  have hgap : ‖a - c‖ₑ ≤ E / μ Q := by
    have he : (⨍ x in Q, f x - c ∂μ) = a - c := by
      simp only [setAverage_eq, smul_eq_mul]; rw [integral_sub hf hc, mul_sub]; simp [a, setAverage_eq, smul_eq_mul, (measureReal_ne_zero_iff hQtop).mpr hQ0]
    rw [← he]
    exact enorm_setAverage_le μ (fun x => f x - c) Q
  rw [setOscillation, positiveSetMean_toReal_eq_setAverage μ f Q hfn hf]
  calc
    _ ≤ (E + ‖a - c‖ₑ * μ Q) / μ Q := by
      apply ENNReal.div_le_div_right
      calc
        _ ≤ ∫⁻ x in Q, ‖f x - c‖ₑ + ‖a - c‖ₑ ∂μ := by
          apply lintegral_mono
          intro x
          change ‖f x - a‖ₑ ≤ ‖f x - c‖ₑ + ‖a - c‖ₑ
          rw [show f x - a = (f x - c) - (a - c) by ring]
          exact enorm_sub_le
        _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ (E + (E / μ Q) * μ Q) / μ Q :=
      ENNReal.div_le_div_right (add_le_add le_rfl (mul_le_mul_left hgap (μ Q))) (μ Q)
    _ = _ := by
      rw [ENNReal.div_mul_cancel hQ0 hQtop, ← two_mul]
      simp only [E, div_eq_mul_inv, mul_assoc]
theorem eLpNorm_le_of_cube_oscillation {ι : Type*} [Fintype ι] [Nonempty ι]
    (f G : (ι → ℝ) → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p < 1)
    (hosc : ∀ Q : Box ι, IsCubeBox Q → ∀ x ∈ Q,
      setOscillation volume f Q ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ Fintype.card ι + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι + 1) / γ) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, Real.enorm_eq_ofReal (hfn _),
    Real.enorm_eq_ofReal (hGn _)]
  have h := ENNReal.rpow_le_rpow
    (global_oscillation_moment_bound f G hfn hGn hfc hf hp hγ hsmall hosc)
    (one_div_pos.mpr hp0).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  simpa only [mul_assoc] using h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.EuclideanSharp ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set BoxIntegral
open scoped ENNReal
theorem setLIntegral_euclideanBox {n : ℕ} (g : Space n → ℝ≥0∞) (Q : Box (Fin n)) :
    (∫⁻ x in euclideanBox Q, g x) =
      ∫⁻ x in (Q : Set (Fin n → ℝ)), g (WithLp.toLp 2 x) := by
  simpa only [euclideanBox, WithLp.toLp_ofLp] using
    (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun x => g (WithLp.toLp 2 x)) (Q : Set (Fin n → ℝ))
theorem positiveSetMean_euclideanBox {n : ℕ} (f : Space n → ℝ) (Q : Box (Fin n)) :
    positiveSetMean volume f (euclideanBox Q) =
      positiveSetMean volume (fun x => f (WithLp.toLp 2 x)) Q := by
  rw [positiveSetMean, positiveSetMean, setLIntegral_euclideanBox, volume_euclideanBox]
theorem setOscillation_euclideanBox {n : ℕ} (f : Space n → ℝ) (Q : Box (Fin n)) :
    setOscillation volume f (euclideanBox Q) =
      setOscillation volume (fun x => f (WithLp.toLp 2 x)) Q := by
  rw [setOscillation, setOscillation, positiveSetMean_euclideanBox,
    setLIntegral_euclideanBox, volume_euclideanBox]
theorem eLpNorm_le_of_euclidean_cube_oscillation {n : ℕ} [NeZero n]
    (f G : Space n → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∀ x ∈ euclideanBox Q,
      setOscillation volume f (euclideanBox Q) ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_cube_oscillation
    (f ∘ WithLp.toLp 2) (G ∘ WithLp.toLp 2)
    (fun x => hfn _) (fun x => hGn _)
    (hfc.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)))
    ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable hf)
    (hG.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin n)))
    hp hγ (by simpa only [Fintype.card_fin] using hsmall) ?_
  · rw [eLpNorm_comp_measurePreserving hfc.aestronglyMeasurable (PiLp.volume_preserving_toLp (Fin n)),
      eLpNorm_comp_measurePreserving hG (PiLp.volume_preserving_toLp (Fin n))] at h
    simpa only [Fintype.card_fin] using h
  · intro Q hQ x hx
    change setOscillation volume (fun x => f (WithLp.toLp 2 x)) Q ≤ _
    rw [← setOscillation_euclideanBox]
    exact hosc Q hQ (WithLp.toLp 2 x) hx
theorem eLpNorm_le_of_euclidean_centered_oscillation {n : ℕ} [NeZero n]
    (f G : Space n → ℝ) (hfn : ∀ x, 0 ≤ f x) (hGn : ∀ x, 0 ≤ G x)
    (hfc : Continuous f) (hf : Integrable f) (hG : AEStronglyMeasurable G)
    {p γ : ℝ} (hp : 1 < p) (hγ : 0 < γ)
    (hsmall : γ * ((2 : ℝ) ^ n + 1) ^ p < 1)
    (hosc : ∀ Q : Box (Fin n), IsCubeBox Q → ∃ c : ℝ, ∀ x ∈ euclideanBox Q,
      (∫⁻ y in euclideanBox Q, ‖f y - c‖ₑ) / volume (euclideanBox Q) ≤ ENNReal.ofReal (G x)) :
    eLpNorm f (ENNReal.ofReal p) volume ≤
      2 * ((ENNReal.ofReal (1 / (1 - γ * ((2 : ℝ) ^ n + 1) ^ p))) ^ (1 / p) *
        ENNReal.ofReal (((2 : ℝ) ^ n + 1) / γ)) *
          eLpNorm G (ENNReal.ofReal p) volume := by
  have h := eLpNorm_le_of_euclidean_cube_oscillation f (fun x => 2 * G x) hfn
    (fun x => mul_nonneg (by norm_num) (hGn x)) hfc hf (hG.const_mul 2)
    hp hγ hsmall ?_
  · have he : eLpNorm (fun x => 2 * G x) (ENNReal.ofReal p) volume =
        2 * eLpNorm G (ENNReal.ofReal p) volume := by
      change eLpNorm ((2 : ℝ) • G) (ENNReal.ofReal p) volume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [he] at h
    convert h using 1 ; ac_rfl
  · intro Q hQ x hx
    obtain ⟨c, hc⟩ := hosc Q hQ
    have hQ0 : volume (euclideanBox Q) ≠ 0 := by
      rw [volume_euclideanBox]
      exact volume_box_ne_zero Q
    have hQtop : volume (euclideanBox Q) ≠ ∞ := by
      rw [volume_euclideanBox]
      exact (Q.measure_coe_lt_top volume).ne
    have h := (setOscillation_le_twice_centered volume f (euclideanBox Q) hfn
      hf.integrableOn hQ0 hQtop c).trans (mul_le_mul_right (hc x hx) 2)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.KernelVariation ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Metric
open scoped ENNReal
theorem polynomial_decay_nearby {E : Type*} [NormedAddCommGroup E]
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) {u v : E}
    (huv : a * dist u v ≤ 1) :
    (a * ‖u‖ + 1) ^ (-q) ≤ (2 : ℝ) ^ q * (a * ‖v‖ + 1) ^ (-q) := by
  have htri : ‖v‖ ≤ ‖u‖ + dist u v := by
    simpa only [dist_eq_norm, norm_sub_rev u v] using norm_le_insert' v u
  have hb : (a * ‖v‖ + 1) / 2 ≤ a * ‖u‖ + 1 := by
    have h := mul_le_mul_of_nonneg_left htri ha
    nlinarith [norm_nonneg u, mul_nonneg ha (norm_nonneg u)]
  calc
    _ ≤ ((a * ‖v‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring
theorem kernel_variation_of_deriv {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {x c z : Space n} (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1) :
    ‖K x - K c‖ ≤ (C * 2 ^ q * a * dist x c) *
      (a ^ n * (a * ‖z‖ + 1) ^ (-q)) := by
  have hxb : x ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hx]))
  have hcb : c ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hc]))
  have hb (u : Space n) (hu : u ∈ closedBall z (1 / a)) :
      ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q)) := by
    apply (hK u).trans
    apply mul_le_mul_of_nonneg_left
    · apply polynomial_decay_nearby hq ha.le
      have hu' := (le_div_iff₀ ha).1 (mem_closedBall.mp hu)
      nlinarith
    · positivity
  have h := (convex_closedBall z (1 / a)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hKd u) hb hcb hxb
  calc
    _ ≤ (C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q))) * ‖x - c‖ := h
    _ = _ := by rw [dist_eq_norm]; ring
theorem convolution_variation_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x c z : Space n}
    (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1)
    (hix : Integrable (fun y => f y • K (x - y)))
    (hic : Integrable (fun y => f y • K (c - y))) :
    ‖(∫ y, f y • K (x - y)) - ∫ y, f y • K (c - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => K (w + (x - z)) - K (w + (c - z))
  have hD (w : Space n) : ‖D w‖ₑ ≤ ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-q))) := by
    have h := kernel_variation_of_deriv ha hq.le hC hKd hK
      (x := w + (x - z)) (c := w + (c - z)) (z := w)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hx)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hc)
    have hd : dist (w + (x - z)) (w + (c - z)) = dist x c := by
      simp only [dist_eq_norm]
      congr 1
      abel
    rw [hd] at h
    simpa only [D, ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ C * 2 ^ q * a * dist x c),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  have h := enorm_kernel_convolution_le_maximal ha hq hf hD z
  rw [← integral_sub hix hic]
  convert h using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  dsimp [D]
  rw [smul_sub]
  congr 2 <;> abel_nf
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.KernelTail ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Metric
open scoped ENNReal
theorem polynomial_decay_tail {a R q r t : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hqr : r ≤ q) (ht : R ≤ t) :
    (a * t + 1) ^ (-q) ≤ (a * R) ^ (r - q) * (a * t + 1) ^ (-r) := by
  have ht0 : 0 < t := hR.trans_le ht
  have hb : 0 < a * t + 1 := by positivity
  have hpow : (a * t + 1) ^ (r - q) ≤ (a * R) ^ (r - q) := by
    apply Real.rpow_le_rpow_of_nonpos (mul_pos ha hR) _ (sub_nonpos.mpr hqr)
    nlinarith
  calc
    _ = (a * t + 1) ^ (r - q) * (a * t + 1) ^ (-r) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)
theorem polynomial_decay_of_half_shift {E : Type*} [NormedAddCommGroup E]
    {a q R : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    {w v : E} (hw : R ≤ ‖w‖) (hv : ‖v‖ ≤ R / 2) :
    (a * ‖w + v‖ + 1) ^ (-q) ≤ 2 ^ q * (a * ‖w‖ + 1) ^ (-q) := by
  have htri : ‖w‖ ≤ ‖w + v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (w + v) v
  have hrel : ‖w‖ ≤ 2 * ‖w + v‖ := by linarith
  have hb : (a * ‖w‖ + 1) / 2 ≤ a * ‖w + v‖ + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hrel ha]
  calc
    _ ≤ ((a * ‖w‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring
theorem enorm_truncated_shifted_kernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a R q r C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hq : 0 ≤ q) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {v : Space n} (hv : ‖v‖ ≤ R / 2) (w : Space n) :
    ‖(if R ≤ ‖w‖ then K (w + v) else 0)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-r))) := by
  split_ifs with hw
  · have h : ‖K (w + v)‖ ≤ (C * 2 ^ q * (a * R) ^ (r - q)) *
        (a ^ n * (a * ‖w‖ + 1) ^ (-r)) := by
      calc
        _ ≤ C * a ^ n * (2 ^ q * (a * ‖w‖ + 1) ^ (-q)) :=
          (hK _).trans (mul_le_mul_of_nonneg_left
            (polynomial_decay_of_half_shift ha.le hq hw hv) (by positivity))
        _ ≤ C * a ^ n * (2 ^ q * ((a * R) ^ (r - q) * (a * ‖w‖ + 1) ^ (-r))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (polynomial_decay_tail ha hR hqr hw) (by positivity)
        _ = _ := by ring
    simpa only [ofReal_norm, ENNReal.ofReal_mul
      (by positivity : 0 ≤ C * 2 ^ q * (a * R) ^ (r - q)),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  · simp only [enorm_zero]
    exact bot_le
theorem tail_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a R q r C : ℝ} (ha : 0 < a) (hR : 0 < R) (hr : 0 < r)
    (hqr : r ≤ q) (hC : 0 ≤ C) {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x z : Space n}
    (hx : dist x z ≤ R / 2)
    (hfzero : ∀ y, dist y z < R → f y = 0) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => if R ≤ ‖w‖ then K (w + (x - z)) else 0
  have hD := enorm_truncated_shifted_kernel ha hR (hr.le.trans hqr) hqr hC hK
    (v := x - z) (by simpa only [dist_eq_norm] using hx)
  have h := enorm_kernel_convolution_le_maximal ha hr hf hD z
  convert h using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  split_ifs with hy
  · congr 2
    abel
  · have hf0 := hfzero y (by simpa only [dist_eq_norm, norm_sub_rev y z] using lt_of_not_ge hy)
    simp only [hf0, zero_smul, smul_zero]
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ConvolutionRegularity ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal Convolution
public noncomputable def convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) : H :=
  ∫ y, f y • K (x - y)
theorem integrable_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f) (hK : Integrable K) :
    Integrable (convolveKernel K f) :=
  hf.integrable_convolution (L := ContinuousLinearMap.lsmul ℂ ℂ) hK
theorem continuous_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) :
    Continuous (convolveKernel K f) :=
  hB.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.lsmul ℂ ℂ) hf hK
theorem integrable_convolveKernel_integrand {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) (x : Space n) :
    Integrable (fun y => f y • K (x - y)) := by
  have hb : BddAbove ((fun i => ‖K i‖) '' ((fun t => x - t) ⁻¹' univ)) := by
    simpa only [preimage_univ, image_univ] using hB
  exact hb.convolutionExistsAt (L := ContinuousLinearMap.lsmul ℂ ℂ) MeasurableSet.univ
    (subset_univ _) hf.integrableOn hK.aestronglyMeasurable
theorem norm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) {B : ℝ} (hB : ∀ x, ‖K x‖ ≤ B) (x : Space n) :
    ‖convolveKernel K f x‖ ≤ (∫ y, ‖f y‖) * B := by
  have hbi : BddAbove (range fun x => ‖K x‖) := ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  calc
    _ ≤ ∫ y, ‖f y • K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ * B := by
      apply integral_mono (integrable_convolveKernel_integrand hf hK hbi x).norm (hf.norm.mul_const B)
      intro y
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _
theorem integrable_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 < a) (hq : (n : ℝ) < q)
    {K : Space n → H} (hKm : AEStronglyMeasurable K)
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    Integrable K := by
  refine ⟨hKm, ?_⟩
  change (∫⁻ u, ‖K u‖ₑ) < ∞
  have hmass : (∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q))) < ∞ := by
    have h := polynomial_kernel_mass_scaling ha q (0 : Space n)
    simp only [dist_zero_right] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (polynomialKernelMass_lt_top hq)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (C * a ^ n) * ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) := by
      apply lintegral_mono
      intro u
      have h := ENNReal.ofReal_le_ofReal (hK u)
      rw [ofReal_norm, ENNReal.ofReal_mul' (Real.rpow_nonneg (by positivity) _)] at h
      exact h
    _ = ENNReal.ofReal (C * a ^ n) * ∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass
theorem bounded_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    ∀ u, ‖K u‖ ≤ C * a ^ n := by
  intro u
  calc
    _ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q) := hK u
    _ ≤ C * a ^ n * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonneg ha (norm_nonneg u)])
        (neg_nonpos.mpr hq)) (mul_nonneg hC (pow_nonneg ha _))
    _ = _ := mul_one _
theorem convolveKernel_indicator_add_compl {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {P : Set (Space n)} (hP : MeasurableSet P) (x : Space n) :
    convolveKernel K f x = convolveKernel K (P.indicator f) x +
      convolveKernel K (Pᶜ.indicator f) x := by
  rw [convolveKernel, convolveKernel, convolveKernel, ← integral_add
    (integrable_convolveKernel_integrand (hf.indicator hP) hK hB x)
    (integrable_convolveKernel_integrand (hf.indicator hP.compl) hK hB x)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ P <;> simp [hy]
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.VectorYoung ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem convolveKernel_commuted {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) :
    convolveKernel K f x = ∫ y, f (x - y) • K y := by
  unfold convolveKernel
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => f y • K (x - y)) volume x).symm
theorem eLpNorm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hK : Continuous K)
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (convolveKernel K f) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hconv : AEStronglyMeasurable (convolveKernel K f) volume := by
    have hsub : Measure.QuasiMeasurePreserving (fun p : Space n × Space n => p.1 - p.2)
        ((volume : Measure (Space n)).prod volume) volume := by
      refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
      rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
      have hsec (y : Space n) : volume ((fun x => x - y) ⁻¹' s) = 0 := by
        rw [show (fun x => x - y) = (· + (-y)) by funext x; rw [sub_eq_add_neg],
          ← Measure.map_apply (measurable_add_const (-y)) hs, map_add_right_eq_self]
        exact h0
      change (∫⁻ y, volume ((fun x => x - y) ⁻¹' s) ∂volume) = 0
      exact (lintegral_eq_zero_iff' (by measurability)).mpr (Filter.Eventually.of_forall hsec)
    have hprod : AEStronglyMeasurable (fun p : Space n × Space n => f (p.1 - p.2) • K p.2)
        ((volume : Measure (Space n)).prod volume) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hsub).smul (hK.aestronglyMeasurable.comp_snd (μ := volume))
    simpa only [show convolveKernel K f = fun x => ∫ y, f (x - y) • K y from funext (convolveKernel_commuted K f)]
      using hprod.integral_prod_right'
  have he : (∫⁻ x, ‖convolveKernel K f x‖ₑ ^ p.toReal) ≤
      (∫⁻ y, ‖K y‖ₑ) ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
    apply le_trans ?_ (OAI.Analysis.Fourier.WavePackets.lintegral_convolution_rpow_le
      hK.enorm.measurable hf.enorm hpr)
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow ?_ hpr0.le
    rw [convolveKernel_commuted]
    simpa only [enorm_smul, mul_comm] using
      enorm_integral_le_lintegral_enorm (fun y => f (x - y) • K y)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  have hb := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one] using hb
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.ConvolutionDensity ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set
open scoped ENNReal NNReal
theorem exists_schwartz_eLpNorm_sub_le {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hc, hd, hbound⟩ := MemLp.exist_eLpNorm_sub_le hpt hp hf hε
  exact ⟨hc.toSchwartzMap hd, hbound⟩
theorem exists_pos_mul_ofReal_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
  have he : 0 < (ε : ℝ) := hε
  refine ⟨(ε : ℝ) / (C.toReal + 1), by positivity, ?_⟩
  have hb : C.toReal * ((ε : ℝ) / (C.toReal + 1)) ≤ ε := by
    calc
      _ ≤ (C.toReal + 1) * ((ε : ℝ) / (C.toReal + 1)) := by
        gcongr
        linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    using ENNReal.ofReal_le_ofReal hb
theorem convolveKernel_add {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    convolveKernel K (f + g) = fun x => convolveKernel K f x + convolveKernel K g x := by
  funext x
  unfold convolveKernel
  simp only [Pi.add_apply, add_smul]
  exact integral_add (integrable_convolveKernel_integrand hf hK hB x)
    (integrable_convolveKernel_integrand hg hK hB x)
theorem convolution_bound_of_schwartz {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let B := eLpNorm K 1 volume
  have hB : B ≠ ⊤ := (memLp_one_iff_integrable.mpr hKi).eLpNorm_lt_top.ne
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, herror⟩ := exists_pos_mul_ofReal_le (C := A + B)
    (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hε
  obtain ⟨g, hg⟩ := exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hgm : Measurable (g : Space n → ℂ) := g.continuous.measurable
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    calc
      _ = eLpNorm (f - (f - (g : Space n → ℂ))) p volume := congrArg (fun u => eLpNorm u p volume) hid
      _ ≤ eLpNorm f p volume + eLpNorm (f - (g : Space n → ℂ)) p volume := eLpNorm_sub_le hfm.aestronglyMeasurable (hfm.sub hgm).aestronglyMeasurable hp
      _ ≤ _ := add_le_add le_rfl hg
  have hsum : convolveKernel K f =
      fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x := by
    have hid : f = (g : Space n → ℂ) + (f - (g : Space n → ℂ)) := by ext x; simp
    exact (congrArg (convolveKernel K) hid).trans
      (convolveKernel_add hK hKb g.integrable (hfi.sub g.integrable))
  calc
    _ = eLpNorm (fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x) p volume :=
      congrArg (fun u => eLpNorm u p volume) hsum
    _ ≤ eLpNorm (convolveKernel K g) p volume +
        eLpNorm (convolveKernel K (f - (g : Space n → ℂ))) p volume := by
      have hcm (u : Space n → ℂ) (hu : Measurable u) : AEStronglyMeasurable (convolveKernel K u) volume := by
        have hsub : Measure.QuasiMeasurePreserving (fun p : Space n × Space n => p.1 - p.2)
            ((volume : Measure (Space n)).prod volume) volume := by
          refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
          rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
          have hsec (y : Space n) : volume ((fun x => x - y) ⁻¹' s) = 0 := by
            rw [show (fun x => x - y) = (· + (-y)) by funext x; rw [sub_eq_add_neg],
              ← Measure.map_apply (measurable_add_const (-y)) hs, map_add_right_eq_self]
            exact h0
          change (∫⁻ y, volume ((fun x => x - y) ⁻¹' s) ∂volume) = 0
          exact (lintegral_eq_zero_iff' (by measurability)).mpr (Filter.Eventually.of_forall hsec)
        have hprod : AEStronglyMeasurable (fun p : Space n × Space n => u (p.1 - p.2) • K p.2)
            ((volume : Measure (Space n)).prod volume) :=
          (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hsub).smul (hK.aestronglyMeasurable.comp_snd (μ := volume))
        simpa only [show convolveKernel K u = fun x => ∫ y, u (x - y) • K y from funext (convolveKernel_commuted K u)]
          using hprod.integral_prod_right'
      exact eLpNorm_add_le (hcm g hgm) (hcm (f - g) (hfm.sub hgm)) hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume :=
      add_le_add (hbound g) (eLpNorm_convolveKernel_le hK (hfm.sub hgm) hp hpt)
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by
      gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror
theorem convolution_bound_of_schwartz_ae {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have hcg : convolveKernel K f = convolveKernel K g := by
    funext x
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [hcg, eLpNorm_congr_ae hfg]
  have hgp : MemLp g p volume := hfp.ae_eq hfg
  exact convolution_bound_of_schwartz hK hKi hKb hp hpt hA hbound
    hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hfi.congr hfg) hgp
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.CompactApprox ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem exists_schwartz_compact_approx {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      (∀ x, R + 2 ≤ ‖x‖ → g x = 0) ∧
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hε
  let b : ContDiffBump (0 : Space n) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : Space n → ℂ := fun x => (b x : ℂ) * u x
  have hgd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (u.smooth ⊤)
  have hgzero (x : Space n) (hx : R + 2 ≤ ‖x‖) : g x = 0 := by
    have hb : b x = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using hx)
    simp only [g, hb, Complex.ofReal_zero, zero_mul]
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R + 2))
    intro x hx
    apply hgzero x
    have h := not_le.mp (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact h.le
  refine ⟨hgc.toSchwartzMap hgd, hgzero, ?_⟩
  apply le_trans _ hu
  apply eLpNorm_mono
  intro x
  have he : f x - g x = (b x : ℂ) * (f x - u x) := by
    by_cases hx : ‖x‖ ≤ R
    · have hb : b x = 1 := b.one_of_mem_closedBall (by
        simp only [mem_closedBall, dist_zero_right]
        change ‖x‖ ≤ R + 1
        linarith)
      simp [g, hb]
    · rw [hs x (lt_of_not_ge hx)]
      simp [g]
  change ‖f x - g x‖ ≤ ‖f x - u x‖
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
theorem eLpNorm_one_le_compact {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {R : ℝ} (hs : Function.support f ⊆ closedBall 0 R) :
    eLpNorm f 1 volume ≤ eLpNorm f p volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p.toReal) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (closedBall 0 R)) hp hf.restrict
  simpa only [eLpNorm_restrict_eq_of_support_subset hs, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one] using H
theorem exists_schwartz_compact_approx_two_norms {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (f - (g : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal ε := by
  let D : ℝ≥0∞ := volume (closedBall (0 : Space n) (R + 2)) ^ (1 - 1 / p.toReal)
  have hpR : (1 : ℝ) ≤ p.toReal := by
    simpa using (ENNReal.toReal_mono hpt hp)
  have he : 0 ≤ 1 - 1 / p.toReal := by
    have H := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpR
    norm_num only [div_one] at H
    linarith
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he measure_closedBall_lt_top.ne
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := 1 + D) (ENNReal.add_ne_top.mpr ⟨by simp, hD⟩)
    (ε := ⟨ε, hε.le⟩) hε
  have hηbound' : (1 + D) * ENNReal.ofReal η ≤ ENNReal.ofReal ε := by
    convert hηbound using 1
    exact ENNReal.ofReal_eq_coe_nnreal hε.le
  obtain ⟨g, hgzero, hgp⟩ := exists_schwartz_compact_approx hp hpt hfm hfp hR hs hη
  have hs' : Function.support (f - (g : Space n → ℂ)) ⊆ closedBall 0 (R + 2) := by
    intro x hx
    by_contra hn
    have hxR : R + 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hn
    apply hx
    simp only [Pi.sub_apply, hs x (by linarith), hgzero x hxR.le, sub_zero]
  refine ⟨g, hgp.trans ?_, ?_⟩
  · calc
      ENNReal.ofReal η = 1 * ENNReal.ofReal η := (one_mul _).symm
      _ ≤ (1 + D) * ENNReal.ofReal η := mul_le_mul' le_self_add le_rfl
      _ ≤ _ := hηbound'
  · apply (eLpNorm_one_le_compact hp (hfm.sub g.continuous.aestronglyMeasurable) hs').trans
    change eLpNorm (f - (g : Space n → ℂ)) p volume * D ≤ _
    calc
      _ ≤ ENNReal.ofReal η * D := mul_le_mul' hgp le_rfl
      _ ≤ (1 + D) * ENNReal.ofReal η := by
        rw [mul_comm]
        exact mul_le_mul' le_add_self le_rfl
      _ ≤ _ := hηbound'
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyL2 ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem sum_norm_sq_fourierMultiplierL2_le {ι : Type*} {n : ℕ}
    (s : Finset ι) (m : ι → Space n → ℂ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hmf : ∀ i, MemLp (fun ξ ↦ m i ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2)
    (M : ℝ) (hM : ∀ᵐ ξ ∂volume, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ M) :
    ∑ i ∈ s, ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (m i) f (hmf i)‖ ^ 2 ≤ M * ‖f‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun ξ ↦
      ‖m i ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) := by
    simpa only [norm_mul, mul_pow] using (hmf i).norm.integrable_sq
  calc
    _ = ∫ ξ, ∑ i ∈ s, ‖m i ξ‖ ^ 2 * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
      rw [MeasureTheory.integral_finsetSum s (fun i _ ↦ hi i)]
      exact Finset.sum_congr rfl (fun i _ ↦ OAI.Analysis.Fourier.Wave.norm_sq_fourierMultiplierL2 (m i) f (hmf i))
    _ ≤ ∫ ξ, M * ‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
      apply integral_mono_ae (MeasureTheory.integrable_finsetSum s (fun i _ ↦ hi i))
        ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) f)).norm.integrable_sq.const_mul M)
      filter_upwards [hM] with ξ hξ
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, ← OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral, LinearIsometryEquiv.norm_map]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.DyadicOverlap ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem dyadic_band_index_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {k j : ℤ} {ξ : E}
    (hk : (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖(2 : ℝ) ^ (-k) • ξ‖)
    (hj : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ (2 : ℝ) ^ (N : ℤ)) :
    k ≤ j + 2 * (N : ℤ) := by
  have hn (i : ℤ) : ‖(2 : ℝ) ^ (-i) • ξ‖ = (2 : ℝ) ^ (-i) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]
  rw [hn] at hk hj
  have hl : (2 : ℝ) ^ (k - N) ≤ ‖ξ‖ := by
    calc
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(N : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hk (le_of_lt (zpow_pos (by norm_num) _))
      _ = ‖ξ‖ := by rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have hu : ‖ξ‖ ≤ (2 : ℝ) ^ (j + N) := by
    calc
      _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * ‖ξ‖) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      _ ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (N : ℤ) :=
        mul_le_mul_of_nonneg_left hj (le_of_lt (zpow_pos (by norm_num) _))
      _ = _ := (zpow_add₀ (by norm_num) _ _).symm
  have h := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hl.trans hu)
  omega
theorem card_dyadic_annular_support_le {n N : ℕ} (χ : Space n → ℂ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    (s : Finset ℤ) (ξ : Space n) :
    (s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)).card ≤ 2 * N + 1 := by
  classical
  let a := s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)
  change a.card ≤ _
  rcases a.eq_empty_or_nonempty with he | he
  · simp [he]
  let j := a.min' he
  have hj : j ∈ a := Finset.min'_mem a he
  have hsub : a ⊆ Finset.Icc j (j + 2 * (N : ℤ)) := by
    intro k hk
    apply Finset.mem_Icc.mpr
    refine ⟨Finset.min'_le a k hk, ?_⟩
    exact dyadic_band_index_range
      (hband _ (Finset.mem_filter.mp hk).2).1
      (hband _ (Finset.mem_filter.mp hj).2).2
  calc
    _ ≤ (Finset.Icc j (j + 2 * (N : ℤ))).card := Finset.card_le_card hsub
    _ = 2 * N + 1 := by rw [Int.card_Icc]; omega
theorem sum_sq_dyadic_annular_symbol_le {n N : ℕ} (χ : Space n → ℂ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (s : Finset ℤ) (ξ : Space n) :
    ∑ k ∈ s, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2 ≤ (2 * (N : ℝ) + 1) * M ^ 2 := by
  classical
  let a := s.filter (fun k ↦ χ ((2 : ℝ) ^ (-k) • ξ) ≠ 0)
  have he : (∑ k ∈ s, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2) =
      ∑ k ∈ a, ‖χ ((2 : ℝ) ^ (-k) • ξ)‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hka
    have hz : χ ((2 : ℝ) ^ (-k) • ξ) = 0 := by
      by_contra hn
      exact hka (Finset.mem_filter.mpr ⟨hk, hn⟩)
    rw [hz]
    norm_num
  rw [he]
  calc
    _ ≤ ∑ k ∈ a, M ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound _) 2
    _ = (a.card : ℝ) * M ^ 2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast card_dyadic_annular_support_le χ hband s ξ
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.FourierCompatibility ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem fourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Space n))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕 φ) ξ = (𝓕 (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ (Space n)) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Space n)) g x
  simpa only [smul_eq_mul] using h
theorem fourierL2_integral_pairing {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =
      ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm
theorem fourierL2_coe {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =ᵐ[volume]
      𝓕 (g : Space n → ℂ) := by
  have hc : Continuous (𝓕 (g : Space n → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourierL2_integral_pairing g φ).trans
    (fourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.MultiplierCompatibility ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem continuous_fourier_of_integrable {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous
theorem fourier_toLp_ae {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fun ξ ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have hc := hf2.coeFn_toLp
  have hi : Integrable ((hf2.toLp f) : Space n → ℂ) := hf.congr hc.symm
  exact (fourierL2_coe _ hi).trans (Filter.Eventually.of_forall
    (fun ξ ↦ Real.fourier_congr_ae hc ξ))
theorem fourierMultiplierL2_coe {n : ℕ} {m f : Space n → ℂ}
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f) (hf2 : MemLp f 2)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) 2) :
    (fun x ↦ (OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m (hf2.toLp f) hmf) x) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hmf.toLp _
  have he : (g : Space n → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
    filter_upwards [hmf.coeFn_toLp, fourier_toLp_ae hf hf2] with ξ hξ hF
    exact hξ.trans (congrArg (m ξ * ·) hF)
  have hi : Integrable (fun ξ ↦ m ξ * (𝓕 f) ξ) :=
    (hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hc.mul_right
  have hg : Integrable (g : Space n → ℂ) := hi.congr he.symm
  exact (OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg).trans
    (Filter.Eventually.of_forall (fun x ↦ Real.fourierInv_congr_ae he x))
theorem frequencyHalfWave_zero_eq_fourierInv {n : ℕ} (χ : Space n → ℂ) (h : ℝ)
    (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f =
      𝓕⁻ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f) ξ) := by
  funext x
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]
theorem fourierMultiplierL2_coe_repr {n : ℕ} {m f : Space n → ℂ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    (fun x ↦ (OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m u hmf) x) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
  have hF := (fourierL2_coe u (hf.congr hu.symm)).trans
    (Filter.Eventually.of_forall (fun ξ ↦ Real.fourier_congr_ae hu ξ))
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hmf.toLp _
  have he : (g : Space n → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
    filter_upwards [hmf.coeFn_toLp, hF] with ξ hξ hFξ
    exact hξ.trans (congrArg (m ξ * ·) hFξ)
  have hi : Integrable (fun ξ ↦ m ξ * (𝓕 f) ξ) :=
    (hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hc.mul_right
  have hg : Integrable (g : Space n → ℂ) := hi.congr he.symm
  exact (OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg).trans
    (Filter.Eventually.of_forall (fun x ↦ Real.fourierInv_congr_ae he x))
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyIntegral ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem integral_norm_sq_of_ae_L2 {n : ℕ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n) (f : Space n → ℂ)
    (he : (u : Space n → ℂ) =ᵐ[volume] f) :
    (∫ x, ‖f x‖ ^ 2) = ‖u‖ ^ 2 := by
  calc
    _ = ∫ x, ‖u x‖ ^ 2 := integral_congr_ae (he.mono
      (fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm))
    _ = _ := (OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral u).symm
theorem memLp_inverse_fourier_mul_repr {n : ℕ} {m f : Space n → ℂ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    MemLp (𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ)) 2 :=
  (memLp_congr_ae (fourierMultiplierL2_coe_repr u hu hm hc hf hmf)).mp (Lp.memLp _)
theorem integral_norm_sq_inverse_fourier_mul_repr {n : ℕ} {m f : Space n → ℂ}
    (u : OAI.Analysis.Fourier.Wave.WaveL2 n) (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    (∫ x : Space n, ‖𝓕⁻ (fun ξ : Space n ↦ m ξ * (𝓕 f) ξ) x‖ ^ 2) =
      ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m u hmf‖ ^ 2 :=
  integral_norm_sq_of_ae_L2 _ _ (fourierMultiplierL2_coe_repr u hu hm hc hf hmf)
theorem integral_sum_norm_sq_inverse_fourier_mul_le {ι : Type*} {n : ℕ}
    (s : Finset ι) (m : ι → Space n → ℂ)
    (hm : ∀ i, Continuous (m i)) (hc : ∀ i, HasCompactSupport (m i))
    {f : Space n → ℂ} (hf : Integrable f) (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hmf : ∀ i, MemLp (fun ξ ↦ m i ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2)
    (M : ℝ) (hM : ∀ᵐ ξ ∂volume, ∑ i ∈ s, ‖m i ξ‖ ^ 2 ≤ M) :
    (∫ x, ∑ i ∈ s, ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) ≤
      M * ∫ x, ‖f x‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun x ↦ ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) :=
    (memLp_inverse_fourier_mul_repr u hu (hm i) (hc i) hf (hmf i)).norm.integrable_sq
  rw [integral_finsetSum s (fun i _ ↦ hi i)]
  have he : (∑ i ∈ s, ∫ x, ‖𝓕⁻ (fun ξ ↦ m i ξ * (𝓕 f) ξ) x‖ ^ 2) =
      ∑ i ∈ s, ‖OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (m i) u (hmf i)‖ ^ 2 :=
    Finset.sum_congr rfl (fun i _ ↦ integral_norm_sq_inverse_fourier_mul_repr
      u hu (hm i) (hc i) hf (hmf i))
  rw [he, integral_norm_sq_of_ae_L2 u f hu]
  exact sum_norm_sq_fourierMultiplierL2_le s m u hmf M hM
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaley ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
public def dyadicAnnularKernel {n : ℕ} (χ : Space n → ℂ) (k : ℤ) : Space n → ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ χ ((2 : ℝ) ^ (-k) • ξ))
public def dyadicAnnularConvolution {n : ℕ} (χ : Space n → ℂ) (k : ℤ)
    (f : Space n → ℂ) : Space n → ℂ :=
  OAI.Analysis.Fourier.WavePackets.complexConvolution (dyadicAnnularKernel χ k) f volume
theorem dyadicAnnularConvolution_eq_fourierInv {n : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Integrable f) (k : ℤ) :
    dyadicAnnularConvolution χ k f =
      𝓕⁻ (fun ξ ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ)) * (𝓕 f) ξ) := by
  funext x
  unfold dyadicAnnularConvolution dyadicAnnularKernel
  rw [← frequencyHalfWave_zero_eq_convolution hχ hc (zpow_pos (by norm_num) _) hf x]
  exact congrFun (frequencyHalfWave_zero_eq_fourierInv χ _ f) x
theorem dyadicAnnularConvolution_L2 {n N : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (hf : Integrable f) (hf2 : MemLp f 2) :
    (∀ k : ℤ, MemLp (dyadicAnnularConvolution χ k f) 2) ∧
    ∀ s : Finset ℤ,
      (∫ x, ∑ k ∈ s, ‖dyadicAnnularConvolution χ k f x‖ ^ 2) ≤
        ((2 * (N : ℝ) + 1) * M ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  let m : ℤ → Space n → ℂ := fun k ξ ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))
  have hm (k : ℤ) : Continuous (m k) := by
    dsimp only [m]
    fun_prop
  have hcm (k : ℤ) : HasCompactSupport (m k) :=
    (hc.comp_smul (ne_of_gt (zpow_pos (by norm_num) (-k)))).comp_smul (by positivity)
  have hmf (k : ℤ) : MemLp (fun ξ ↦ m k ξ *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) 2 :=
    OAI.Analysis.Fourier.Wave.memLp_mul_bounded_symbol (m k) (hm k).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun ξ ↦ hbound _)) _
  have he (k : ℤ) : dyadicAnnularConvolution χ k f =
      𝓕⁻ (fun ξ ↦ m k ξ * (𝓕 f) ξ) :=
    dyadicAnnularConvolution_eq_fourierInv hχ hc hf k
  constructor
  · intro k
    rw [he]
    exact memLp_inverse_fourier_mul_repr (hf2.toLp f) hf2.coeFn_toLp (hm k) (hcm k) hf (hmf k)
  · intro s
    simp_rw [he]
    apply integral_sum_norm_sq_inverse_fourier_mul_le s m hm hcm hf (hf2.toLp f) hf2.coeFn_toLp hmf
    exact Filter.Eventually.of_forall (fun ξ ↦
      sum_sq_dyadic_annular_symbol_le χ hband hM hbound s ((2 * Real.pi) • ξ))
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.VectorMaximal ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem sum_rpow_le_rpow_sum {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) : ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq)
theorem finite_middle_holder {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {p : ℝ} (hp : 2 ≤ p) :
    (∑ i ∈ s, a i) ^ (1 / 2 : ℝ) ≤
      (s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) * (∑ i ∈ s, a i ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have h := ENNReal.rpow_le_rpow
    (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := a) (by linarith : 1 ≤ p / 2)) hq
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul] at h
  have h1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have h2 : (p / 2 - 1) * (1 / p) = 1 / 2 - 1 / p := by field_simp
  simpa only [h1, h2] using h
theorem maximal_squares_sum_moment {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have he (i : I) (hi : i ∈ s) (x : Space n) :
      ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) = ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    _ = ∑ i ∈ s, ∫⁻ x,
        ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2) :=
      lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)
    _ ≤ ∑ i ∈ s, ((2 : ℝ≥0∞) ^ (p / 2) *
        ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
      apply Finset.sum_le_sum
      intro i hi
      have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
        (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
        (D := (5 : ℝ) ^ n) (by positivity)
        (fun x r hr => euclidean_ball_finite_pos x hr)
        (fun x r hr => (euclidean_ball_five x r).le)
      simpa only [he i hi] using h
    _ = ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (b i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (b i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h
theorem eLpNorm_maximal_squares_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const _)).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow (maximal_squares_sum_moment s b hb hbn hp)
    (one_div_pos.mpr hp0).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le] at h
theorem maximal_squares_sum_moment_raw {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
  rw [lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
    (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
    (D := (5 : ℝ) ^ n) (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)
  have he (x : Space n) : ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) =
      ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  simpa only [he] using h
theorem maximal_squares_sum_moment_of_scalar_bounds {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) * B) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have h := maximal_squares_sum_moment_raw s b hb hbn hp
  refine h.trans ?_
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ s, B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := Finset.sum_le_sum hbp
    _ = B * ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (f i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (f i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h
theorem eLpNorm_rpow_eq_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {f : X → E} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
theorem moment_le_of_eLpNorm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure X) {f : X → E} {g : X → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hh := ENNReal.rpow_le_rpow h hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_rpow_eq_moment μ hf hp, eLpNorm_rpow_eq_moment μ hg hp] at hh
theorem eLpNorm_middle_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    (hfn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, eLpNorm (b i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      ((((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) * B) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const _)).pow_const _
  have hbound : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B ^ p * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := by
    intro i hi
    simpa only [Real.enorm_eq_ofReal (hbn i hi _), Real.enorm_eq_ofReal (hfn i hi _)] using
      moment_le_of_eLpNorm_le volume (hb i hi).aestronglyMeasurable
        (hf i hi).aestronglyMeasurable hp0 (hbp i hi)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow
    (maximal_squares_sum_moment_of_scalar_bounds s b f hb hbn hf hp hbound) hp1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  exact h
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.LocalSquare ===
section
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory
open scoped ENNReal
theorem laverage_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ∞) :
    (⨍⁻ x, f x ∂μ) ≤ (⨍⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let ν : Measure X := (μ Set.univ)⁻¹ • μ
  have hν : ν Set.univ = 1 := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμtop]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hν,
    laverage, ν] using h
theorem set_average_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (Q : Set X)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    (∫⁻ x in Q, f x ∂μ) / μ Q ≤
      ((∫⁻ x in Q, f x ^ (2 : ℝ) ∂μ) / μ Q) ^ (1 / 2 : ℝ) := by
  rw [← setLAverage_eq, ← setLAverage_eq]
  exact laverage_le_square_root (μ.restrict Q) f hf (by simpa) (by simpa)
public noncomputable def vectorNorm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : ℝ := ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : I => H))‖
theorem vectorNorm_eq_sqrt {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  exact PiLp.norm_eq_of_L2 _
theorem vectorNorm_nonneg {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : 0 ≤ vectorNorm v := norm_nonneg _
theorem vectorNorm_sq {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : I => H) _
theorem abs_vectorNorm_sub_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : |vectorNorm v - vectorNorm w| ≤ vectorNorm (fun i => v i - w i) := by
  exact abs_norm_sub_norm_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)
theorem vectorNorm_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : vectorNorm (fun i => v i + w i) ≤ vectorNorm v + vectorNorm w := by
  exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)
theorem vectorNorm_le_weighted {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) (a : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, ‖v i‖ ≤ a i * c) :
    vectorNorm v ≤ Real.sqrt (∑ i, a i ^ 2) * c := by
  rw [vectorNorm_eq_sqrt]
  calc
    _ ≤ Real.sqrt (∑ i, (a i * c) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (ha i) hc)).mpr (hv i))
    _ = Real.sqrt ((∑ i, a i ^ 2) * c ^ 2) := by
      congr 1
      simp only [mul_pow, Finset.sum_mul]
    _ = _ := by
      rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))), Real.sqrt_sq hc]
theorem vectorNorm_le_sum_norm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ≤ ∑ i, ‖v i‖ := by
  rw [vectorNorm_eq_sqrt]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => norm_nonneg (v i)))).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg (v i))))
theorem continuous_vectorNorm {X I H : Type*} [TopologicalSpace X] [Fintype I]
    [SeminormedAddCommGroup H] (v : I → X → H) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ (fun i _ => (hv i).norm.pow 2))
theorem integrable_vectorNorm {X I H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] [NormedAddCommGroup H]
    (μ : Measure X) (v : I → X → H) (hvc : ∀ i, Continuous (v i)) (hv : ∀ i, Integrable (v i) μ) :
    Integrable (fun x => vectorNorm (fun i => v i x)) μ := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (hv i).norm)).mono'
    (continuous_vectorNorm v hvc).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
  exact vectorNorm_le_sum_norm _
theorem vectorNorm_mono {I H G : Type*} [Fintype I]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup G]
    (v : I → H) (w : I → G) (h : ∀ i, ‖v i‖ ≤ ‖w i‖) :
    vectorNorm v ≤ vectorNorm w := by
  rw [vectorNorm_eq_sqrt, vectorNorm_eq_sqrt]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h i))
theorem component_norm_le_vectorNorm {I H : Type*} [Fintype I]
    [SeminormedAddCommGroup H] (v : I → H) (i : I) : ‖v i‖ ≤ vectorNorm v :=
  PiLp.norm_apply_le (WithLp.toLp 2 v) i
theorem vectorNorm_four_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (a b c d : I → H) :
    vectorNorm (fun i => a i + b i + c i + d i) ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  have hab := vectorNorm_add_le a b
  have habc := vectorNorm_add_le (fun i => a i + b i) c
  have habcd := vectorNorm_add_le (fun i => a i + b i + c i) d
  exact habcd.trans (add_le_add (habc.trans (add_le_add hab le_rfl)) le_rfl)
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.CubeGeometry ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory BoxIntegral Metric
open scoped ENNReal
public noncomputable def cubeCorner {n : ℕ} (Q : Box (Fin n)) : Space n := WithLp.toLp 2 Q.upper
theorem dist_cubeCorner_le {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (_ : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x : Space n} (hx : x ∈ euclideanBox Q) :
    dist x (cubeCorner Q) ≤ (n : ℝ) * s := by
  have hd (i : Fin n) : ‖x i - Q.upper i‖ ≤ s := by
    have hi := hx i
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi.2)]
    linarith [hi.1, hside i]
  calc
    _ = vectorNorm (fun i => x i - Q.upper i) := by rfl
    _ ≤ ∑ i, ‖x i - Q.upper i‖ := vectorNorm_le_sum_norm _
    _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => hd i)
    _ = _ := by simp
theorem euclideanBox_subset_ball {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    euclideanBox Q ⊆ ball (cubeCorner Q) (((n : ℝ) + 1) * s) := by
  intro x hx
  exact (dist_cubeCorner_le Q hs.le hside hx).trans_lt (by nlinarith)
theorem dist_le_cube_diameter {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    dist x z ≤ 2 * (n : ℝ) * s := by
  calc
    _ ≤ dist x (cubeCorner Q) + dist (cubeCorner Q) z := dist_triangle _ _ _
    _ = dist x (cubeCorner Q) + dist z (cubeCorner Q) := by rw [dist_comm (cubeCorner Q)]
    _ ≤ (n : ℝ) * s + (n : ℝ) * s :=
      add_le_add (dist_cubeCorner_le Q hs hside hx) (dist_cubeCorner_le Q hs hside hz)
    _ = _ := by ring
theorem volume_euclideanCube {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (euclideanBox Q) = ENNReal.ofReal s ^ n := by
  rw [volume_euclideanBox, Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem volume_enlarged_cube_ball {n : ℕ} (Q : Box (Fin n)) {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (ball (cubeCorner Q) (a * s)) =
      (ENNReal.ofReal (a ^ n) * volume (ball (0 : Space n) 1)) * volume (euclideanBox Q) := by
  rw [show a * s = (a * s) * 1 by ring,
    Measure.addHaar_ball_mul_of_pos volume (cubeCorner Q) (mul_pos ha hs) 1,
    volume_euclideanCube Q hside]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, mul_pow]
  rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow hs.le]
  ac_rfl
theorem complement_enlarged_ball_vanishes {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {z : Space n} (hz : z ∈ euclideanBox Q) (f : Space n → ℂ)
    {y : Space n} (hy : dist y z < 4 * (((n : ℝ) + 1) * s)) :
    (ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f y = 0 := by
  have hzball := euclideanBox_subset_ball Q hs hside hz
  have hr : 0 < ((n : ℝ) + 1) * s := by positivity
  have hyball : y ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    calc
      dist y (cubeCorner Q) ≤ dist y z + dist z (cubeCorner Q) := dist_triangle _ _ _
      _ < 4 * (((n : ℝ) + 1) * s) + (((n : ℝ) + 1) * s) := add_lt_add hy hzball
      _ < _ := by linarith
  exact Set.indicator_of_notMem (by simpa using hyball) f
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.SquareFunction.LocalizedL2 ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.SquareFunction
open _root_.MeasureTheory Set Metric
open scoped ENNReal
theorem enorm_vectorNorm_sq {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) :
    ENNReal.ofReal (vectorNorm v) ^ (2 : ℝ) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (vectorNorm_nonneg v), vectorNorm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖v i‖)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
theorem measurable_vectorNorm {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (v : I → X → H) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ (fun i _ => (hv i).norm.pow_const 2))
theorem localized_vector_L2_moment {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) (u : I → X → H) (f : I → X → ℂ)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hf : ∀ i, Measurable (f i))
    {P : Set X} (hP : MeasurableSet P) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 μ ≤ B * eLpNorm (P.indicator (f i)) 2 μ) :
    (∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      B ^ (2 : ℝ) * ∫⁻ x in P, ∑ i, ‖f i x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [lintegral_finsetSum' Finset.univ (fun i _ => (hu i).enorm.pow_const 2),
    lintegral_finsetSum Finset.univ (fun i _ => (hf i).enorm.pow_const 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := moment_le_of_eLpNorm_le μ (hu i) ((hf i).indicator hP).aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (by simpa using h2 i)
  have he : (fun x => ‖P.indicator (f i) x‖ₑ ^ (2 : ℝ)) =
      P.indicator (fun x => ‖f i x‖ₑ ^ (2 : ℝ)) := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [he, lintegral_indicator hP] at h
  exact h
theorem localized_vector_average_le_maximal {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i))
    {Q P : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    (hP : MeasurableSet P) {c z : Space n} {R : ℝ}
    (hPball : P ⊆ ball c R) (hz : z ∈ ball c R) {B D : ℝ≥0∞}
    (hvol : volume (ball c R) ≤ D * volume Q)
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm (P.indicator (f i)) 2 volume) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) / volume Q ≤
      B * (D * ballMaximal volume (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  let F : Space n → ℝ≥0∞ := fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)
  let M := ballMaximal volume F z
  have hball := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, F x) ≤ M * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hball.1) (.inl hball.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  have hmoment : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) ≤
      B ^ (2 : ℝ) * (M * (D * volume Q)) := by
    simp_rw [enorm_vectorNorm_sq]
    calc
      _ ≤ ∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in P, F x :=
        localized_vector_L2_moment volume u f (fun i => (hu i).aestronglyMeasurable) hf hP h2
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in ball c R, F x :=
        mul_le_mul_right (lintegral_mono' (Measure.restrict_mono_set _ hPball) le_rfl) _
      _ ≤ B ^ (2 : ℝ) * (M * volume (ball c R)) := mul_le_mul_right havg _
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right hvol _) _
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm u hu).ennreal_ofReal Q hQ0 hQtop
    _ ≤ ((B ^ (2 : ℝ) * (M * (D * volume Q))) / volume Q) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hmoment _) (by positivity)
    _ = _ := by
      have he : B ^ (2 : ℝ) * (M * (D * volume Q)) =
          (B ^ (2 : ℝ) * (D * M)) * volume Q := by ac_rfl
      rw [he, ENNReal.mul_div_cancel_right hQ0 hQtop,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul]
      norm_num [M, F]
public noncomputable def cubeBallRatio (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((8 * ((n : ℝ) + 1)) ^ n) * volume (ball (0 : Space n) 1)
theorem cubeBallRatio_lt_top (n : ℕ) : cubeBallRatio n < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
theorem localized_cube_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (Q : BoxIntegral.Box (Fin n)) {s : ℝ} (hs : 0 < s)
    (hside : ∀ i, Q.upper i - Q.lower i = s)
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))).indicator (f i)) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤
      B * (cubeBallRatio n * ballMaximal volume
        (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hzball : z ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    have hz0 := euclideanBox_subset_ball Q hs hside hz
    have hr : 0 < ((n : ℝ) + 1) * s := by positivity
    exact mem_ball.mpr ((mem_ball.mp hz0).trans_le (by linarith))
  apply localized_vector_average_le_maximal u f hu hf
    (P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))
    (c := cubeCorner Q) (R := 8 * (((n : ℝ) + 1) * s))
    (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
    (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    isOpen_ball.measurableSet (Subset.refl _) hzball
  · exact (by simpa only [cubeBallRatio, mul_assoc] using
      (volume_enlarged_cube_ball Q hs (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le)
  · exact h2
end OAI.Analysis.Fourier.SquareFunction
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.SquareEnergy ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_two_eq_energy {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
    (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖f x‖))]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem eLpNorm_vectorNorm_two_eq_energy {X I : Type*} [MeasurableSpace X]
    [Fintype I] {μ : Measure X} (v : I → X → ℂ)
    (hv : ∀ i, Measurable (v i)) (hv2 : ∀ i, MemLp (v i) 2 μ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) 2 μ =
      ENNReal.ofReal (∫ x, ∑ i, ‖v i x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)) μ :=
    (OAI.Analysis.Fourier.SquareFunction.measurable_vectorNorm v hv).aestronglyMeasurable
  have hi : Integrable (fun x ↦ ‖OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i ↦ v i x)‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq] using
      (integrable_finsetSum Finset.univ (fun i _ ↦ (hv2 i).norm.integrable_sq))
  have h2 := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [eLpNorm_two_eq_energy h2]
  simp only [Real.norm_eq_abs, sq_abs, OAI.Analysis.Fourier.SquareFunction.vectorNorm_sq]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.LittlewoodPaleyNorm ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory FourierTransform
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem continuous_dyadicAnnularConvolution {n : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Integrable f) (k : ℤ) :
    Continuous (dyadicAnnularConvolution χ k f) := by
  rw [dyadicAnnularConvolution_eq_fourierInv hχ hc hf k]
  have hm : Continuous (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) := by
    fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul (ne_of_gt (zpow_pos (by norm_num) (-k)))).comp_smul (by positivity)
  exact continuous_fourierInv_of_integrable
    ((hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hcm.mul_right)
theorem eLpNorm_dyadicAnnularConvolution_vector_two {n N : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (hf : Integrable f) (hf2 : MemLp f 2) (s : Finset ℤ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x)) 2 volume ≤
      ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have H := dyadicAnnularConvolution_L2 hχ hc hband hM hbound hf hf2
  have hv (i : s) : Measurable (dyadicAnnularConvolution χ i.val f) :=
    (continuous_dyadicAnnularConvolution hχ hc hf i.val).measurable
  have hn := eLpNorm_vectorNorm_two_eq_energy (μ := (volume : Measure (Space n)))
    (fun i : s ↦ dyadicAnnularConvolution χ i.val f) hv (fun i ↦ H.1 i.val)
  rw [hn, eLpNorm_two_eq_energy hf2]
  have he : (∫ x, ∑ i : s, ‖dyadicAnnularConvolution χ i.val f x‖ ^ 2) =
      ∫ x, ∑ k ∈ s, ‖dyadicAnnularConvolution χ k f x‖ ^ 2 := by
    congr 1
    funext x
    exact Finset.sum_coe_sort s (fun k : ℤ ↦ ‖dyadicAnnularConvolution χ k f x‖ ^ 2)
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (((2 * (N : ℝ) + 1) * M ^ 2) * ∫ x, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (H.2 s)) (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
end OAI.Analysis.Fourier.BochnerRiesz
end
end

-- === MOD: OAI.Analysis.Fourier.BochnerRiesz.VectorDilation ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz
theorem eLpNorm_dilate_vector {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    (f : Space n → H) (hf : StronglyMeasurable f) (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ f (r • x)) p (volume : Measure (Space n)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p (volume : Measure (Space n)) := by
  have hcont : Continuous (fun x : Space n ↦ r • x) := by fun_prop
  have hm : AEMeasurable (fun x : Space n ↦ r • x) (volume : Measure (Space n)) :=
    hcont.measurable.aemeasurable
  have h := (eLpNorm_map_measure (p := p) (g := f) hf.aestronglyMeasurable hm).symm
  rw [Measure.map_addHaar_smul (volume : Measure (Space n)) hr.ne'] at h
  simp only [Space, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr n))] at h
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity) _ _ _] at h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using h
end OAI.Analysis.Fourier.BochnerRiesz
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m1 : Prop := Measurable OAI.Analysis.Fourier.BochnerRiesz.timeDensity
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3
def H1 : Prop := OAI.LS_SM.m1
def H2 : Prop := OAI.LS_SM.m1 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → type_of% @OMA.S_wpc_local_smoothing_conjecture.main :=
  fun h1 h2 => h2 h1
end OMA.R_wpc_local_smoothing_conjecture_R3
end
