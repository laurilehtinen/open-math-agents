import Mathlib

/-!
# Independent convolution with the law of an adapted Wiener shift

Source: https://mathoverflow.net/questions/385900
Credit: @laurilehtinen

The question asks for equality or a disproof. The statement expresses its
negative answer by quantifying over the shift, its velocity and its Brownian
stochastic integral. One counterexample on [0,1] disproves the assertion for
general time horizons. For locally square-integrable velocities we use the
standard definition by convergence in probability of elementary predictable sums.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_385900

abbrev Paths := C(unitInterval, ℝ)

instance instPaths : MeasurableSpace Paths := borel Paths
instance instBorelPaths : BorelSpace Paths := ⟨rfl⟩

def coord (t : unitInterval) (w : Paths) : ℝ := w t

noncomputable def past : Filtration unitInterval (inferInstance : MeasurableSpace Paths) :=
  Filtration.natural coord (fun t =>
    (continuous_eval_const t : Continuous (coord t)).stronglyMeasurable)

def increment (s t : unitInterval) (w : Paths) : ℝ := w t - w s

/-- The canonical process has centered Gaussian coordinates, stationary Gaussian
increments, and future increments independent of its natural past. -/
structure Wiener (P : Measure Paths) : Prop where
  marginal : ∀ t : unitInterval, P.map (coord t) = gaussianReal 0 (t : ℝ).toNNReal
  law : ∀ s t : unitInterval, s ≤ t →
    P.map (increment s t) = gaussianReal 0 ((t:ℝ) - s).toNNReal
  independent : ∀ s t : unitInterval, s ≤ t →
    Indep (past s) (MeasurableSpace.comap (increment s t) inferInstance) P

/-- One bounded predictable term on a deterministic time interval. -/
structure PredictableTerm where
  start : unitInterval
  stop : unitInterval
  ordered : start ≤ stop
  coefficient : Paths → ℝ
  known : Measurable[past start] coefficient
  bounded : ∃ K : ℝ, ∀ w, |coefficient w| ≤ K

noncomputable def simpleVelocity (terms : List PredictableTerm) (u : ℝ) (w : Paths) : ℝ :=
  (terms.map fun a => if (a.start:ℝ) < u ∧ u ≤ (a.stop:ℝ) then a.coefficient w else 0).sum

noncomputable def simpleIntegral (terms : List PredictableTerm) (t : unitInterval) (w : Paths) : ℝ :=
  (terms.map fun a => a.coefficient w * (w (min t a.stop) - w (min t a.start))).sum

/-- Brownian integration of a locally square-integrable velocity. Elementary
predictable velocities approximate it in the pathwise L² norm in probability,
and their Itô sums converge in probability at each time. -/
def IsItoIntegral (P : Measure Paths) (v : ℝ → Paths → ℝ) (J : unitInterval → Paths → ℝ) : Prop :=
  ∃ approximants : ℕ → List PredictableTerm,
    TendstoInMeasure P (fun n w => ∫ u in (0:ℝ)..1, (simpleVelocity (approximants n) u w - v u w)^2)
      Filter.atTop (fun _ => 0) ∧
    ∀ t, TendstoInMeasure P (fun n => simpleIntegral (approximants n) t) Filter.atTop (J t)

noncomputable def exponential (v : ℝ → Paths → ℝ) (J : unitInterval → Paths → ℝ)
    (t : unitInterval) (w : Paths) : ℝ :=
  Real.exp (J t w - (∫ u in (0:ℝ)..(t:ℝ), (v u w)^2) / 2)

noncomputable def independentSum (P : Measure Paths) (H : Paths → Paths) : Measure Paths :=
  (P.prod (P.map H)).map (fun p : Paths × Paths => p.1 + p.2)

noncomputable def weighted (P : Measure Paths) (M : unitInterval → Paths → ℝ) : Measure Paths :=
  P.withDensity (fun w => ENNReal.ofReal (M 1 w))

/-- Even when the exponential is a true martingale, independently adding a
shift with the correct law need not yield the Girsanov measure. -/
theorem main : ∀ (P : Measure Paths) [IsProbabilityMeasure P], Wiener P →
    ∃ (H : Paths → Paths) (v : ℝ → Paths → ℝ) (J : unitInterval → Paths → ℝ),
      Measurable H ∧ (∀ t : unitInterval, Measurable[past t] (fun w => H w t)) ∧
      Measurable (fun z : ℝ × Paths => v z.1 z.2) ∧
      (∀ t : unitInterval, Measurable[past t] (v t)) ∧
      (∀ᵐ w ∂P, MemLp (fun u => v u w) 2 (volume.restrict (Icc 0 1)) ∧
        ∀ t : unitInterval, H w t = ∫ u in (0:ℝ)..(t:ℝ), v u w) ∧
      IsItoIntegral P v J ∧ Martingale (exponential v J) past P ∧
      IsProbabilityMeasure (weighted P (exponential v J)) ∧ independentSum P H ≠ weighted P (exponential v J) := by
  sorry

end OMA.S_mo_385900
