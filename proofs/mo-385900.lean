import OMAStatements.S_mo_385900

/-!
# Independent addition of an adapted Wiener shift gives a different law

Source: https://mathoverflow.net/questions/385900
Credit: @laurilehtinen

A positive Brownian observation halfway through the interval switches on unit
drift for the remaining half. The normalized exponential is a true martingale
by independence of future Gaussian increments. Independent addition loses
strictly positive mass from the event that the midpoint and last increment are
both nonpositive. On precisely this event the original density is one.
-/

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_385900
open scoped ENNReal NNReal

namespace WienerShift

theorem measurable_coord (t : unitInterval) : StronglyMeasurable (coord t) :=
  (continuous_eval_const t : Continuous (coord t)).stronglyMeasurable

noncomputable def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

noncomputable def ramp : Paths :=
  ⟨fun t => max ((t:ℝ) - (half:ℝ)) 0, by fun_prop⟩

noncomputable def shift (w : Paths) : Paths := if 0 < w half then ramp else 0

noncomputable def velocity (t : ℝ) (w : Paths) : ℝ :=
  if (half:ℝ) < t then (if 0 < w half then 1 else 0) else 0

noncomputable def tilt (t : unitInterval) (w : Paths) : ℝ :=
  if half ≤ t then
    if 0 < w half then Real.exp (increment half t w - ((t:ℝ) - half) / 2) else 1
  else 1

noncomputable def convolution (P : Measure Paths) : Measure Paths :=
  (P.prod (P.map shift)).map (fun p : Paths × Paths => p.1 + p.2)

noncomputable def tilted (P : Measure Paths) : Measure Paths :=
  P.withDensity (fun w => ENNReal.ofReal (tilt 1 w))

def active : Set Paths := {w | 0 < w half}

theorem evalPast {u t : unitInterval} (hut : u ≤ t) : Measurable[past t] (coord u) :=
  ((Filtration.stronglyAdapted_natural measurable_coord u).measurable).mono (past.mono hut) le_rfl

theorem activePast {t : unitInterval} (ht : half ≤ t) : MeasurableSet[past t] active :=
  measurableSet_lt measurable_const (evalPast ht)

theorem activeMeas : MeasurableSet active := past.le half _ (activePast le_rfl)

theorem shiftMeas : Measurable shift :=
  Measurable.ite activeMeas measurable_const measurable_const

theorem velocityPast (t : unitInterval) : Measurable[past t] (velocity t) := by
  change Measurable[past t] (fun w : Paths => if (half:ℝ) < (t:ℝ) then (if 0 < w half then (1:ℝ) else 0) else 0)
  by_cases h : (half:ℝ) < t
  · simpa only [velocity,if_pos h] using
      (Measurable.ite (activePast (show half ≤ t from h.le))
        (measurable_const (a:=(1:ℝ))) (measurable_const (a:=(0:ℝ))))
  · simp [h,measurable_const]

theorem cameronMartin (w : Paths) :
    MemLp (fun u => velocity u w) 2 (volume.restrict (Icc 0 1)) ∧
    ∀ t : unitInterval, shift w t = ∫ u in (0:ℝ)..(t:ℝ), velocity u w := by
  by_cases hw : 0 < w half
  · have vel : (fun u => velocity u w) = (Ioi (half:ℝ)).indicator (fun _ => (1:ℝ)) := by
      funext u; simp [velocity,hw,indicator]
    rw [vel]
    constructor
    · exact (memLp_const (1:ℝ)).indicator measurableSet_Ioi
    · intro t
      rw [intervalIntegral.integral_of_le t.property.1,setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi, sup_eq_right.mpr half.property.1,setIntegral_const,Real.volume_real_Ioc]
      simp [shift,hw,ramp]
  · simp [velocity,hw,shift]

end WienerShift
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_385900
open scoped ENNReal NNReal

namespace WienerShift

noncomputable def factor (s t : unitInterval) (w : Paths) : ℝ :=
  Real.exp (increment s t w - ((t:ℝ) - s)/2)

theorem factorPast {s t : unitInterval} (hst : s ≤ t) : Measurable[past t] (factor s t) :=
  (((evalPast (u:=t) le_rfl).sub (evalPast hst)).sub measurable_const).exp

theorem factorLaw {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P)
    {s t : unitInterval} (hst : s ≤ t) :
    Integrable (factor s t) P ∧ ∫ w, factor s t w ∂P = 1 := by
  have law := hW.law s t hst
  have mg := mgf_gaussianReal law 1
  have nonneg : 0 ≤ (t:ℝ) - s := sub_nonneg.mpr hst
  have mg' : (∫ w, Real.exp (increment s t w) ∂P) = Real.exp (((t:ℝ)-s)/2) := by
    simpa [mgf,Real.coe_toNNReal _ nonneg] using mg
  have hi : Integrable (fun w => Real.exp (increment s t w)) P := by
    have hp : 0 < mgf (increment s t) P 1 := mg.symm ▸ Real.exp_pos _
    simpa only [one_mul] using (mgf_pos_iff.mp hp)
  have fac : factor s t = (fun w => Real.exp (increment s t w) * Real.exp (-(((t:ℝ)-s)/2))) := by
    funext w; simp [factor,sub_eq_add_neg,Real.exp_add]
  rw [fac]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,mg',← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem factorProduct (a s t : unitInterval) (w : Paths) :
    factor a t w = factor a s w * factor s t w := by
  simp only [factor,increment,← Real.exp_add]; congr 1; ring

/-- The normalized Gaussian increment has mean one independently of everything
measurable at the initial time. -/
theorem integrateFactor {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P)
    {s t : unitInterval} (hst : s ≤ t) {f : Paths → ℝ} (mf : Measurable[past s] f) :
    (∫ w, f w * factor s t w ∂P) = ∫ w, f w ∂P := by
  have idInd : @IndepFun Paths Paths ℝ _ (past s) _ id (increment s t) P := by
    change Indep (MeasurableSpace.comap id (past s)) (MeasurableSpace.comap (increment s t) _) P
    rw [MeasurableSpace.comap_id]; exact hW.independent s t hst
  let g := fun x : ℝ => Real.exp (x - ((t:ℝ)-s)/2)
  have mg : Measurable g := (measurable_id.sub measurable_const).exp
  have h : IndepFun f (factor s t) P := idInd.comp mf mg
  rw [h.integral_fun_mul_eq_mul_integral (mf.mono (past.le s) le_rfl).aestronglyMeasurable
    ((factorPast hst).mono (past.le _) le_rfl).aestronglyMeasurable,(factorLaw hW hst).2,mul_one]

end WienerShift
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_385900
open scoped ENNReal NNReal Classical

namespace WienerShift

theorem tiltBefore {t : unitInterval} (ht : t ≤ half) : tilt t = fun _ => 1 := by
  funext w
  by_cases h : half ≤ t
  · obtain rfl := le_antisymm ht h; simp [tilt,increment]
  · simp [tilt,h]

theorem tiltAfter {t : unitInterval} (ht : half ≤ t) :
    tilt t = active.piecewise (factor half t) (fun _ => 1) := by
  classical
  funext w; by_cases h : 0 < w half <;> simp [tilt,ht,Set.piecewise,active,h,factor]

theorem tiltAdapted : StronglyAdapted past tilt := by
  intro t
  by_cases h : half ≤ t
  · rw [tiltAfter h]
    exact ((factorPast h).piecewise (activePast h) measurable_const).stronglyMeasurable
  · rw [tiltBefore (le_of_not_ge h)]; exact stronglyMeasurable_const

theorem tiltIntegrable {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P)
    (t : unitInterval) : Integrable (tilt t) P := by
  by_cases h : half ≤ t
  · rw [tiltAfter h]; exact Integrable.piecewise activeMeas (factorLaw hW h).1.integrableOn (integrable_const _).integrableOn
  · rw [tiltBefore (le_of_not_ge h)]; exact integrable_const _

private theorem factorSet {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P)
    {s t : unitInterval} (hs : half ≤ s) (hst : s ≤ t) {B : Set Paths}
    (hB : MeasurableSet[past s] B) :
    ∫ w in B, factor half t w ∂P = ∫ w in B, factor half s w ∂P := by
  classical
  have hB' := past.le s B hB
  rw [← integral_indicator hB',← integral_indicator hB']
  convert (integrateFactor hW hst ((factorPast hs).indicator hB)) using 1
  apply integral_congr_ae; apply ae_of_all; intro w
  by_cases h : w ∈ B <;> simp [h,factorProduct half s t w]

private theorem afterSet {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P)
    {s t : unitInterval} (hs : half ≤ s) (hst : s ≤ t) {B : Set Paths}
    (hB : MeasurableSet[past s] B) : ∫ w in B, tilt s w ∂P = ∫ w in B, tilt t w ∂P := by
  classical
  have split (u : unitInterval) (hu : half ≤ u) : tilt u =
      active.indicator (factor half u) + activeᶜ.indicator (fun _ => 1) := by
    rw [tiltAfter hu]; funext w
    by_cases hw : w ∈ active <;> simp [Set.piecewise,hw]
  rw [split s hs,split t (hs.trans hst)]
  simp only [Pi.add_apply]
  rw [integral_add (((factorLaw hW hs).1.indicator activeMeas).integrableOn)
      (((integrable_const (1:ℝ) (μ:=P)).indicator activeMeas.compl).integrableOn),
    integral_add (((factorLaw hW (hs.trans hst)).1.indicator activeMeas).integrableOn)
      (((integrable_const (1:ℝ) (μ:=P)).indicator activeMeas.compl).integrableOn),
    setIntegral_indicator activeMeas,setIntegral_indicator activeMeas]
  rw [factorSet hW hs hst (hB.inter (activePast hs))]

theorem trueMartingale {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P) :
    Martingale tilt past P := by
  refine ⟨tiltAdapted,fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (past.le s) (tiltIntegrable hW t)
    (fun _ _ _ => (tiltIntegrable hW s).integrableOn) _ (tiltAdapted s).aestronglyMeasurable
  intro B hB _
  by_cases ht : t ≤ half
  · rw [tiltBefore (hst.trans ht),tiltBefore ht]
  by_cases hs : half ≤ s
  · exact afterSet hW hs hst hB
  have sb : s ≤ half := le_of_not_ge hs
  have h := afterSet hW (s:=half) le_rfl (le_of_not_ge ht) (past.mono sb B hB)
  rwa [tiltBefore sb,← tiltBefore (t:=half) le_rfl]

theorem tiltedProbability {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P) :
    IsProbabilityMeasure (tilted P) := by
  have start := (trueMartingale hW).setIntegral_eq (show (0:unitInterval) ≤ 1 by exact bot_le) (s:=univ) MeasurableSet.univ
  have integral : (∫ w, tilt 1 w ∂P) = 1 := by
    simpa [tiltBefore (show (0:unitInterval) ≤ half from bot_le)] using start.symm
  constructor
  rw [tilted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tiltIntegrable hW 1),integral,ENNReal.ofReal_one]
  exact ae_of_all _ (fun w => by simp only [tilt]; split <;> positivity)

end WienerShift
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_385900
open scoped ENNReal NNReal Classical

namespace WienerShift

def event : Set Paths := {w | w half ≤ 0 ∧ increment half 1 w ≤ 0}

def near : Set Paths := (coord half ⁻¹' Iio 0) ∩ (increment half 1 ⁻¹' Ioo (-(1/2)) 0)

theorem incrementMeas (s t : unitInterval) : Measurable (increment s t) :=
  (measurable_coord t).measurable.sub (measurable_coord s).measurable

theorem eventMeas : MeasurableSet event :=
  (measurableSet_le (measurable_coord half).measurable measurable_const).inter
    (measurableSet_le (incrementMeas half 1) measurable_const)

theorem nearMeas : MeasurableSet near := ((measurable_coord half).measurable measurableSet_Iio).inter
  (incrementMeas half 1 measurableSet_Ioo)

private theorem openMass {P : Measure Paths} {f : Paths → ℝ} (mf : Measurable f)
    {v : ℝ≥0} (law : P.map f = gaussianReal 0 v) (hv : v ≠ 0)
    {A : Set ℝ} (hA : IsOpen A) (hn : A.Nonempty) : P (f ⁻¹' A) ≠ 0 := by
  rw [← Measure.map_apply mf hA.measurableSet,law]
  intro h; exact (hA.measure_pos volume hn).ne' (gaussianReal_absolutelyContinuous' 0 hv h)

theorem lossMass {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P) :
    (P.prod P) (near ×ˢ active) ≠ 0 := by
  have vm : (half:ℝ).toNNReal ≠ 0 := by norm_num [half]
  have vi : ((1:ℝ)-(half:ℝ)).toNNReal ≠ 0 := by norm_num [half]
  have low := openMass (measurable_coord half).measurable (hW.marginal half) vm
    (A:=Iio 0) isOpen_Iio nonempty_Iio
  have high := openMass (measurable_coord half).measurable (hW.marginal half) vm
    (A:=Ioi 0) isOpen_Ioi nonempty_Ioi
  have band := openMass (incrementMeas half 1) (hW.law half 1 le_top) vi
    (A:=Ioo (-(1/2)) 0) isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
  have split := (Indep_iff _ _ _).mp (hW.independent half 1 le_top)
    (coord half ⁻¹' Iio 0) (increment half 1 ⁻¹' Ioo (-(1/2)) 0)
    (evalPast le_rfl measurableSet_Iio) ⟨_,measurableSet_Ioo,rfl⟩
  rw [Measure.prod_prod,near,split]; exact mul_ne_zero (mul_ne_zero low band) high

theorem tiltedEvent (P : Measure Paths) : tilted P event = P event := by
  rw [tilted,withDensity_apply _ eventMeas]
  calc
    _ = ∫⁻ _ in event, (1:ℝ≥0∞) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem eventMeas] with w hw
      have closed : ¬ 0 < w half := not_lt.mpr hw.1
      simp [tilt,closed]
    _ = _ := by simp

noncomputable def addShift (p : Paths × Paths) : Paths := p.1 + shift p.2

theorem addShiftMeas : Measurable addShift := measurable_fst.add (shiftMeas.comp measurable_snd)

theorem convolutionMap (P : Measure Paths) [IsProbabilityMeasure P] :
    convolution P = (P.prod P).map addShift := by
  have pm := Measure.map_prod_map P P measurable_id shiftMeas
  rw [Measure.map_id] at pm
  change (P.prod (P.map shift)).map (fun p : Paths × Paths => p.1 + p.2) = _
  have madd : Measurable (fun p : Paths × Paths => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [pm,Measure.map_map madd (measurable_id.prodMap shiftMeas)]
  rfl

theorem shiftedEvent (p : Paths × Paths) : addShift p ∈ event ↔
    p.1 half ≤ 0 ∧ increment half 1 p.1 + (if 0 < p.2 half then (1/2:ℝ) else 0) ≤ 0 := by
  have midpoint : shift p.2 half = 0 := by
    by_cases h : 0 < p.2 half <;> simp [shift,h,ramp]
  have endpoint : shift p.2 1 = (if 0 < p.2 half then (1/2:ℝ) else 0) := by
    by_cases h : 0 < p.2 half
    · simp only [shift,if_pos h]; norm_num [ramp,half]
    · simp [shift,h]
  change (p.1 half + shift p.2 half ≤ 0 ∧ p.1 1 + shift p.2 1 - (p.1 half + shift p.2 half) ≤ 0) ↔ _
  rw [midpoint,endpoint,add_zero]; simp only [increment]; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩

theorem different {P : Measure Paths} [IsProbabilityMeasure P] (hW : Wiener P) :
    convolution P ≠ tilted P := by
  let before := event ×ˢ (univ : Set Paths)
  let after := addShift ⁻¹' event
  let loss := near ×ˢ active
  have first : after ⊆ before := by
    intro p hp
    obtain ⟨a,b⟩ := (shiftedEvent p).mp hp
    refine ⟨⟨a,?_⟩,mem_univ _⟩; split at b <;> linarith
  have second : loss ⊆ before := by
    intro p hp
    exact ⟨⟨hp.1.1.le,hp.1.2.2.le⟩,mem_univ _⟩
  have disjoint : Disjoint after loss := by
    refine disjoint_left.mpr ?_
    intro p ha hl
    have hb := ((shiftedEvent p).mp ha).2
    have on : 0 < p.2 half := hl.2
    rw [if_pos on] at hb
    have lower : -(1/2:ℝ) < increment half 1 p.1 := hl.1.2.1
    linarith
  have strict : (P.prod P) after < (P.prod P) before := calc
    _ < (P.prod P) after + (P.prod P) loss := ENNReal.lt_add_right (measure_ne_top _ _) (lossMass hW)
    _ = (P.prod P) (after ∪ loss) := (measure_union disjoint (nearMeas.prod activeMeas)).symm
    _ ≤ _ := measure_mono (union_subset first second)
  have beforeP : (P.prod P) before = P event := by simp [before]
  rw [beforeP] at strict
  intro eq
  have equal := congrArg (fun Q : Measure Paths => Q event) eq
  change convolution P event = tilted P event at equal
  rw [convolutionMap,Measure.map_apply addShiftMeas eventMeas,tiltedEvent] at equal
  exact strict.ne equal

end WienerShift
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_385900
open scoped ENNReal NNReal Classical Topology

namespace WienerShift

noncomputable def switchTerm : PredictableTerm where
  start := half
  stop := 1
  ordered := le_top
  coefficient := fun w => if 0 < w half then 1 else 0
  known := Measurable.ite (activePast (t:=half) le_rfl) measurable_const measurable_const
  bounded := ⟨1,fun w => by split <;> norm_num⟩

private theorem constantInMeasure (P : Measure Paths) (f : Paths → ℝ) :
    TendstoInMeasure P (fun _ : ℕ => f) Filter.atTop f := by
  intro ε hε; simpa [not_le.mpr hε] using
    (Filter.tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) Filter.atTop (𝓝 0))

theorem itoWitness (P : Measure Paths) :
    IsItoIntegral P velocity (simpleIntegral [switchTerm]) := by
  refine ⟨fun _ => [switchTerm],?_,fun t => constantInMeasure P _⟩
  have exactTime (w : Paths) : (∫ u in (0:ℝ)..1, (simpleVelocity [switchTerm] u w - velocity u w)^2) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr; intro u hu
        have bound : u ≤ 1 := (uIcc_of_le (zero_le_one' ℝ) ▸ hu).2
        simp [simpleVelocity,switchTerm,velocity,bound]
      _ = _ := by simp
  simp_rw [exactTime]; exact constantInMeasure P _

theorem exponentialWitness : exponential velocity (simpleIntegral [switchTerm]) = tilt := by
  funext t w
  have square (u : ℝ) : (velocity u w)^2 = velocity u w := by
    by_cases h : (half:ℝ)<u <;> by_cases q : 0 < w half <;> simp [velocity,h,q]
  rw [exponential]; simp_rw [square]; rw [← (cameronMartin w).2 t]
  have last : min t 1 = t := min_eq_left (show t ≤ (1:unitInterval) from le_top)
  by_cases h : half ≤ t
  · have hn : 0 ≤ (t:ℝ) - half := sub_nonneg.mpr h
    by_cases hw : 0 < w half <;>
      simp [simpleIntegral,switchTerm,last,tilt,increment,h,hw,shift,ramp,max_eq_left hn,min_eq_right h]
  · have hn : (t:ℝ) - half ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
    by_cases hw : 0 < w half <;>
      simp [simpleIntegral,switchTerm,last,tilt,h,hw,shift,ramp,max_eq_right hn,min_eq_left (le_of_not_ge h)]

theorem shiftPast (t : unitInterval) : Measurable[past t] (fun w : Paths => shift w t) := by
  by_cases h : half ≤ t
  · have e : (fun w : Paths => shift w t) = fun w => if 0 < w half then ramp t else 0 := by
      funext w; by_cases q : 0 < w half <;> simp [shift,q]
    rw [e]; exact Measurable.ite (activePast h) measurable_const measurable_const
  · have e : (fun w : Paths => shift w t) = fun _ => 0 := by
      funext w; by_cases q : 0 < w half <;> simp [shift,q,ramp,max_eq_right (sub_nonpos.mpr (show (t:ℝ) ≤ half from le_of_not_ge h))]
    rw [e]; exact measurable_const

theorem jointVelocity : Measurable (fun z : ℝ × Paths => velocity z.1 z.2) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (Measurable.ite (measurable_snd activeMeas) measurable_const measurable_const) measurable_const

theorem solution : type_of% @OMA.S_mo_385900.main := by
  intro P _ hW
  refine ⟨shift,velocity,simpleIntegral [switchTerm],shiftMeas,shiftPast,jointVelocity,velocityPast,
    ae_of_all _ cameronMartin,itoWitness P,?_⟩
  rw [exponentialWitness]
  exact ⟨trueMartingale hW,tiltedProbability hW,different hW⟩

end WienerShift
end

theorem OMA.solution : type_of% @OMA.S_mo_385900.main := WienerShift.solution
