import OMAStatements.S_mo_314747

open MeasureTheory Filter Topology NumberField
open scoped NumberField Classical Matrix BigOperators Pointwise

namespace MO314747


def IsArchFactor (f : ℝ → ℝ) : Prop :=
  f = OMA.S_mo_314747.realKernel ∨ f = OMA.S_mo_314747.complexKernel

lemma isArchFactor_continuous {f : ℝ → ℝ} (hf : IsArchFactor f) : Continuous f := by
  rcases hf with rfl | rfl
  · unfold OMA.S_mo_314747.realKernel; fun_prop
  · unfold OMA.S_mo_314747.complexKernel; fun_prop

lemma isArchFactor_pos {f : ℝ → ℝ} (hf : IsArchFactor f) (x : ℝ) : 0 < f x := by
  rcases hf with rfl | rfl
  · unfold OMA.S_mo_314747.realKernel; positivity
  · unfold OMA.S_mo_314747.complexKernel; positivity

lemma isArchFactor_le_exp_neg_max {f : ℝ → ℝ} (hf : IsArchFactor f) (t : ℝ) :
    f (Real.exp t) ≤ 2 * Real.exp (-Real.pi * max t 0) := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
    have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hexp_ge : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    rcases hf with rfl | rfl
    · unfold OMA.S_mo_314747.realKernel
      have hsq : t ≤ (Real.exp t) ^ 2 := by nlinarith
      have harg : -Real.pi * (Real.exp t) ^ 2 ≤ -Real.pi * t := by nlinarith [Real.pi_pos]
      gcongr
    · unfold OMA.S_mo_314747.complexKernel
      have harg : -(2 * Real.pi) * Real.exp t ≤ -Real.pi * t := by nlinarith [Real.pi_pos]
      gcongr
  · push Not at ht
    rw [max_eq_right ht.le, mul_zero, Real.exp_zero, mul_one]
    rcases hf with rfl | rfl
    · unfold OMA.S_mo_314747.realKernel
      have h1 : Real.exp (-Real.pi * (Real.exp t) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (Real.exp t)])
      linarith
    · unfold OMA.S_mo_314747.complexKernel
      have h1 : Real.exp (-(2 * Real.pi) * Real.exp t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, Real.exp_pos t])
      linarith

lemma two_mul_max_zero (x : ℝ) : 2 * max x 0 = x + |x| := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring

lemma integrable_exp_neg_abs (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 :=
    (Set.Iic_union_Ioi (a := (0 : ℝ))).symm
  rw [← integrableOn_univ, hunion, integrableOn_union]
  constructor
  · have hpos : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hpos_ici : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ici 0) volume :=
      hpos.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
    have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-c * (-x))) (Set.Iic 0) volume := by
      have hneg := hpos_ici.comp_neg
      simpa using hneg
    refine hcomp.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]
  · have hpos : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

lemma integrable_prod_exp_neg_abs {m : ℕ} (c : ℝ) (hc : 0 < c) :
    Integrable (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-c * |u i|)) volume := by
  induction m with
  | zero =>
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ < ⊤ := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨hvol⟩
    simp
  | succ m ih =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
        (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      simpa [MeasureTheory.volume_pi] using
        (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0)
    have hprod : Integrable
        (fun p : ℝ × (Fin m → ℝ) =>
          Real.exp (-c * |p.1|) * ∏ i : Fin m, Real.exp (-c * |p.2 i|))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (integrable_exp_neg_abs c hc).mul_prod ih
    have hback := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mpr hprod
    refine hback.congr (Eventually.of_forall fun u => ?_)
    have h1 : ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).1 = u 0 := rfl
    have h2 : ∀ i : Fin m,
        ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).2 i = u i.succ := fun i => by
      change u (Fin.succAbove 0 i) = u i.succ
      rw [Fin.succAbove_zero]
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, h1, h2, Fin.prod_univ_succ]

lemma archProd_bound {m : ℕ} (fs : Fin m → ℝ → ℝ) (flast : ℝ → ℝ)
    (hfs : ∀ i, IsArchFactor (fs i)) (hlast : IsArchFactor flast) (s : ℝ) (u : Fin m → ℝ) :
    (∏ i : Fin m, fs i (Real.exp (u i))) * flast (Real.exp (s - ∑ i : Fin m, u i)) ≤
      (2 : ℝ) ^ (m + 1) * Real.exp (-(Real.pi / 2) * s) *
        ∏ i : Fin m, Real.exp (-(Real.pi / 2) * |u i|) := by
  have h1 : (∏ i : Fin m, fs i (Real.exp (u i))) ≤
      ∏ i : Fin m, (2 * Real.exp (-Real.pi * max (u i) 0)) :=
    Finset.prod_le_prod (fun i _ => (isArchFactor_pos (hfs i) _).le)
      (fun i _ => isArchFactor_le_exp_neg_max (hfs i) (u i))
  have h2 : flast (Real.exp (s - ∑ i : Fin m, u i)) ≤
      2 * Real.exp (-Real.pi * max (s - ∑ i : Fin m, u i) 0) :=
    isArchFactor_le_exp_neg_max hlast _
  have h3 := mul_le_mul h1 h2 (isArchFactor_pos hlast _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have hsum_max :
      (s + ∑ i : Fin m, |u i|) / 2 ≤
        (∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0 := by
    have hsum2 :
        2 * ((∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0) =
          s + (∑ i : Fin m, |u i|) + |s - ∑ i : Fin m, u i| := by
      rw [mul_add, Finset.mul_sum]
      simp_rw [two_mul_max_zero]
      rw [Finset.sum_add_distrib]
      ring
    have habs : 0 ≤ |s - ∑ i : Fin m, u i| := abs_nonneg _
    linarith
  have hexp_bound :
      Real.exp (-Real.pi * ((∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0)) ≤
        Real.exp (-(Real.pi / 2) * s) * ∏ i : Fin m, Real.exp (-(Real.pi / 2) * |u i|) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hprod_eq :
      (∏ i : Fin m, (2 * Real.exp (-Real.pi * max (u i) 0))) *
        (2 * Real.exp (-Real.pi * max (s - ∑ i : Fin m, u i) 0)) =
      (2 : ℝ) ^ (m + 1) *
        Real.exp (-Real.pi * ((∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
    calc
      (2 : ℝ) ^ m * Real.exp (-Real.pi * ∑ i : Fin m, max (u i) 0) *
          (2 * Real.exp (-Real.pi * max (s - ∑ i : Fin m, u i) 0))
        = ((2 : ℝ) ^ m * 2) *
            (Real.exp (-Real.pi * ∑ i : Fin m, max (u i) 0) *
              Real.exp (-Real.pi * max (s - ∑ i : Fin m, u i) 0)) := by ring
      _ = (2 : ℝ) ^ (m + 1) *
            Real.exp (-Real.pi * ((∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0)) := by
          rw [← pow_succ, ← Real.exp_add]
          congr 2
          ring
  calc
    (∏ i : Fin m, fs i (Real.exp (u i))) * flast (Real.exp (s - ∑ i : Fin m, u i))
      ≤ (∏ i : Fin m, (2 * Real.exp (-Real.pi * max (u i) 0))) *
          (2 * Real.exp (-Real.pi * max (s - ∑ i : Fin m, u i) 0)) := h3
    _ = (2 : ℝ) ^ (m + 1) *
          Real.exp (-Real.pi * ((∑ i : Fin m, max (u i) 0) + max (s - ∑ i : Fin m, u i) 0)) :=
        hprod_eq
    _ ≤ (2 : ℝ) ^ (m + 1) *
          (Real.exp (-(Real.pi / 2) * s) * ∏ i : Fin m, Real.exp (-(Real.pi / 2) * |u i|)) := by
        gcongr
    _ = _ := by ring

lemma integrable_archProd {m : ℕ} (fs : Fin m → ℝ → ℝ) (flast : ℝ → ℝ)
    (hfs : ∀ i, IsArchFactor (fs i)) (hlast : IsArchFactor flast) (s : ℝ) :
    Integrable (fun u : Fin m → ℝ =>
      (∏ i : Fin m, fs i (Real.exp (u i))) * flast (Real.exp (s - ∑ i : Fin m, u i))) volume := by
  have hdom : Integrable (fun u : Fin m → ℝ =>
      (2 : ℝ) ^ (m + 1) * Real.exp (-(Real.pi / 2) * s) *
        ∏ i : Fin m, Real.exp (-(Real.pi / 2) * |u i|)) volume :=
    (integrable_prod_exp_neg_abs (Real.pi / 2) (by positivity)).const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
  · have hcont : Continuous (fun u : Fin m → ℝ =>
        (∏ i : Fin m, fs i (Real.exp (u i))) * flast (Real.exp (s - ∑ i : Fin m, u i))) := by
      have hc1 : Continuous (fun u : Fin m → ℝ => ∏ i : Fin m, fs i (Real.exp (u i))) :=
        continuous_finsetProd _ fun i _ =>
          (isArchFactor_continuous (hfs i)).comp (Real.continuous_exp.comp (continuous_apply i))
      have hc2 : Continuous (fun u : Fin m → ℝ => flast (Real.exp (s - ∑ i : Fin m, u i))) :=
        (isArchFactor_continuous hlast).comp
          (Real.continuous_exp.comp (continuous_const.sub
            (continuous_finsetSum _ fun i _ => continuous_apply i)))
      exact hc1.mul hc2
    exact hcont.aestronglyMeasurable
  · have hnn : 0 ≤ (∏ i : Fin m, fs i (Real.exp (u i))) *
        flast (Real.exp (s - ∑ i : Fin m, u i)) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => (isArchFactor_pos (hfs i) _).le)
        (isArchFactor_pos hlast _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact archProd_bound fs flast hfs hlast s u

lemma multiplicativeConvolution_eq_integral_exp (f g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_314747.multiplicativeConvolution f g a =
      ∫ u : ℝ, f (Real.exp u) * g (Real.exp (Real.log a - u)) := by
  unfold OMA.S_mo_314747.multiplicativeConvolution
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn, MeasureTheory.setIntegral_univ]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  rw [smul_eq_mul, abs_of_pos hexp_pos, Real.exp_sub, Real.exp_log ha]
  field_simp

lemma convolve_eq_integral_fin :
    ∀ (m : ℕ) (fs : Fin m → ℝ → ℝ) (flast : ℝ → ℝ),
      (∀ i, IsArchFactor (fs i)) → IsArchFactor flast →
      ∀ {a : ℝ}, 0 < a →
        OMA.S_mo_314747.convolve (List.ofFn fs ++ [flast]) a =
          ∫ u : Fin m → ℝ,
            (∏ i : Fin m, fs i (Real.exp (u i))) *
              flast (Real.exp (Real.log a - ∑ i : Fin m, u i)) := by
  intro m
  induction m with
  | zero =>
    intro fs flast _ _ a ha
    simp only [List.ofFn_zero, List.nil_append, OMA.S_mo_314747.convolve, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_empty, one_mul, sub_zero, Real.exp_log ha]
    rw [MeasureTheory.integral_const, Measure.real]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]
      simp
    simp [hvol]
  | succ m ih =>
    intro fs flast hfs hlast a ha
    have hcons : List.ofFn fs ++ [flast] =
        fs 0 :: (List.ofFn (fun i : Fin m => fs i.succ) ++ [flast]) := by
      rw [List.ofFn_succ, List.cons_append]
    have hne : List.ofFn (fun i : Fin m => fs i.succ) ++ [flast] ≠ [] := by simp
    obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
    rw [hcons, hgs]
    change OMA.S_mo_314747.multiplicativeConvolution (fs 0)
      (OMA.S_mo_314747.convolve (g :: gs)) a = _
    rw [← hgs, multiplicativeConvolution_eq_integral_exp _ _ ha]
    have hinner : ∀ x : ℝ,
        OMA.S_mo_314747.convolve (List.ofFn (fun i : Fin m => fs i.succ) ++ [flast])
          (Real.exp (Real.log a - x)) =
        ∫ v : Fin m → ℝ,
          (∏ i : Fin m, fs i.succ (Real.exp (v i))) *
            flast (Real.exp (Real.log a - x - ∑ i : Fin m, v i)) := by
      intro x
      rw [ih (fun i => fs i.succ) flast (fun i => hfs i.succ) hlast (Real.exp_pos _),
        Real.log_exp]
    simp_rw [hinner, ← MeasureTheory.integral_const_mul]
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
        (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      simpa [MeasureTheory.volume_pi] using
        (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0)
    have hInt : Integrable (fun u : Fin (m + 1) → ℝ =>
        (∏ i : Fin (m + 1), fs i (Real.exp (u i))) *
          flast (Real.exp (Real.log a - ∑ i : Fin (m + 1), u i))) volume :=
      integrable_archProd fs flast hfs hlast (Real.log a)
    have hIntProd : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        fs 0 (Real.exp p.1) *
          ((∏ i : Fin m, fs i.succ (Real.exp (p.2 i))) *
            flast (Real.exp (Real.log a - p.1 - ∑ i : Fin m, p.2 i))))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding]
      refine hInt.congr (Eventually.of_forall fun u => ?_)
      have h1 : ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).1 = u 0 := rfl
      have h2 : ∀ i : Fin m,
          ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).2 i = u i.succ := fun i => by
        change u (Fin.succAbove 0 i) = u i.succ
        rw [Fin.succAbove_zero]
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, h1, h2,
        Fin.prod_univ_succ, Fin.sum_univ_succ]
      rw [mul_assoc, sub_sub]
    rw [← MeasureTheory.integral_prod _ hIntProd, ← hmp.integral_comp']
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h1 : ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).1 = u 0 := rfl
    have h2 : ∀ i : Fin m,
        ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) 0).symm u).2 i = u i.succ := fun i => by
      change u (Fin.succAbove 0 i) = u i.succ
      rw [Fin.succAbove_zero]
    simp only [MeasurableEquiv.piFinSuccAbove_apply, h1, h2, Fin.prod_univ_succ, Fin.sum_univ_succ]
    rw [mul_assoc, sub_sub]

/-- Linear involution swapping coordinate `k` with `-∑ j, u j` in `Fin m → ℝ`. -/
noncomputable def hyperplaneSwap {m : ℕ} (k : Fin m) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun u i := if i = k then -(∑ j : Fin m, u j) else u i
  invFun v i := if i = k then -(∑ j : Fin m, v j) else v i
  map_add' u v := by
    ext i
    by_cases hi : i = k
    · simp only [hi, ↓reduceIte, Pi.add_apply, Finset.sum_add_distrib]; ring
    · simp [hi]
  map_smul' c u := by
    ext i; by_cases hi : i = k <;> simp [hi, Finset.mul_sum]
  left_inv u := by
    ext i
    by_cases hi : i = k
    · subst hi
      simp only [↓reduceIte]
      have hsum : (∑ j : Fin m, if j = i then -(∑ r : Fin m, u r) else u j) = -u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have herase : (∑ x ∈ Finset.univ.erase i, if x = i then -(∑ r : Fin m, u r) else u x) =
            ∑ x ∈ Finset.univ.erase i, u x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [(Finset.mem_erase.mp hx).1]
        rw [herase]
        have htot : u i + ∑ x ∈ Finset.univ.erase i, u x = ∑ r : Fin m, u r :=
          Finset.add_sum_erase _ _ (Finset.mem_univ i)
        linarith
      rw [hsum, neg_neg]
    · simp [hi]
  right_inv v := by
    ext i
    by_cases hi : i = k
    · subst hi
      simp only [↓reduceIte]
      have hsum : (∑ j : Fin m, if j = i then -(∑ r : Fin m, v r) else v j) = -v i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have herase : (∑ x ∈ Finset.univ.erase i, if x = i then -(∑ r : Fin m, v r) else v x) =
            ∑ x ∈ Finset.univ.erase i, v x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [(Finset.mem_erase.mp hx).1]
        rw [herase]
        have htot : v i + ∑ x ∈ Finset.univ.erase i, v x = ∑ r : Fin m, v r :=
          Finset.add_sum_erase _ _ (Finset.mem_univ i)
        linarith
      rw [hsum, neg_neg]
    · simp [hi]

lemma det_hyperplaneSwap {m : ℕ} (k : Fin m) :
    |LinearMap.det (hyperplaneSwap k).toLinearMap| = 1 := by
  have hsq : (hyperplaneSwap k).toLinearMap ∘ₗ (hyperplaneSwap k).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun u => ?_
    change hyperplaneSwap k (hyperplaneSwap k u) = u
    exact (hyperplaneSwap k).left_inv u
  have hdet_sq : (LinearMap.det (hyperplaneSwap k).toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hsq, LinearMap.det_id]
  rcases sq_eq_one_iff.mp hdet_sq with h1 | h2
  · rw [h1, abs_one]
  · rw [h2, abs_neg, abs_one]

lemma measurePreserving_linearEquiv_of_abs_det_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) (hdet : |LinearMap.det L.toLinearMap| = 1) :
    MeasurePreserving L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      (volume : Measure E) (volume : Measure E) := by
  refine ⟨L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurable hs]
  have hpre : L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv ⁻¹' s =
      L.symm.toLinearMap '' s := by
    ext x
    simp [Set.mem_image, LinearEquiv.symm_apply_eq]
  rw [hpre, Measure.addHaar_image_linearMap]
  have hdet_symm : |LinearMap.det L.symm.toLinearMap| = 1 := by
    have hmul : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : L.toLinearMap ∘ₗ L.symm.toLinearMap = LinearMap.id := by
        refine LinearMap.ext fun x => ?_; simp
      rw [this, LinearMap.det_id]
    have habs : |LinearMap.det L.toLinearMap| * |LinearMap.det L.symm.toLinearMap| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    rw [hdet, one_mul] at habs
    exact habs
  rw [hdet_symm, ENNReal.ofReal_one, one_mul]

/-- The real or complex archimedean kernel attached to an infinite place `w`. -/
noncomputable def placeKernel {K : Type*} [Field K] (w : NumberField.InfinitePlace K) : ℝ → ℝ :=
  if w.IsReal then OMA.S_mo_314747.realKernel else OMA.S_mo_314747.complexKernel

lemma isArchFactor_placeKernel {K : Type*} [Field K] (w : NumberField.InfinitePlace K) :
    IsArchFactor (placeKernel w) := by
  unfold placeKernel IsArchFactor
  split_ifs <;> simp

/-- Full log-coordinates on `InfinitePlace K` summing to `Real.log a`, parametrized by `logSpace K`. -/
noncomputable def fullCoord (K : Type*) [Field K] [NumberField K] (a : ℝ)
    (u : NumberField.Units.dirichletUnitTheorem.logSpace K)
    (w : NumberField.InfinitePlace K) : ℝ :=
  if hw : w = NumberField.Units.dirichletUnitTheorem.w₀ then
    Real.log a - ∑ v : { v : NumberField.InfinitePlace K //
      v ≠ NumberField.Units.dirichletUnitTheorem.w₀ }, u v
  else
    u ⟨w, hw⟩

lemma sum_fullCoord (K : Type*) [Field K] [NumberField K] (a : ℝ)
    (u : NumberField.Units.dirichletUnitTheorem.logSpace K) :
    ∑ w : NumberField.InfinitePlace K, fullCoord K a u w = Real.log a := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
  have h1 : fullCoord K a u w₀ =
      Real.log a - ∑ v : { v : NumberField.InfinitePlace K // v ≠ w₀ }, u v := by
    simp [fullCoord, w₀]
  have h2 : (∑ w ∈ Finset.univ.erase w₀, fullCoord K a u w) =
      ∑ v : { v : NumberField.InfinitePlace K // v ≠ w₀ }, u v := by
    symm
    refine Finset.sum_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
      (fun v₁ _ v₂ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ => ?_)
    simp [fullCoord, w₀, v.2]
  rw [h1, h2]
  ring

lemma archKernel_eq_integral_logSpace (K : Type*) [Field K] [NumberField K] {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_314747.archKernel K a =
      ∫ u : NumberField.Units.dirichletUnitTheorem.logSpace K,
        ∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K a u w)) := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  let r₁ := NumberField.InfinitePlace.nrRealPlaces K
  let r₂ := NumberField.InfinitePlace.nrComplexPlaces K
  have hcard_inf : Fintype.card (NumberField.InfinitePlace K) = r₁ + r₂ := by
    have hdisj : Disjoint (Finset.univ.filter fun w : NumberField.InfinitePlace K => w.IsReal)
        (Finset.univ.filter fun w : NumberField.InfinitePlace K => w.IsComplex) := by
      rw [Finset.disjoint_filter]
      intro w _ hr hc
      exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hc hr
    have hunion : (Finset.univ.filter fun w : NumberField.InfinitePlace K => w.IsReal) ∪
        (Finset.univ.filter fun w : NumberField.InfinitePlace K => w.IsComplex) = Finset.univ := by
      ext w
      simp [NumberField.InfinitePlace.isReal_or_isComplex]
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
  have hpos_r : 0 < r₁ + r₂ := by
    rw [← hcard_inf]
    exact Fintype.card_pos_iff.mpr ⟨w₀⟩
  set m := r₁ + r₂ - 1 with hm_def
  have hm1 : m + 1 = r₁ + r₂ := Nat.sub_add_cancel hpos_r
  let eReal : Fin r₁ ≃ { w : NumberField.InfinitePlace K // w.IsReal } :=
    (Fintype.equivFin _).symm
  let eComp : Fin r₂ ≃ { w : NumberField.InfinitePlace K // w.IsComplex } :=
    (Fintype.equivFin _).symm
  let eSum : Fin r₁ ⊕ Fin r₂ ≃ NumberField.InfinitePlace K :=
    (Equiv.sumCongr eReal eComp).trans
      { toFun := fun s => Sum.elim Subtype.val Subtype.val s
        invFun := fun w => if hw : w.IsReal then Sum.inl ⟨w, hw⟩
          else Sum.inr ⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
        left_inv := fun s => by
          rcases s with ⟨w, hw⟩ | ⟨w, hw⟩
          · simp [hw]
          · have hnr : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw
            simp [hnr]
        right_inv := fun w => by
          by_cases hw : w.IsReal <;> simp [hw] }
  let eFin : Fin (m + 1) ≃ NumberField.InfinitePlace K :=
    (finCongr hm1).trans (finSumFinEquiv.symm.trans eSum)
  let fs : Fin m → ℝ → ℝ := fun i => placeKernel (eFin i.castSucc)
  let flast : ℝ → ℝ := placeKernel (eFin (Fin.last m))
  have hlist :
      List.replicate r₁ OMA.S_mo_314747.realKernel ++
        List.replicate r₂ OMA.S_mo_314747.complexKernel =
      List.ofFn fs ++ [flast] := by
    have hlen1 : (List.replicate r₁ OMA.S_mo_314747.realKernel ++
        List.replicate r₂ OMA.S_mo_314747.complexKernel).length = m + 1 := by
      simp [hm1]
    have hlen2 : (List.ofFn fs ++ [flast]).length = m + 1 := by simp
    refine List.ext_getElem (by rw [hlen1, hlen2]) fun i h1 h2 => ?_
    have hi : i < m + 1 := by omega
    have hrhs : (List.ofFn fs ++ [flast])[i]'h2 = placeKernel (eFin ⟨i, hi⟩) := by
      by_cases hil : i < m
      · rw [List.getElem_append_left (by simp [hil]), List.getElem_ofFn]
        rfl
      · have heq : i = m := by omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp [flast, Fin.last]
    rw [hrhs]
    have hlhs : (List.replicate r₁ OMA.S_mo_314747.realKernel ++
        List.replicate r₂ OMA.S_mo_314747.complexKernel)[i]'h1 =
        if i < r₁ then OMA.S_mo_314747.realKernel else OMA.S_mo_314747.complexKernel := by
      by_cases hir : i < r₁
      · rw [List.getElem_append_left (by simp [hir]), List.getElem_replicate]
        simp [hir]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [hir]
    rw [hlhs]
    have hreal_iff : (eFin ⟨i, hi⟩).IsReal ↔ i < r₁ := by
      simp only [eFin, Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
      by_cases hir : i < r₁
      · have hcast : (⟨i, by omega⟩ : Fin (r₁ + r₂)) = finSumFinEquiv (Sum.inl ⟨i, hir⟩) := by
          ext; simp [finSumFinEquiv_apply_left]
        rw [hcast, Equiv.symm_apply_apply]
        simp [eSum, hir, (eReal ⟨i, hir⟩).2]
      · have hir2 : i - r₁ < r₂ := by omega
        have hcast : (⟨i, by omega⟩ : Fin (r₁ + r₂)) = finSumFinEquiv (Sum.inr ⟨i - r₁, hir2⟩) := by
          ext; simp [finSumFinEquiv_apply_right]; omega
        rw [hcast, Equiv.symm_apply_apply]
        have hcomp : (eComp ⟨i - r₁, hir2⟩).1.IsComplex := (eComp ⟨i - r₁, hir2⟩).2
        have hnr : ¬ (eComp ⟨i - r₁, hir2⟩).1.IsReal :=
          NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hcomp
        simp [eSum, hir, hnr]
    unfold placeKernel
    by_cases hir : i < r₁
    · rw [if_pos hir, if_pos (hreal_iff.mpr hir)]
    · rw [if_neg hir, if_neg (mt hreal_iff.mp hir)]
  unfold OMA.S_mo_314747.archKernel
  rw [hlist, convolve_eq_integral_fin m fs flast (fun i => isArchFactor_placeKernel _)
    (isArchFactor_placeKernel _) ha]
  let i₀ : Fin (m + 1) := eFin.symm w₀
  have hcard_rem : Fintype.card { w : NumberField.InfinitePlace K // w ≠ w₀ } = m := by
    have h1 := Fintype.card_subtype_compl (fun w : NumberField.InfinitePlace K => w = w₀)
    have h2 : Fintype.card { w : NumberField.InfinitePlace K // w = w₀ } = 1 :=
      Fintype.card_unique
    rw [hcard_inf, h2] at h1
    omega
  have htransfer : ∀ (g : Fin m → { w : NumberField.InfinitePlace K // w ≠ w₀ }),
      Function.Injective g →
      (∫ u : Fin m → ℝ,
        (∏ i : Fin m, placeKernel (g i).1 (Real.exp (u i))) *
          placeKernel w₀ (Real.exp (Real.log a - ∑ i : Fin m, u i))) =
      ∫ u : NumberField.Units.dirichletUnitTheorem.logSpace K,
        ∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K a u w)) := by
    intro g hg_inj
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard_rem]⟩
    let eRem : Fin m ≃ { w : NumberField.InfinitePlace K // w ≠ w₀ } := Equiv.ofBijective g hg_bij
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem)
        (volume : Measure (Fin m → ℝ))
        (volume : Measure (NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
      simpa [MeasureTheory.volume_pi] using
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eRem)
    rw [← hmp.integral_comp']
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hpi_eval : ∀ v : { w : NumberField.InfinitePlace K // w ≠ w₀ },
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem u) v = u (eRem.symm v) := fun v => by
      change (Equiv.piCongrLeft (fun _ => ℝ) eRem u) v = u (eRem.symm v)
      have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eRem u (eRem.symm v)
      simpa using h
    have hsum_eq :
        (∑ v : { w : NumberField.InfinitePlace K // w ≠ w₀ },
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem u) v) =
        ∑ i : Fin m, u i := by
      simp_rw [hpi_eval]
      exact Fintype.sum_equiv eRem.symm _ _ fun _ => rfl
    have hprod_eq :
        (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K a
            (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem u) w))) =
        placeKernel w₀ (Real.exp (Real.log a - ∑ i : Fin m, u i)) *
          ∏ i : Fin m, placeKernel (g i).1 (Real.exp (u i)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
      congr 1
      · unfold fullCoord
        rw [dif_pos rfl, hsum_eq]
      · refine Finset.prod_bij (fun w hw => eRem.symm ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ hw₁ w₂ hw₂ h => by
            have h1 := eRem.symm.injective h
            exact congrArg Subtype.val h1)
          (fun i _ => ⟨(g i).1, Finset.mem_erase.mpr ⟨(g i).2, Finset.mem_univ _⟩, by
            change eRem.symm (eRem i) = i
            exact eRem.symm_apply_apply i⟩)
          (fun w hw => ?_)
        have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
        have hgi : (g (eRem.symm ⟨w, hne⟩)).1 = w := by
          change (eRem (eRem.symm ⟨w, hne⟩)).1 = w
          simp
        rw [hgi]
        unfold fullCoord
        rw [dif_neg hne, hpi_eval]
    rw [hprod_eq, mul_comm]
  by_cases hlast_eq : i₀ = Fin.last m
  · have hw0 : eFin (Fin.last m) = w₀ := by rw [← hlast_eq, Equiv.apply_symm_apply]
    let g : Fin m → { w : NumberField.InfinitePlace K // w ≠ w₀ } := fun i =>
      ⟨eFin i.castSucc, fun h => by
        have h1 : i.castSucc = Fin.last m := eFin.injective (h.trans hw0.symm)
        exact Fin.castSucc_ne_last i h1⟩
    have hg_inj : Function.Injective g := fun i j h => by
      have h1 : eFin i.castSucc = eFin j.castSucc := congrArg Subtype.val h
      exact Fin.castSucc_injective m (eFin.injective h1)
    have hgoal := htransfer g hg_inj
    simpa [fs, flast, g, hw0] using hgoal
  · have hi0_lt : i₀.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) (by
      intro h; apply hlast_eq; ext; exact h)
    let k : Fin m := ⟨i₀.val, hi0_lt⟩
    have hk_eq : k.castSucc = i₀ := by ext; rfl
    have hek : eFin k.castSucc = w₀ := by rw [hk_eq, Equiv.apply_symm_apply]
    let shift : Fin m → ℝ := Pi.single (M := fun _ : Fin m => ℝ) k (Real.log a)
    have htrans := MeasureTheory.integral_add_right_eq_self
      (μ := (volume : Measure (Fin m → ℝ)))
      (fun v : Fin m → ℝ =>
        (∏ i : Fin m, placeKernel (eFin i.castSucc) (Real.exp (v i))) *
          placeKernel (eFin (Fin.last m)) (Real.exp (Real.log a - ∑ i : Fin m, v i)))
      shift
    have hmp_swap := measurePreserving_linearEquiv_of_abs_det_one
      (hyperplaneSwap k) (det_hyperplaneSwap k)
    change (∫ u : Fin m → ℝ,
      (∏ i : Fin m, placeKernel (eFin i.castSucc) (Real.exp (u i))) *
        placeKernel (eFin (Fin.last m)) (Real.exp (Real.log a - ∑ i : Fin m, u i))) = _
    rw [← htrans, ← hmp_swap.integral_comp']
    have hrew : ∀ v : Fin m → ℝ,
        (∏ i : Fin m, placeKernel (eFin i.castSucc)
            (Real.exp (hyperplaneSwap k v i + shift i))) *
          placeKernel (eFin (Fin.last m))
            (Real.exp (Real.log a - ∑ i : Fin m, (hyperplaneSwap k v i + shift i))) =
        (∏ i : Fin m, placeKernel (eFin (if i = k then Fin.last m else i.castSucc))
            (Real.exp (v i))) *
          placeKernel w₀ (Real.exp (Real.log a - ∑ i : Fin m, v i)) := by
      intro v
      have hsum_v :
          ∑ i : Fin m, (hyperplaneSwap k v i + shift i) =
            Real.log a - v k := by
        rw [Finset.sum_add_distrib]
        have hsum_sh : ∑ i : Fin m, shift i = Real.log a := by
          simp [shift]
        rw [hsum_sh]
        have hsum_sw : ∑ i : Fin m, hyperplaneSwap k v i = -v k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have h1 : hyperplaneSwap k v k = -(∑ j : Fin m, v j) := by simp [hyperplaneSwap]
          have h2 : (∑ x ∈ Finset.univ.erase k, hyperplaneSwap k v x) =
              ∑ x ∈ Finset.univ.erase k, v x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [hyperplaneSwap, (Finset.mem_erase.mp hx).1]
          rw [h1, h2]
          have htot : v k + ∑ x ∈ Finset.univ.erase k, v x = ∑ j : Fin m, v j :=
            Finset.add_sum_erase _ _ (Finset.mem_univ k)
          linarith
        linarith
      rw [hsum_v, sub_sub_cancel]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hk_lhs : hyperplaneSwap k v k + shift k =
          Real.log a - ∑ j : Fin m, v j := by
        simp [hyperplaneSwap, shift, sub_eq_add_neg, add_comm]
      rw [hk_lhs, hek]
      simp only [↓reduceIte]
      have herase_eq :
          (∏ x ∈ Finset.univ.erase k, placeKernel (eFin x.castSucc)
            (Real.exp (hyperplaneSwap k v x + shift x))) =
          (∏ x ∈ Finset.univ.erase k,
            placeKernel (eFin (if x = k then Fin.last m else x.castSucc)) (Real.exp (v x))) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        simp [hyperplaneSwap, shift, hxk]
      rw [herase_eq]
      ring
    have hfun_eq : (fun v : Fin m → ℝ =>
        (∏ i : Fin m, placeKernel (eFin i.castSucc)
          (Real.exp (((hyperplaneSwap k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv v + shift) i))) *
        placeKernel (eFin (Fin.last m))
          (Real.exp (Real.log a - ∑ i : Fin m,
            ((hyperplaneSwap k).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv v + shift) i))) =
      fun v : Fin m → ℝ =>
        (∏ i : Fin m, placeKernel (eFin (if i = k then Fin.last m else i.castSucc))
          (Real.exp (v i))) *
        placeKernel w₀ (Real.exp (Real.log a - ∑ i : Fin m, v i)) :=
      funext fun v => hrew v
    rw [hfun_eq]
    let g : Fin m → { w : NumberField.InfinitePlace K // w ≠ w₀ } := fun i =>
      ⟨eFin (if i = k then Fin.last m else i.castSucc), by
        by_cases hik : i = k
        · simp only [hik, ↓reduceIte]
          intro h
          have h1 : Fin.last m = i₀ := eFin.injective (by simpa [i₀] using h)
          exact hlast_eq h1.symm
        · simp only [hik, ↓reduceIte]
          intro h
          have h1 : i.castSucc = k.castSucc := eFin.injective (h.trans hek.symm)
          exact hik (Fin.castSucc_injective m h1)⟩
    have hg_inj : Function.Injective g := fun i j h => by
      have h1 : (if i = k then Fin.last m else i.castSucc) =
          (if j = k then Fin.last m else j.castSucc) :=
        eFin.injective (congrArg Subtype.val h)
      by_cases hik : i = k <;> by_cases hjk : j = k
      · exact hik.trans hjk.symm
      · simp only [hik, hjk, ↓reduceIte] at h1
        exact absurd h1.symm (Fin.castSucc_ne_last j)
      · simp only [hik, hjk, ↓reduceIte] at h1
        exact absurd h1 (Fin.castSucc_ne_last i)
      · simp only [hik, hjk, ↓reduceIte] at h1
        exact Fin.castSucc_injective m h1
    exact htransfer g hg_inj

lemma ofReal_archKernel_eq_lintegral_logSpace (K : Type*) [Field K] [NumberField K]
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (OMA.S_mo_314747.archKernel K a) =
      ∫⁻ u : NumberField.Units.dirichletUnitTheorem.logSpace K,
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K a u w))) := by
  rw [archKernel_eq_integral_logSpace K ha]
  have hnn : 0 ≤ᶠ[ae volume] fun u : NumberField.Units.dirichletUnitTheorem.logSpace K =>
      ∏ w : NumberField.InfinitePlace K, placeKernel w (Real.exp (fullCoord K a u w)) :=
    Eventually.of_forall fun u => Finset.prod_nonneg fun w _ =>
      (isArchFactor_pos (isArchFactor_placeKernel w) _).le
  have hint : Integrable (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K =>
      ∏ w : NumberField.InfinitePlace K, placeKernel w (Real.exp (fullCoord K a u w))) volume := by
    let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
    let eRem : Fin (Fintype.card { w : NumberField.InfinitePlace K // w ≠ w₀ }) ≃
        { w : NumberField.InfinitePlace K // w ≠ w₀ } := (Fintype.equivFin _).symm
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem)
        (volume : Measure (Fin _ → ℝ))
        (volume : Measure (NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
      simpa [MeasureTheory.volume_pi] using
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eRem)
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem).measurableEmbedding]
    have hbase := integrable_archProd
      (fun i => placeKernel (eRem i).1) (placeKernel w₀)
      (fun i => isArchFactor_placeKernel _) (isArchFactor_placeKernel w₀) (Real.log a)
    refine hbase.congr (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply]
    have hpi_eval : ∀ v : { w : NumberField.InfinitePlace K // w ≠ w₀ },
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem u) v = u (eRem.symm v) := fun v => by
      change (Equiv.piCongrLeft (fun _ => ℝ) eRem u) v = u (eRem.symm v)
      have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eRem u (eRem.symm v)
      simpa using h
    have hsum_eq :
        (∑ v : { w : NumberField.InfinitePlace K // w ≠ w₀ },
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eRem u) v) =
        ∑ i, u i := by
      simp_rw [hpi_eval]
      exact Fintype.sum_equiv eRem.symm _ _ fun _ => rfl
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀), mul_comm]
    congr 1
    · unfold fullCoord
      rw [dif_pos rfl, hsum_eq]
    · refine Finset.prod_bij (fun i _ => (eRem i).1)
        (fun i _ => Finset.mem_erase.mpr ⟨(eRem i).2, Finset.mem_univ _⟩)
        (fun i _ j _ h => eRem.injective (Subtype.ext h))
        (fun w hw => ⟨eRem.symm ⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, by simp⟩)
        (fun i _ => ?_)
      have hne : (eRem i).1 ≠ w₀ := (eRem i).2
      unfold fullCoord
      rw [dif_neg hne, hpi_eval]
      simp
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]



/-- Summability of `exp (-c * (k + y)^2)` over `k : ℤ` for `c > 0`. -/
lemma summable_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + y) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-c)).le hlt
    refine hgeo.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have h2 : Summable (fun k : ℤ => Real.exp (-c * ((|k| : ℤ) : ℝ))) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine h1.congr fun n => ?_; simp
    · refine h1.congr fun n => ?_; simp
  let R : ℝ := |y| + 1
  have hdom : Summable (fun k : ℤ => Real.exp (c * R ^ 2) * Real.exp (-c * ((|k| : ℤ) : ℝ))) :=
    h2.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hdom
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hk : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := by simp
  rw [hk]
  have hR1 : 1 ≤ R := by linarith [abs_nonneg y]
  by_cases hbig : R ≤ |(k : ℝ)|
  · have htri : |(k : ℝ)| - |y| ≤ |(k : ℝ) + y| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-y)
      simpa [sub_neg_eq_add, abs_neg] using this
    have h1le : 1 ≤ |(k : ℝ) + y| := by linarith
    have hsq : |(k : ℝ) + y| ≤ ((k : ℝ) + y) ^ 2 := by
      have := sq_abs ((k : ℝ) + y)
      nlinarith
    have hRsq : |y| ≤ R ^ 2 := by nlinarith [abs_nonneg y]
    nlinarith
  · push Not at hbig
    have hsq0 : 0 ≤ ((k : ℝ) + y) ^ 2 := sq_nonneg _
    have hRsq : R ≤ R ^ 2 := by nlinarith
    nlinarith

/-- Summability of `exp (-c * ∑ i, (k i + y i)^2)` over `k : Fin n → ℤ` for `c > 0`. -/
lemma summable_exp_neg_sum_sq {n : ℕ} {c : ℝ} (hc : 0 < c) (y : Fin n → ℝ) :
    Summable (fun k : Fin n → ℤ =>
      Real.exp (-c * ∑ i : Fin n, ((k i : ℝ) + y i) ^ 2)) := by
  induction n with
  | zero =>
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℤ) 0).symm
    rw [← e.symm.summable_iff]
    have hrew : ∀ p : ℤ × (Fin n → ℤ),
        Real.exp (-c * ∑ i : Fin (n + 1), (((e.symm p i : ℤ) : ℝ) + y i) ^ 2) =
        Real.exp (-c * ((p.1 : ℝ) + y 0) ^ 2) *
          Real.exp (-c * ∑ i : Fin n, ((p.2 i : ℝ) + y i.succ) ^ 2) := by
      intro ⟨k0, k'⟩
      rw [← Real.exp_add, Fin.sum_univ_succ]
      congr 1
      have h0 : e.symm (k0, k') 0 = k0 :=
        Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℤ) 0 k0 k'
      have hs : ∀ i : Fin n, e.symm (k0, k') i.succ = k' i := fun i => by
        have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℤ) 0 k0 k' i
        rw [Fin.succAbove_zero] at h
        exact h
      simp only [h0, hs]
      ring
    simp_rw [Function.comp_def, hrew]
    exact (summable_exp_neg_mul_add_sq hc (y 0)).mul_of_nonneg
      (ih (Fin.tail y)) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

/-- Every positive definite symmetric matrix `Q` satisfies `c * ∑ x_i^2 ≤ x^T Q x` for some `c > 0`. -/
lemma posDef_lower_bound {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (∑ i : Fin n, (x i) ^ 2) ≤ dotProduct x (Q.mulVec x) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun _ => by simp⟩
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let S : Set (Fin n → ℝ) := { x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 = 1 }
    have hS_closed : IsClosed S :=
      isClosed_eq (by fun_prop) continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      rw [hx] at hle
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (x i)]
    have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_nonempty : S.Nonempty := by
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      refine ⟨Pi.single (M := fun _ : Fin n => ℝ) i0 (1 : ℝ), ?_⟩
      change ∑ i : Fin n, (Pi.single (M := fun _ : Fin n => ℝ) i0 (1 : ℝ) i) ^ 2 = 1
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcont : Continuous (fun x : Fin n → ℝ => dotProduct x (Q.mulVec x)) := by
      unfold dotProduct Matrix.mulVec
      fun_prop
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have : ∑ i : Fin n, (x₀ i) ^ 2 = 0 := by simp [h0]
      linarith [show ∑ i : Fin n, (x₀ i) ^ 2 = 1 from hx₀S]
    have hc_pos : 0 < dotProduct x₀ (Q.mulVec x₀) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx₀_ne
    refine ⟨dotProduct x₀ (Q.mulVec x₀), hc_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ∑ i : Fin n, (x i) ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
      let r : ℝ := Real.sqrt (∑ i : Fin n, (x i) ^ 2)
      let u : Fin n → ℝ := r⁻¹ • x
      have huS : u ∈ S := by
        change ∑ i : Fin n, (r⁻¹ * x i) ^ 2 = 1
        simp_rw [mul_pow, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ i : Fin n, (x i) ^ 2 := Real.sq_sqrt hnorm_pos.le
        rw [inv_pow, hr2]
        field_simp [hnorm_pos.ne']
      have hmin : dotProduct x₀ (Q.mulVec x₀) ≤ dotProduct u (Q.mulVec u) := hx₀min huS
      have hquad : dotProduct u (Q.mulVec u) = (r ^ 2)⁻¹ * dotProduct x (Q.mulVec x) := by
        simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hquad, Real.sq_sqrt hnorm_pos.le] at hmin
      have := mul_le_mul_of_nonneg_right hmin hnorm_pos.le
      have hcancel : (∑ i : Fin n, x i ^ 2)⁻¹ * dotProduct x (Q.mulVec x) *
          (∑ i : Fin n, x i ^ 2) = dotProduct x (Q.mulVec x) := by
        field_simp [hnorm_pos.ne']
      linarith

/-- Summability of the Gaussian sum over `Fin n → ℤ` for any positive definite `Q`. -/
lemma summable_gaussian_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (y ξ : Fin n → ℝ) :
    Summable (fun k : Fin n → ℤ =>
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (k i : ℝ) + y i) (Q.mulVec (fun i => (k i : ℝ) + y i)) : ℝ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (dotProduct ξ (fun i => (k i : ℝ) + y i) : ℝ))) := by
  obtain ⟨c, hc, hlow⟩ := posDef_lower_bound hQ
  refine Summable.of_norm_bounded (g := fun k : Fin n → ℤ =>
      Real.exp (-(Real.pi * c) * ∑ i : Fin n, ((k i : ℝ) + y i) ^ 2))
    (summable_exp_neg_sum_sq (by positivity) y) fun k => ?_
  rw [Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) *
        (dotProduct (fun i => (k i : ℝ) + y i) (Q.mulVec (fun i => (k i : ℝ) + y i)) : ℝ) +
      2 * (Real.pi : ℂ) * Complex.I *
        (dotProduct ξ (fun i => (k i : ℝ) + y i) : ℝ)).re =
      -Real.pi * dotProduct (fun i => (k i : ℝ) + y i) (Q.mulVec (fun i => (k i : ℝ) + y i)) := by
    simp
  rw [hre]
  apply Real.exp_le_exp.mpr
  have h := hlow (fun i => (k i : ℝ) + y i)
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- 1D shifted complex Gaussian Poisson summation from Mathlib's `Complex.tsum_exp_neg_quadratic`. -/
lemma poisson_gaussian_1d {a : ℝ} (ha : 0 < a) (y ξ : ℝ) :
    (∑' k : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (y : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((k : ℂ) + (y : ℂ)))) =
    ((Real.sqrt a : ℝ) : ℂ)⁻¹ *
      ∑' m : ℤ,
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((m : ℂ) - (ξ : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ)) := by
  have ha_re : 0 < (a : ℂ).re := by simpa using ha
  have hq := Complex.tsum_exp_neg_quadratic ha_re (-(a : ℂ) * (y : ℂ) + Complex.I * (ξ : ℂ))
  have hpref_lhs : ∀ k : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (y : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((k : ℂ) + (y : ℂ))) =
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (y : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (k : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (-(a : ℂ) * (y : ℂ) + Complex.I * (ξ : ℂ)) * (k : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    ring
  have hpref_rhs : ∀ m : ℤ,
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (y : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) / (a : ℂ) *
          ((m : ℂ) + Complex.I * (-(a : ℂ) * (y : ℂ) + Complex.I * (ξ : ℂ))) ^ 2) =
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((m : ℂ) - (ξ : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ)) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hsq : ((m : ℂ) + Complex.I * (-(a : ℂ) * (y : ℂ) + Complex.I * (ξ : ℂ))) =
        ((m : ℂ) - (ξ : ℂ)) - Complex.I * (a : ℂ) * (y : ℂ) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (ξ : ℂ) * hI
    rw [hsq]
    have hsq2 : (((m : ℂ) - (ξ : ℂ)) - Complex.I * (a : ℂ) * (y : ℂ)) ^ 2 =
        ((m : ℂ) - (ξ : ℂ)) ^ 2 - 2 * Complex.I * (a : ℂ) * (y : ℂ) * ((m : ℂ) - (ξ : ℂ)) -
          (a : ℂ) ^ 2 * (y : ℂ) ^ 2 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (a : ℂ) ^ 2 * (y : ℂ) ^ 2 * hI
    rw [hsq2]
    field_simp [ha0]
    ring
  have hsqrt : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt a : ℝ) : ℂ)⁻¹ := by
    rw [one_div, Real.sqrt_eq_rpow]
    congr 1
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow ha.le]
  simp_rw [hpref_lhs]
  rw [tsum_mul_left, hq, hsqrt, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr hpref_rhs

/-- Block-matrix helper via `Fin.cases`: unit lower-triangular `L` eliminating column `0`. -/
noncomputable def schurL {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases (-a⁻¹ * v i') (fun j' => if i' = j' then 1 else 0) j) i

/-- Block-diagonal matrix `diag(a, S)` via `Fin.cases`. -/
def blockDiag1 {n : ℕ} (a : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => S i' j') j) i

lemma schurL_det {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : (schurL a v).det = 1 := by
  have hlt : (schurL a v).IsLowerTriangular := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
      simp [schurL]
    · refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun j' h => ?_) j
      have hne : i' ≠ j' := ne_of_lt (Fin.succ_lt_succ_iff.mp h)
      simp [schurL, hne]
  rw [Matrix.det_of_isLowerTriangular (schurL a v) hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  refine Fin.cases ?_ (fun i' => ?_) i <;> simp [schurL]

lemma blockDiag1_det {n : ℕ} (a : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (blockDiag1 a S).det = a * S.det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, blockDiag1, Matrix.of_apply, Fin.cases_zero]
    congr 1
  · intro j _ hj
    refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j hj
    simp [blockDiag1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blockDiag1_mul {n : ℕ} (a b : ℝ) (S T : Matrix (Fin n) (Fin n) ℝ) :
    blockDiag1 a S * blockDiag1 b T = blockDiag1 (a * b) (S * T) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockDiag1, Matrix.mul_apply]

lemma blockDiag1_one {n : ℕ} :
    blockDiag1 (1 : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockDiag1, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

lemma schurL_mulVec {n : ℕ} (a : ℝ) (v : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    (schurL a v).mulVec u = Fin.cons (u 0) (fun i : Fin n => u i.succ - a⁻¹ * u 0 * v i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [schurL]
  · simp only [schurL, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, Fin.cons_succ]
    have hsum : ∑ x : Fin n, (if i' = x then (1 : ℝ) else 0) * u x.succ = u i'.succ := by
      simp
    rw [hsum]
    ring

/-- Schur-complement induction proving `n`-dimensional shifted Gaussian Poisson summation. -/
theorem poisson_gaussian_fin :
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : Q.PosDef) (y ξ : Fin n → ℝ),
      (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ) + y i) (Q.mulVec (fun i => (k i : ℝ) + y i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct ξ (fun i => (k i : ℝ) + y i) : ℝ))) =
      ((Real.sqrt Q.det : ℝ) : ℂ)⁻¹ *
        ∑' m : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (m i : ℝ) - ξ i) (Q⁻¹.mulVec (fun i => (m i : ℝ) - ξ i)) : ℝ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (dotProduct (fun i => (m i : ℝ)) y : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro Q _ y ξ
    simp [Matrix.det_fin_zero]
  | succ n ih =>
    intro Q hQ y ξ
    have hQsym : Q.IsSymm := hQ.isHermitian
    let a : ℝ := Q 0 0
    have ha : 0 < a := by
      have he0_ne : Pi.single (M := fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp at this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 he0_ne
      simpa [a, dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using h
    let v : Fin n → ℝ := fun i => Q 0 i.succ
    have hv_sym : ∀ i : Fin n, Q i.succ 0 = v i := fun i => by
      have := congrFun (congrFun hQsym.eq i.succ) 0
      simpa [Matrix.transpose_apply, v] using this.symm
    let Q' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Q i.succ j.succ
    let S : Matrix (Fin n) (Fin n) ℝ := Q' - a⁻¹ • Matrix.vecMulVec v v
    -- Quadratic decomposition of Q
    have hQ_quad : ∀ z : Fin (n + 1) → ℝ,
        dotProduct z (Q.mulVec z) =
          dotProduct (Fin.tail z) (S.mulVec (Fin.tail z)) +
            a * (z 0 + a⁻¹ * dotProduct v (Fin.tail z)) ^ 2 := by
      intro z
      have h1 : dotProduct z (Q.mulVec z) =
          a * (z 0) ^ 2 + 2 * z 0 * dotProduct v (Fin.tail z) +
            dotProduct (Fin.tail z) (Q'.mulVec (Fin.tail z)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.tail]
        simp_rw [hv_sym, mul_add, Finset.sum_add_distrib]
        have hcross : (∑ i : Fin n, z i.succ * (v i * z 0)) =
            z 0 * ∑ i : Fin n, v i * z i.succ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hcross2 : (∑ i : Fin n, Q 0 i.succ * z i.succ) =
            ∑ i : Fin n, v i * z i.succ := rfl
        have hhead : z 0 * (Q 0 0 * z 0) = a * z 0 ^ 2 := by simp [a]; ring
        have htailQ : (∑ i : Fin n, z i.succ * ∑ j : Fin n, Q i.succ j.succ * z j.succ) =
            ∑ i : Fin n, z i.succ * ∑ j : Fin n, Q' i j * z j.succ := rfl
        rw [hcross, hcross2, hhead, htailQ]
        ring
      have hS_quad : dotProduct (Fin.tail z) (S.mulVec (Fin.tail z)) =
          dotProduct (Fin.tail z) (Q'.mulVec (Fin.tail z)) -
            a⁻¹ * (dotProduct v (Fin.tail z)) ^ 2 := by
        simp only [S, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
        congr 2
        calc
          dotProduct (Fin.tail z) ((Matrix.vecMulVec v v).mulVec (Fin.tail z))
            = ∑ i : Fin n, Fin.tail z i * ∑ j : Fin n, (v i * v j) * Fin.tail z j := rfl
          _ = (∑ i : Fin n, v i * Fin.tail z i) * (∑ j : Fin n, v j * Fin.tail z j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = (dotProduct v (Fin.tail z)) ^ 2 := by rw [sq]; rfl
      rw [h1, hS_quad]
      field_simp [ha.ne']
      ring
    -- S is PosDef
    have hS_posDef : S.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w hw => ?_⟩
      · ext i j
        have hsym := congrFun (congrFun hQsym.eq i.succ) j.succ
        simp only [Matrix.transpose_apply] at hsym
        change S j i = S i j
        dsimp only [S]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
        simp only [Q', Matrix.of_apply, smul_eq_mul, hsym]
        ring
      · let z : Fin (n + 1) → ℝ := Fin.cons (-a⁻¹ * dotProduct v w) w
        have hz_ne : z ≠ 0 := by
          intro h0
          apply hw
          ext i
          have := congrFun h0 i.succ
          simpa [z] using this
        have hz_pos : 0 < dotProduct z (Q.mulVec z) := by
          simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hz_ne
        have hq := hQ_quad z
        have htail : Fin.tail z = w := Fin.tail_cons _ _
        have hzero : z 0 + a⁻¹ * dotProduct v (Fin.tail z) = 0 := by
          simp [z]
        rw [hzero, htail] at hq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at hq
        simpa [star_trivial, ← hq] using hz_pos
    -- Unimodular congruence: schurL a v * Q * (schurL a v)ᵀ = blockDiag1 a S
    let L := schurL a v
    have hLQL : L * Q * Lᵀ = blockDiag1 a S := by
      have hLQ : ∀ i j, (L * Q) i j =
          Fin.cases (Q 0 j) (fun i' => Q i'.succ j - a⁻¹ * v i' * Q 0 j) i := by
        intro i j
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [L, schurL]
        · simp only [L, schurL, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
          have hsum : ∑ x : Fin n, (if i' = x then (1 : ℝ) else 0) * Q x.succ j = Q i'.succ j := by
            simp
          rw [hsum]
          ring
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply]
      refine Fin.cases ?_ (fun j' => ?_) j
      · have hrest : ∑ x : Fin n, (L * Q) i x.succ * L 0 x.succ = 0 := by
          refine Finset.sum_eq_zero fun x _ => by simp [L, schurL]
        rw [hrest, add_zero, hLQ i 0]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [L, schurL, blockDiag1, a]
        · simp only [L, schurL, blockDiag1, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
            mul_one, hv_sym]
          change v i' - a⁻¹ * v i' * a = 0
          field_simp [ha.ne']
          ring
      · have hrest : ∑ x : Fin n, (L * Q) i x.succ * L j'.succ x.succ = (L * Q) i j'.succ := by
          simp [L, schurL]
        rw [hrest, hLQ i 0, hLQ i j'.succ]
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [L, schurL, blockDiag1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
          change a * (-a⁻¹ * v j') + v j' = 0
          field_simp [ha.ne']
          ring
        · simp only [L, schurL, blockDiag1, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
            S, Q', hv_sym]
          change (v i' - a⁻¹ * v i' * a) * (-a⁻¹ * v j') +
            (Q i'.succ j'.succ - a⁻¹ * v i' * v j') = Q i'.succ j'.succ - a⁻¹ * (v i' * v j')
          field_simp [ha.ne']
          ring
    have hL_det : L.det = 1 := schurL_det a v
    have hQ_det : Q.det = a * S.det := by
      have h1 : (L * Q * Lᵀ).det = Q.det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
        ring
      rw [← h1, hLQL, blockDiag1_det]
    have hS_det_pos : 0 < S.det := hS_posDef.det_pos
    have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det_pos.ne')
    let Dinv := blockDiag1 a⁻¹ S⁻¹
    have hDDinv : blockDiag1 a S * Dinv = 1 := by
      rw [blockDiag1_mul, mul_inv_cancel₀ ha.ne', hS_inv, blockDiag1_one]
    have hQinv_eq : Q⁻¹ = Lᵀ * Dinv * L := by
      have hmul : Q * (Lᵀ * Dinv * L) = 1 := by
        have hL_unit : IsUnit L.det := by rw [hL_det]; exact isUnit_one
        have hLinv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_unit
        calc
          Q * (Lᵀ * Dinv * L)
            = L⁻¹ * (L * Q * Lᵀ) * Dinv * L := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc L⁻¹ L, hLinv, Matrix.one_mul]
          _ = L⁻¹ * (blockDiag1 a S * Dinv) * L := by rw [hLQL]; simp only [Matrix.mul_assoc]
          _ = L⁻¹ * L := by rw [hDDinv, Matrix.mul_one]
          _ = 1 := hLinv
      exact Matrix.inv_eq_right_inv hmul
    have hQinv_quad : ∀ u : Fin (n + 1) → ℝ,
        dotProduct u (Q⁻¹.mulVec u) =
          a⁻¹ * (u 0) ^ 2 +
            dotProduct (fun i : Fin n => u i.succ - a⁻¹ * u 0 * v i)
              (S⁻¹.mulVec (fun i : Fin n => u i.succ - a⁻¹ * u 0 * v i)) := by
      intro u
      have h1 : dotProduct u (Q⁻¹.mulVec u) =
          dotProduct (L.mulVec u) (Dinv.mulVec (L.mulVec u)) := by
        rw [hQinv_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      rw [h1, schurL_mulVec]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Dinv, blockDiag1, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Fin.cons_zero, Fin.cons_succ]
      ring
    -- Fubini + 1D Poisson + IH
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℤ) 0).symm
    have he0 : ∀ (k0 : ℤ) (k' : Fin n → ℤ), e.symm (k0, k') 0 = k0 := fun k0 k' =>
      Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℤ) 0 k0 k'
    have hes : ∀ (k0 : ℤ) (k' : Fin n → ℤ) (i : Fin n), e.symm (k0, k') i.succ = k' i :=
      fun k0 k' i => by
        have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℤ) 0 k0 k' i
        rw [Fin.succAbove_zero] at h
        exact h
    have hsum_lhs := summable_gaussian_posDef hQ y ξ
    have hQinv_posDef : Q⁻¹.PosDef := hQ.inv
    have hsum_rhs : Summable (fun m : Fin (n + 1) → ℤ =>
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (m i : ℝ) - ξ i) (Q⁻¹.mulVec (fun i => (m i : ℝ) - ξ i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct (fun i => (m i : ℝ)) y : ℝ))) := by
      have h := (summable_gaussian_posDef hQinv_posDef (-ξ) y).mul_left
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dotProduct y ξ : ℝ)))
      refine h.congr fun m => ?_
      rw [← Complex.exp_add]
      congr 1
      have hsub : (fun i => (m i : ℝ) + (-ξ) i) = (fun i => (m i : ℝ) - ξ i) := by
        ext i; simp [sub_eq_add_neg]
      have hphase : dotProduct y (fun i => (m i : ℝ) - ξ i) + dotProduct y ξ =
          dotProduct (fun i => (m i : ℝ)) y := by
        simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hsub, ← hphase]
      push_cast
      ring
    let midTerm : ℤ → (Fin n → ℤ) → ℂ := fun m₀ k' =>
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (k' i : ℝ) + y i.succ)
            (S.mulVec (fun i => (k' i : ℝ) + y i.succ)) : ℝ) -
        ((Real.pi / a * ((m₀ : ℝ) - ξ 0) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((dotProduct (fun i => ξ i.succ + a⁻¹ * ((m₀ : ℝ) - ξ 0) * v i)
            (fun i => (k' i : ℝ) + y i.succ) + (m₀ : ℝ) * y 0 : ℝ) : ℂ))
    have hmid_summable : Summable (Function.uncurry midTerm) := by
      have hs1 : Summable (fun m₀ : ℤ => Real.exp (-(Real.pi / a) * ((m₀ : ℝ) - ξ 0) ^ 2)) := by
        simpa [sub_eq_add_neg] using
          summable_exp_neg_mul_add_sq (by positivity : 0 < Real.pi / a) (-ξ 0)
      obtain ⟨cS, hcS, hlowS⟩ := posDef_lower_bound hS_posDef
      have hs2 : Summable (fun k' : Fin n → ℤ =>
          Real.exp (-(Real.pi * cS) * ∑ i : Fin n, ((k' i : ℝ) + y i.succ) ^ 2)) :=
        summable_exp_neg_sum_sq (by positivity) (Fin.tail y)
      have hprod_sum : Summable (fun p : ℤ × (Fin n → ℤ) =>
          Real.exp (-(Real.pi / a) * ((p.1 : ℝ) - ξ 0) ^ 2) *
            Real.exp (-(Real.pi * cS) * ∑ i : Fin n, ((p.2 i : ℝ) + y i.succ) ^ 2)) :=
        hs1.mul_of_nonneg hs2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      refine Summable.of_norm_bounded hprod_sum fun ⟨m₀, k'⟩ => ?_
      rw [Function.uncurry_apply_pair, Complex.norm_exp, ← Real.exp_add]
      let r1 : ℝ := dotProduct (fun i => (k' i : ℝ) + y i.succ)
        (S.mulVec (fun i => (k' i : ℝ) + y i.succ))
      let r2 : ℝ := Real.pi / a * ((m₀ : ℝ) - ξ 0) ^ 2
      let r3 : ℝ := dotProduct (fun i => ξ i.succ + a⁻¹ * ((m₀ : ℝ) - ξ 0) * v i)
        (fun i => (k' i : ℝ) + y i.succ) + (m₀ : ℝ) * y 0
      have hre : (-(Real.pi : ℂ) * (r1 : ℂ) - (r2 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (r3 : ℂ)).re = -Real.pi * r1 - r2 := by
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      change Real.exp ((-(Real.pi : ℂ) * (r1 : ℂ) - (r2 : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (r3 : ℂ)).re) ≤ _
      rw [hre]
      apply Real.exp_le_exp.mpr
      have h := hlowS (fun i => (k' i : ℝ) + y i.succ)
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [r1, r2]
      nlinarith
    have hstep1 :
        (∑' k : Fin (n + 1) → ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => (k i : ℝ) + y i) (Q.mulVec (fun i => (k i : ℝ) + y i)) : ℝ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (dotProduct ξ (fun i => (k i : ℝ) + y i) : ℝ))) =
        ((Real.sqrt a : ℝ) : ℂ)⁻¹ * ∑' k' : Fin n → ℤ, ∑' m₀ : ℤ, midTerm m₀ k' := by
      rw [← e.symm.tsum_eq]
      let fPair : ℤ → (Fin n → ℤ) → ℂ := fun k₀ k' =>
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i)
              (Q.mulVec (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct ξ (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i) : ℝ))
      have hsum_pair : Summable (Function.uncurry fPair) :=
        hsum_lhs.comp_injective e.symm.injective
      change (∑' p : ℤ × (Fin n → ℤ), Function.uncurry fPair p) = _
      rw [hsum_pair.tsum_prod' (fun b => hsum_pair.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
      simp only [Function.uncurry_apply_pair]
      rw [← Summable.tsum_comm (f := fPair) hsum_pair, ← tsum_mul_left]
      refine tsum_congr fun k' => ?_
      change (∑' k₀ : ℤ, fPair k₀ k') = _
      dsimp only [fPair]
      let z' : Fin n → ℝ := fun i => (k' i : ℝ) + y i.succ
      let qS : ℝ := dotProduct z' (S.mulVec z')
      let vd : ℝ := dotProduct v z'
      let xd : ℝ := dotProduct (Fin.tail ξ) z'
      let b : ℝ := y 0 + a⁻¹ * vd
      have hinner : ∀ k₀ : ℤ,
          Complex.exp (-(Real.pi : ℂ) *
              (dotProduct (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i)
                (Q.mulVec (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i)) : ℝ) +
            2 * (Real.pi : ℂ) * Complex.I *
              (dotProduct ξ (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i) : ℝ)) =
          Complex.exp (-(Real.pi : ℂ) * (qS : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((xd - ξ 0 * (a⁻¹ * vd) : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((k₀ : ℂ) + (b : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * ((k₀ : ℂ) + (b : ℂ))) := by
        intro k₀
        rw [← Complex.exp_add]
        congr 1
        have hz0 : ((e.symm (k₀, k') 0 : ℤ) : ℝ) + y 0 = (k₀ : ℝ) + y 0 := by rw [he0]
        have hztail : Fin.tail (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i) = z' := by
          ext i; simp only [Fin.tail, z', hes]
        have hquad := hQ_quad (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i)
        rw [hz0, hztail] at hquad
        have hdot : dotProduct ξ (fun i => ((e.symm (k₀, k') i : ℤ) : ℝ) + y i) =
            ξ 0 * ((k₀ : ℝ) + y 0) + xd := by
          simp only [dotProduct, Fin.sum_univ_succ, hz0, xd, Fin.tail, z', hes]
        rw [hquad, hdot]
        dsimp only [qS, vd, xd, b]
        push_cast
        ring
      simp_rw [hinner]
      rw [tsum_mul_left, poisson_gaussian_1d ha b (ξ 0), mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m₀ => ?_
      rw [← Complex.exp_add]
      congr 1
      have hdot_lin :
          dotProduct (fun i => ξ i.succ + a⁻¹ * ((m₀ : ℝ) - ξ 0) * v i) z' =
          xd + a⁻¹ * ((m₀ : ℝ) - ξ 0) * vd := by
        simp only [dotProduct, add_mul, Finset.sum_add_distrib, xd, vd, Fin.tail, mul_assoc,
          ← Finset.mul_sum]
      change -(Real.pi : ℂ) * (qS : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((xd - ξ 0 * (a⁻¹ * vd) : ℝ) : ℂ) +
          (-(Real.pi : ℂ) / (a : ℂ) * ((m₀ : ℂ) - (ξ 0 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (m₀ : ℂ) * (b : ℂ)) =
        -(Real.pi : ℂ) * (qS : ℂ) - ((Real.pi / a * ((m₀ : ℝ) - ξ 0) ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((dotProduct (fun i => ξ i.succ + a⁻¹ * ((m₀ : ℝ) - ξ 0) * v i) z' +
              (m₀ : ℝ) * y 0 : ℝ) : ℂ)
      rw [hdot_lin]
      simp only [b]
      push_cast
      ring
    have hmid_swap : Summable (Function.uncurry fun k' m₀ => midTerm m₀ k') := by
      have heq : (Function.uncurry midTerm) ∘ (Equiv.prodComm (Fin n → ℤ) ℤ) =
          Function.uncurry (fun k' m₀ => midTerm m₀ k') :=
        funext fun ⟨_, _⟩ => rfl
      exact heq ▸ hmid_summable.comp_injective (Equiv.prodComm (Fin n → ℤ) ℤ).injective
    have hswap_mid :
        (∑' k' : Fin n → ℤ, ∑' m₀ : ℤ, midTerm m₀ k') =
          ∑' m₀ : ℤ, ∑' k' : Fin n → ℤ, midTerm m₀ k' :=
      (Summable.tsum_comm (f := fun k' m₀ => midTerm m₀ k') hmid_swap).symm
    rw [hstep1, hswap_mid]
    have hstep2 : ∀ m₀ : ℤ,
        (∑' k' : Fin n → ℤ, midTerm m₀ k') =
          ((Real.sqrt S.det : ℝ) : ℂ)⁻¹ *
            ∑' m' : Fin n → ℤ,
              Complex.exp (-(Real.pi : ℂ) *
                  (dotProduct (fun i => ((e.symm (m₀, m') i : ℤ) : ℝ) - ξ i)
                    (Q⁻¹.mulVec (fun i => ((e.symm (m₀, m') i : ℤ) : ℝ) - ξ i)) : ℝ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  (dotProduct (fun i => ((e.symm (m₀, m') i : ℤ) : ℝ)) y : ℝ)) := by
      intro m₀
      let ξ' : Fin n → ℝ := fun i => ξ i.succ + a⁻¹ * ((m₀ : ℝ) - ξ 0) * v i
      have hpull : ∀ k' : Fin n → ℤ,
          midTerm m₀ k' =
            Complex.exp (-((Real.pi / a * ((m₀ : ℝ) - ξ 0) ^ 2 : ℝ) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (((m₀ : ℝ) * y 0 : ℝ) : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) *
                  (dotProduct (fun i => (k' i : ℝ) + Fin.tail y i)
                    (S.mulVec (fun i => (k' i : ℝ) + Fin.tail y i)) : ℝ) +
                2 * (Real.pi : ℂ) * Complex.I *
                  (dotProduct ξ' (fun i => (k' i : ℝ) + Fin.tail y i) : ℝ)) := by
        intro k'
        dsimp only [midTerm, ξ', Fin.tail]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp_rw [hpull]
      rw [tsum_mul_left, ih S hS_posDef (Fin.tail y) ξ', mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m' => ?_
      rw [← Complex.exp_add]
      congr 1
      have hu := hQinv_quad (fun i => ((e.symm (m₀, m') i : ℤ) : ℝ) - ξ i)
      have hu0 : ((e.symm (m₀, m') 0 : ℤ) : ℝ) - ξ 0 = (m₀ : ℝ) - ξ 0 := by rw [he0]
      have hvec_eq : (fun i : Fin n =>
          ((e.symm (m₀, m') i.succ : ℤ) : ℝ) - ξ i.succ -
            a⁻¹ * (((e.symm (m₀, m') 0 : ℤ) : ℝ) - ξ 0) * v i) =
          fun i : Fin n => (m' i : ℝ) - ξ' i := by
        ext i; rw [he0, hes]; simp only [ξ']; ring
      rw [hu, hvec_eq, hu0]
      have hdot_y : dotProduct (fun i => ((e.symm (m₀, m') i : ℤ) : ℝ)) y =
          (m₀ : ℝ) * y 0 + dotProduct (fun i => (m' i : ℝ)) (Fin.tail y) := by
        simp only [dotProduct, Fin.sum_univ_succ, Fin.tail, he0, hes]
      rw [hdot_y]
      push_cast
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp [ha0]
      ring
    simp_rw [hstep2]
    rw [tsum_mul_left, ← mul_assoc]
    have hsqrt_eq : ((Real.sqrt a : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.det : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt Q.det : ℝ) : ℂ)⁻¹ := by
      rw [hQ_det, Real.sqrt_mul ha.le]
      push_cast
      rw [mul_inv]
    rw [hsqrt_eq]
    congr 1
    have hsum_rhs_pair : Summable (fun p : ℤ × (Fin n → ℤ) =>
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => ((e.symm p i : ℤ) : ℝ) - ξ i)
              (Q⁻¹.mulVec (fun i => ((e.symm p i : ℤ) : ℝ) - ξ i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct (fun i => ((e.symm p i : ℤ) : ℝ)) y : ℝ))) :=
      hsum_rhs.comp_injective e.symm.injective
    rw [← hsum_rhs_pair.tsum_prod' (fun b => hsum_rhs_pair.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
    exact e.symm.tsum_eq fun m : Fin (n + 1) → ℤ =>
      Complex.exp (-(Real.pi : ℂ) *
          (dotProduct (fun i => (m i : ℝ) - ξ i)
            (Q⁻¹.mulVec (fun i => (m i : ℝ) - ξ i)) : ℝ) +
        2 * (Real.pi : ℂ) * Complex.I *
          (dotProduct (fun i => (m i : ℝ)) y : ℝ))

/-- Real `y = 0, ξ = 0` specialization of `n`-dimensional Gaussian Poisson summation. -/
theorem poisson_gaussian_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (∑' k : Fin n → ℤ,
      Real.exp (-Real.pi * dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ))))) =
    (Real.sqrt Q.det)⁻¹ *
      ∑' m : Fin n → ℤ,
        Real.exp (-Real.pi * dotProduct (fun i => (m i : ℝ)) (Q⁻¹.mulVec (fun i => (m i : ℝ)))) := by
  have h := poisson_gaussian_fin n Q hQ 0 0
  have hlhs :
      (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (k i : ℝ) + (0 : Fin n → ℝ) i)
              (Q.mulVec (fun i => (k i : ℝ) + (0 : Fin n → ℝ) i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct (0 : Fin n → ℝ) (fun i => (k i : ℝ) + (0 : Fin n → ℝ) i) : ℝ))) =
      ((∑' k : Fin n → ℤ,
        Real.exp (-Real.pi * dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    simp [Complex.ofReal_exp]
  have hrhs :
      (∑' m : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) *
            (dotProduct (fun i => (m i : ℝ) - (0 : Fin n → ℝ) i)
              (Q⁻¹.mulVec (fun i => (m i : ℝ) - (0 : Fin n → ℝ) i)) : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (dotProduct (fun i => (m i : ℝ)) (0 : Fin n → ℝ) : ℝ))) =
      ((∑' m : Fin n → ℤ,
        Real.exp (-Real.pi * dotProduct (fun i => (m i : ℝ)) (Q⁻¹.mulVec (fun i => (m i : ℝ)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    simp [Complex.ofReal_exp]
  rw [hlhs, hrhs] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_inv] using h)



/-- Unit fractional ideals of a number field `K`. -/
abbrev FracUnit (K : Type*) [Field K] [NumberField K] :=
  (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ

/-- Real coordinate representation of `x : K` in `NumberField.mixedEmbedding.stdBasis K`. -/
noncomputable def stdCoord (K : Type*) [Field K] [NumberField K] (x : K) :
    NumberField.mixedEmbedding.index K → ℝ :=
  (NumberField.mixedEmbedding.stdBasis K).repr (NumberField.mixedEmbedding K x)

lemma stdCoord_add (K : Type*) [Field K] [NumberField K] (x y : K) :
    stdCoord K (x + y) = stdCoord K x + stdCoord K y := by
  ext p
  simp [stdCoord, map_add]

lemma stdCoord_rat_smul (K : Type*) [Field K] [NumberField K] (q : ℚ) (x : K) :
    stdCoord K (q • x) = (q : ℝ) • stdCoord K x := by
  have hme : NumberField.mixedEmbedding K (q • x) = (q : ℝ) • NumberField.mixedEmbedding K x := by
    rw [Algebra.smul_def, map_mul]
    ext v
    · simp [NumberField.mixedEmbedding, Algebra.smul_def]
    · simp [NumberField.mixedEmbedding, Algebra.smul_def]
  ext p
  simp [stdCoord, hme, map_smul]

lemma stdCoord_sum {ι : Type*} (K : Type*) [Field K] [NumberField K]
    (s : Finset ι) (f : ι → K) :
    stdCoord K (∑ i ∈ s, f i) = ∑ i ∈ s, stdCoord K (f i) := by
  ext p
  simp [stdCoord, map_sum]

lemma stdCoord_inl (K : Type*) [Field K] [NumberField K] (x : K)
    (v : { w : NumberField.InfinitePlace K // w.IsReal }) :
    stdCoord K x (Sum.inl v) = NumberField.InfinitePlace.embedding_of_isReal v.2 x := by
  simp [stdCoord, NumberField.mixedEmbedding.stdBasis, NumberField.mixedEmbedding]

lemma stdCoord_inr_zero (K : Type*) [Field K] [NumberField K] (x : K)
    (w : { w : NumberField.InfinitePlace K // w.IsComplex }) :
    stdCoord K x (Sum.inr (w, (0 : Fin 2))) = (w.1.embedding x).re := by
  simp [stdCoord, NumberField.mixedEmbedding.stdBasis, NumberField.mixedEmbedding,
    Module.Basis.repr_reindex, Complex.basisOneI]

lemma stdCoord_inr_one (K : Type*) [Field K] [NumberField K] (x : K)
    (w : { w : NumberField.InfinitePlace K // w.IsComplex }) :
    stdCoord K x (Sum.inr (w, (1 : Fin 2))) = (w.1.embedding x).im := by
  simp [stdCoord, NumberField.mixedEmbedding.stdBasis, NumberField.mixedEmbedding,
    Module.Basis.repr_reindex, Complex.basisOneI]

lemma sq_stdCoord_inl (K : Type*) [Field K] [NumberField K] (x : K)
    (v : { w : NumberField.InfinitePlace K // w.IsReal }) :
    (stdCoord K x (Sum.inl v)) ^ 2 = (v.1 x) ^ 2 := by
  rw [stdCoord_inl, ← NumberField.InfinitePlace.norm_embedding_eq,
    ← NumberField.InfinitePlace.embedding_of_isReal_apply v.2 x, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

lemma sq_stdCoord_inr (K : Type*) [Field K] [NumberField K] (x : K)
    (w : { w : NumberField.InfinitePlace K // w.IsComplex }) :
    (stdCoord K x (Sum.inr (w, (0 : Fin 2)))) ^ 2 +
      (stdCoord K x (Sum.inr (w, (1 : Fin 2)))) ^ 2 = (w.1 x) ^ 2 := by
  rw [stdCoord_inr_zero, stdCoord_inr_one, ← NumberField.InfinitePlace.norm_embedding_eq]
  have h := Complex.sq_norm (w.1.embedding x)
  rw [Complex.normSq_apply] at h
  linarith [sq (w.1.embedding x).re, sq (w.1.embedding x).im]

/-- Diagonal entries of the trace bilinear form in `stdBasis K`. -/
def JDiag (K : Type*) [Field K] : NumberField.mixedEmbedding.index K → ℝ
  | Sum.inl _ => 1
  | Sum.inr (_, 0) => 2
  | Sum.inr (_, 1) => -2

/-- Diagonal entries of the Gaussian quadratic form in `stdBasis K`. -/
def DDiag (K : Type*) [Field K] (t : NumberField.InfinitePlace K → ℝ) :
    NumberField.mixedEmbedding.index K → ℝ
  | Sum.inl v => (t v.1) ^ 2
  | Sum.inr (w, _) => 2 * t w.1

/-- Gaussian weight attached to positive place parameters `t` at `α : K`. -/
noncomputable def gaussWeight (K : Type*) [Field K] [NumberField K]
    (t : NumberField.InfinitePlace K → ℝ) (α : K) : ℝ :=
  Real.exp (-Real.pi *
    ((∑ v : { w : NumberField.InfinitePlace K // w.IsReal }, (t v.1 * v.1 α) ^ 2) +
      ∑ w : { w : NumberField.InfinitePlace K // w.IsComplex }, 2 * t w.1 * (w.1 α) ^ 2))

lemma gaussWeight_pos (K : Type*) [Field K] [NumberField K]
    (t : NumberField.InfinitePlace K → ℝ) (α : K) :
    0 < gaussWeight K t α :=
  Real.exp_pos _

lemma gaussWeight_zero (K : Type*) [Field K] [NumberField K]
    (t : NumberField.InfinitePlace K → ℝ) :
    gaussWeight K t 0 = 1 := by
  simp [gaussWeight]

lemma gaussWeight_eq_exp_sum_DDiag (K : Type*) [Field K] [NumberField K]
    (t : NumberField.InfinitePlace K → ℝ) (α : K) :
    gaussWeight K t α =
      Real.exp (-Real.pi *
        ∑ p : NumberField.mixedEmbedding.index K, DDiag K t p * (stdCoord K α p) ^ 2) := by
  unfold gaussWeight
  congr 2
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp only [DDiag, sq_stdCoord_inl, mul_pow]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.sum_univ_two]
    simp only [DDiag]
    rw [← mul_add, sq_stdCoord_inr]

/-- Trace of `x * y` expressed via `stdCoord` and `JDiag`. -/
lemma trace_eq_sum_JDiag (K : Type*) [Field K] [NumberField K] (x y : K) :
    ((Algebra.trace ℚ K (x * y) : ℚ) : ℝ) =
      ∑ p : NumberField.mixedEmbedding.index K,
        JDiag K p * stdCoord K x p * stdCoord K y p := by
  have htrC : ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ (x * y) := by
    have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x * y)
    have h2 : (algebraMap ℚ ℂ) ((Algebra.trace ℚ K) (x * y)) =
        ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) := by
      simp
    rw [h2] at h1
    rw [h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ fun _ => rfl
  have htrR : ((Algebra.trace ℚ K (x * y) : ℚ) : ℝ) =
      ∑ φ : K →+* ℂ, (φ (x * y)).re := by
    have h := congrArg Complex.re htrC
    simpa [Complex.re_sum] using h
  rw [htrR]
  -- Partition `K →+* ℂ` into real and non-real embeddings
  have hpart :
      (∑ φ : K →+* ℂ, (φ (x * y)).re) =
        (∑ φ : { φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ }, (φ.1 (x * y)).re) +
        (∑ φ : { φ : K →+* ℂ // ¬NumberField.ComplexEmbedding.IsReal φ }, (φ.1 (x * y)).re) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun φ : K →+* ℂ => NumberField.ComplexEmbedding.IsReal φ)]
    congr 1
    · exact Finset.sum_subtype _ (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
    · exact Finset.sum_subtype _ (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
  rw [hpart, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · -- Real places biject with real embeddings
    refine Finset.sum_bij'
      (fun φ _ => ⟨NumberField.InfinitePlace.mk φ.1,
        (NumberField.InfinitePlace.isReal_iff).mpr (by
          have hmk : NumberField.InfinitePlace.mk (NumberField.InfinitePlace.mk φ.1).embedding =
              NumberField.InfinitePlace.mk φ.1 := NumberField.InfinitePlace.mk_embedding _
          rcases (NumberField.InfinitePlace.mk_eq_iff).mp hmk with h | h
          · rw [h]; exact φ.2
          · have hφ2 : NumberField.ComplexEmbedding.IsReal φ.1 := φ.2
            rw [NumberField.ComplexEmbedding.isReal_iff] at hφ2 ⊢
            have hconj : NumberField.ComplexEmbedding.conjugate
                (NumberField.InfinitePlace.mk φ.1).embedding = φ.1 := h
            have h2 : NumberField.ComplexEmbedding.conjugate φ.1 =
                (NumberField.InfinitePlace.mk φ.1).embedding := by
              ext z
              have hz := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f z)) hconj
              simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using hz.symm
            rw [hφ2] at h2
            rw [← h2, hφ2])⟩)
      (fun v _ => ⟨v.1.embedding, (NumberField.InfinitePlace.isReal_iff).mp v.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun φ _ => by
        ext1
        have hmk : NumberField.InfinitePlace.mk (NumberField.InfinitePlace.mk φ.1).embedding =
            NumberField.InfinitePlace.mk φ.1 := NumberField.InfinitePlace.mk_embedding _
        rcases (NumberField.InfinitePlace.mk_eq_iff).mp hmk with h | h
        · exact h
        · have hreal : NumberField.ComplexEmbedding.conjugate φ.1 = φ.1 :=
            (NumberField.ComplexEmbedding.isReal_iff).mp φ.2
          ext z
          have hz := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f z)) h
          have hz2 : (NumberField.InfinitePlace.mk φ.1).embedding z = starRingEnd ℂ (φ.1 z) := by
            simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using hz
          have hz3 : starRingEnd ℂ (φ.1 z) = φ.1 z := by
            simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using congrArg (fun f : K →+* ℂ => f z) hreal
          exact hz2.trans hz3)
      (fun v _ => by ext1; exact NumberField.InfinitePlace.mk_embedding v.1)
      (fun φ _ => by
        set v : { w : NumberField.InfinitePlace K // w.IsReal } :=
          ⟨NumberField.InfinitePlace.mk φ.1, _⟩
        have hveq : v.1.embedding = φ.1 := by
          have hmk : NumberField.InfinitePlace.mk v.1.embedding = NumberField.InfinitePlace.mk φ.1 :=
            NumberField.InfinitePlace.mk_embedding _
          rcases (NumberField.InfinitePlace.mk_eq_iff).mp hmk with h | h
          · exact h
          · have hreal : NumberField.ComplexEmbedding.conjugate φ.1 = φ.1 :=
              (NumberField.ComplexEmbedding.isReal_iff).mp φ.2
            ext z
            have hz := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f z)) h
            have hz2 : v.1.embedding z = starRingEnd ℂ (φ.1 z) := by
              simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using hz
            have hz3 : starRingEnd ℂ (φ.1 z) = φ.1 z := by
              simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using congrArg (fun f : K →+* ℂ => f z) hreal
            exact hz2.trans hz3
        simp only [JDiag, one_mul, stdCoord_inl]
        have hx := NumberField.InfinitePlace.embedding_of_isReal_apply v.2 x
        have hy := NumberField.InfinitePlace.embedding_of_isReal_apply v.2 y
        rw [← hveq, map_mul, ← hx, ← hy, ← Complex.ofReal_mul, Complex.ofReal_re])
  · -- Complex places × Bool biject with non-real embeddings
    let eC : { w : NumberField.InfinitePlace K // w.IsComplex } × Bool ≃
        { φ : K →+* ℂ // ¬NumberField.ComplexEmbedding.IsReal φ } :=
      Equiv.ofBijective
        (fun p =>
          ⟨if p.2 then p.1.1.embedding else NumberField.ComplexEmbedding.conjugate p.1.1.embedding,
            by
              have hnr : ¬NumberField.ComplexEmbedding.IsReal p.1.1.embedding :=
                (NumberField.InfinitePlace.isComplex_iff).mp p.1.2
              cases hb : p.2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                intro hreal
                apply hnr
                rw [NumberField.ComplexEmbedding.isReal_iff] at hreal ⊢
                ext z
                have hz := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f z)) hreal
                simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using hz
              · simpa using hnr⟩)
        ⟨by
          intro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ h
          have hval : (if b₁ then w₁.1.embedding else NumberField.ComplexEmbedding.conjugate w₁.1.embedding) =
              (if b₂ then w₂.1.embedding else NumberField.ComplexEmbedding.conjugate w₂.1.embedding) :=
            congrArg Subtype.val h
          have hmk1 : NumberField.InfinitePlace.mk
              (if b₁ then w₁.1.embedding else NumberField.ComplexEmbedding.conjugate w₁.1.embedding) = w₁.1 := by
            cases b₁
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← NumberField.InfinitePlace.mk_embedding w₁.1]
              exact (NumberField.InfinitePlace.mk_eq_iff).mpr (Or.inr (by
                ext z; simp))
            · exact NumberField.InfinitePlace.mk_embedding w₁.1
          have hmk2 : NumberField.InfinitePlace.mk
              (if b₂ then w₂.1.embedding else NumberField.ComplexEmbedding.conjugate w₂.1.embedding) = w₂.1 := by
            cases b₂
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← NumberField.InfinitePlace.mk_embedding w₂.1]
              exact (NumberField.InfinitePlace.mk_eq_iff).mpr (Or.inr (by
                ext z; simp))
            · exact NumberField.InfinitePlace.mk_embedding w₂.1
          have hw : w₁ = w₂ := Subtype.ext (by rw [← hmk1, hval, hmk2])
          subst hw
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have hnr := (NumberField.InfinitePlace.isComplex_iff).mp w₁.2
            rw [NumberField.ComplexEmbedding.isReal_iff] at hnr
            exact hnr (by simpa using hval)
          · exfalso
            have hnr := (NumberField.InfinitePlace.isComplex_iff).mp w₁.2
            rw [NumberField.ComplexEmbedding.isReal_iff] at hnr
            exact hnr (by simpa using hval.symm)
          · rfl,
         by
          intro ⟨φ, hφ⟩
          have hwC : (NumberField.InfinitePlace.mk φ).IsComplex := by
            rw [NumberField.InfinitePlace.isComplex_iff]
            intro hreal
            have hmk : NumberField.InfinitePlace.mk (NumberField.InfinitePlace.mk φ).embedding =
                NumberField.InfinitePlace.mk φ := NumberField.InfinitePlace.mk_embedding _
            rcases (NumberField.InfinitePlace.mk_eq_iff).mp hmk with h | h
            · rw [h] at hreal; exact hφ hreal
            · apply hφ
              rw [NumberField.ComplexEmbedding.isReal_iff] at hreal ⊢
              rw [← h, hreal]
              exact hreal
          have hmk : NumberField.InfinitePlace.mk (NumberField.InfinitePlace.mk φ).embedding =
              NumberField.InfinitePlace.mk φ := NumberField.InfinitePlace.mk_embedding _
          rcases (NumberField.InfinitePlace.mk_eq_iff).mp hmk with h | h
          · refine ⟨(⟨NumberField.InfinitePlace.mk φ, hwC⟩, true), Subtype.ext (by simpa using h)⟩
          · refine ⟨(⟨NumberField.InfinitePlace.mk φ, hwC⟩, false), Subtype.ext (by simpa using h)⟩⟩
    rw [← Fintype.sum_equiv eC (fun p => ((eC p).1 (x * y)).re) (fun φ => (φ.1 (x * y)).re) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_bool, Fin.sum_univ_two]
    have htrue : ((eC (w, true)).1 (x * y)).re = (w.1.embedding (x * y)).re := rfl
    have hfalse : ((eC (w, false)).1 (x * y)).re = (w.1.embedding (x * y)).re := by
      change (NumberField.ComplexEmbedding.conjugate w.1.embedding (x * y)).re = _
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
      simp
    rw [htrue, hfalse, map_mul, Complex.mul_re]
    simp only [JDiag, stdCoord_inr_zero, stdCoord_inr_one]
    ring

/-- The trace-dual `𝓞 K`-submodule of a nonzero fractional ideal `I`. -/
def dualSubmodule (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    Submodule (𝓞 K) K where
  carrier := { β : K | ∀ α ∈ (I.val : Set K), ∃ k : ℤ, Algebra.trace ℚ K (α * β) = (k : ℚ) }
  add_mem' {β₁ β₂} h₁ h₂ α hα := by
    obtain ⟨k₁, hk₁⟩ := h₁ α hα
    obtain ⟨k₂, hk₂⟩ := h₂ α hα
    exact ⟨k₁ + k₂, by rw [mul_add, map_add, hk₁, hk₂]; push_cast; rfl⟩
  zero_mem' α _ := ⟨0, by simp⟩
  smul_mem' r {β} hβ α hα := by
    have hrα : r • α ∈ (I.val : Set K) := I.val.val.smul_mem r hα
    obtain ⟨k, hk⟩ := hβ (r • α) hrα
    refine ⟨k, ?_⟩
    have heq : α * (r • β) = (r • α) * β := by
      simp [Algebra.smul_def, mul_comm, mul_left_comm]
    rw [heq, hk]

/-- The `ℚ`-basis of `K` dual to `NumberField.basisOfFractionalIdeal K I` under `traceForm`. -/
noncomputable def dualBasisOfFrac (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K)) ℚ K :=
  (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K)
    (NumberField.basisOfFractionalIdeal K I)

lemma mem_dualSubmodule_iff (K : Type*) [Field K] [NumberField K] (I : FracUnit K) (β : K) :
    β ∈ dualSubmodule K I ↔
      ∀ i, ∃ k : ℤ, (dualBasisOfFrac K I).repr β i = (k : ℚ) := by
  constructor
  · intro hβ i
    have hrepr : (dualBasisOfFrac K I).repr β i =
        Algebra.trace ℚ K (NumberField.basisOfFractionalIdeal K I i * β) := by
      rw [dualBasisOfFrac, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply,
        mul_comm]
    rw [hrepr]
    have hmem : NumberField.basisOfFractionalIdeal K I i ∈ (I.val : Set K) := by
      rw [NumberField.basisOfFractionalIdeal_apply]
      exact (NumberField.fractionalIdealBasis K I.val i).2
    exact hβ _ hmem
  · intro h β_α hα
    let bZ := NumberField.fractionalIdealBasis K I.val
    have hα_eq : β_α = ∑ i, ((bZ.repr ⟨β_α, hα⟩ i : ℤ) : ℚ) •
        NumberField.basisOfFractionalIdeal K I i := by
      have h1 : (⟨β_α, hα⟩ : ↥(I.val : Submodule (𝓞 K) K)) =
          ∑ i, bZ.repr ⟨β_α, hα⟩ i • bZ i := (bZ.sum_repr ⟨β_α, hα⟩).symm
      have h2 := congrArg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      change β_α = _ at h2
      conv_lhs => rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [NumberField.basisOfFractionalIdeal_apply]
      simp [bZ, Algebra.smul_def]
    choose k hk using h
    refine ⟨∑ i, bZ.repr ⟨β_α, hα⟩ i * k i, ?_⟩
    conv_lhs => rw [hα_eq]
    rw [Finset.sum_mul, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have htr : Algebra.trace ℚ K (NumberField.basisOfFractionalIdeal K I i * β) = (k i : ℚ) := by
      rw [mul_comm, ← Algebra.traceForm_apply, ← LinearMap.BilinForm.dualBasis_repr_apply]
      exact hk i
    rw [htr]

lemma dualBasisOfFrac_mem (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (i : Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K)) :
    dualBasisOfFrac K I i ∈ dualSubmodule K I := by
  rw [mem_dualSubmodule_iff]
  intro j
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

/-- The trace-dual fractional ideal `dualFrac K I` as a unit fractional ideal. -/
noncomputable def dualFrac (K : Type*) [Field K] [NumberField K] (I : FracUnit K) : FracUnit K := by
  let S : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    { val := dualSubmodule K I
      property := by
        obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
          (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K)))
          (dualBasisOfFrac K I)
        refine ⟨d.1, d.2, fun β hβ => ?_⟩
        have hcoords := (mem_dualSubmodule_iff K I β).mp hβ
        choose k hk using hcoords
        have hβ_eq : β = ∑ i, (k i : ℚ) • dualBasisOfFrac K I i := by
          have h1 := ((dualBasisOfFrac K I).sum_repr β).symm
          simpa [hk] using h1
        have hterm : ∀ i, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a =
            (d.1 : 𝓞 K) • ((k i : ℚ) • dualBasisOfFrac K I i) := fun i => by
          obtain ⟨a, ha⟩ := hd i (Finset.mem_univ i)
          refine ⟨k i • a, ?_⟩
          have ha' : algebraMap (𝓞 K) K a = d.1 • dualBasisOfFrac K I i := ha
          have hkz : k i • dualBasisOfFrac K I i = (k i : ℚ) • dualBasisOfFrac K I i := by
            rw [zsmul_eq_mul, Algebra.smul_def]
            simp
          rw [map_zsmul, ha', smul_comm, hkz]
        choose a ha using hterm
        refine ⟨∑ i, a i, ?_⟩
        rw [map_sum, hβ_eq, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => ha i }
  have hS_ne : S ≠ 0 := by
    intro h0
    have h1 : (1 : K) ≠ 0 := one_ne_zero
    have hnonempty : Nonempty (Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hzero : (1 : K) = 0 := by
        have := ((dualBasisOfFrac K I).sum_repr (1 : K)).symm
        simp at this
      exact h1 hzero
    obtain ⟨i₀⟩ := hnonempty
    have hmem : dualBasisOfFrac K I i₀ ∈ (S : Set K) := dualBasisOfFrac_mem K I i₀
    rw [h0] at hmem
    have hzero : dualBasisOfFrac K I i₀ = 0 := by
      simpa [FractionalIdeal.mem_zero_iff] using hmem
    exact (dualBasisOfFrac K I).ne_zero i₀ hzero
  exact Units.mk0 S hS_ne

lemma mem_dualFrac_iff (K : Type*) [Field K] [NumberField K] (I : FracUnit K) (β : K) :
    β ∈ (dualFrac K I).val ↔
      ∀ α ∈ (I.val : Set K), ∃ k : ℤ, Algebra.trace ℚ K (α * β) = (k : ℚ) :=
  Iff.rfl

/-- Algebraic duality identity: `dualFrac K I = I⁻¹ * dualFrac K 1`. -/
lemma dualFrac_eq_inv_mul_dualOne (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    dualFrac K I = I⁻¹ * dualFrac K 1 := by
  apply Units.ext
  change (dualFrac K I).val = I⁻¹.val * (dualFrac K 1).val
  apply le_antisymm
  · have hmul : I.val * (dualFrac K I).val ≤ (dualFrac K 1).val := by
      rw [FractionalIdeal.mul_le]
      intro α hα β hβ
      rw [mem_dualFrac_iff] at hβ ⊢
      intro γ hγ
      have hγα : γ * α ∈ (I.val : Set K) := by
        obtain ⟨r, hr⟩ : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = γ := by
          simpa [FractionalIdeal.mem_one_iff] using hγ
        rw [← hr, ← Algebra.smul_def]
        exact I.val.val.smul_mem r hα
      simpa [mul_assoc] using hβ (γ * α) hγα
    calc
      (dualFrac K I).val = (I⁻¹.val * I.val) * (dualFrac K I).val := by
        have h : I⁻¹.val * I.val = 1 := congrArg Units.val (inv_mul_cancel I)
        rw [h, one_mul]
      _ = I⁻¹.val * (I.val * (dualFrac K I).val) := mul_assoc _ _ _
      _ ≤ I⁻¹.val * (dualFrac K 1).val :=
        FractionalIdeal.mul_le.mpr fun x hx y hy => FractionalIdeal.mul_mem_mul hx (hmul hy)
  · rw [FractionalIdeal.mul_le]
    intro x hx y hy
    rw [mem_dualFrac_iff] at hy ⊢
    intro α hα
    have hαx : α * x ∈ ((1 : FracUnit K).val : Set K) := by
      have hmul : I.val * I⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel I)
      change α * x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
      rw [← hmul]
      exact FractionalIdeal.mul_mem_mul hα hx
    simpa [mul_assoc] using hy (α * x) hαx

/-- Equivalence between `Fin (Module.finrank ℚ K)` and `mixedEmbedding.index K`. -/
noncomputable def indexFinEquiv (K : Type*) [Field K] [NumberField K] :
    Fin (Module.finrank ℚ K) ≃ NumberField.mixedEmbedding.index K := by
  have hcard : Fintype.card (NumberField.mixedEmbedding.index K) = Module.finrank ℚ K := by
    simp only [NumberField.mixedEmbedding.index, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin]
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    linarith [mul_comm 2 (Fintype.card { w : NumberField.InfinitePlace K // w.IsComplex })]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Equivalence between `Fin (Module.finrank ℚ K)` and the `ℤ`-basis index of `I`. -/
noncomputable def fracIndexFinEquiv (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    Fin (Module.finrank ℚ K) ≃
      Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥(I.val : Submodule (𝓞 K) K)) =
      Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal K I)]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Explicit `ℤ`-basis equivalence `Fin n → ℤ ≃ I`. -/
noncomputable def equivFracPoints (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ (I.val : Set K) :=
  let bZ := NumberField.fractionalIdealBasis K I.val
  let eI := fracIndexFinEquiv K I
  { toFun := fun k =>
      ⟨∑ j, (k j : ℚ) • NumberField.basisOfFractionalIdeal K I (eI j), by
        have h : (∑ j, (k j : ℚ) • NumberField.basisOfFractionalIdeal K I (eI j)) =
            ((∑ j, k j • bZ (eI j) : ↥(I.val : Submodule (𝓞 K) K)) : K) := by
          rw [AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [NumberField.basisOfFractionalIdeal_apply]
          simp [bZ, Algebra.smul_def]
        rw [h]
        exact (∑ j, k j • bZ (eI j)).2⟩
    invFun := fun α j => bZ.repr ⟨α.1, α.2⟩ (eI j)
    left_inv := fun k => by
      ext j
      dsimp only
      have h : ∀ hm, (⟨∑ i, (k i : ℚ) • NumberField.basisOfFractionalIdeal K I (eI i), hm⟩ :
          ↥(I.val : Submodule (𝓞 K) K)) = ∑ i, k i • bZ (eI i) := fun _ => by
        apply Subtype.ext
        change (∑ i, (k i : ℚ) • NumberField.basisOfFractionalIdeal K I (eI i)) =
          ((∑ i, k i • bZ (eI i) : ↥(I.val : Submodule (𝓞 K) K)) : K)
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [NumberField.basisOfFractionalIdeal_apply]
        simp [bZ, Algebra.smul_def]
      rw [h, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_zsmul, Finsupp.coe_smul,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : eI i ≠ eI j := fun h' => hij (eI.injective h')
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    right_inv := fun α => by
      apply Subtype.ext
      dsimp only
      have h1 := (bZ.sum_repr ⟨α.1, α.2⟩).symm
      have h2 := congrArg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      change α.1 = _ at h2
      conv_rhs => rw [h2]
      rw [← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [NumberField.basisOfFractionalIdeal_apply]
      simp [bZ, Algebra.smul_def] }

/-- Explicit `ℤ`-basis equivalence `Fin n → ℤ ≃ dualFrac K I`. -/
noncomputable def equivDualFracPoints (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    (Fin (Module.finrank ℚ K) → ℤ) ≃ ((dualFrac K I).val : Set K) :=
  let bD := dualBasisOfFrac K I
  let eI := fracIndexFinEquiv K I
  { toFun := fun m =>
      ⟨∑ j, (m j : ℚ) • bD (eI j), by
        change ∑ j, (m j : ℚ) • bD (eI j) ∈ dualSubmodule K I
        rw [mem_dualSubmodule_iff]
        intro i
        refine ⟨m (eI.symm i), ?_⟩
        change (bD.repr (∑ j, (m j : ℚ) • bD (eI j))) i = _
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (eI.symm i)]
        · simp
        · intro j _ hj
          have hne : eI j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    invFun := fun β j => Classical.choose ((mem_dualSubmodule_iff K I β.1).mp β.2 (eI j))
    left_inv := fun m => by
      ext j
      dsimp only
      have hmem : ∑ i, (m i : ℚ) • bD (eI i) ∈ dualSubmodule K I := by
        rw [mem_dualSubmodule_iff]
        intro i
        refine ⟨m (eI.symm i), ?_⟩
        change (bD.repr (∑ j, (m j : ℚ) • bD (eI j))) i = _
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (eI.symm i)]
        · simp
        · intro k _ hk
          have hne : eI k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hspec := Classical.choose_spec
        ((mem_dualSubmodule_iff K I (∑ i, (m i : ℚ) • bD (eI i))).mp hmem (eI j))
      have hrepr : bD.repr (∑ i, (m i : ℚ) • bD (eI i)) (eI j) = (m j : ℚ) := by
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : eI i ≠ eI j := fun h' => hij (eI.injective h')
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      exact Int.cast_injective (α := ℚ) (hspec.symm.trans hrepr)
    right_inv := fun β => by
      apply Subtype.ext
      dsimp only
      have h1 := (bD.sum_repr β.1).symm
      conv_rhs => rw [h1]
      rw [← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hspec := Classical.choose_spec ((mem_dualSubmodule_iff K I β.1).mp β.2 (eI j))
      exact congrArg (· • bD (eI j)) hspec.symm }

/-- Coordinate matrix `B` of `basisOfFractionalIdeal K I` in `stdBasis K`. -/
noncomputable def basisMatrix (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.of fun p j =>
    stdCoord K (NumberField.basisOfFractionalIdeal K I (fracIndexFinEquiv K I j))
      (indexFinEquiv K p)

/-- Coordinate matrix `B*` of `dualBasisOfFrac K I` in `stdBasis K`. -/
noncomputable def dualBasisMatrix (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℝ :=
  Matrix.of fun p j =>
    stdCoord K (dualBasisOfFrac K I (fracIndexFinEquiv K I j)) (indexFinEquiv K p)

/-- Trace duality matrix identity: `Bᵀ * diag(JDiag) * B* = 1`. -/
lemma basisMatrix_transpose_mul_J_mul_dualBasisMatrix (K : Type*) [Field K] [NumberField K]
    (I : FracUnit K) :
    (basisMatrix K I)ᵀ * Matrix.diagonal (fun p => JDiag K (indexFinEquiv K p)) *
      dualBasisMatrix K I = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k, ((basisMatrix K I)ᵀ * Matrix.diagonal (fun p => JDiag K (indexFinEquiv K p))) i k =
      basisMatrix K I k i * JDiag K (indexFinEquiv K k) := fun k => by
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp_rw [h1]
  have hsum :
      (∑ k : Fin (Module.finrank ℚ K),
        basisMatrix K I k i * JDiag K (indexFinEquiv K k) * dualBasisMatrix K I k j) =
      ((Algebra.trace ℚ K
        (NumberField.basisOfFractionalIdeal K I (fracIndexFinEquiv K I i) *
          dualBasisOfFrac K I (fracIndexFinEquiv K I j)) : ℚ) : ℝ) := by
    rw [trace_eq_sum_JDiag K, ← Equiv.sum_comp (indexFinEquiv K)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [basisMatrix, dualBasisMatrix, Matrix.of_apply]
    ring
  rw [hsum]
  have hdual :
      Algebra.trace ℚ K
        (NumberField.basisOfFractionalIdeal K I (fracIndexFinEquiv K I i) *
          dualBasisOfFrac K I (fracIndexFinEquiv K I j)) =
      if i = j then (1 : ℚ) else 0 := by
    rw [← Algebra.traceForm_apply, dualBasisOfFrac,
      LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate ℚ K)
        (Algebra.traceForm_isSymm ℚ)]
    by_cases h : i = j
    · subst h; simp
    · have hne : fracIndexFinEquiv K I i ≠ fracIndexFinEquiv K I j :=
        fun h' => h (Equiv.injective _ h')
      simp [h, hne]
  rw [hdual]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Covolume formula: `|det (basisMatrix K I)| = absNorm I * 2^(-r₂) * √|discr K|`. -/
lemma abs_det_basisMatrix (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    |(basisMatrix K I).det| =
      (FractionalIdeal.absNorm I.val : ℝ) *
        (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(NumberField.discr K : ℝ)| := by
  let bStd := (NumberField.mixedEmbedding.stdBasis K).reindex (indexFinEquiv K).symm
  let bLat := (NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I).reindex
    (fracIndexFinEquiv K I).symm
  let f : NumberField.mixedEmbedding.mixedSpace K →ₗ[ℝ]
      NumberField.mixedEmbedding.mixedSpace K :=
    bStd.constr ℝ bLat
  have hf_apply : ∀ j, f (bStd j) = bLat j := fun j => bStd.constr_basis ℝ bLat j
  have hf_mat : LinearMap.toMatrix bStd bStd f = basisMatrix K I := by
    ext p j
    rw [LinearMap.toMatrix_apply, hf_apply]
    simp only [bStd, bLat, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
      Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
      NumberField.mixedEmbedding.fractionalIdealLatticeBasis_apply, basisMatrix, Matrix.of_apply,
      stdCoord]
  have hf_det : LinearMap.det f = (basisMatrix K I).det := by
    rw [← LinearMap.det_toMatrix bStd f, hf_mat]
  have hf_img : f '' ZSpan.fundamentalDomain bStd = ZSpan.fundamentalDomain bLat := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [ZSpan.mem_fundamentalDomain] at hx ⊢
      intro j
      have hrepr : bLat.repr (f x) j = bStd.repr x j := by
        have hx_eq : x = ∑ i, bStd.repr x i • bStd i := (bStd.sum_repr x).symm
        conv_lhs => rw [hx_eq, map_sum]
        simp_rw [map_smul, hf_apply]
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hrepr]
      exact hx j
    · intro hy
      refine ⟨∑ j, bLat.repr y j • bStd j, ?_, ?_⟩
      · rw [ZSpan.mem_fundamentalDomain] at hy ⊢
        intro j
        rw [map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simpa using hy j
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [map_sum]
        simp_rw [map_smul, hf_apply]
        exact bLat.sum_repr y
  have hdom_std : ZSpan.fundamentalDomain bStd =
      ZSpan.fundamentalDomain (NumberField.mixedEmbedding.stdBasis K) := by
    ext x
    simp only [ZSpan.mem_fundamentalDomain, bStd, Module.Basis.repr_reindex,
      Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
    exact ⟨fun h i => by simpa using h ((indexFinEquiv K).symm i), fun h i => h (indexFinEquiv K i)⟩
  have hdom_lat : ZSpan.fundamentalDomain bLat =
      ZSpan.fundamentalDomain (NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I) := by
    ext x
    simp only [ZSpan.mem_fundamentalDomain, bLat, Module.Basis.repr_reindex,
      Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
    exact ⟨fun h i => by simpa using h ((fracIndexFinEquiv K I).symm i),
      fun h i => h (fracIndexFinEquiv K I i)⟩
  have hvol_eq :
      volume (ZSpan.fundamentalDomain (NumberField.mixedEmbedding.fractionalIdealLatticeBasis K I)) =
        ENNReal.ofReal |(basisMatrix K I).det| := by
    rw [← hdom_lat, ← hf_img, Measure.addHaar_image_linearMap volume f, hf_det, hdom_std,
      NumberField.mixedEmbedding.volume_fundamentalDomain_stdBasis K, mul_one]
  have hvol_mathlib := NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis K I
  rw [NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis K, hvol_eq] at hvol_mathlib
  have hrhs_nn : 0 ≤ (FractionalIdeal.absNorm I.val : ℝ) *
      (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Real.sqrt |(NumberField.discr K : ℝ)| := by
    have hnorm_nn : 0 ≤ (FractionalIdeal.absNorm I.val : ℝ) := by
      have h := FractionalIdeal.absNorm_nonneg I.val
      exact_mod_cast h
    positivity
  have hvol_rhs :
      ENNReal.ofReal (FractionalIdeal.absNorm I.val : ℝ) *
        (2⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) =
      ENNReal.ofReal ((FractionalIdeal.absNorm I.val : ℝ) *
        (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(NumberField.discr K : ℝ)|) := by
    have hnorm_nn : 0 ≤ (FractionalIdeal.absNorm I.val : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg I.val
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hnorm_nn,
      ENNReal.ofReal_pow (by positivity)]
    have h2 : ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsq : ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) =
        ↑(NNReal.sqrt ‖NumberField.discr K‖₊) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
      congr 1
      ext
      simp [Int.norm_eq_abs]
    rw [h2, hsq, mul_assoc]
  rw [hvol_rhs] at hvol_mathlib
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) hrhs_nn).mp hvol_mathlib

lemma absNorm_pos (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    0 < (FractionalIdeal.absNorm I.val : ℝ) := by
  have hdet_ne : (basisMatrix K I).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det (basisMatrix_transpose_mul_J_mul_dualBasisMatrix K I)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_one] at h
    exact zero_ne_one h
  have hpos : 0 < |(basisMatrix K I).det| := abs_pos.mpr hdet_ne
  rw [abs_det_basisMatrix K I] at hpos
  have hfac : 0 < (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Real.sqrt |(NumberField.discr K : ℝ)| := by
    have hd : (NumberField.discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
    positivity
  have hnorm_nn : 0 ≤ (FractionalIdeal.absNorm I.val : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg I.val
  by_contra hle
  have h0 : (FractionalIdeal.absNorm I.val : ℝ) = 0 := le_antisymm (not_lt.mp hle) hnorm_nn
  rw [h0, zero_mul, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- `|det (dualBasisMatrix K I)| = |det (basisMatrix K (dualFrac K I))|`. -/
lemma abs_det_dualBasisMatrix (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    |(dualBasisMatrix K I).det| = |(basisMatrix K (dualFrac K I)).det| := by
  let n := Module.finrank ℚ K
  let b1 := dualBasisOfFrac K I
  let e1 := fracIndexFinEquiv K I
  let b2 := NumberField.basisOfFractionalIdeal K (dualFrac K I)
  let e2 := fracIndexFinEquiv K (dualFrac K I)
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (equivDualFracPoints K I).symm
      ⟨b2 (e2 j), by rw [NumberField.basisOfFractionalIdeal_apply]; exact (NumberField.fractionalIdealBasis K (dualFrac K I).val (e2 j)).2⟩ i
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (equivFracPoints K (dualFrac K I)).symm
      ⟨b1 (e1 j), dualBasisOfFrac_mem K I (e1 j)⟩ i
  have hU_rel : ∀ j, b2 (e2 j) = ∑ i, (U i j : ℚ) • b1 (e1 i) := fun j => by
    have h := congrArg Subtype.val ((equivDualFracPoints K I).apply_symm_apply
      ⟨b2 (e2 j), by rw [NumberField.basisOfFractionalIdeal_apply]; exact (NumberField.fractionalIdealBasis K (dualFrac K I).val (e2 j)).2⟩)
    simpa [U, equivDualFracPoints] using h.symm
  have hV_rel : ∀ j, b1 (e1 j) = ∑ i, (V i j : ℚ) • b2 (e2 i) := fun j => by
    have h := congrArg Subtype.val ((equivFracPoints K (dualFrac K I)).apply_symm_apply
      ⟨b1 (e1 j), dualBasisOfFrac_mem K I (e1 j)⟩)
    simpa [V, equivFracPoints] using h.symm
  have hmatU : basisMatrix K (dualFrac K I) = dualBasisMatrix K I * U.map (Int.cast : ℤ → ℝ) := by
    ext p j
    simp only [basisMatrix, dualBasisMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    change stdCoord K (b2 (e2 j)) (indexFinEquiv K p) = _
    rw [hU_rel j, stdCoord_sum]
    simp only [Finset.sum_apply, stdCoord_rat_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmatV : dualBasisMatrix K I = basisMatrix K (dualFrac K I) * V.map (Int.cast : ℤ → ℝ) := by
    ext p j
    simp only [basisMatrix, dualBasisMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    change stdCoord K (b1 (e1 j)) (indexFinEquiv K p) = _
    rw [hV_rel j, stdCoord_sum]
    simp only [Finset.sum_apply, stdCoord_rat_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdet_ne : (dualBasisMatrix K I).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det (basisMatrix_transpose_mul_J_mul_dualBasisMatrix K I)
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h
    exact zero_ne_one h
  have hU_det_cast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det U).symm
  have hV_det_cast : (V.map (Int.cast : ℤ → ℝ)).det = (V.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det V).symm
  have hUV : (U.det : ℝ) * (V.det : ℝ) = 1 := by
    have h1 : (dualBasisMatrix K I).det =
        (dualBasisMatrix K I).det * ((U.map (Int.cast : ℤ → ℝ)).det * (V.map (Int.cast : ℤ → ℝ)).det) := by
      conv_lhs => rw [hmatV, hmatU]
      rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
    have h2 : (U.map (Int.cast : ℤ → ℝ)).det * (V.map (Int.cast : ℤ → ℝ)).det = 1 := by
      exact mul_left_cancel₀ hdet_ne (by simpa using h1.symm)
    rwa [hU_det_cast, hV_det_cast] at h2
  have hU_abs : |(U.det : ℝ)| = 1 := by
    have hint : U.det * V.det = 1 := by
      exact Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, Int.cast_one]; exact hUV)
    have hunit : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨V.det, hint⟩
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  rw [hmatU, Matrix.det_mul, abs_mul, hU_det_cast, hU_abs, mul_one]

/-- Exact norm of the trace-dual fractional ideal: `N(I*) = (|discr K| * N(I))⁻¹`. -/
lemma absNorm_dualFrac (K : Type*) [Field K] [NumberField K] (I : FracUnit K) :
    (FractionalIdeal.absNorm (dualFrac K I).val : ℝ) =
      (|(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ))⁻¹ := by
  have hdet := congrArg (fun M => |M.det|) (basisMatrix_transpose_mul_J_mul_dualBasisMatrix K I)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, abs_one,
    abs_mul, abs_mul, abs_det_dualBasisMatrix, abs_det_basisMatrix K I,
    abs_det_basisMatrix K (dualFrac K I)] at hdet
  have hJ_det : |(Matrix.diagonal (fun p => JDiag K (indexFinEquiv K p))).det| =
      (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) := by
    rw [Matrix.det_diagonal, Finset.abs_prod,
      Fintype.prod_equiv (indexFinEquiv K) (fun p => |JDiag K (indexFinEquiv K p)|)
        (fun q => |JDiag K q|) (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    have h1 : (∏ _v : { w : NumberField.InfinitePlace K // w.IsReal }, |(1 : ℝ)|) = 1 := by simp
    have h2 : (∏ w : { w : NumberField.InfinitePlace K // w.IsComplex },
        ∏ i : Fin 2, |JDiag K (Sum.inr (w, i))|) =
        (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) := by
      have hinner : ∀ w : { w : NumberField.InfinitePlace K // w.IsComplex },
          (∏ i : Fin 2, |JDiag K (Sum.inr (w, i))|) = (2 : ℝ) ^ 2 := fun w => by
        rw [Fin.prod_univ_two]
        norm_num [JDiag]
      simp_rw [hinner, Finset.prod_const, Finset.card_univ, ← pow_mul]
    simpa [JDiag, h1] using h2
  rw [hJ_det] at hdet
  have hdisc_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hI_pos : 0 < (FractionalIdeal.absNorm I.val : ℝ) := absNorm_pos K I
  have hsq : Real.sqrt |(NumberField.discr K : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)| =
      |(NumberField.discr K : ℝ)| := Real.mul_self_sqrt hdisc_pos.le
  have h2pow :
      (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
        (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
        (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    calc
      (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
          (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
        = ((2 : ℝ)⁻¹ * (2 : ℝ) ^ 2 * (2 : ℝ)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
            rw [pow_mul, ← mul_pow, ← mul_pow]
      _ = 1 := by norm_num
  have hprod :
      |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
        (FractionalIdeal.absNorm (dualFrac K I).val : ℝ) = 1 := by
    calc
      |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
          (FractionalIdeal.absNorm (dualFrac K I).val : ℝ)
        = (Real.sqrt |(NumberField.discr K : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)|) *
            ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
              (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
              (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
            (FractionalIdeal.absNorm I.val : ℝ) *
            (FractionalIdeal.absNorm (dualFrac K I).val : ℝ) := by
              rw [hsq, h2pow, mul_one]
      _ = (FractionalIdeal.absNorm I.val : ℝ) *
            (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
            ((FractionalIdeal.absNorm (dualFrac K I).val : ℝ) *
              (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
              Real.sqrt |(NumberField.discr K : ℝ)|) := by ring
      _ = 1 := hdet
  exact eq_inv_of_mul_eq_one_right hprod

/-- Summability of the Gaussian weight over any nonzero fractional ideal `I`. -/
lemma summable_gaussWeight (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {t : NumberField.InfinitePlace K → ℝ} (ht : ∀ w, 0 < t w) :
    Summable (fun α : (I.val : Set K) => gaussWeight K t α.1) := by
  let B := basisMatrix K I
  let D := Matrix.diagonal (fun p => DDiag K t (indexFinEquiv K p))
  let Q := Bᵀ * D * B
  have hD_pos : ∀ p, 0 < DDiag K t (indexFinEquiv K p) := fun p => by
    cases h : indexFinEquiv K p with
    | inl v => simp only [DDiag]; exact sq_pos_of_pos (ht v.1)
    | inr wp => simp only [DDiag]; linarith [ht wp.1.1]
  have hB_det : B.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det (basisMatrix_transpose_mul_J_mul_dualBasisMatrix K I)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_one] at h
    exact zero_ne_one h
  have hQ_posDef : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (Bᵀ * D * B)ᵀ = Bᵀ * D * B
      simp [Matrix.transpose_mul, D, Matrix.mul_assoc]
    · have hBx_ne : B.mulVec x ≠ 0 := by
        intro h0
        apply hx
        have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det)
        have := congrArg (B⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hquad : dotProduct x (Q.mulVec x) =
          ∑ p, DDiag K t (indexFinEquiv K p) * (B.mulVec x p) ^ 2 := by
        calc
          dotProduct x (Q.mulVec x)
            = dotProduct (B.mulVec x) (D.mulVec (B.mulVec x)) := by
                simp only [Q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_transpose]
          _ = ∑ p, DDiag K t (indexFinEquiv K p) * (B.mulVec x p) ^ 2 := by
                simp only [dotProduct, D, Matrix.mulVec_diagonal]
                refine Finset.sum_congr rfl fun p _ => by ring
      rw [star_trivial, hquad]
      obtain ⟨p₀, hp₀⟩ : ∃ p₀, B.mulVec x p₀ ≠ 0 := Function.ne_iff.mp hBx_ne
      exact lt_of_lt_of_le (mul_pos (hD_pos p₀) (sq_pos_of_ne_zero hp₀))
        (Finset.single_le_sum (fun p _ => mul_nonneg (hD_pos p).le (sq_nonneg _))
          (Finset.mem_univ p₀))
  rw [← (equivFracPoints K I).summable_iff]
  have hsumC := summable_gaussian_posDef hQ_posDef 0 0
  have hsumR : Summable (fun k : Fin (Module.finrank ℚ K) → ℤ =>
      Real.exp (-Real.pi * dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ))))) := by
    have hnorm := hsumC.norm
    refine hnorm.congr fun k => ?_
    rw [Complex.norm_exp]
    simp
  refine hsumR.congr fun k => ?_
  change Real.exp (-Real.pi * dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ)))) =
    gaussWeight K t (equivFracPoints K I k).1
  rw [gaussWeight_eq_exp_sum_DDiag, ← Equiv.sum_comp (indexFinEquiv K)]
  congr 2
  have hBk : B.mulVec (fun i => (k i : ℝ)) =
      fun p => stdCoord K (equivFracPoints K I k).1 (indexFinEquiv K p) := by
    ext p
    have hval : (equivFracPoints K I k).1 =
        ∑ j, (k j : ℚ) • NumberField.basisOfFractionalIdeal K I (fracIndexFinEquiv K I j) := rfl
    rw [hval, stdCoord_sum]
    simp only [Matrix.mulVec, dotProduct, B, basisMatrix, Matrix.of_apply, Finset.sum_apply,
      stdCoord_rat_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc
    dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ)))
      = dotProduct (B.mulVec (fun i => (k i : ℝ))) (D.mulVec (B.mulVec (fun i => (k i : ℝ)))) := by
          simp only [Q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
    _ = ∑ p, DDiag K t (indexFinEquiv K p) *
          (stdCoord K (equivFracPoints K I k).1 (indexFinEquiv K p)) ^ 2 := by
          rw [hBk]
          simp only [dotProduct, D, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun p _ => by ring

/-- Gaussian Poisson summation formula on any nonzero fractional ideal `I` of `K`. -/
theorem poisson_fractionalIdeal (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {t : NumberField.InfinitePlace K → ℝ} (ht : ∀ w, 0 < t w) :
    (∑' α : (I.val : Set K), gaussWeight K t α.1) =
      (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
        ∏ w : NumberField.InfinitePlace K, t w)⁻¹ *
      ∑' β : ((dualFrac K I).val : Set K), gaussWeight K (fun w => (t w)⁻¹) β.1 := by
  let B := basisMatrix K I
  let Bstar := dualBasisMatrix K I
  let J := Matrix.diagonal (fun p => JDiag K (indexFinEquiv K p))
  let D := Matrix.diagonal (fun p => DDiag K t (indexFinEquiv K p))
  let Dinv := Matrix.diagonal (fun p => DDiag K (fun w => (t w)⁻¹) (indexFinEquiv K p))
  let Q := Bᵀ * D * B
  have hD_pos : ∀ p, 0 < DDiag K t (indexFinEquiv K p) := fun p => by
    cases h : indexFinEquiv K p with
    | inl v => simp only [DDiag]; exact sq_pos_of_pos (ht v.1)
    | inr wp => simp only [DDiag]; linarith [ht wp.1.1]
  have hBJB : Bᵀ * J * Bstar = 1 := basisMatrix_transpose_mul_J_mul_dualBasisMatrix K I
  have hB_det : B.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hBJB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_one] at h
    exact zero_ne_one h
  have hQ_posDef : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (Bᵀ * D * B)ᵀ = Bᵀ * D * B
      simp [Matrix.transpose_mul, D, Matrix.mul_assoc]
    · have hBx_ne : B.mulVec x ≠ 0 := by
        intro h0
        apply hx
        have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det)
        have := congrArg (B⁻¹.mulVec) h0
        rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hquad : dotProduct x (Q.mulVec x) =
          ∑ p, DDiag K t (indexFinEquiv K p) * (B.mulVec x p) ^ 2 := by
        calc
          dotProduct x (Q.mulVec x)
            = dotProduct (B.mulVec x) (D.mulVec (B.mulVec x)) := by
                simp only [Q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_transpose]
          _ = ∑ p, DDiag K t (indexFinEquiv K p) * (B.mulVec x p) ^ 2 := by
                simp only [dotProduct, D, Matrix.mulVec_diagonal]
                refine Finset.sum_congr rfl fun p _ => by ring
      rw [star_trivial, hquad]
      obtain ⟨p₀, hp₀⟩ : ∃ p₀, B.mulVec x p₀ ≠ 0 := Function.ne_iff.mp hBx_ne
      exact lt_of_lt_of_le (mul_pos (hD_pos p₀) (sq_pos_of_ne_zero hp₀))
        (Finset.single_le_sum (fun p _ => mul_nonneg (hD_pos p).le (sq_nonneg _))
          (Finset.mem_univ p₀))
  -- Identify `Q⁻¹ = Bstarᵀ * Dinv * Bstar`
  have hQinv : Q⁻¹ = Bstarᵀ * Dinv * Bstar := by
    have hBBstar : B * Bstarᵀ * J = 1 := by
      have hT : Bstarᵀ * J * B = 1 := by
        have h := congrArg Matrix.transpose hBJB
        simpa [Matrix.transpose_mul, J, Matrix.mul_assoc] using h
      have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
      have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
      have hBinv_eq : B⁻¹ = Bstarᵀ * J := Matrix.inv_eq_left_inv hT
      have h1 : B * (Bstarᵀ * J) = 1 := by rw [← hBinv_eq, hBinv]
      simpa [Matrix.mul_assoc] using h1
    have hJinv : J * Matrix.diagonal (fun p => (JDiag K (indexFinEquiv K p))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hne : JDiag K (indexFinEquiv K i) ≠ 0 := by
          cases h : indexFinEquiv K i with
          | inl _ => simp [JDiag]
          | inr wp =>
            rcases wp with ⟨w, r⟩
            fin_cases r <;> norm_num [JDiag]
        exact mul_inv_cancel₀ hne
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hD_J_Dinv : D * Matrix.diagonal (fun p => (JDiag K (indexFinEquiv K p))⁻¹) * Dinv = J := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, J]
        cases h : indexFinEquiv K i with
        | inl v =>
          simp only [DDiag, JDiag, inv_one, mul_one]
          have hv := (ht v.1).ne'
          field_simp [hv]
        | inr wp =>
          rcases wp with ⟨w, r⟩
          have hw := (ht w.1).ne'
          fin_cases r
          · simp only [DDiag, JDiag]
            field_simp [hw]
          · simp only [DDiag, JDiag]
            field_simp [hw]
      · simp [Matrix.diagonal_apply_ne _ hij, J]
    have hmul : Q * (Bstarᵀ * Dinv * Bstar) = 1 := by
      have hBBstar_eq : B * Bstarᵀ = Matrix.diagonal (fun p => (JDiag K (indexFinEquiv K p))⁻¹) := by
        calc
          B * Bstarᵀ = (B * Bstarᵀ * J) * Matrix.diagonal (fun p => (JDiag K (indexFinEquiv K p))⁻¹) := by
            rw [Matrix.mul_assoc, hJinv, Matrix.mul_one]
          _ = Matrix.diagonal (fun p => (JDiag K (indexFinEquiv K p))⁻¹) := by
            rw [hBBstar, Matrix.one_mul]
      calc
        Q * (Bstarᵀ * Dinv * Bstar)
          = Bᵀ * (D * (B * Bstarᵀ) * Dinv) * Bstar := by simp only [Q, Matrix.mul_assoc]
        _ = Bᵀ * J * Bstar := by rw [hBBstar_eq, hD_J_Dinv]
        _ = 1 := hBJB
    exact Matrix.inv_eq_right_inv hmul
  -- Evaluate `Real.sqrt Q.det`
  have hsqrtQ : Real.sqrt Q.det =
      Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
        ∏ w : NumberField.InfinitePlace K, t w := by
    have hD_det : D.det =
        (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
          (∏ w : NumberField.InfinitePlace K, t w) ^ 2 := by
      rw [Matrix.det_diagonal, Equiv.prod_comp (indexFinEquiv K), Fintype.prod_sum_type,
        Fintype.prod_prod_type]
      have hreal : (∏ v : { w : NumberField.InfinitePlace K // w.IsReal },
          DDiag K t (Sum.inl v)) =
          (∏ v : { w : NumberField.InfinitePlace K // w.IsReal }, t v.1) ^ 2 := by
        simp [DDiag, Finset.prod_pow]
      have hcomp : (∏ w : { w : NumberField.InfinitePlace K // w.IsComplex },
          ∏ i : Fin 2, DDiag K t (Sum.inr (w, i))) =
          (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
            (∏ w : { w : NumberField.InfinitePlace K // w.IsComplex }, t w.1) ^ 2 := by
        have hinner : ∀ w : { w : NumberField.InfinitePlace K // w.IsComplex },
            (∏ i : Fin 2, DDiag K t (Sum.inr (w, i))) = (2 : ℝ) ^ 2 * (t w.1) ^ 2 := fun w => by
          rw [Fin.prod_univ_two]
          simp only [DDiag]
          ring
        simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul,
          mul_comm 2, Finset.prod_pow]
      have hprod_split :
          (∏ w : NumberField.InfinitePlace K, t w) =
            (∏ v : { w : NumberField.InfinitePlace K // w.IsReal }, t v.1) *
            (∏ w : { w : NumberField.InfinitePlace K // w.IsComplex }, t w.1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
          (p := fun w : NumberField.InfinitePlace K => w.IsReal)]
        congr 1
        · exact Finset.prod_subtype _ (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
        · refine Finset.prod_bij (fun w hw => ⟨w, (NumberField.InfinitePlace.not_isReal_iff_isComplex).mp (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (NumberField.InfinitePlace.not_isReal_iff_isComplex).mpr w.2⟩, rfl⟩)
            (fun _ _ => rfl)
      rw [hreal, hcomp, hprod_split, mul_pow]
      ring
    have hQdet : Q.det =
        (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
          ∏ w : NumberField.InfinitePlace K, t w) ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hBsq : B.det * B.det = |(basisMatrix K I).det| ^ 2 := by
        rw [sq_abs, sq]
      calc
        B.det * D.det * B.det = (B.det * B.det) * D.det := by ring
        _ = |(basisMatrix K I).det| ^ 2 * D.det := by rw [hBsq]
        _ = ((FractionalIdeal.absNorm I.val : ℝ) *
              (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
              Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
            ((2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
              (∏ w : NumberField.InfinitePlace K, t w) ^ 2) := by
                rw [abs_det_basisMatrix K I, hD_det]
        _ = (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
              ∏ w : NumberField.InfinitePlace K, t w) ^ 2 := by
                have h2c :
                    ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) ^ 2 *
                      (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) = 1 := by
                  rw [← pow_mul, mul_comm _ 2, ← mul_pow]
                  norm_num
                calc
                  ((FractionalIdeal.absNorm I.val : ℝ) *
                        (2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
                        Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
                      ((2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
                        (∏ w : NumberField.InfinitePlace K, t w) ^ 2)
                    = (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
                          ∏ w : NumberField.InfinitePlace K, t w) ^ 2 *
                        (((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) ^ 2 *
                          (2 : ℝ) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K)) := by ring
                  _ = _ := by rw [h2c, mul_one]
    rw [hQdet, Real.sqrt_sq]
    have hI_pos := absNorm_pos K I
    have hprod_pos : 0 < ∏ w : NumberField.InfinitePlace K, t w :=
      Finset.prod_pos fun w _ => ht w
    positivity
  -- Apply `poisson_gaussian_real` and reindex by `equivFracPoints` / `equivDualFracPoints`
  have hpois := poisson_gaussian_real hQ_posDef
  rw [hsqrtQ, hQinv] at hpois
  rw [← (equivFracPoints K I).tsum_eq, ← (equivDualFracPoints K I).tsum_eq]
  have hlhs :
      (∑' k : Fin (Module.finrank ℚ K) → ℤ, gaussWeight K t (equivFracPoints K I k).1) =
      ∑' k : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-Real.pi * dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ)))) := by
    refine tsum_congr fun k => ?_
    rw [gaussWeight_eq_exp_sum_DDiag, ← Equiv.sum_comp (indexFinEquiv K)]
    congr 2
    have hBk : B.mulVec (fun i => (k i : ℝ)) =
        fun p => stdCoord K (equivFracPoints K I k).1 (indexFinEquiv K p) := by
      ext p
      have hval : (equivFracPoints K I k).1 =
          ∑ j, (k j : ℚ) • NumberField.basisOfFractionalIdeal K I (fracIndexFinEquiv K I j) := rfl
      rw [hval, stdCoord_sum]
      simp only [Matrix.mulVec, dotProduct, B, basisMatrix, Matrix.of_apply, Finset.sum_apply,
        stdCoord_rat_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    symm
    calc
      dotProduct (fun i => (k i : ℝ)) (Q.mulVec (fun i => (k i : ℝ)))
        = dotProduct (B.mulVec (fun i => (k i : ℝ))) (D.mulVec (B.mulVec (fun i => (k i : ℝ)))) := by
            simp only [Q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
      _ = ∑ p, DDiag K t (indexFinEquiv K p) *
            (stdCoord K (equivFracPoints K I k).1 (indexFinEquiv K p)) ^ 2 := by
            rw [hBk]
            simp only [dotProduct, D, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun p _ => by ring
  have hrhs :
      (∑' m : Fin (Module.finrank ℚ K) → ℤ,
        gaussWeight K (fun w => (t w)⁻¹) (equivDualFracPoints K I m).1) =
      ∑' m : Fin (Module.finrank ℚ K) → ℤ,
        Real.exp (-Real.pi *
          dotProduct (fun i => (m i : ℝ)) ((Bstarᵀ * Dinv * Bstar).mulVec (fun i => (m i : ℝ)))) := by
    refine tsum_congr fun m => ?_
    rw [gaussWeight_eq_exp_sum_DDiag, ← Equiv.sum_comp (indexFinEquiv K)]
    congr 2
    have hBsm : Bstar.mulVec (fun i => (m i : ℝ)) =
        fun p => stdCoord K (equivDualFracPoints K I m).1 (indexFinEquiv K p) := by
      ext p
      have hval : (equivDualFracPoints K I m).1 =
          ∑ j, (m j : ℚ) • dualBasisOfFrac K I (fracIndexFinEquiv K I j) := rfl
      rw [hval, stdCoord_sum]
      simp only [Matrix.mulVec, dotProduct, Bstar, dualBasisMatrix, Matrix.of_apply,
        Finset.sum_apply, stdCoord_rat_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_intCast]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    symm
    calc
      dotProduct (fun i => (m i : ℝ)) ((Bstarᵀ * Dinv * Bstar).mulVec (fun i => (m i : ℝ)))
        = dotProduct (Bstar.mulVec (fun i => (m i : ℝ)))
            (Dinv.mulVec (Bstar.mulVec (fun i => (m i : ℝ)))) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose]
      _ = ∑ p, DDiag K (fun w => (t w)⁻¹) (indexFinEquiv K p) *
            (stdCoord K (equivDualFracPoints K I m).1 (indexFinEquiv K p)) ^ 2 := by
            rw [hBsm]
            simp only [dotProduct, Dinv, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlhs, hrhs]
  exact hpois

/-- Monotonicity of `gaussWeight` in the positive place weights `t`. -/
lemma gaussWeight_anti (K : Type*) [Field K] [NumberField K]
    {t₁ t₂ : NumberField.InfinitePlace K → ℝ}
    (ht₁ : ∀ w, 0 < t₁ w) (hle : ∀ w, t₁ w ≤ t₂ w) (α : K) :
    gaussWeight K t₂ α ≤ gaussWeight K t₁ α := by
  unfold gaussWeight
  apply Real.exp_le_exp.mpr
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 :
      (∑ v : { w : NumberField.InfinitePlace K // w.IsReal }, (t₁ v.1 * v.1 α) ^ 2) ≤
      ∑ v : { w : NumberField.InfinitePlace K // w.IsReal }, (t₂ v.1 * v.1 α) ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hv : 0 ≤ v.1 α := apply_nonneg v.1 α
    have hmul : t₁ v.1 * v.1 α ≤ t₂ v.1 * v.1 α := mul_le_mul_of_nonneg_right (hle v.1) hv
    exact pow_le_pow_left₀ (mul_nonneg (ht₁ v.1).le hv) hmul 2
  have h2 :
      (∑ w : { w : NumberField.InfinitePlace K // w.IsComplex }, 2 * t₁ w.1 * (w.1 α) ^ 2) ≤
      ∑ w : { w : NumberField.InfinitePlace K // w.IsComplex }, 2 * t₂ w.1 * (w.1 α) ^ 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    have hsq : 0 ≤ (w.1 α) ^ 2 := sq_nonneg _
    nlinarith [hle w.1]
  nlinarith

/-- Monotonicity of the lattice Gaussian theta series in the positive place weights `t`. -/
lemma tsum_gaussWeight_anti (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {t₁ t₂ : NumberField.InfinitePlace K → ℝ}
    (ht₁ : ∀ w, 0 < t₁ w) (hle : ∀ w, t₁ w ≤ t₂ w) :
    (∑' α : (I.val : Set K), gaussWeight K t₂ α.1) ≤
      ∑' α : (I.val : Set K), gaussWeight K t₁ α.1 := by
  have ht₂ : ∀ w, 0 < t₂ w := fun w => lt_of_lt_of_le (ht₁ w) (hle w)
  exact Summable.tsum_le_tsum (fun α => gaussWeight_anti K ht₁ hle α.1)
    (summable_gaussWeight K I ht₂) (summable_gaussWeight K I ht₁)



/-- The log-vector of a nonzero element `α : K` in Dirichlet's `logSpace K`. -/
noncomputable def logVec (K : Type*) [Field K] [NumberField K] (α : K) :
    NumberField.Units.dirichletUnitTheorem.logSpace K :=
  fun v => (v.1.mult : ℝ) * Real.log (v.1 α)

lemma logVec_mul (K : Type*) [Field K] [NumberField K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    logVec K (α * β) = logVec K α + logVec K β := by
  ext v
  simp only [logVec, Pi.add_apply, map_mul]
  have h1 : v.1 α ≠ 0 := (map_ne_zero v.1).mpr hα
  have h2 : v.1 β ≠ 0 := (map_ne_zero v.1).mpr hβ
  rw [Real.log_mul h1 h2, mul_add]

lemma logVec_unit_mul (K : Type*) [Field K] [NumberField K] (ε : (𝓞 K)ˣ) {α : K}
    (hα : α ≠ 0) :
    logVec K (algebraMap (𝓞 K) K ε.1 * α) =
      NumberField.Units.logEmbedding K (Additive.ofMul ε) + logVec K α := by
  have hε0 : algebraMap (𝓞 K) K ε.1 ≠ 0 := by
    intro h0
    have h1 : (ε.1 : 𝓞 K) = 0 := IsFractionRing.injective (𝓞 K) K (by rw [map_zero]; exact h0)
    exact ε.ne_zero h1
  rw [logVec_mul K hε0 hα]
  rfl

/-- Shifting `fullCoord K T u` by `logVec K α` scales the norm parameter `T` by `|norm ℚ α|`. -/
lemma fullCoord_add_logVec (K : Type*) [Field K] [NumberField K] {T : ℝ} (hT : 0 < T)
    (u : NumberField.Units.dirichletUnitTheorem.logSpace K) {α : K} (hα : α ≠ 0)
    (w : NumberField.InfinitePlace K) :
    fullCoord K T u w + (w.mult : ℝ) * Real.log (w α) =
      fullCoord K (|(Algebra.norm ℚ α : ℝ)| * T) (u + logVec K α) w := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  have hnorm_eq : (∏ v : NumberField.InfinitePlace K, (v α) ^ v.mult) =
      |(Algebra.norm ℚ α : ℝ)| := by
    have h := NumberField.InfinitePlace.prod_eq_abs_norm α
    simpa using h
  have hpos_v : ∀ v : NumberField.InfinitePlace K, 0 < v α := fun v =>
    lt_of_le_of_ne (apply_nonneg v α) ((map_ne_zero v).mpr hα).symm
  have hnorm_pos : 0 < |(Algebra.norm ℚ α : ℝ)| := by
    rw [← hnorm_eq]
    exact Finset.prod_pos fun v _ => pow_pos (hpos_v v) _
  have hlog_norm : Real.log |(Algebra.norm ℚ α : ℝ)| =
      ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v α) := by
    rw [← hnorm_eq, Real.log_prod (fun v _ => (pow_pos (hpos_v v) _).ne')]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_pow]
  by_cases hw : w = w₀
  · subst hw
    unfold fullCoord
    rw [dif_pos rfl, dif_pos rfl, Real.log_mul hnorm_pos.ne' hT.ne', hlog_norm]
    have hsplit :
        (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v α)) =
          (w₀.mult : ℝ) * Real.log (w₀ α) +
            ∑ v : { v : NumberField.InfinitePlace K // v ≠ w₀ }, (v.1.mult : ℝ) * Real.log (v.1 α) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      congr 1
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v _ => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit]
    simp only [Pi.add_apply, logVec, Finset.sum_add_distrib]
    ring
  · unfold fullCoord
    rw [dif_neg hw, dif_neg hw]
    simp [logVec]

/-- Negating `fullCoord K T u` equals `fullCoord K T⁻¹ (-u)`. -/
lemma neg_fullCoord (K : Type*) [Field K] [NumberField K] {T : ℝ}
    (u : NumberField.Units.dirichletUnitTheorem.logSpace K)
    (w : NumberField.InfinitePlace K) :
    -fullCoord K T u w = fullCoord K T⁻¹ (-u) w := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  by_cases hw : w = w₀
  · subst hw
    unfold fullCoord
    rw [dif_pos rfl, dif_pos rfl, Real.log_inv]
    simp [Finset.sum_neg_distrib]
    ring
  · unfold fullCoord
    rw [dif_neg hw, dif_neg hw]
    simp

/-- Product of `exp (fullCoord K T u w)` over all infinite places equals `T`. -/
lemma prod_exp_fullCoord (K : Type*) [Field K] [NumberField K] {T : ℝ} (hT : 0 < T)
    (u : NumberField.Units.dirichletUnitTheorem.logSpace K) :
    (∏ w : NumberField.InfinitePlace K, Real.exp (fullCoord K T u w)) = T := by
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  rw [← Real.exp_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
  have h1 : fullCoord K T u w₀ =
      Real.log T - ∑ v : { v : NumberField.InfinitePlace K // v ≠ w₀ }, u v := by
    unfold fullCoord; rw [dif_pos rfl]
  have h2 : (∑ w ∈ Finset.univ.erase w₀, fullCoord K T u w) =
      ∑ v : { v : NumberField.InfinitePlace K // v ≠ w₀ }, u v := by
    refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun v _ => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩)
      (fun w hw => by
        unfold fullCoord
        rw [dif_neg (Finset.mem_erase.mp hw).1])
  rw [h1, h2, sub_add_cancel, Real.exp_log hT]

/-- Exact relation between `2^(r₁+r₂) * gaussWeight` and the product of `placeKernel`. -/
lemma two_pow_mul_gaussWeight_eq_prod_placeKernel (K : Type*) [Field K] [NumberField K]
    {T : ℝ} (hT : 0 < T) (u : NumberField.Units.dirichletUnitTheorem.logSpace K)
    {α : K} (hα : α ≠ 0) :
    (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K) *
      gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α =
    ∏ w : NumberField.InfinitePlace K,
      placeKernel w (Real.exp (fullCoord K (|(Algebra.norm ℚ α : ℝ)| * T) (u + logVec K α) w)) := by
  have hpos_v : ∀ w : NumberField.InfinitePlace K, 0 < w α := fun w =>
    lt_of_le_of_ne (apply_nonneg w α) ((map_ne_zero w).mpr hα).symm
  have hfactor : ∀ w : NumberField.InfinitePlace K,
      Real.exp (fullCoord K (|(Algebra.norm ℚ α : ℝ)| * T) (u + logVec K α) w) =
        Real.exp (fullCoord K T u w) * (w α) ^ w.mult := fun w => by
    rw [← fullCoord_add_logVec K hT u hα w, Real.exp_add, ← Real.log_pow,
      Real.exp_log (pow_pos (hpos_v w) _)]
  simp_rw [hfactor]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun w : NumberField.InfinitePlace K => w.IsReal)]
  have hreal :
      (∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => w.IsReal),
        placeKernel w (Real.exp (fullCoord K T u w) * (w α) ^ w.mult)) =
      (2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
        Real.exp (-Real.pi *
          ∑ v : { w : NumberField.InfinitePlace K // w.IsReal },
            (Real.exp (fullCoord K T u v.1) * v.1 α) ^ 2) := by
    have hbij :
        (∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => w.IsReal),
          placeKernel w (Real.exp (fullCoord K T u w) * (w α) ^ w.mult)) =
        ∏ v : { w : NumberField.InfinitePlace K // w.IsReal },
          placeKernel v.1 (Real.exp (fullCoord K T u v.1) * (v.1 α) ^ v.1.mult) :=
      Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hterm : ∀ v : { w : NumberField.InfinitePlace K // w.IsReal },
        placeKernel v.1 (Real.exp (fullCoord K T u v.1) * (v.1 α) ^ v.1.mult) =
          2 * Real.exp (-Real.pi * (Real.exp (fullCoord K T u v.1) * v.1 α) ^ 2) := fun v => by
      simp [placeKernel, OMA.S_mo_314747.realKernel, v.2, NumberField.InfinitePlace.mult_isReal]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.mul_sum]
  have hcomp :
      (∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal),
        placeKernel w (Real.exp (fullCoord K T u w) * (w α) ^ w.mult)) =
      (2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        Real.exp (-Real.pi *
          ∑ w : { w : NumberField.InfinitePlace K // w.IsComplex },
            2 * Real.exp (fullCoord K T u w.1) * (w.1 α) ^ 2) := by
    have hbij :
        (∏ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace K => ¬w.IsReal),
          placeKernel w (Real.exp (fullCoord K T u w) * (w α) ^ w.mult)) =
        ∏ w : { w : NumberField.InfinitePlace K // w.IsComplex },
          placeKernel w.1 (Real.exp (fullCoord K T u w.1) * (w.1 α) ^ w.1.mult) :=
      Finset.prod_bij
        (fun w hw => ⟨w, (NumberField.InfinitePlace.not_isReal_iff_isComplex).mp (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (NumberField.InfinitePlace.not_isReal_iff_isComplex).mpr w.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hterm : ∀ w : { w : NumberField.InfinitePlace K // w.IsComplex },
        placeKernel w.1 (Real.exp (fullCoord K T u w.1) * (w.1 α) ^ w.1.mult) =
          2 * Real.exp (-Real.pi * (2 * Real.exp (fullCoord K T u w.1) * (w.1 α) ^ 2)) := fun w => by
      have hnr : ¬w.1.IsReal := (NumberField.InfinitePlace.not_isReal_iff_isComplex).mpr w.2
      simp only [placeKernel, hnr, ↓reduceIte, OMA.S_mo_314747.complexKernel,
        NumberField.InfinitePlace.mult_isComplex]
      congr 2
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.mul_sum]
  rw [hreal, hcomp, pow_add, gaussWeight, mul_add, Real.exp_add]
  ring

/-- Surjective homomorphism from `(𝓞 K)ˣ` onto `NumberField.Units.unitLattice K`. -/
noncomputable def unitToLattice (K : Type*) [Field K] [NumberField K] :
    (𝓞 K)ˣ → NumberField.Units.unitLattice K :=
  fun ε => ⟨NumberField.Units.logEmbedding K (Additive.ofMul ε),
    Submodule.mem_map_of_mem trivial⟩

lemma unitToLattice_mul (K : Type*) [Field K] [NumberField K] (ε₁ ε₂ : (𝓞 K)ˣ) :
    unitToLattice K (ε₁ * ε₂) = unitToLattice K ε₁ + unitToLattice K ε₂ := by
  apply Subtype.ext
  exact map_add (NumberField.Units.logEmbedding K) (Additive.ofMul ε₁) (Additive.ofMul ε₂)

lemma unitToLattice_eq_zero_iff (K : Type*) [Field K] [NumberField K] (ε : (𝓞 K)ˣ) :
    unitToLattice K ε = 0 ↔ ε ∈ NumberField.Units.torsion K := by
  constructor
  · intro h
    exact (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mpr h

lemma unitToLattice_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (unitToLattice K) := by
  rintro ⟨v, hv⟩
  rw [NumberField.Units.unitLattice, Submodule.mem_map] at hv
  obtain ⟨x, -, hx⟩ := hv
  exact ⟨Additive.toMul x, Subtype.ext hx⟩

/-- Summing a `unitLattice`-invariant function over `(𝓞 K)ˣ` multiplies by `torsionOrder K`. -/
lemma tsum_units_comp_unitToLattice (K : Type*) [Field K] [NumberField K]
    (f : NumberField.Units.unitLattice K → ENNReal) :
    (∑' ε : (𝓞 K)ˣ, f (unitToLattice K ε)) =
      (NumberField.Units.torsionOrder K : ENNReal) *
        ∑' g : NumberField.Units.unitLattice K, f g := by
  choose sec hsec using unitToLattice_surjective K
  let eUnit : NumberField.Units.unitLattice K × NumberField.Units.torsion K ≃ (𝓞 K)ˣ :=
    Equiv.ofBijective (fun p => sec p.1 * p.2.1)
      ⟨by
        intro ⟨g₁, ζ₁⟩ ⟨g₂, ζ₂⟩ h
        have hlat : unitToLattice K (sec g₁ * ζ₁.1) = unitToLattice K (sec g₂ * ζ₂.1) :=
          congrArg (unitToLattice K) h
        rw [unitToLattice_mul, unitToLattice_mul, hsec, hsec,
          (unitToLattice_eq_zero_iff K ζ₁.1).mpr ζ₁.2,
          (unitToLattice_eq_zero_iff K ζ₂.1).mpr ζ₂.2, add_zero, add_zero] at hlat
        subst hlat
        have hζ : ζ₁.1 = ζ₂.1 := mul_left_cancel h
        exact Prod.ext rfl (Subtype.ext hζ),
       by
        intro ε
        let g := unitToLattice K ε
        have hmem : (sec g)⁻¹ * ε ∈ NumberField.Units.torsion K := by
          rw [← unitToLattice_eq_zero_iff]
          have h1 : unitToLattice K (sec g * ((sec g)⁻¹ * ε)) = unitToLattice K ε := by
            rw [mul_inv_cancel_left]
          rw [unitToLattice_mul, hsec] at h1
          exact add_left_cancel (a := g) (by rw [add_zero]; exact h1)
        exact ⟨(g, ⟨(sec g)⁻¹ * ε, hmem⟩), mul_inv_cancel_left (sec g) ε⟩⟩
  have : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  rw [← eUnit.tsum_eq]
  have hval : ∀ p : NumberField.Units.unitLattice K × NumberField.Units.torsion K,
      f (unitToLattice K (eUnit p)) = f p.1 := fun ⟨g, ζ⟩ => by
    change f (unitToLattice K (sec g * ζ.1)) = f g
    rw [unitToLattice_mul, hsec, (unitToLattice_eq_zero_iff K ζ.1).mpr ζ.2, add_zero]
  simp_rw [hval, ENNReal.tsum_prod']
  have hinner : ∀ g : NumberField.Units.unitLattice K,
      (∑' _ζ : NumberField.Units.torsion K, f g) =
        (NumberField.Units.torsionOrder K : ENNReal) * f g := fun g => by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  simp_rw [hinner, ENNReal.tsum_mul_left]

/-- Fundamental domain `F` of `NumberField.Units.unitLattice K` in `logSpace K`. -/
noncomputable def unitFundDomain (K : Type*) [Field K] [NumberField K] :
    Set (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
  ZSpan.fundamentalDomain
    (Module.Basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)
      (Module.Free.chooseBasis ℤ (NumberField.Units.unitLattice K)))

lemma isAddFundamentalDomain_unitFundDomain (K : Type*) [Field K] [NumberField K] :
    IsAddFundamentalDomain (NumberField.Units.unitLattice K) (unitFundDomain K) volume :=
  ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ (NumberField.Units.unitLattice K)) volume

lemma isAddFundamentalDomain_neg_unitFundDomain (K : Type*) [Field K] [NumberField K] :
    IsAddFundamentalDomain (NumberField.Units.unitLattice K) (-unitFundDomain K) volume := by
  have hFD := isAddFundamentalDomain_unitFundDomain K
  have hmp_neg : MeasurePreserving (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K => -u)
      volume volume := Measure.measurePreserving_neg volume
  refine ⟨?_, ?_, ?_⟩
  · exact hFD.nullMeasurableSet.preimage hmp_neg.quasiMeasurePreserving
  · have hcov := hmp_neg.quasiMeasurePreserving.ae hFD.ae_covers
    filter_upwards [hcov] with u hu
    obtain ⟨g, hg⟩ := hu
    refine ⟨-g, ?_⟩
    show -((-g) +ᵥ u) ∈ unitFundDomain K
    have heq : -((-g) +ᵥ u) = g +ᵥ (-u) := by
      change -(-g.1 + u) = g.1 + (-u)
      abel
    rw [heq]
    exact hg
  · intro g₁ g₂ hne
    have hdisj := hFD.aedisjoint (fun h => hne (neg_inj.mp h))
    change volume ((g₁ +ᵥ (-unitFundDomain K)) ∩ (g₂ +ᵥ (-unitFundDomain K))) = 0
    change volume (((-g₁) +ᵥ unitFundDomain K) ∩ ((-g₂) +ᵥ unitFundDomain K)) = 0 at hdisj
    have hset : (g₁ +ᵥ (-unitFundDomain K)) ∩ (g₂ +ᵥ (-unitFundDomain K)) =
        (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K => -u) ⁻¹'
          (((-g₁) +ᵥ unitFundDomain K) ∩ ((-g₂) +ᵥ unitFundDomain K)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem]
      have hstep : ∀ g : NumberField.Units.unitLattice K,
          -((-g) +ᵥ u) = -(-g) +ᵥ (-u) := fun g => by
        change -((-g.1) + u) = -(-g.1) + (-u)
        abel
      simp only [hstep]
    rw [hset, hmp_neg.measure_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding]
    exact hdisj

lemma exists_compact_superset_unitFundDomain (K : Type*) [Field K] [NumberField K] :
    ∃ C : Set (NumberField.Units.dirichletUnitTheorem.logSpace K),
      IsCompact C ∧ unitFundDomain K ⊆ C := by
  let bR := Module.Basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)
    (Module.Free.chooseBasis ℤ (NumberField.Units.unitLattice K))
  let box : Set (Module.Free.ChooseBasisIndex ℤ (NumberField.Units.unitLattice K) → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  let lin : (Module.Free.ChooseBasisIndex ℤ (NumberField.Units.unitLattice K) → ℝ) →
      NumberField.Units.dirichletUnitTheorem.logSpace K :=
    fun t => ∑ i, t i • bR i
  have hcomp : IsCompact (lin '' box) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const)
  refine ⟨lin '' box, hcomp, fun u hu => ?_⟩
  rw [unitFundDomain, ZSpan.mem_fundamentalDomain] at hu
  refine ⟨fun i => bR.repr u i, fun i _ => Set.Ico_subset_Icc_self (hu i), ?_⟩
  exact bR.sum_repr u

lemma volume_unitFundDomain (K : Type*) [Field K] [NumberField K] :
    volume (unitFundDomain K) = ENNReal.ofReal (NumberField.Units.regulator K) := by
  have hFD := isAddFundamentalDomain_unitFundDomain K
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain
    (NumberField.Units.unitLattice K) volume hFD
  have hfin : volume (unitFundDomain K) ≠ ⊤ := by
    obtain ⟨C, hC, hsub⟩ := exists_compact_superset_unitFundDomain K
    exact ne_top_of_le_ne_top hC.measure_lt_top.ne (measure_mono hsub)
  have hreal : (volume (unitFundDomain K)).toReal = NumberField.Units.regulator K := by
    simpa [Measure.real, NumberField.Units.regulator] using hcov.symm
  rw [← hreal, ENNReal.ofReal_toReal hfin]

/-- Uniform lower bound on `fullCoord K T u w` for `u ∈ unitFundDomain K`. -/
lemma exists_lower_bound_fullCoord_unitFundDomain (K : Type*) [Field K] [NumberField K] (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ unitFundDomain K, ∀ w : NumberField.InfinitePlace K,
        δ ≤ Real.exp (fullCoord K T u w) := by
  obtain ⟨Kcomp, hKcomp, hsub⟩ := exists_compact_superset_unitFundDomain K
  have hbdd : Bornology.IsBounded (unitFundDomain K) := hKcomp.isBounded.subset hsub
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : NumberField.Units.dirichletUnitTheorem.logSpace K) |>.mp hbdd
  let C : ℝ := |Real.log T| + (Fintype.card { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ } + 1 : ℝ) * max R 0
  refine ⟨Real.exp (-C), Real.exp_pos _, fun u hu w => ?_⟩
  apply Real.exp_le_exp.mpr
  have hnorm : ‖u‖ ≤ max R 0 := by
    have h1 : dist u 0 ≤ R := Metric.mem_closedBall.mp (hR hu)
    rw [dist_zero_right] at h1
    exact le_trans h1 (le_max_left R 0)
  have hcoord : ∀ v : { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ },
      |u v| ≤ max R 0 := fun v => by
    have h1 := norm_le_pi_norm u v
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 hnorm
  by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
  · subst hw
    unfold fullCoord
    rw [dif_pos rfl]
    have hsum_le : ∑ v : { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ },
        u v ≤ (Fintype.card { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ } : ℝ) * max R 0 := by
      calc
        ∑ v, u v ≤ ∑ _v : { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ }, max R 0 :=
          Finset.sum_le_sum fun v _ => le_trans (le_abs_self _) (hcoord v)
        _ = _ := by simp
    have hlog : -|Real.log T| ≤ Real.log T := neg_abs_le _
    dsimp only [C]
    nlinarith [le_max_right R 0]
  · unfold fullCoord
    rw [dif_neg hw]
    have h1 := hcoord ⟨w, hw⟩
    have h2 : -(max R 0) ≤ u ⟨w, hw⟩ := by linarith [neg_abs_le (u ⟨w, hw⟩)]
    have hcard_nn : (0 : ℝ) ≤ Fintype.card { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ } :=
      Nat.cast_nonneg _
    dsimp only [C]
    nlinarith [abs_nonneg (Real.log T), le_max_right R 0]

/-- Integral ideal attached to a nonzero element `α ∈ I.val` via `spanSingleton α * I⁻¹`. -/
noncomputable def idealOfElement (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }) : { J : Ideal (𝓞 K) // J ≠ ⊥ } := by
  let F : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 * I.val⁻¹
  have hF_le_one : F ≤ 1 := by
    have hspan_le : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 ≤ I.val := by
      intro x hx
      rw [FractionalIdeal.mem_spanSingleton] at hx
      obtain ⟨r, rfl⟩ := hx
      exact I.val.val.smul_mem r α.2.1
    have hmul : I.val * I.val⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero I)
    calc
      F ≤ I.val * I.val⁻¹ :=
        FractionalIdeal.mul_le.mpr fun a ha b hb => FractionalIdeal.mul_mem_mul (hspan_le ha) hb
      _ = 1 := hmul
  let J : Ideal (𝓞 K) := Submodule.comap (Algebra.linearMap (𝓞 K) K) F.val
  have hJ_coe : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = F := by
    apply SetLike.ext
    intro x
    change x ∈ Submodule.map (Algebra.linearMap (𝓞 K) K) J ↔ x ∈ F
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hx
      have hx1 : x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := hF_le_one hx
      obtain ⟨r, hr⟩ : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = x := by
        simpa [FractionalIdeal.mem_one_iff] using hx1
      exact ⟨r, by change algebraMap (𝓞 K) K r ∈ F; rw [hr]; exact hx, hr⟩
  have hJ_ne : J ≠ ⊥ := by
    intro h0
    have hF0 : F = 0 := by rw [← hJ_coe, h0]; simp
    have hspan0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 = 0 := by
      have hmul : I.val⁻¹ * I.val = 1 := inv_mul_cancel₀ (Units.ne_zero I)
      calc
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1
          = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 * (I.val⁻¹ * I.val) := by
              rw [hmul, mul_one]
        _ = F * I.val := by rw [mul_assoc]
        _ = 0 := by rw [hF0, zero_mul]
    have hα_mem : α.1 ∈ (0 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← hspan0]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    exact α.2.2 (by simpa [FractionalIdeal.mem_zero_iff] using hα_mem)
  exact ⟨J, hJ_ne⟩

lemma coeIdeal_idealOfElement (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }) :
    ((idealOfElement K I α).1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 * I.val⁻¹ := by
  let F : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 * I.val⁻¹
  have hF_le_one : F ≤ 1 := by
    have hspan_le : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 ≤ I.val := by
      intro x hx
      rw [FractionalIdeal.mem_spanSingleton] at hx
      obtain ⟨r, rfl⟩ := hx
      exact I.val.val.smul_mem r α.2.1
    have hmul : I.val * I.val⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero I)
    calc
      F ≤ I.val * I.val⁻¹ :=
        FractionalIdeal.mul_le.mpr fun a ha b hb => FractionalIdeal.mul_mem_mul (hspan_le ha) hb
      _ = 1 := hmul
  apply SetLike.ext
  intro x
  change x ∈ Submodule.map (Algebra.linearMap (𝓞 K) K)
    (Submodule.comap (Algebra.linearMap (𝓞 K) K) F.val) ↔ x ∈ F
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro hx
    obtain ⟨r, hr⟩ : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = x := by
      simpa [FractionalIdeal.mem_one_iff] using hF_le_one hx
    exact ⟨r, by change algebraMap (𝓞 K) K r ∈ F; rw [hr]; exact hx, hr⟩

lemma absNorm_idealOfElement (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }) :
    (Ideal.absNorm (idealOfElement K I α).1 : ℝ) =
      |(Algebra.norm ℚ α.1 : ℝ)| / (FractionalIdeal.absNorm I.val : ℝ) := by
  have hq : (Ideal.absNorm (idealOfElement K I α).1 : ℚ) =
      |Algebra.norm ℚ α.1| / FractionalIdeal.absNorm I.val := by
    rw [← FractionalIdeal.coeIdeal_absNorm (R := 𝓞 K) (K := K), coeIdeal_idealOfElement K I α,
      map_mul, FractionalIdeal.absNorm_span_singleton, div_eq_mul_inv]
    congr 1
    have hmul : I.val * I.val⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero I)
    have h1 := congrArg (FractionalIdeal.absNorm (R := 𝓞 K) (K := K)) hmul
    rw [map_mul, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

lemma idealOfElement_eq_iff (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (α₁ α₂ : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }) :
    idealOfElement K I α₁ = idealOfElement K I α₂ ↔
      ∃ ε : (𝓞 K)ˣ, algebraMap (𝓞 K) K ε.1 * α₁.1 = α₂.1 := by
  constructor
  · intro h
    have hcoe : ((idealOfElement K I α₁).1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        ((idealOfElement K I α₂).1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [h]
    rw [coeIdeal_idealOfElement, coeIdeal_idealOfElement] at hcoe
    have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₁.1 =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₂.1 := by
      have hmul : I.val⁻¹ * I.val = 1 := inv_mul_cancel₀ (Units.ne_zero I)
      calc
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₁.1
          = (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₁.1 * I.val⁻¹) * I.val := by
              rw [mul_assoc, hmul, mul_one]
        _ = (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₂.1 * I.val⁻¹) * I.val := by
              rw [hcoe]
        _ = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₂.1 := by
              rw [mul_assoc, hmul, mul_one]
    have h2in1 : α₂.1 ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₁.1 := by
      rw [hspan]; exact FractionalIdeal.mem_spanSingleton_self _ _
    have h1in2 : α₁.1 ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α₂.1 := by
      rw [← hspan]; exact FractionalIdeal.mem_spanSingleton_self _ _
    rw [FractionalIdeal.mem_spanSingleton] at h2in1 h1in2
    obtain ⟨r, hr⟩ := h2in1
    obtain ⟨s, hs⟩ := h1in2
    have hr' : algebraMap (𝓞 K) K r * α₁.1 = α₂.1 := by simpa [Algebra.smul_def] using hr
    have hs' : algebraMap (𝓞 K) K s * α₂.1 = α₁.1 := by simpa [Algebra.smul_def] using hs
    have hrsK : algebraMap (𝓞 K) K (r * s) * α₁.1 = algebraMap (𝓞 K) K 1 * α₁.1 := by
      rw [map_mul, map_one, one_mul, mul_comm (algebraMap (𝓞 K) K r), mul_assoc, hr', hs']
    have hrs : r * s = 1 :=
      IsFractionRing.injective (𝓞 K) K (mul_right_cancel₀ α₁.2.2 hrsK)
    exact ⟨Units.mkOfMulEqOne r s hrs, hr'⟩
  · rintro ⟨ε, hε⟩
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [coeIdeal_idealOfElement, coeIdeal_idealOfElement]
    congr 1
    apply SetLike.ext
    intro x
    simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r * ε⁻¹.1, ?_⟩
      rw [← hε, map_mul, mul_assoc, ← mul_assoc (algebraMap (𝓞 K) K ε⁻¹.1), ← map_mul]
      have hinv : ε⁻¹.1 * ε.1 = 1 := congrArg Units.val (inv_mul_cancel ε)
      rw [hinv, map_one, one_mul]
    · rintro ⟨r, rfl⟩
      refine ⟨r * ε.1, ?_⟩
      rw [← hε, map_mul, mul_assoc]

/-- Class of a nonzero integral ideal in `ClassGroup (𝓞 K)` via `ClassGroup.equiv K`. -/
noncomputable def idealCls (K : Type*) [Field K] [NumberField K]
    (J : { J : Ideal (𝓞 K) // J ≠ ⊥ }) : ClassGroup (𝓞 K) :=
  (ClassGroup.equiv K).symm
    (QuotientGroup.mk
      (Units.mk0 (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr J.2)))

/-- A nonzero integral ideal lies in the range of `idealOfElement K I` iff its class is `[I]⁻¹`. -/
lemma idealCls_eq_inv_mk_iff (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    (J : { J : Ideal (𝓞 K) // J ≠ ⊥ }) :
    idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ ↔
      ∃ α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }, idealOfElement K I α = J := by
  let uJ : FracUnit K := Units.mk0 (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr J.2)
  have hcls : idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ ↔
      QuotientGroup.mk (uJ * I) = (1 : FracUnit K ⧸ (toPrincipalIdeal (𝓞 K) K).range) := by
    unfold idealCls
    rw [(ClassGroup.equiv K).symm.injective.eq_iff]
    change QuotientGroup.mk uJ = (QuotientGroup.mk I)⁻¹ ↔ QuotientGroup.mk (uJ * I) = 1
    rw [QuotientGroup.mk_mul, mul_eq_one_iff_eq_inv]
  rw [hcls, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨αu, hαu⟩
    have hval : uJ.val * I.val =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (αu.1 : K) := by
      have h := congrArg Units.val hαu.symm
      simpa [uJ, toPrincipalIdeal] using h
    have hα_mem : (αu.1 : K) ∈ (I.val : Set K) := by
      have hle : uJ.val ≤ 1 := by
        change (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≤ 1
        exact FractionalIdeal.coeIdeal_le_one
      have hleI : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (αu.1 : K) ≤ I.val := by
        rw [← hval]
        calc
          uJ.val * I.val ≤ 1 * I.val :=
            FractionalIdeal.mul_le.mpr fun a ha b hb => FractionalIdeal.mul_mem_mul (hle ha) hb
          _ = I.val := one_mul _
      exact hleI (FractionalIdeal.mem_spanSingleton_self _ _)
    refine ⟨⟨αu.1, hα_mem, αu.ne_zero⟩, ?_⟩
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [coeIdeal_idealOfElement, ← hval, mul_assoc]
    have hmul : I.val * I.val⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero I)
    rw [hmul, mul_one]
    rfl
  · rintro ⟨α, hα⟩
    refine ⟨Units.mk0 α.1 α.2.2, ?_⟩
    apply Units.ext
    have hcoe := coeIdeal_idealOfElement K I α
    rw [hα] at hcoe
    have hmul : I.val⁻¹ * I.val = 1 := inv_mul_cancel₀ (Units.ne_zero I)
    simp only [toPrincipalIdeal, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_mk0, uJ]
    calc
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1
        = (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) α.1 * I.val⁻¹) * I.val := by
            rw [mul_assoc, hmul, mul_one]
      _ = (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * I.val := by rw [← hcoe]

/-- Summability of `gaussWeight` restricted to nonzero elements of a fractional ideal `I`. -/
lemma summable_gaussWeight_nonzero (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {t : NumberField.InfinitePlace K → ℝ} (ht : ∀ w, 0 < t w) :
    Summable (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } => gaussWeight K t α.1) := by
  have hsum := summable_gaussWeight K I ht
  refine summable_of_sum_le (fun α => (gaussWeight_pos K t α.1).le)
    (c := ∑' α : (I.val : Set K), gaussWeight K t α.1) (fun s => ?_)
  let e : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } ↪ (I.val : Set K) :=
    ⟨fun α => ⟨α.1, α.2.1⟩, fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
      have hval : a₁ = a₂ := congrArg (fun x : (I.val : Set K) => x.1) h
      subst hval
      rfl⟩
  have hmap : (∑ α ∈ s, gaussWeight K t α.1) = ∑ β ∈ s.map e, gaussWeight K t β.1 := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact hsum.sum_le_tsum (s.map e) (fun β _ => (gaussWeight_pos K t β.1).le)

/-- Unfolding the `ENNReal` fundamental-domain integral of a nonzero fractional ideal's theta sum
into `torsionOrder K` times the sum of `idealTerm K x J` over ideals in class `[I]⁻¹`. -/
lemma lintegral_nonzero_gaussWeight_eq (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {x : ℝ} (hx : 0 < x)
    {F : Set (NumberField.Units.dirichletUnitTheorem.logSpace K)}
    (hFD : IsAddFundamentalDomain (NumberField.Units.unitLattice K) F volume) :
    let T := x / (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ))
    (∫⁻ u in F,
      ENNReal.ofReal ((2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
          NumberField.InfinitePlace.nrComplexPlaces K) *
        ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1)) =
    (NumberField.Units.torsionOrder K : ENNReal) *
      ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
          idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ },
        ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J.1) := by
  intro T
  have hdisc_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := by
    have hd : (NumberField.discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
    positivity
  have hI_pos : 0 < (FractionalIdeal.absNorm I.val : ℝ) := absNorm_pos K I
  have hT_pos : 0 < T := by positivity
  -- Countability of nonzero elements of `I`
  have hCountI : Countable (I.val : Set K) := Countable.of_equiv _ (equivFracPoints K I)
  have hCountNZ : Countable { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } :=
    Countable.of_equiv { α : (I.val : Set K) // α.1 ≠ 0 }
      { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
        invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- Countability of `unitLattice K`
  have hCountLat : Countable (NumberField.Units.unitLattice K) :=
    Countable.of_equiv _
      (Module.Free.chooseBasis ℤ (NumberField.Units.unitLattice K)).equivFun.symm.toEquiv
  -- Rewrite integrand as `ENNReal` `tsum` over nonzero `α ∈ I`
  have hint_rew : ∀ u : NumberField.Units.dirichletUnitTheorem.logSpace K,
      ENNReal.ofReal ((2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
          NumberField.InfinitePlace.nrComplexPlaces K) *
        ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) =
      ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K (|(Algebra.norm ℚ α.1 : ℝ)| * T) (u + logVec K α.1) w))) := by
    intro u
    let c2 : ℝ := (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K)
    have hc2_nn : 0 ≤ c2 := by positivity
    have hsum_nz : Summable (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } =>
        gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) :=
      summable_gaussWeight_nonzero K I (fun _ => Real.exp_pos _)
    have hmul_sum : Summable (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } =>
        c2 * gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) :=
      hsum_nz.mul_left c2
    change ENNReal.ofReal (c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
        gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) = _
    rw [← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun α => mul_nonneg hc2_nn (gaussWeight_pos _ _ _).le) hmul_sum]
    refine tsum_congr fun α => ?_
    exact congrArg ENNReal.ofReal (two_pow_mul_gaussWeight_eq_prod_placeKernel K hT_pos u α.2.2)
  simp_rw [hint_rew]
  -- Swap `lintegral` and `tsum` via `lintegral_tsum`
  have hmeas : ∀ α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
      AEMeasurable (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K =>
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K (|(Algebra.norm ℚ α.1 : ℝ)| * T) (u + logVec K α.1) w))))
        (volume.restrict F) := fun α => by
    refine Continuous.aemeasurable ?_
    refine ENNReal.continuous_ofReal.comp ?_
    refine continuous_finsetProd Finset.univ fun w _ => ?_
    refine (isArchFactor_continuous (isArchFactor_placeKernel w)).comp (Real.continuous_exp.comp ?_)
    by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
    · subst hw
      have heq : (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K =>
          fullCoord K (|(Algebra.norm ℚ α.1 : ℝ)| * T) (u + logVec K α.1)
            NumberField.Units.dirichletUnitTheorem.w₀) =
        fun u => Real.log (|(Algebra.norm ℚ α.1 : ℝ)| * T) -
          ∑ v : { v : NumberField.InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀ },
            (u v + logVec K α.1 v) := by
        ext u; unfold fullCoord; rw [dif_pos rfl]; rfl
      rw [heq]
      fun_prop
    · have heq : (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K =>
          fullCoord K (|(Algebra.norm ℚ α.1 : ℝ)| * T) (u + logVec K α.1) w) =
        fun u => u ⟨w, hw⟩ + logVec K α.1 ⟨w, hw⟩ := by
        ext u; unfold fullCoord; rw [dif_neg hw]; rfl
      rw [heq]
      fun_prop
  rw [MeasureTheory.lintegral_tsum hmeas]
  -- Group nonzero `α ∈ I` by their ideal `J = idealOfElement K I α`
  let ClsI := { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
    idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ }
  have hex : ∀ J : ClsI, ∃ α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
      idealOfElement K I α = J.1 := fun J => (idealCls_eq_inv_mk_iff K I J.1).mp J.2
  choose gen hgen using hex
  let act : ClsI × (𝓞 K)ˣ → { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } := fun p =>
    ⟨algebraMap (𝓞 K) K p.2.1 * (gen p.1).1,
      by
        have hmem : p.2.1 • (gen p.1).1 ∈ (I.val : Set K) := I.val.val.smul_mem p.2.1 (gen p.1).2.1
        simpa [Algebra.smul_def] using hmem,
      by
        have hε0 : algebraMap (𝓞 K) K p.2.1 ≠ 0 := by
          intro h0
          exact p.2.ne_zero (IsFractionRing.injective (𝓞 K) K (by rw [map_zero]; exact h0))
        exact mul_ne_zero hε0 (gen p.1).2.2⟩
  let eFiber : ClsI × (𝓞 K)ˣ ≃ { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } :=
    Equiv.ofBijective act
      ⟨by
        intro ⟨J₁, ε₁⟩ ⟨J₂, ε₂⟩ h
        have hval : algebraMap (𝓞 K) K ε₁.1 * (gen J₁).1 =
            algebraMap (𝓞 K) K ε₂.1 * (gen J₂).1 := congrArg Subtype.val h
        have hideal1 : idealOfElement K I (act (J₁, ε₁)) = J₁.1 := by
          rw [← hgen J₁]
          exact ((idealOfElement_eq_iff K I _ _).mpr ⟨ε₁⁻¹, by
            change algebraMap (𝓞 K) K ε₁⁻¹.1 * (algebraMap (𝓞 K) K ε₁.1 * (gen J₁).1) = (gen J₁).1
            rw [← mul_assoc, ← map_mul]
            have hinv : ε₁⁻¹.1 * ε₁.1 = 1 := congrArg Units.val (inv_mul_cancel ε₁)
            rw [hinv, map_one, one_mul]⟩)
        have hideal2 : idealOfElement K I (act (J₂, ε₂)) = J₂.1 := by
          rw [← hgen J₂]
          exact ((idealOfElement_eq_iff K I _ _).mpr ⟨ε₂⁻¹, by
            change algebraMap (𝓞 K) K ε₂⁻¹.1 * (algebraMap (𝓞 K) K ε₂.1 * (gen J₂).1) = (gen J₂).1
            rw [← mul_assoc, ← map_mul]
            have hinv : ε₂⁻¹.1 * ε₂.1 = 1 := congrArg Units.val (inv_mul_cancel ε₂)
            rw [hinv, map_one, one_mul]⟩)
        have hJ : J₁ = J₂ := by
          apply Subtype.ext
          rw [← hideal1, ← hideal2, h]
        subst hJ
        have hε : ε₁ = ε₂ := by
          apply Units.ext
          exact IsFractionRing.injective (𝓞 K) K (mul_right_cancel₀ (gen J₁).2.2 hval)
        exact Prod.ext rfl hε,
       by
        intro α
        let J : ClsI := ⟨idealOfElement K I α, (idealCls_eq_inv_mk_iff K I _).mpr ⟨α, rfl⟩⟩
        have heq : idealOfElement K I (gen J) = idealOfElement K I α := hgen J
        obtain ⟨ε, hε⟩ := (idealOfElement_eq_iff K I (gen J) α).mp heq
        exact ⟨(J, ε), Subtype.ext hε⟩⟩
  rw [← eFiber.tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun J => ?_
  -- Evaluate the fiber sum over `ε : (𝓞 K)ˣ` for fixed `J : ClsI`
  let aJ : ℝ := (Ideal.absNorm J.1.1 : ℝ) * x / Real.sqrt |(NumberField.discr K : ℝ)|
  have haJ_eq : ∀ ε : (𝓞 K)ˣ,
      |(Algebra.norm ℚ (eFiber (J, ε)).1 : ℝ)| * T = aJ := fun ε => by
    have hideal : idealOfElement K I (eFiber (J, ε)) = J.1 := by
      rw [← hgen J]
      exact (idealOfElement_eq_iff K I _ _).mpr ⟨ε⁻¹, by
        change algebraMap (𝓞 K) K ε⁻¹.1 * (algebraMap (𝓞 K) K ε.1 * (gen J).1) = (gen J).1
        rw [← mul_assoc, ← map_mul]
        have hinv : ε⁻¹.1 * ε.1 = 1 := congrArg Units.val (inv_mul_cancel ε)
        rw [hinv, map_one, one_mul]⟩
    have hnorm := absNorm_idealOfElement K I (eFiber (J, ε))
    rw [hideal] at hnorm
    dsimp only [aJ, T]
    rw [hnorm]
    field_simp [hI_pos.ne', hdisc_pos.ne']
  have haJ_pos : 0 < aJ := by
    have hJ_fin : Finite (𝓞 K ⧸ J.1.1) := Ideal.finiteQuotientOfFreeOfNeBot J.1.1 J.1.2
    have hJ0 : Ideal.absNorm J.1.1 ≠ 0 := (Ideal.absNorm_ne_zero_iff J.1.1).mpr hJ_fin
    have hJpos : (0 : ℝ) < (Ideal.absNorm J.1.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ0)
    dsimp only [aJ]
    positivity
  have hfiber_term' : ∀ ε : (𝓞 K)ˣ,
      (∫⁻ u in F,
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K (|(Algebra.norm ℚ (eFiber (J, ε)).1 : ℝ)| * T)
            (u + logVec K (eFiber (J, ε)).1) w)))) =
      ∫⁻ u in F,
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K aJ
            (((unitToLattice K ε).1 + u) + logVec K (gen J).1) w))) := fun ε => by
    refine lintegral_congr fun u => ?_
    rw [haJ_eq ε]
    have hlv : logVec K (eFiber (J, ε)).1 = (unitToLattice K ε).1 + logVec K (gen J).1 :=
      logVec_unit_mul K ε (gen J).2.2
    rw [hlv]
    have hadd : u + ((unitToLattice K ε).1 + logVec K (gen J).1) =
        ((unitToLattice K ε).1 + u) + logVec K (gen J).1 := by abel
    rw [hadd]
  simp_rw [hfiber_term']
  rw [tsum_units_comp_unitToLattice K (fun g =>
    ∫⁻ u in F,
      ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
        placeKernel w (Real.exp (fullCoord K aJ ((g.1 + u) + logVec K (gen J).1) w))))]
  congr 1
  let Φ : NumberField.Units.dirichletUnitTheorem.logSpace K → ENNReal := fun v =>
    ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
      placeKernel w (Real.exp (fullCoord K aJ (v + logVec K (gen J).1) w)))
  have hshift : ∀ g : NumberField.Units.unitLattice K,
      (∫⁻ u in F, Φ (g.1 + u)) = ∫⁻ v in g +ᵥ F, Φ v := fun g => by
    have hmp : MeasurePreserving (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K => g.1 + u)
        volume volume := MeasureTheory.measurePreserving_add_left volume g.1
    have hpre : (fun u => g.1 + u) ⁻¹' (g +ᵥ F) = F := by
      ext u
      simp only [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem]
      change (-g.1) + (g.1 + u) ∈ F ↔ u ∈ F
      simp
    have h1 := hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft g.1).measurableEmbedding Φ (g +ᵥ F)
    simpa [hpre] using h1
  change (∑' g : NumberField.Units.unitLattice K, ∫⁻ u in F, Φ (g.1 + u)) = _
  simp_rw [hshift]
  have : VAddInvariantMeasure (↥(NumberField.Units.unitLattice K))
      (NumberField.Units.dirichletUnitTheorem.logSpace K) volume :=
    ⟨fun g s hs => (MeasureTheory.measurePreserving_add_left volume g.1).measure_preimage hs.nullMeasurableSet⟩
  have hfold := hFD.setLIntegral_eq_tsum Φ Set.univ
  simp only [Set.univ_inter, Measure.restrict_univ] at hfold
  rw [← hfold]
  have htrans : (∫⁻ v : NumberField.Units.dirichletUnitTheorem.logSpace K, Φ v) =
      ∫⁻ v : NumberField.Units.dirichletUnitTheorem.logSpace K,
        ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
          placeKernel w (Real.exp (fullCoord K aJ v w))) :=
    MeasureTheory.lintegral_add_right_eq_self
      (fun v => ENNReal.ofReal (∏ w : NumberField.InfinitePlace K,
        placeKernel w (Real.exp (fullCoord K aJ v w))))
      (logVec K (gen J).1)
  rw [htrans, ← ofReal_archKernel_eq_lintegral_logSpace K haJ_pos]
  rfl

/-- Exact algebraic simplification of `OMA.S_mo_314747.completedResidue K`. -/
lemma completedResidue_eq (K : Type*) [Field K] [NumberField K] :
    OMA.S_mo_314747.completedResidue K =
      (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
          NumberField.InfinitePlace.nrComplexPlaces K) *
        NumberField.Units.regulator K * (NumberField.classNumber K : ℝ) /
        (NumberField.Units.torsionOrder K : ℝ) := by
  unfold OMA.S_mo_314747.completedResidue NumberField.dedekindZeta_residue
  have hdisc : Real.sqrt |(NumberField.discr K : ℝ)| ≠ 0 := by
    have hd : (NumberField.discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
    positivity
  have hpi : Real.pi ^ NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 :=
    pow_ne_zero _ Real.pi_pos.ne'
  have htors : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := by
    have h1 : (1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.mem_torsion]
      intro w; simp
    have hpos : 0 < NumberField.Units.torsionOrder K :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, h1⟩⟩, inferInstance⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [mul_pow, pow_add]
  field_simp [hdisc, hpi, htors]

/-- Nonnegativity of every term `idealTerm K y J` for `y > 0`. -/
lemma idealTerm_nonneg (K : Type*) [Field K] [NumberField K] {y : ℝ} (hy : 0 < y)
    (J : { J : Ideal (𝓞 K) // J ≠ ⊥ }) :
    0 ≤ OMA.S_mo_314747.idealTerm K y J := by
  have hdisc_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := by
    have hd : (NumberField.discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
    positivity
  have hJ_fin : Finite (𝓞 K ⧸ J.1) := Ideal.finiteQuotientOfFreeOfNeBot J.1 J.2
  have hJ_ne : Ideal.absNorm J.1 ≠ 0 := (Ideal.absNorm_ne_zero_iff J.1).mpr hJ_fin
  have hJ_pos : (0 : ℝ) < (Ideal.absNorm J.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ_ne)
  have ha : 0 < (Ideal.absNorm J.1 : ℝ) * y / Real.sqrt |(NumberField.discr K : ℝ)| := by positivity
  unfold OMA.S_mo_314747.idealTerm
  rw [archKernel_eq_integral_logSpace K ha]
  exact integral_nonneg fun u => Finset.prod_nonneg fun w _ =>
    (isArchFactor_pos (isArchFactor_placeKernel w) _).le

/-- Splitting `α = 0` from `α ≠ 0` in the Gaussian lattice sum over `I`. -/
lemma tsum_gaussWeight_split_zero (K : Type*) [Field K] [NumberField K] (I : FracUnit K)
    {t : NumberField.InfinitePlace K → ℝ} (ht : ∀ w, 0 < t w) :
    (∑' α : (I.val : Set K), gaussWeight K t α.1) =
      1 + ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 }, gaussWeight K t α.1 := by
  have hzero : (0 : K) ∈ (I.val : Set K) := I.val.val.zero_mem
  have hsum := summable_gaussWeight K I ht
  rw [hsum.tsum_eq_add_tsum_ite (⟨0, hzero⟩ : (I.val : Set K)), gaussWeight_zero]
  congr 1
  let f : ↥(I.val : Set K) → ℝ := fun α =>
    if α = ⟨0, hzero⟩ then 0 else gaussWeight K t α.1
  have hsupp : Function.support f ⊆ Set.range
      (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } => (⟨α.1, α.2.1⟩ : (I.val : Set K))) := by
    intro α hα
    have hne : α ≠ ⟨0, hzero⟩ := fun h => hα (by simp [f, h])
    exact ⟨⟨α.1, α.2, fun h0 => hne (Subtype.ext h0)⟩, rfl⟩
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let eSub : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } ≃
      Set.range (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } =>
        (⟨α.1, α.2.1⟩ : (I.val : Set K))) :=
    Equiv.ofInjective
      (fun α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 } => (⟨α.1, α.2.1⟩ : (I.val : Set K)))
      (fun _ _ h => Subtype.ext (congrArg (fun x : ↥(I.val : Set K) => x.1) h))
  rw [← eSub.tsum_eq]
  refine tsum_congr fun α => ?_
  have heval : (eSub α).1 = (⟨α.1, α.2.1⟩ : (I.val : Set K)) := rfl
  have hne : (⟨α.1, α.2.1⟩ : (I.val : Set K)) ≠ ⟨0, hzero⟩ :=
    fun h => α.2.2 (congrArg (fun x : ↥(I.val : Set K) => x.1) h)
  change f (eSub α).1 = gaussWeight K t α.1
  rw [heval]
  simp [f, hne]

/-- Finiteness of each class-restricted `ENNReal` ideal sum for `y > 0`. -/
lemma class_tsum_ofReal_ne_top (K : Type*) [Field K] [NumberField K] {y : ℝ} (hy : 0 < y)
    (I : FracUnit K) :
    (∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
        idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ },
      ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J.1)) ≠ ⊤ := by
  have htors_pos : 0 < NumberField.Units.torsionOrder K := by
    have h1 : (1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.mem_torsion]; intro w; simp
    exact Nat.card_pos_iff.mpr ⟨⟨⟨1, h1⟩⟩, inferInstance⟩
  let c2 : ℝ := (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
      NumberField.InfinitePlace.nrComplexPlaces K)
  have hc2_pos : 0 < c2 := by positivity
  let T := y / (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ))
  have hunfold := lintegral_nonzero_gaussWeight_eq K I hy (isAddFundamentalDomain_unitFundDomain K)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_lower_bound_fullCoord_unitFundDomain K T
  let M : ℝ := c2 * ∑' α : (I.val : Set K), gaussWeight K (fun _ => δ) α.1
  have hM_bound : ∀ u ∈ unitFundDomain K,
      ENNReal.ofReal (c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
        gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) ≤ ENNReal.ofReal M := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hc2_pos.le
    have hsplit := tsum_gaussWeight_split_zero K I
      (t := fun w => Real.exp (fullCoord K T u w)) (fun _ => Real.exp_pos _)
    have hle_all :
        (∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) ≤
        ∑' α : (I.val : Set K), gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1 := by
      linarith
    exact le_trans hle_all (tsum_gaussWeight_anti K I (fun _ => hδ_pos) (hδ_le u hu))
  have hlint_lt :
      (∫⁻ u in unitFundDomain K,
        ENNReal.ofReal (c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1)) < ⊤ := by
    calc
      _ ≤ ∫⁻ _u in unitFundDomain K, ENNReal.ofReal M :=
          MeasureTheory.setLIntegral_mono measurable_const hM_bound
      _ = ENNReal.ofReal M * volume (unitFundDomain K) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal M * ENNReal.ofReal (NumberField.Units.regulator K) := by
          rw [volume_unitFundDomain K]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hunfold] at hlint_lt
  intro htop
  rw [htop] at hlint_lt
  have htors_ne : (NumberField.Units.torsionOrder K : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr htors_pos.ne'
  rw [ENNReal.mul_top htors_ne] at hlint_lt
  exact lt_irrefl ⊤ hlint_lt

/-- Per-class `ENNReal` Poisson identity obtained by integrating over `unitFundDomain K`. -/
lemma class_poisson_ennreal (K : Type*) [Field K] [NumberField K] {x : ℝ} (hx : 0 < x)
    (I : FracUnit K) :
    let c2 : ℝ := (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
        NumberField.InfinitePlace.nrComplexPlaces K)
    ENNReal.ofReal c2 * volume (unitFundDomain K) +
      (NumberField.Units.torsionOrder K : ENNReal) *
        ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
            idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk I)⁻¹ },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J.1) =
    ENNReal.ofReal x⁻¹ *
      (ENNReal.ofReal c2 * volume (unitFundDomain K) +
        (NumberField.Units.torsionOrder K : ENNReal) *
          ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
              idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K I))⁻¹ },
            ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) := by
  intro c2
  have hc2_pos : 0 < c2 := by positivity
  have hdisc_abs_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hdisc_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := Real.sqrt_pos.mpr hdisc_abs_pos
  have hI_pos : 0 < (FractionalIdeal.absNorm I.val : ℝ) := absNorm_pos K I
  let T := x / (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ))
  have hT_pos : 0 < T := by positivity
  let Tstar := x⁻¹ / (Real.sqrt |(NumberField.discr K : ℝ)| *
    (FractionalIdeal.absNorm (dualFrac K I).val : ℝ))
  have hTstar_eq : Tstar = T⁻¹ := by
    dsimp only [Tstar, T]
    rw [absNorm_dualFrac K I]
    have hsq : Real.sqrt |(NumberField.discr K : ℝ)| ^ 2 = |(NumberField.discr K : ℝ)| :=
      Real.sq_sqrt hdisc_abs_pos.le
    field_simp [hx.ne', hdisc_pos.ne', hI_pos.ne', hdisc_abs_pos.ne']
    nlinarith [hsq]
  have hpt : ∀ u : NumberField.Units.dirichletUnitTheorem.logSpace K,
      ENNReal.ofReal c2 +
        ENNReal.ofReal (c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1) =
      ENNReal.ofReal x⁻¹ *
        (ENNReal.ofReal c2 +
          ENNReal.ofReal (c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
            gaussWeight K (fun w => Real.exp (fullCoord K Tstar (-u) w)) β.1)) := by
    intro u
    have hpois := poisson_fractionalIdeal K I (t := fun w => Real.exp (fullCoord K T u w))
      (fun _ => Real.exp_pos _)
    have hpref :
        (Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ) *
          ∏ w : NumberField.InfinitePlace K, Real.exp (fullCoord K T u w))⁻¹ = x⁻¹ := by
      rw [prod_exp_fullCoord K hT_pos u]
      dsimp only [T]
      field_simp [hx.ne', hdisc_pos.ne', hI_pos.ne']
    rw [hpref] at hpois
    have htw_inv : (fun w : NumberField.InfinitePlace K => (Real.exp (fullCoord K T u w))⁻¹) =
        fun w => Real.exp (fullCoord K Tstar (-u) w) := by
      ext w
      rw [← Real.exp_neg, neg_fullCoord, hTstar_eq]
    rw [tsum_gaussWeight_split_zero K I (fun _ => Real.exp_pos _), htw_inv,
      tsum_gaussWeight_split_zero K (dualFrac K I) (fun _ => Real.exp_pos _)] at hpois
    have hmul_c2 := congrArg (c2 * ·) hpois
    have hR :
        c2 + c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
            gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1 =
        x⁻¹ * (c2 + c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
            gaussWeight K (fun w => Real.exp (fullCoord K Tstar (-u) w)) β.1) := by
      linarith
    have h1nn : 0 ≤ c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
        gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1 :=
      mul_nonneg hc2_pos.le (tsum_nonneg fun _ => (gaussWeight_pos _ _ _).le)
    have h2nn : 0 ≤ c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
        gaussWeight K (fun w => Real.exp (fullCoord K Tstar (-u) w)) β.1 :=
      mul_nonneg hc2_pos.le (tsum_nonneg fun _ => (gaussWeight_pos _ _ _).le)
    rw [← ENNReal.ofReal_add hc2_pos.le h1nn, ← ENNReal.ofReal_add hc2_pos.le h2nn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), hR]
  have hint_eq :
      (∫⁻ u in unitFundDomain K,
        (ENNReal.ofReal c2 +
          ENNReal.ofReal (c2 * ∑' α : { α : K // α ∈ (I.val : Set K) ∧ α ≠ 0 },
            gaussWeight K (fun w => Real.exp (fullCoord K T u w)) α.1))) =
      ∫⁻ u in unitFundDomain K,
        ENNReal.ofReal x⁻¹ *
          (ENNReal.ofReal c2 +
            ENNReal.ofReal (c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
              gaussWeight K (fun w => Real.exp (fullCoord K Tstar (-u) w)) β.1)) :=
    lintegral_congr hpt
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' (ENNReal.ofReal x⁻¹) _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, setLIntegral_const] at hint_eq
  have hlhs_unfold := lintegral_nonzero_gaussWeight_eq K I hx
    (isAddFundamentalDomain_unitFundDomain K)
  have hrhs_unfold :
      (∫⁻ u in unitFundDomain K,
        ENNReal.ofReal (c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
          gaussWeight K (fun w => Real.exp (fullCoord K Tstar (-u) w)) β.1)) =
      (NumberField.Units.torsionOrder K : ENNReal) *
        ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
            idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K I))⁻¹ },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1) := by
    have hmp_neg : MeasurePreserving
        (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K => -u) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre_neg : (fun u : NumberField.Units.dirichletUnitTheorem.logSpace K => -u) ⁻¹'
        (-unitFundDomain K) = unitFundDomain K := by
      ext u; simp
    let gDual : NumberField.Units.dirichletUnitTheorem.logSpace K → ENNReal := fun v =>
      ENNReal.ofReal (c2 * ∑' β : { β : K // β ∈ ((dualFrac K I).val : Set K) ∧ β ≠ 0 },
        gaussWeight K (fun w => Real.exp (fullCoord K Tstar v w)) β.1)
    have hneg_int : (∫⁻ u in unitFundDomain K, gDual (-u)) = ∫⁻ v in (-unitFundDomain K), gDual v := by
      have h1 := hmp_neg.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg _).measurableEmbedding gDual (-unitFundDomain K)
      simpa [hpre_neg] using h1
    change (∫⁻ u in unitFundDomain K, gDual (-u)) = _
    rw [hneg_int]
    exact lintegral_nonzero_gaussWeight_eq K (dualFrac K I) (inv_pos.mpr hx)
      (isAddFundamentalDomain_neg_unitFundDomain K)
  rw [hlhs_unfold, hrhs_unfold] at hint_eq
  exact hint_eq

/-- Main theorem: summability and Poisson functional equation for `idealTheta K x`. -/
theorem poisson_ideal_theta (K : Type) [Field K] [NumberField K] (x : ℝ) (hx : 0 < x) :
    Summable (OMA.S_mo_314747.idealTerm K x) ∧
    OMA.S_mo_314747.idealTheta K x =
      x⁻¹ * OMA.S_mo_314747.idealTheta K x⁻¹ +
        OMA.S_mo_314747.completedResidue K * (x⁻¹ - 1) := by
  have htors_pos : 0 < NumberField.Units.torsionOrder K := by
    have h1 : (1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.mem_torsion]; intro w; simp
    exact Nat.card_pos_iff.mpr ⟨⟨⟨1, h1⟩⟩, inferInstance⟩
  let c2 : ℝ := (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces K +
      NumberField.InfinitePlace.nrComplexPlaces K)
  have hc2_pos : 0 < c2 := by positivity
  let rep : ClassGroup (𝓞 K) → FracUnit K := fun c =>
    Quotient.out ((ClassGroup.equiv K) c⁻¹)
  have hrep_cls : ∀ c : ClassGroup (𝓞 K),
      (ClassGroup.equiv K).symm (QuotientGroup.mk (rep c))⁻¹ = c := fun c => by
    have hout : QuotientGroup.mk (rep c) = (ClassGroup.equiv K) c⁻¹ := Quotient.out_eq _
    rw [hout, ← map_inv, inv_inv, MulEquiv.symm_apply_apply]
  have hsum_all_eq : ∀ (y : ℝ),
      (∑' J : { J : Ideal (𝓞 K) // J ≠ ⊥ }, ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J)) =
        ∑ c : ClassGroup (𝓞 K),
          ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c },
            ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J.1) := by
    intro y
    let eCls : (Σ c : ClassGroup (𝓞 K), { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c }) ≃
        { J : Ideal (𝓞 K) // J ≠ ⊥ } :=
      { toFun := fun p => p.2.1
        invFun := fun J => ⟨idealCls K J, ⟨J, rfl⟩⟩
        left_inv := fun ⟨c, ⟨J, hc⟩⟩ => by subst hc; rfl
        right_inv := fun _ => rfl }
    rw [← eCls.tsum_eq, ENNReal.tsum_sigma', tsum_fintype]
    rfl
  have hsub_eq : ∀ {c₁ c₂ : ClassGroup (𝓞 K)} (_heq : c₁ = c₂)
      (f : { J : Ideal (𝓞 K) // J ≠ ⊥ } → ENNReal),
      (∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c₁ }, f J.1) =
      ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c₂ }, f J.1 := by
    intro c₁ c₂ heq f
    subst heq
    rfl
  have hsummable : ∀ (y : ℝ), 0 < y → Summable (OMA.S_mo_314747.idealTerm K y) := by
    intro y hy
    have hfin : (∑' J : { J : Ideal (𝓞 K) // J ≠ ⊥ },
        ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J)) ≠ ⊤ := by
      rw [hsum_all_eq y, ENNReal.sum_ne_top]
      intro c _
      have h := class_tsum_ofReal_ne_top K hy (rep c)
      rw [hsub_eq (hrep_cls c) (fun J => ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J))] at h
      exact h
    refine summable_of_sum_le (fun J => idealTerm_nonneg K hy J)
      (c := (∑' J : { J : Ideal (𝓞 K) // J ≠ ⊥ },
        ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J)).toReal) (fun s => ?_)
    have hle : ENNReal.ofReal (∑ J ∈ s, OMA.S_mo_314747.idealTerm K y J) ≤
        ENNReal.ofReal (∑' J : { J : Ideal (𝓞 K) // J ≠ ⊥ },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J)).toReal := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun J _ => idealTerm_nonneg K hy J),
        ENNReal.ofReal_toReal hfin]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  refine ⟨hsummable x hx, ?_⟩
  have hclass_eq : ∀ c : ClassGroup (𝓞 K),
      ENNReal.ofReal c2 * volume (unitFundDomain K) +
        (NumberField.Units.torsionOrder K : ENNReal) *
          ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c },
            ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J.1) =
      ENNReal.ofReal x⁻¹ *
        (ENNReal.ofReal c2 * volume (unitFundDomain K) +
          (NumberField.Units.torsionOrder K : ENNReal) *
            ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
                idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ },
              ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) := fun c => by
    have h := class_poisson_ennreal K hx (rep c)
    change ENNReal.ofReal c2 * volume (unitFundDomain K) +
        (NumberField.Units.torsionOrder K : ENNReal) *
          ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
              idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (rep c))⁻¹ },
            ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J.1) =
        ENNReal.ofReal x⁻¹ *
          (ENNReal.ofReal c2 * volume (unitFundDomain K) +
            (NumberField.Units.torsionOrder K : ENNReal) *
              ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
                  idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ },
                ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) at h
    rw [hsub_eq (hrep_cls c) (fun J => ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J))] at h
    exact h
  have hsum_cls :
      (Fintype.card (ClassGroup (𝓞 K)) : ENNReal) * (ENNReal.ofReal c2 * volume (unitFundDomain K)) +
        (NumberField.Units.torsionOrder K : ENNReal) *
          ∑ c : ClassGroup (𝓞 K),
            ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c },
              ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x J.1) =
      ENNReal.ofReal x⁻¹ *
        ((Fintype.card (ClassGroup (𝓞 K)) : ENNReal) * (ENNReal.ofReal c2 * volume (unitFundDomain K)) +
          (NumberField.Units.torsionOrder K : ENNReal) *
            ∑ c : ClassGroup (𝓞 K),
              ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
                  idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ },
                ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (ClassGroup (𝓞 K)))) rfl
      (fun c _ => hclass_eq c)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    conv_rhs at h =>
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
    exact h
  let aDual : ClassGroup (𝓞 K) :=
    ((ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K 1)))⁻¹
  let eDual : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    { toFun := fun c => aDual * c⁻¹
      invFun := fun c => aDual * c⁻¹
      left_inv := fun c => by simp [mul_comm, mul_left_comm]
      right_inv := fun c => by simp [mul_comm, mul_left_comm] }
  have hdual_cls : ∀ c : ClassGroup (𝓞 K),
      (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ = eDual c := fun c => by
    have h1 : dualFrac K (rep c) = (rep c)⁻¹ * dualFrac K 1 := dualFrac_eq_inv_mul_dualOne K (rep c)
    rw [h1, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_inv, map_mul, map_inv, mul_inv, inv_inv]
    have h2 : (ClassGroup.equiv K).symm (QuotientGroup.mk (rep c)) = c⁻¹ := by
      have h3 := hrep_cls c
      rw [map_inv] at h3
      exact inv_eq_iff_eq_inv.mp h3
    rw [h2, mul_comm]
    rfl
  have hrhs_reindex :
      (∑ c : ClassGroup (𝓞 K),
        ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
            idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) =
      ∑ c : ClassGroup (𝓞 K),
        ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = c },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1) := by
    have hrew : ∀ c : ClassGroup (𝓞 K),
        (∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } //
            idealCls K J = (ClassGroup.equiv K).symm (QuotientGroup.mk (dualFrac K (rep c)))⁻¹ },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1)) =
        ∑' J : { J : { J : Ideal (𝓞 K) // J ≠ ⊥ } // idealCls K J = eDual c },
          ENNReal.ofReal (OMA.S_mo_314747.idealTerm K x⁻¹ J.1) := fun c => by
      rw [hdual_cls c]
    simp_rw [hrew]
    exact Fintype.sum_equiv eDual _ _ fun _ => rfl
  rw [hrhs_reindex, ← hsum_all_eq x, ← hsum_all_eq x⁻¹, volume_unitFundDomain K] at hsum_cls
  have hofReal_theta : ∀ (y : ℝ), 0 < y →
      (∑' J : { J : Ideal (𝓞 K) // J ≠ ⊥ }, ENNReal.ofReal (OMA.S_mo_314747.idealTerm K y J)) =
        ENNReal.ofReal (OMA.S_mo_314747.idealTheta K y) := fun y hy =>
    (ENNReal.ofReal_tsum_of_nonneg (idealTerm_nonneg K hy) (hsummable y hy)).symm
  rw [hofReal_theta x hx, hofReal_theta x⁻¹ (inv_pos.mpr hx)] at hsum_cls
  have hreg_nn : 0 ≤ NumberField.Units.regulator K := by
    have hcov := ZLattice.covolume_eq_measure_fundamentalDomain
      (NumberField.Units.unitLattice K) volume (isAddFundamentalDomain_unitFundDomain K)
    change 0 ≤ ZLattice.covolume (NumberField.Units.unitLattice K) volume
    rw [hcov]
    exact ENNReal.toReal_nonneg
  have hthx : 0 ≤ OMA.S_mo_314747.idealTheta K x := tsum_nonneg (idealTerm_nonneg K hx)
  have hthxi : 0 ≤ OMA.S_mo_314747.idealTheta K x⁻¹ :=
    tsum_nonneg (idealTerm_nonneg K (inv_pos.mpr hx))
  have hcls_nat : (Fintype.card (ClassGroup (𝓞 K)) : ENNReal) =
      ENNReal.ofReal (NumberField.classNumber K : ℝ) := by
    rw [NumberField.classNumber, ENNReal.ofReal_natCast]
  have htors_nat : (NumberField.Units.torsionOrder K : ENNReal) =
      ENNReal.ofReal (NumberField.Units.torsionOrder K : ℝ) := by
    rw [ENNReal.ofReal_natCast]
  rw [hcls_nat, htors_nat] at hsum_cls
  have hterm1_nn : 0 ≤ (NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc2_pos.le hreg_nn)
  have htermx_nn : 0 ≤ (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x :=
    mul_nonneg (Nat.cast_nonneg _) hthx
  have htermxi_nn : 0 ≤ (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x⁻¹ :=
    mul_nonneg (Nat.cast_nonneg _) hthxi
  have hL_ofReal :
      ENNReal.ofReal (NumberField.classNumber K : ℝ) *
          (ENNReal.ofReal c2 * ENNReal.ofReal (NumberField.Units.regulator K)) +
        ENNReal.ofReal (NumberField.Units.torsionOrder K : ℝ) *
          ENNReal.ofReal (OMA.S_mo_314747.idealTheta K x) =
      ENNReal.ofReal ((NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) +
        (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x) := by
    rw [← ENNReal.ofReal_mul hc2_pos.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hterm1_nn htermx_nn]
  have hR_ofReal :
      ENNReal.ofReal x⁻¹ *
        (ENNReal.ofReal (NumberField.classNumber K : ℝ) *
            (ENNReal.ofReal c2 * ENNReal.ofReal (NumberField.Units.regulator K)) +
          ENNReal.ofReal (NumberField.Units.torsionOrder K : ℝ) *
            ENNReal.ofReal (OMA.S_mo_314747.idealTheta K x⁻¹)) =
      ENNReal.ofReal (x⁻¹ *
        ((NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) +
          (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x⁻¹)) := by
    rw [← ENNReal.ofReal_mul hc2_pos.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hterm1_nn htermxi_nn,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
  rw [hL_ofReal, hR_ofReal] at hsum_cls
  have hreal_eq :
      (NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) +
        (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x =
      x⁻¹ * ((NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) +
        (NumberField.Units.torsionOrder K : ℝ) * OMA.S_mo_314747.idealTheta K x⁻¹) :=
    (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hterm1_nn htermx_nn)
      (mul_nonneg (inv_nonneg.mpr hx.le) (add_nonneg hterm1_nn htermxi_nn))).mp hsum_cls
  rw [completedResidue_eq K]
  have htors_ne : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htors_pos.ne'
  have halg : ∀ (A T1 T2 W xi : ℝ), W ≠ 0 →
      A + W * T1 = xi * (A + W * T2) → T1 = xi * T2 + (A / W) * (xi - 1) := by
    intro A T1 T2 W xi hW h
    field_simp [hW]
    linarith
  have hA : (NumberField.classNumber K : ℝ) * (c2 * NumberField.Units.regulator K) =
      c2 * NumberField.Units.regulator K * (NumberField.classNumber K : ℝ) := by ring
  rw [hA] at hreal_eq
  exact halg _ _ _ _ _ htors_ne hreal_eq


end MO314747

theorem OMA.solution : type_of% @OMA.S_mo_314747.main :=
  fun K _ _ x hx => MO314747.poisson_ideal_theta K x hx
