import OMAStatements.S_mo_161475
import Mathlib

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

-- ===== MO161475/LpAlgebra.lean =====
namespace MO161475

section LpOps

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Shorthand for `L^∞(μ)`. -/
abbrev LpInf (μ : Measure Ω) := MeasureTheory.Lp ℝ ⊤ μ

/-- Essential supremum norm bound via `∀ᵐ`. -/
lemma lp_norm_le_iff {x : LpInf μ} {C : ℝ} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ᵐ ω ∂μ, |x ω| ≤ C := by
  have h1 : ‖x‖ = (eLpNormEssSup (x : Ω → ℝ) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top]
  have hfin : eLpNormEssSup (x : Ω → ℝ) μ ≠ ⊤ := by
    have h := Lp.eLpNorm_lt_top x
    rw [eLpNorm_exponent_top] at h
    exact h.ne
  rw [h1]
  constructor
  · intro hle
    have hle' : eLpNormEssSup (x : Ω → ℝ) μ ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hle
    have hae := ae_le_eLpNormEssSup (f := (x : Ω → ℝ)) (μ := μ)
    filter_upwards [hae] with ω hω
    have h2 : ‖x ω‖ₑ ≤ ENNReal.ofReal C := le_trans hω hle'
    rw [Real.enorm_eq_ofReal_abs] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp h2
  · intro hae
    have hle' : eLpNormEssSup (x : Ω → ℝ) μ ≤ ENNReal.ofReal C :=
      eLpNormEssSup_le_of_ae_bound (by simpa [Real.norm_eq_abs] using hae)
    calc (eLpNormEssSup (x : Ω → ℝ) μ).toReal
        ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle'
      _ = C := ENNReal.toReal_ofReal hC

lemma lp_ae_abs_le_norm (x : LpInf μ) : ∀ᵐ ω ∂μ, |x ω| ≤ ‖x‖ :=
  (lp_norm_le_iff (norm_nonneg x)).mp le_rfl

lemma lp_ext_ae {x y : LpInf μ} (h : (x : Ω → ℝ) =ᵐ[μ] (y : Ω → ℝ)) : x = y := by
  apply Subtype.ext
  exact AEEqFun.ext h

/-- Construct an element of `LpInf μ` from an `AEStronglyMeasurable` bounded function. -/
def mkLp (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    LpInf μ :=
  MemLp.toLp f ⟨hf, by
    rw [eLpNorm_exponent_top]
    have hle : eLpNormEssSup f μ ≤ ENNReal.ofReal (max C 0) :=
      eLpNormEssSup_le_of_ae_bound (by
        filter_upwards [hC] with ω hω
        simpa [Real.norm_eq_abs] using le_trans hω (le_max_left C 0))
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

lemma mkLp_coeFn (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    (mkLp f hf C hC : Ω → ℝ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

lemma mkLp_norm_le (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    ‖mkLp f hf C hC‖ ≤ C := by
  rw [lp_norm_le_iff hC0]
  filter_upwards [mkLp_coeFn f hf C hC, hC] with ω h1 h2
  rw [h1]
  exact h2

/-- Constant 1 in `L^∞(μ)`. -/
def lpOne (μ : Measure Ω) : LpInf μ :=
  mkLp (fun _ => (1 : ℝ)) aestronglyMeasurable_const 1 (Eventually.of_forall fun _ => by norm_num)

lemma lpOne_coeFn : (lpOne μ : Ω → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) :=
  mkLp_coeFn _ _ _ _

lemma norm_lpOne_le : ‖lpOne μ‖ ≤ 1 :=
  mkLp_norm_le _ _ zero_le_one (Eventually.of_forall fun _ => by norm_num)

/-- Indicator of a measurable set in `L^∞(μ)`. -/
def lpInd (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) : LpInf μ :=
  mkLp (E.indicator fun _ => (1 : ℝ)) (aestronglyMeasurable_const.indicator hE) 1
    (Eventually.of_forall fun ω => by
      by_cases h : ω ∈ E <;> simp [Set.indicator, h])

lemma lpInd_coeFn (E : Set Ω) (hE : MeasurableSet E) :
    (lpInd μ E hE : Ω → ℝ) =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) :=
  mkLp_coeFn _ _ _ _

lemma norm_lpInd_le (E : Set Ω) (hE : MeasurableSet E) : ‖lpInd μ E hE‖ ≤ 1 :=
  mkLp_norm_le _ _ zero_le_one (Eventually.of_forall fun ω => by
    by_cases h : ω ∈ E <;> simp [Set.indicator, h])

lemma lpInd_empty : lpInd μ ∅ MeasurableSet.empty = 0 := by
  apply lp_ext_ae
  filter_upwards [lpInd_coeFn (μ := μ) ∅ MeasurableSet.empty, Lp.coeFn_zero ℝ ⊤ μ] with ω h1 h2
  simp only [Pi.zero_apply] at h2
  rw [h1, h2]
  simp

lemma lpInd_univ : lpInd μ Set.univ MeasurableSet.univ = lpOne μ := by
  apply lp_ext_ae
  filter_upwards [lpInd_coeFn (μ := μ) Set.univ MeasurableSet.univ, lpOne_coeFn (μ := μ)] with ω h1 h2
  rw [h1, h2]
  simp

/-- Pointwise multiplication in `L^∞(μ)`. -/
def lpMul (x y : LpInf μ) : LpInf μ :=
  mkLp (fun ω => x ω * y ω) ((Lp.aestronglyMeasurable x).mul (Lp.aestronglyMeasurable y))
    (‖x‖ * ‖y‖) (by
      filter_upwards [lp_ae_abs_le_norm x, lp_ae_abs_le_norm y] with ω hx hy
      rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg x))

lemma lpMul_coeFn (x y : LpInf μ) : (lpMul x y : Ω → ℝ) =ᵐ[μ] fun ω => x ω * y ω :=
  mkLp_coeFn _ _ _ _

lemma norm_lpMul_le (x y : LpInf μ) : ‖lpMul x y‖ ≤ ‖x‖ * ‖y‖ :=
  mkLp_norm_le _ _ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (by
    filter_upwards [lp_ae_abs_le_norm x, lp_ae_abs_le_norm y] with ω hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg x))

lemma lpMul_comm (x y : LpInf μ) : lpMul x y = lpMul y x := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn x y, lpMul_coeFn y x] with ω h1 h2
  rw [h1, h2, mul_comm]

lemma lpMul_assoc (x y z : LpInf μ) : lpMul (lpMul x y) z = lpMul x (lpMul y z) := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn (lpMul x y) z, lpMul_coeFn x y,
    lpMul_coeFn x (lpMul y z), lpMul_coeFn y z] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

lemma lpMul_one_left (x : LpInf μ) : lpMul (lpOne μ) x = x := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn (lpOne μ) x, lpOne_coeFn (μ := μ)] with ω h1 h2
  rw [h1, h2, one_mul]

lemma lpMul_add_right (x y z : LpInf μ) : lpMul x (y + z) = lpMul x y + lpMul x z := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn x (y + z), Lp.coeFn_add y z,
    Lp.coeFn_add (lpMul x y) (lpMul x z), lpMul_coeFn x y, lpMul_coeFn x z] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h3
  rw [h1, h2, h3, h4, h5, mul_add]

lemma lpMul_add_left (x y z : LpInf μ) : lpMul (x + y) z = lpMul x z + lpMul y z := by
  rw [lpMul_comm, lpMul_add_right, lpMul_comm z x, lpMul_comm z y]

lemma lpMul_sub_right (x y z : LpInf μ) : lpMul x (y - z) = lpMul x y - lpMul x z := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn x (y - z), Lp.coeFn_sub y z,
    Lp.coeFn_sub (lpMul x y) (lpMul x z), lpMul_coeFn x y, lpMul_coeFn x z] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h2 h3
  rw [h1, h2, h3, h4, h5, mul_sub]

lemma lpMul_sub_left (x y z : LpInf μ) : lpMul (x - y) z = lpMul x z - lpMul y z := by
  rw [lpMul_comm, lpMul_sub_right, lpMul_comm z x, lpMul_comm z y]

lemma lpMul_smul_right (c : ℝ) (x y : LpInf μ) : lpMul x (c • y) = c • lpMul x y := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn x (c • y), Lp.coeFn_smul c y,
    Lp.coeFn_smul c (lpMul x y), lpMul_coeFn x y] with ω h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h1, h2, h3, h4]
  ring

lemma lpMul_smul_left (c : ℝ) (x y : LpInf μ) : lpMul (c • x) y = c • lpMul x y := by
  rw [lpMul_comm, lpMul_smul_right, lpMul_comm]

lemma lpMul_zero_right (x : LpInf μ) : lpMul x 0 = 0 := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn x 0, Lp.coeFn_zero ℝ ⊤ μ] with ω h1 h2
  simp only [Pi.zero_apply] at h2
  rw [h1, h2, mul_zero]

lemma lpMul_zero_left (x : LpInf μ) : lpMul 0 x = 0 := by
  rw [lpMul_comm, lpMul_zero_right]

/-- Pointwise absolute value in `L^∞(μ)`. -/
def lpAbs (x : LpInf μ) : LpInf μ :=
  mkLp (fun ω => |x ω|) ((Lp.aestronglyMeasurable x).norm) ‖x‖ (by
    filter_upwards [lp_ae_abs_le_norm x] with ω hω
    simpa [abs_abs] using hω)

lemma lpAbs_coeFn (x : LpInf μ) : (lpAbs x : Ω → ℝ) =ᵐ[μ] fun ω => |x ω| :=
  mkLp_coeFn _ _ _ _

lemma norm_lpAbs_le (x : LpInf μ) : ‖lpAbs x‖ ≤ ‖x‖ :=
  mkLp_norm_le _ _ (norm_nonneg x) (by
    filter_upwards [lp_ae_abs_le_norm x] with ω hω
    simpa [abs_abs] using hω)

/-- Pointwise positive part `max (x ω) 0` in `L^∞(μ)`. -/
def lpPos (x : LpInf μ) : LpInf μ :=
  mkLp (fun ω => max (x ω) 0) ((Lp.aestronglyMeasurable x).sup aestronglyMeasurable_const)
    ‖x‖ (by
      filter_upwards [lp_ae_abs_le_norm x] with ω hω
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) hω) (norm_nonneg x))

lemma lpPos_coeFn (x : LpInf μ) : (lpPos x : Ω → ℝ) =ᵐ[μ] fun ω => max (x ω) 0 :=
  mkLp_coeFn _ _ _ _

/-- Pointwise negative part `max (-x ω) 0` in `L^∞(μ)`. -/
def lpNeg (x : LpInf μ) : LpInf μ := lpPos (-x)

lemma lpNeg_coeFn (x : LpInf μ) : (lpNeg x : Ω → ℝ) =ᵐ[μ] fun ω => max (-x ω) 0 := by
  filter_upwards [lpPos_coeFn (-x), Lp.coeFn_neg x] with ω h1 h2
  simp only [Pi.neg_apply] at h2
  change (lpPos (-x) : Ω → ℝ) ω = max (-x ω) 0
  rw [h1, h2]

lemma lpPos_sub_lpNeg (x : LpInf μ) : lpPos x - lpNeg x = x := by
  apply lp_ext_ae
  filter_upwards [Lp.coeFn_sub (lpPos x) (lpNeg x), lpPos_coeFn x, lpNeg_coeFn x] with ω h1 h2 h3
  simp only [Pi.sub_apply] at h1
  rw [h1, h2, h3]
  rcases le_total 0 (x ω) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring

lemma lpPos_add_lpNeg (x : LpInf μ) : lpPos x + lpNeg x = lpAbs x := by
  apply lp_ext_ae
  filter_upwards [Lp.coeFn_add (lpPos x) (lpNeg x), lpPos_coeFn x, lpNeg_coeFn x,
    lpAbs_coeFn x] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at h1
  rw [h1, h2, h3, h4]
  rcases le_total 0 (x ω) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]; ring

/-- Pointwise sign `if 0 ≤ x ω then 1 else -1` in `L^∞(μ)`. -/
def lpSign (x : LpInf μ) : LpInf μ :=
  mkLp (fun ω => if 0 ≤ (Lp.aestronglyMeasurable x).mk (x : Ω → ℝ) ω then (1 : ℝ) else -1)
    ((Measurable.ite (measurableSet_le measurable_const (Lp.aestronglyMeasurable x).measurable_mk)
      measurable_const measurable_const).aestronglyMeasurable)
    1 (Eventually.of_forall fun ω => by split_ifs <;> norm_num)

lemma lpSign_coeFn (x : LpInf μ) :
    (lpSign x : Ω → ℝ) =ᵐ[μ]
      fun ω => if 0 ≤ (Lp.aestronglyMeasurable x).mk (x : Ω → ℝ) ω then (1 : ℝ) else -1 :=
  mkLp_coeFn _ _ _ _

lemma norm_lpSign_le (x : LpInf μ) : ‖lpSign x‖ ≤ 1 :=
  mkLp_norm_le _ _ zero_le_one (Eventually.of_forall fun ω => by split_ifs <;> norm_num)

lemma lpMul_lpSign (x : LpInf μ) : lpMul x (lpSign x) = lpAbs x := by
  apply lp_ext_ae
  have hge : (x : Ω → ℝ) =ᵐ[μ] (Lp.aestronglyMeasurable x).mk (x : Ω → ℝ) :=
    (Lp.aestronglyMeasurable x).ae_eq_mk
  filter_upwards [lpMul_coeFn x (lpSign x), lpAbs_coeFn x, hge, lpSign_coeFn x] with ω h1 h2 h3 h4
  rw [h1, h2, h4, ← h3]
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · push Not at h
    rw [mul_neg_one, abs_of_neg h]

/-- Pointwise truncation `max (-C) (min C (x ω))` in `L^∞(μ)`. -/
def lpTrunc (C : ℝ) (hC : 0 ≤ C) (x : LpInf μ) : LpInf μ :=
  mkLp (fun ω => max (-C) (min C (x ω)))
    (aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (Lp.aestronglyMeasurable x)))
    C (Eventually.of_forall fun ω => by
      rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _))

lemma lpTrunc_coeFn (C : ℝ) (hC : 0 ≤ C) (x : LpInf μ) :
    (lpTrunc C hC x : Ω → ℝ) =ᵐ[μ] fun ω => max (-C) (min C (x ω)) :=
  mkLp_coeFn _ _ _ _

lemma norm_lpTrunc_le (C : ℝ) (hC : 0 ≤ C) (x : LpInf μ) : ‖lpTrunc C hC x‖ ≤ C :=
  mkLp_norm_le _ _ hC (Eventually.of_forall fun ω => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

/-- Exact algebraic identity for truncation: `(x - x̃) · x̃ = C · |x - x̃|`. -/
lemma lpMul_sub_lpTrunc (C : ℝ) (hC : 0 ≤ C) (x : LpInf μ) :
    lpMul (x - lpTrunc C hC x) (lpTrunc C hC x) = C • lpAbs (x - lpTrunc C hC x) := by
  apply lp_ext_ae
  filter_upwards [lpMul_coeFn (x - lpTrunc C hC x) (lpTrunc C hC x),
    Lp.coeFn_sub x (lpTrunc C hC x), lpTrunc_coeFn C hC x,
    Lp.coeFn_smul C (lpAbs (x - lpTrunc C hC x)),
    lpAbs_coeFn (x - lpTrunc C hC x)] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h4
  rw [h1, h4, h5, h2, h3]
  by_cases hgt : C ≤ x ω
  · have hm : max (-C) (min C (x ω)) = C := by
      rw [min_eq_left hgt, max_eq_right (by linarith)]
    rw [hm, abs_of_nonneg (by linarith)]
    ring
  · push Not at hgt
    by_cases hlt : x ω ≤ -C
    · have hm : max (-C) (min C (x ω)) = -C := by
        rw [min_eq_right (le_of_lt hgt), max_eq_left hlt]
      rw [hm, abs_of_nonpos (by linarith)]
      ring
    · push Not at hlt
      have hm : max (-C) (min C (x ω)) = x ω := by
        rw [min_eq_right (le_of_lt hgt), max_eq_right (le_of_lt hlt)]
      rw [hm, sub_self, abs_zero, mul_zero, zero_mul]

/-- Restriction projection `x ↦ 1_E · x` as a bounded linear map `L^∞(μ) →L[ℝ] L^∞(μ)`. -/
def lpRestr (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) : LpInf μ →L[ℝ] LpInf μ :=
  LinearMap.mkContinuous
    { toFun := fun x => lpMul (lpInd μ E hE) x
      map_add' := fun x y => lpMul_add_right _ x y
      map_smul' := fun c x => by simp [lpMul_smul_right] }
    1 (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖lpMul (lpInd μ E hE) x‖
          ≤ ‖lpInd μ E hE‖ * ‖x‖ := norm_lpMul_le _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_lpInd_le E hE) (norm_nonneg x)
        _ = ‖x‖ := one_mul _)

lemma lpRestr_apply (E : Set Ω) (hE : MeasurableSet E) (x : LpInf μ) :
    lpRestr μ E hE x = lpMul (lpInd μ E hE) x := rfl

lemma lpRestr_coeFn (E : Set Ω) (hE : MeasurableSet E) (x : LpInf μ) :
    (lpRestr μ E hE x : Ω → ℝ) =ᵐ[μ] fun ω => E.indicator (fun _ => (1 : ℝ)) ω * x ω := by
  filter_upwards [lpMul_coeFn (lpInd μ E hE) x, lpInd_coeFn (μ := μ) E hE] with ω h1 h2
  rw [lpRestr_apply, h1, h2]

lemma norm_lpRestr_le (E : Set Ω) (hE : MeasurableSet E) : ‖lpRestr μ E hE‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_lpRestr_apply_le (E : Set Ω) (hE : MeasurableSet E) (x : LpInf μ) :
    ‖lpRestr μ E hE x‖ ≤ ‖x‖ := by
  calc ‖lpRestr μ E hE x‖
      ≤ ‖lpRestr μ E hE‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_lpRestr_le E hE) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

lemma lpRestr_comp_apply (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F) (x : LpInf μ) :
    lpRestr μ E hE (lpRestr μ F hF x) = lpRestr μ (E ∩ F) (hE.inter hF) x := by
  apply lp_ext_ae
  filter_upwards [lpRestr_coeFn E hE (lpRestr μ F hF x), lpRestr_coeFn F hF x,
    lpRestr_coeFn (E ∩ F) (hE.inter hF) x] with ω h1 h2 h3
  rw [h1, h2, h3]
  by_cases hωE : ω ∈ E <;> by_cases hωF : ω ∈ F <;> simp [Set.indicator, hωE, hωF]

lemma lpRestr_union_disjoint (E F : Set Ω) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdisj : Disjoint E F) (x : LpInf μ) :
    lpRestr μ (E ∪ F) (hE.union hF) x = lpRestr μ E hE x + lpRestr μ F hF x := by
  apply lp_ext_ae
  filter_upwards [lpRestr_coeFn (E ∪ F) (hE.union hF) x,
    Lp.coeFn_add (lpRestr μ E hE x) (lpRestr μ F hF x),
    lpRestr_coeFn E hE x, lpRestr_coeFn F hF x] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4]
  by_cases hωE : ω ∈ E
  · have hωF : ω ∉ F := Set.disjoint_left.mp hdisj hωE
    simp [Set.indicator, hωE, hωF]
  · by_cases hωF : ω ∈ F <;> simp [Set.indicator, hωE, hωF]

lemma lpRestr_empty (x : LpInf μ) : lpRestr μ ∅ MeasurableSet.empty x = 0 := by
  rw [lpRestr_apply, lpInd_empty, lpMul_zero_left]

lemma lpRestr_univ (x : LpInf μ) : lpRestr μ Set.univ MeasurableSet.univ x = x := by
  rw [lpRestr_apply, lpInd_univ, lpMul_one_left]

lemma lpRestr_eq_zero_of_measure_zero {E : Set Ω} (hE : MeasurableSet E) (hμ : μ E = 0)
    (x : LpInf μ) : lpRestr μ E hE x = 0 := by
  apply lp_ext_ae
  have hnot : ∀ᵐ ω ∂μ, ω ∉ E := by
    rw [ae_iff]
    simpa using hμ
  filter_upwards [lpRestr_coeFn E hE x, Lp.coeFn_zero ℝ ⊤ μ, hnot] with ω h1 h2 h3
  simp only [Pi.zero_apply] at h2
  rw [h1, h2]
  simp [Set.indicator, h3]

lemma lpRestr_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hμ : μ (symmDiff E F) = 0) (x : LpInf μ) :
    lpRestr μ E hE x = lpRestr μ F hF x := by
  apply lp_ext_ae
  have hnot : ∀ᵐ ω ∂μ, ω ∉ symmDiff E F := by
    rw [ae_iff]
    simpa using hμ
  filter_upwards [lpRestr_coeFn E hE x, lpRestr_coeFn F hF x, hnot] with ω h1 h2 h3
  rw [h1, h2]
  have hiff : ω ∈ E ↔ ω ∈ F := by
    simp only [Set.mem_symmDiff, not_or, not_and, not_not] at h3
    exact ⟨h3.1, h3.2⟩
  by_cases hω : ω ∈ E
  · simp [Set.indicator, hω, hiff.mp hω]
  · simp [Set.indicator, hω, mt hiff.mpr hω]

lemma lpInd_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hμ : μ (symmDiff E F) = 0) :
    lpInd μ E hE = lpInd μ F hF := by
  have h := lpRestr_eq_of_ae_eq hE hF hμ (lpOne μ)
  rw [lpRestr_apply, lpRestr_apply, lpMul_comm (lpInd μ E hE), lpMul_comm (lpInd μ F hF),
    lpMul_one_left, lpMul_one_left] at h
  exact h

lemma norm_add_lpRestr_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hdisj : Disjoint E F) {x y : LpInf μ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖lpRestr μ E hE x + lpRestr μ F hF y‖ ≤ 1 := by
  rw [lp_norm_le_iff zero_le_one]
  filter_upwards [Lp.coeFn_add (lpRestr μ E hE x) (lpRestr μ F hF y),
    lpRestr_coeFn E hE x, lpRestr_coeFn F hF y,
    lp_ae_abs_le_norm x, lp_ae_abs_le_norm y] with ω hadd h1 h2 hax hay
  simp only [Pi.add_apply] at hadd
  rw [hadd, h1, h2]
  by_cases hωE : ω ∈ E
  · have hωF : ω ∉ F := Set.disjoint_left.mp hdisj hωE
    simp only [Set.indicator_of_mem hωE, Set.indicator_of_notMem hωF, one_mul, zero_mul, add_zero]
    exact le_trans hax hx
  · by_cases hωF : ω ∈ F
    · simp only [Set.indicator_of_notMem hωE, Set.indicator_of_mem hωF, zero_mul, one_mul, zero_add]
      exact le_trans hay hy
    · simp [Set.indicator_of_notMem hωE, Set.indicator_of_notMem hωF]

/-- Countable disjoint gluing of unit-ball elements supported on pairwise disjoint measurable sets. -/
lemma lpDisjointGlue (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (hdisj : Pairwise (Disjoint on E))
    (x : ℕ → LpInf μ) (hx_norm : ∀ k, ‖x k‖ ≤ 1)
    (hx_supp : ∀ k, lpRestr μ (E k) (hE k) (x k) = x k) :
    ∃ z : LpInf μ, ‖z‖ ≤ 1 ∧
      lpRestr μ (⋃ k, E k) (MeasurableSet.iUnion hE) z = z ∧
      ∀ k, lpRestr μ (E k) (hE k) z = x k := by
  let g : ℕ → Ω → ℝ := fun k => (Lp.aestronglyMeasurable (x k)).mk (x k : Ω → ℝ)
  have hg_meas : ∀ k, Measurable (g k) := fun k => (Lp.aestronglyMeasurable (x k)).measurable_mk
  have hg_ae : ∀ k, (x k : Ω → ℝ) =ᵐ[μ] g k := fun k => (Lp.aestronglyMeasurable (x k)).ae_eq_mk
  let gc : ℕ → Ω → ℝ := fun k ω => max (-1) (min 1 (g k ω))
  have hgc_meas : ∀ k, Measurable (gc k) := fun k =>
    measurable_const.max (measurable_const.min (hg_meas k))
  have hgc_bound : ∀ k ω, |gc k ω| ≤ 1 := fun k ω => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgc_ae : ∀ k, (x k : Ω → ℝ) =ᵐ[μ] gc k := by
    intro k
    filter_upwards [hg_ae k, lp_ae_abs_le_norm (x k)] with ω h1 h2
    have hle : |g k ω| ≤ 1 := by
      rw [← h1]
      exact le_trans h2 (hx_norm k)
    rw [abs_le] at hle
    simp only [gc, min_eq_right hle.2, max_eq_right hle.1, h1]
  let partSum : ℕ → Ω → ℝ := fun N ω =>
    ∑ k ∈ Finset.range N, (E k).indicator (gc k) ω
  let G : Ω → ℝ := fun ω => ∑' k, (E k).indicator (gc k) ω
  have hpart_meas : ∀ N, Measurable (partSum N) := fun N =>
    Finset.measurable_sum _ fun k _ => (hgc_meas k).indicator (hE k)
  have hG_at : ∀ ω, (∀ k, ω ∉ E k) ∧ G ω = 0 ∨
      ∃ k, ω ∈ E k ∧ (∀ j, j ≠ k → ω ∉ E j) ∧ G ω = gc k ω := by
    intro ω
    by_cases hex : ∃ k, ω ∈ E k
    · rcases hex with ⟨k, hk⟩
      have huniq : ∀ j, j ≠ k → ω ∉ E j := fun j hj =>
        Set.disjoint_left.mp (hdisj hj.symm) hk
      right
      refine ⟨k, hk, huniq, ?_⟩
      rw [show G ω = ∑' j, (E j).indicator (gc j) ω from rfl,
        tsum_eq_single k (fun j hj => Set.indicator_of_notMem (huniq j hj) _),
        Set.indicator_of_mem hk]
    · push Not at hex
      left
      refine ⟨hex, ?_⟩
      simp [G, Set.indicator_of_notMem (hex _)]
  have hG_tendsto : ∀ ω, Tendsto (fun N => partSum N ω) atTop (nhds (G ω)) := by
    intro ω
    rcases hG_at ω with ⟨hnone, hG0⟩ | ⟨k, hk, huniq, hGk⟩
    · rw [hG0]
      have hzero : ∀ N, partSum N ω = 0 := fun N => by
        simp [partSum, Set.indicator_of_notMem (hnone _)]
      simp [hzero]
    · rw [hGk]
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => ?_
      simp only [partSum]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hk _
      · intro j _ hjk
        exact Set.indicator_of_notMem (huniq j hjk) _
      · intro hkN
        exact absurd (Finset.mem_range.mpr hN) hkN
  have hG_meas : Measurable G :=
    measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr hG_tendsto)
  have hG_bound : ∀ ω, |G ω| ≤ 1 := by
    intro ω
    rcases hG_at ω with ⟨_, hG0⟩ | ⟨k, _, _, hGk⟩
    · simp [hG0]
    · rw [hGk]; exact hgc_bound k ω
  let z : LpInf μ := mkLp G hG_meas.aestronglyMeasurable 1 (Eventually.of_forall hG_bound)
  refine ⟨z, mkLp_norm_le _ _ zero_le_one (Eventually.of_forall hG_bound), ?_, ?_⟩
  · apply lp_ext_ae
    filter_upwards [lpRestr_coeFn (⋃ k, E k) (MeasurableSet.iUnion hE) z,
      mkLp_coeFn G hG_meas.aestronglyMeasurable 1 (Eventually.of_forall hG_bound)] with ω h1 h2
    rw [h1, h2]
    rcases hG_at ω with ⟨hnone, hG0⟩ | ⟨k, hk, _, _⟩
    · simp [hG0]
    · have hmem : ω ∈ ⋃ j, E j := Set.mem_iUnion.mpr ⟨k, hk⟩
      simp [Set.indicator_of_mem hmem]
  · intro k
    rw [← hx_supp k]
    apply lp_ext_ae
    filter_upwards [lpRestr_coeFn (E k) (hE k) z, lpRestr_coeFn (E k) (hE k) (x k),
      mkLp_coeFn G hG_meas.aestronglyMeasurable 1 (Eventually.of_forall hG_bound),
      hgc_ae k] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    by_cases hk : ω ∈ E k
    · rcases hG_at ω with ⟨hnone, _⟩ | ⟨j, hj, huniq, hGj⟩
      · exact absurd hk (hnone k)
      · have hjk : j = k := by
          by_contra hne
          exact huniq k (Ne.symm hne) hk
        subst hjk
        rw [hGj]
    · simp [Set.indicator_of_notMem hk]

end LpOps

section DualAndVariation

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Restriction of a dual functional `φ ∈ (L^∞(μ))*` to a measurable set `E`. -/
def dualRestr (E : Set Ω) (hE : MeasurableSet E) (φ : LpInf μ →L[ℝ] ℝ) : LpInf μ →L[ℝ] ℝ :=
  φ.comp (lpRestr μ E hE)

lemma dualRestr_apply (E : Set Ω) (hE : MeasurableSet E) (φ : LpInf μ →L[ℝ] ℝ) (x : LpInf μ) :
    dualRestr E hE φ x = φ (lpRestr μ E hE x) := rfl

/-- Total variation of `φ ∈ (L^∞(μ))*` on a measurable set `E`. -/
def var (φ : LpInf μ →L[ℝ] ℝ) (E : Set Ω) (hE : MeasurableSet E) : ℝ :=
  ‖dualRestr E hE φ‖

lemma var_nonneg (φ : LpInf μ →L[ℝ] ℝ) (E : Set Ω) (hE : MeasurableSet E) :
    0 ≤ var φ E hE := norm_nonneg _

lemma var_empty (φ : LpInf μ →L[ℝ] ℝ) : var φ ∅ MeasurableSet.empty = 0 := by
  unfold var
  have h : dualRestr (μ := μ) ∅ MeasurableSet.empty φ = 0 := by
    ext x
    simp [dualRestr_apply, lpRestr_empty]
  rw [h, norm_zero]

lemma var_univ (φ : LpInf μ →L[ℝ] ℝ) : var φ Set.univ MeasurableSet.univ = ‖φ‖ := by
  unfold var
  have h : dualRestr (μ := μ) Set.univ MeasurableSet.univ φ = φ := by
    ext x
    simp [dualRestr_apply, lpRestr_univ]
  rw [h]

lemma var_le_norm (φ : LpInf μ →L[ℝ] ℝ) (E : Set Ω) (hE : MeasurableSet E) :
    var φ E hE ≤ ‖φ‖ := by
  unfold var dualRestr
  calc ‖φ.comp (lpRestr μ E hE)‖
      ≤ ‖φ‖ * ‖lpRestr μ E hE‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (norm_lpRestr_le E hE) (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

lemma var_mono (φ : LpInf μ →L[ℝ] ℝ) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEF : E ⊆ F) : var φ E hE ≤ var φ F hF := by
  unfold var
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have heq : lpRestr μ E hE x = lpRestr μ F hF (lpRestr μ E hE x) := by
    rw [lpRestr_comp_apply]
    exact lpRestr_eq_of_ae_eq hE (hF.inter hE)
      (by rw [Set.inter_eq_right.mpr hEF, symmDiff_self]; simp) x
  calc ‖dualRestr E hE φ x‖
      = ‖dualRestr F hF φ (lpRestr μ E hE x)‖ := by rw [dualRestr_apply, dualRestr_apply, ← heq]
    _ ≤ ‖dualRestr F hF φ‖ * ‖lpRestr μ E hE x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖dualRestr F hF φ‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (norm_lpRestr_apply_le E hE x) (norm_nonneg _)

lemma var_eq_zero_of_measure_zero (φ : LpInf μ →L[ℝ] ℝ) {E : Set Ω} (hE : MeasurableSet E)
    (hμ : μ E = 0) : var φ E hE = 0 := by
  unfold var
  have h : dualRestr (μ := μ) E hE φ = 0 := by
    ext x
    simp [dualRestr_apply, lpRestr_eq_zero_of_measure_zero hE hμ x]
  rw [h, norm_zero]

lemma var_eq_of_ae_eq (φ : LpInf μ →L[ℝ] ℝ) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hμ : μ (symmDiff E F) = 0) :
    var φ E hE = var φ F hF := by
  unfold var
  congr 1
  ext x
  simp [dualRestr_apply, lpRestr_eq_of_ae_eq hE hF hμ x]

lemma exists_unit_witness_of_lt_var (φ : LpInf μ →L[ℝ] ℝ) (E : Set Ω) (hE : MeasurableSet E)
    {t : ℝ} (ht : t < var φ E hE) :
    ∃ x : LpInf μ, ‖x‖ ≤ 1 ∧ lpRestr μ E hE x = x ∧ t < φ x := by
  by_contra hno
  push Not at hno
  have hle : var φ E hE ≤ max t 0 := by
    unfold var
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right t 0)
    intro y
    by_cases hy : ‖y‖ = 0
    · have hy0 : y = 0 := norm_eq_zero.mp hy
      simp [hy0]
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      let u := (‖y‖⁻¹) • lpRestr μ E hE y
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hypos))]
        calc ‖y‖⁻¹ * ‖lpRestr μ E hE y‖
            ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left (norm_lpRestr_apply_le E hE y)
              (inv_nonneg.mpr (le_of_lt hypos))
          _ = 1 := inv_mul_cancel₀ hy
      have hu_supp : lpRestr μ E hE u = u := by
        simp only [u, map_smul, lpRestr_comp_apply, Set.inter_self]
      have hpos_val : φ u ≤ t := hno u hu_norm hu_supp
      have hneg_val : φ (-u) ≤ t := hno (-u) (by rwa [norm_neg]) (by rw [map_neg, hu_supp])
      have habs : |φ u| ≤ max t 0 := by
        rw [abs_le]
        exact ⟨by linarith [map_neg φ u, le_max_left t 0], le_trans hpos_val (le_max_left t 0)⟩
      have hscale : |dualRestr E hE φ y| = ‖y‖ * |φ u| := by
        rw [dualRestr_apply]
        have : φ u = ‖y‖⁻¹ * φ (lpRestr μ E hE y) := by
          simp [u, map_smul, smul_eq_mul]
        rw [this, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hypos)),
          ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
      rw [Real.norm_eq_abs, hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right habs (le_of_lt hypos)
  have ht0 : 0 ≤ t := by
    have h0 := hno 0 (by simp) (by simp)
    simpa using h0
  rw [max_eq_left ht0] at hle
  linarith

/-- Finite additivity of total variation on disjoint measurable sets. -/
lemma var_union_disjoint (φ : LpInf μ →L[ℝ] ℝ) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hdisj : Disjoint E F) :
    var φ (E ∪ F) (hE.union hF) = var φ E hE + var φ F hF := by
  apply le_antisymm
  · unfold var
    have hsum : dualRestr (E ∪ F) (hE.union hF) φ = dualRestr E hE φ + dualRestr F hF φ := by
      ext x
      simp [dualRestr_apply, lpRestr_union_disjoint E F hE hF hdisj x, map_add]
    rw [hsum]
    exact norm_add_le _ _
  · by_contra hlt
    push Not at hlt
    set δ := (var φ E hE + var φ F hF - var φ (E ∪ F) (hE.union hF)) / 3 with hδ_def
    have hδ : 0 < δ := by linarith
    obtain ⟨x, hx_norm, hx_supp, hx_val⟩ :=
      exists_unit_witness_of_lt_var φ E hE (t := var φ E hE - δ) (by linarith)
    obtain ⟨y, hy_norm, hy_supp, hy_val⟩ :=
      exists_unit_witness_of_lt_var φ F hF (t := var φ F hF - δ) (by linarith)
    let z := lpRestr μ E hE x + lpRestr μ F hF y
    have hz_norm : ‖z‖ ≤ 1 := norm_add_lpRestr_disjoint hE hF hdisj hx_norm hy_norm
    have hz_supp : lpRestr μ (E ∪ F) (hE.union hF) z = z := by
      rw [lpRestr_union_disjoint E F hE hF hdisj]
      have hEF : E ∩ F = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
      have hFE : F ∩ E = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj.symm
      have h1 : lpRestr μ E hE z = lpRestr μ E hE x := by
        simp [z, map_add, lpRestr_comp_apply, Set.inter_self, hEF, lpRestr_empty]
      have h2 : lpRestr μ F hF z = lpRestr μ F hF y := by
        simp [z, map_add, lpRestr_comp_apply, Set.inter_self, hFE, lpRestr_empty]
      rw [h1, h2]
    have hval : φ z ≤ var φ (E ∪ F) (hE.union hF) := by
      have h1 : |dualRestr (E ∪ F) (hE.union hF) φ z| ≤ var φ (E ∪ F) (hE.union hF) * ‖z‖ := by
        simpa [var, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (dualRestr (E ∪ F) (hE.union hF) φ) z
      rw [dualRestr_apply, hz_supp] at h1
      calc φ z ≤ |φ z| := le_abs_self _
        _ ≤ var φ (E ∪ F) (hE.union hF) * ‖z‖ := h1
        _ ≤ var φ (E ∪ F) (hE.union hF) * 1 :=
            mul_le_mul_of_nonneg_left hz_norm (var_nonneg _ _ _)
        _ = var φ (E ∪ F) (hE.union hF) := mul_one _
    have hφz : φ z = φ x + φ y := by
      simp [z, hx_supp, hy_supp, map_add]
    linarith

/-- Finite additivity of total variation over a `Finset` of pairwise disjoint measurable sets. -/
lemma var_biUnion_finset {ι : Type*} (φ : LpInf μ →L[ℝ] ℝ) (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : (s : Set ι).PairwiseDisjoint E) :
    var φ (⋃ i ∈ s, E i) (Finset.measurableSet_biUnion s fun i _ => hE i) =
      ∑ i ∈ s, var φ (E i) (hE i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [var_empty]
  | insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint E :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hdisj_a : Disjoint (E a) (⋃ i ∈ s, E i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext ω; simp
    have hms_s : MeasurableSet (⋃ i ∈ s, E i) :=
      Finset.measurableSet_biUnion s fun i _ => hE i
    have hms_ins : MeasurableSet (⋃ i ∈ insert a s, E i) :=
      Finset.measurableSet_biUnion (insert a s) fun i _ => hE i
    have hvar_eq : var φ (⋃ i ∈ insert a s, E i) hms_ins =
        var φ (E a ∪ ⋃ i ∈ s, E i) ((hE a).union hms_s) := by
      congr 1
    rw [hvar_eq, var_union_disjoint φ (hE a) hms_s hdisj_a, Finset.sum_insert ha, ih hdisj_s]

/-- Pointwise order predicate on `L^∞(μ)`. -/
def lpNonneg (x : LpInf μ) : Prop := ∀ᵐ ω ∂μ, 0 ≤ x ω

lemma lpNonneg_zero : lpNonneg (0 : LpInf μ) := by
  filter_upwards [Lp.coeFn_zero ℝ ⊤ μ] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [hω]

lemma lpNonneg_add {x y : LpInf μ} (hx : lpNonneg x) (hy : lpNonneg y) : lpNonneg (x + y) := by
  filter_upwards [Lp.coeFn_add x y, hx, hy] with ω hadd hxω hyω
  simp only [Pi.add_apply] at hadd
  rw [hadd]
  linarith

lemma lpNonneg_smul {c : ℝ} (hc : 0 ≤ c) {x : LpInf μ} (hx : lpNonneg x) : lpNonneg (c • x) := by
  filter_upwards [Lp.coeFn_smul c x, hx] with ω hsmul hxω
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [hsmul]
  exact mul_nonneg hc hxω

lemma lpNonneg_lpPos (x : LpInf μ) : lpNonneg (lpPos x) := by
  filter_upwards [lpPos_coeFn x] with ω hω
  rw [hω]; exact le_max_right _ _

lemma lpNonneg_lpNeg (x : LpInf μ) : lpNonneg (lpNeg x) := lpNonneg_lpPos (-x)

lemma lpNonneg_lpAbs (x : LpInf μ) : lpNonneg (lpAbs x) := by
  filter_upwards [lpAbs_coeFn x] with ω hω
  rw [hω]; exact abs_nonneg _

lemma lpNonneg_lpInd (E : Set Ω) (hE : MeasurableSet E) : lpNonneg (lpInd μ E hE) := by
  filter_upwards [lpInd_coeFn (μ := μ) E hE] with ω hω
  rw [hω]
  by_cases h : ω ∈ E <;> simp [Set.indicator, h]

lemma lpNonneg_lpMul {x y : LpInf μ} (hx : lpNonneg x) (hy : lpNonneg y) :
    lpNonneg (lpMul x y) := by
  filter_upwards [lpMul_coeFn x y, hx, hy] with ω hω hxω hyω
  rw [hω]; exact mul_nonneg hxω hyω

lemma lpNonneg_lpMul_self (x : LpInf μ) : lpNonneg (lpMul x x) := by
  filter_upwards [lpMul_coeFn x x] with ω hω
  rw [hω]; exact mul_self_nonneg _

/-- Order relation `x ≤_ae y` on `L^∞(μ)`. -/
def lpLe (x y : LpInf μ) : Prop := ∀ᵐ ω ∂μ, x ω ≤ y ω

lemma lpLe_iff_lpNonneg_sub {x y : LpInf μ} : lpLe x y ↔ lpNonneg (y - x) := by
  constructor
  · intro h
    filter_upwards [Lp.coeFn_sub y x, h] with ω hsub hle
    simp only [Pi.sub_apply] at hsub
    rw [hsub]; linarith
  · intro h
    filter_upwards [Lp.coeFn_sub y x, h] with ω hsub hnn
    simp only [Pi.sub_apply] at hsub
    rw [hsub] at hnn; linarith

lemma norm_le_of_lpNonneg_lpLe {x y : LpInf μ} (hx : lpNonneg x) (hxy : lpLe x y) :
    ‖x‖ ≤ ‖y‖ := by
  rw [lp_norm_le_iff (norm_nonneg y)]
  filter_upwards [hx, hxy, lp_ae_abs_le_norm y] with ω hxω hle hyω
  rw [abs_of_nonneg hxω]
  exact le_trans hle (le_trans (le_abs_self _) hyω)

/-- Riesz decomposition in `L^∞(μ)`: if `0 ≤ z ≤ x + y` with `0 ≤ x, y`, then `z = z₁ + z₂`
with `0 ≤ z₁ ≤ x` and `0 ≤ z₂ ≤ y`. -/
lemma lpRieszDecomp {x y z : LpInf μ} (hx : lpNonneg x) (hy : lpNonneg y)
    (hz0 : lpNonneg z) (hz : lpLe z (x + y)) :
    ∃ z₁ z₂ : LpInf μ, z = z₁ + z₂ ∧ lpNonneg z₁ ∧ lpLe z₁ x ∧ lpNonneg z₂ ∧ lpLe z₂ y := by
  let z₁ : LpInf μ := mkLp (fun ω => min (z ω) (x ω))
    ((Lp.aestronglyMeasurable z).inf (Lp.aestronglyMeasurable x))
    (max ‖z‖ ‖x‖) (by
      filter_upwards [lp_ae_abs_le_norm z, lp_ae_abs_le_norm x] with ω hzw hxw
      rw [abs_le]
      have h1 : -(max ‖z‖ ‖x‖) ≤ z ω := by linarith [(abs_le.mp hzw).1, le_max_left ‖z‖ ‖x‖]
      have h2 : -(max ‖z‖ ‖x‖) ≤ x ω := by linarith [(abs_le.mp hxw).1, le_max_right ‖z‖ ‖x‖]
      have h3 : z ω ≤ max ‖z‖ ‖x‖ := le_trans (le_abs_self _) (le_trans hzw (le_max_left _ _))
      exact ⟨le_min h1 h2, le_trans (min_le_left _ _) h3⟩)
  have hz₁_ae : (z₁ : Ω → ℝ) =ᵐ[μ] fun ω => min (z ω) (x ω) := mkLp_coeFn _ _ _ _
  refine ⟨z₁, z - z₁, (add_sub_cancel z₁ z).symm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hz₁_ae, hz0, hx] with ω h1 h2 h3
    rw [h1]; exact le_min h2 h3
  · filter_upwards [hz₁_ae] with ω h1
    rw [h1]; exact min_le_right _ _
  · filter_upwards [Lp.coeFn_sub z z₁, hz₁_ae] with ω hsub h1
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h1]; linarith [min_le_left (z ω) (x ω)]
  · filter_upwards [Lp.coeFn_sub z z₁, hz₁_ae,
      Lp.coeFn_add x y, hz, hy] with ω hsub h1 hadd hle hyω
    simp only [Pi.sub_apply] at hsub
    simp only [Pi.add_apply] at hadd
    rw [hadd] at hle
    rw [hsub, h1]
    rcases le_total (z ω) (x ω) with hzx | hxz
    · rw [min_eq_left hzx]; linarith
    · rw [min_eq_right hxz]; linarith

/-- Raw positive part on nonnegative elements: `sup { φ y | 0 ≤ y ≤ x }`. -/
def posPartRaw (φ : LpInf μ →L[ℝ] ℝ) (x : LpInf μ) : ℝ :=
  sSup { r : ℝ | ∃ y : LpInf μ, lpNonneg y ∧ lpLe y x ∧ φ y = r }

lemma posPartRaw_bddAbove (φ : LpInf μ →L[ℝ] ℝ) (x : LpInf μ) :
    BddAbove { r : ℝ | ∃ y : LpInf μ, lpNonneg y ∧ lpLe y x ∧ φ y = r } := by
  refine ⟨‖φ‖ * ‖x‖, ?_⟩
  rintro r ⟨y, hy0, hyx, rfl⟩
  calc φ y ≤ |φ y| := le_abs_self _
    _ ≤ ‖φ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm φ y
    _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_of_lpNonneg_lpLe hy0 hyx) (norm_nonneg φ)

lemma posPartRaw_nonempty (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    { r : ℝ | ∃ y : LpInf μ, lpNonneg y ∧ lpLe y x ∧ φ y = r }.Nonempty :=
  ⟨0, 0, lpNonneg_zero, by
    filter_upwards [Lp.coeFn_zero ℝ ⊤ μ, hx] with ω h0 hxω; rwa [h0], map_zero φ⟩

lemma posPartRaw_nonneg (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    0 ≤ posPartRaw φ x :=
  le_csSup (posPartRaw_bddAbove φ x)
    ⟨0, lpNonneg_zero, by filter_upwards [Lp.coeFn_zero ℝ ⊤ μ, hx] with ω h0 hxω; rwa [h0], map_zero φ⟩

lemma apply_le_posPartRaw (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    φ x ≤ posPartRaw φ x :=
  le_csSup (posPartRaw_bddAbove φ x) ⟨x, hx, Eventually.of_forall (fun _ => le_rfl), rfl⟩

lemma posPartRaw_le_norm (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    posPartRaw φ x ≤ ‖φ‖ * ‖x‖ := by
  apply csSup_le (posPartRaw_nonempty φ hx)
  rintro r ⟨y, hy0, hyx, rfl⟩
  calc φ y ≤ |φ y| := le_abs_self _
    _ ≤ ‖φ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm φ y
    _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_of_lpNonneg_lpLe hy0 hyx) (norm_nonneg φ)

lemma posPartRaw_add (φ : LpInf μ →L[ℝ] ℝ) {x y : LpInf μ} (hx : lpNonneg x) (hy : lpNonneg y) :
    posPartRaw φ (x + y) = posPartRaw φ x + posPartRaw φ y := by
  apply le_antisymm
  · apply csSup_le (posPartRaw_nonempty φ (lpNonneg_add hx hy))
    rintro r ⟨z, hz0, hzxy, rfl⟩
    obtain ⟨z₁, z₂, rfl, hz₁0, hz₁x, hz₂0, hz₂y⟩ := lpRieszDecomp hx hy hz0 hzxy
    rw [map_add]
    exact add_le_add
      (le_csSup (posPartRaw_bddAbove φ x) ⟨z₁, hz₁0, hz₁x, rfl⟩)
      (le_csSup (posPartRaw_bddAbove φ y) ⟨z₂, hz₂0, hz₂y, rfl⟩)
  · by_contra hlt
    push Not at hlt
    set δ := (posPartRaw φ x + posPartRaw φ y - posPartRaw φ (x + y)) / 3 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    obtain ⟨r₁, ⟨z₁, hz₁0, hz₁x, rfl⟩, hr₁⟩ :=
      exists_lt_of_lt_csSup (posPartRaw_nonempty φ hx) (show posPartRaw φ x - δ < posPartRaw φ x by linarith)
    obtain ⟨r₂, ⟨z₂, hz₂0, hz₂y, rfl⟩, hr₂⟩ :=
      exists_lt_of_lt_csSup (posPartRaw_nonempty φ hy) (show posPartRaw φ y - δ < posPartRaw φ y by linarith)
    have hsum_le : φ (z₁ + z₂) ≤ posPartRaw φ (x + y) :=
      le_csSup (posPartRaw_bddAbove φ (x + y))
        ⟨z₁ + z₂, lpNonneg_add hz₁0 hz₂0, by
          filter_upwards [Lp.coeFn_add z₁ z₂, Lp.coeFn_add x y, hz₁x, hz₂y] with ω h1 h2 h3 h4
          simp only [Pi.add_apply] at h1 h2
          rw [h1, h2]; linarith, rfl⟩
    rw [map_add] at hsum_le
    rw [hδ_def] at hr₁ hr₂
    linarith

lemma posPartRaw_smul (φ : LpInf μ →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) {x : LpInf μ} (hx : lpNonneg x) :
    posPartRaw φ (c • x) = c * posPartRaw φ x := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · have h := posPartRaw_le_norm φ (x := (0 : LpInf μ)) lpNonneg_zero
      simpa using h
    · exact posPartRaw_nonneg φ lpNonneg_zero
  · apply le_antisymm
    · apply csSup_le (posPartRaw_nonempty φ (lpNonneg_smul hc hx))
      rintro r ⟨y, hy0, hycx, rfl⟩
      have h1 : lpNonneg (c⁻¹ • y) := lpNonneg_smul (inv_nonneg.mpr hc) hy0
      have h2 : lpLe (c⁻¹ • y) x := by
        filter_upwards [Lp.coeFn_smul c⁻¹ y, Lp.coeFn_smul c x, hycx] with ω hsm1 hsm2 hle
        simp only [Pi.smul_apply, smul_eq_mul] at hsm1 hsm2
        rw [hsm1]; rw [hsm2] at hle
        calc c⁻¹ * y ω ≤ c⁻¹ * (c * x ω) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc)
          _ = x ω := by field_simp [hcpos.ne']
      have h3 : φ (c⁻¹ • y) ≤ posPartRaw φ x :=
        le_csSup (posPartRaw_bddAbove φ x) ⟨c⁻¹ • y, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hc
      rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at h4
    · rw [← le_div_iff₀' hcpos]
      apply csSup_le (posPartRaw_nonempty φ hx)
      rintro r ⟨y, hy0, hyx, rfl⟩
      have h1 : lpNonneg (c • y) := lpNonneg_smul hc hy0
      have h2 : lpLe (c • y) (c • x) := by
        filter_upwards [Lp.coeFn_smul c y, Lp.coeFn_smul c x, hyx] with ω hsm1 hsm2 hle
        simp only [Pi.smul_apply, smul_eq_mul] at hsm1 hsm2
        rw [hsm1, hsm2]
        exact mul_le_mul_of_nonneg_left hle hc
      have h3 : φ (c • y) ≤ posPartRaw φ (c • x) :=
        le_csSup (posPartRaw_bddAbove φ (c • x)) ⟨c • y, h1, h2, rfl⟩
      rw [map_smul, smul_eq_mul] at h3
      exact (le_div_iff₀' hcpos).mpr h3

/-- Positive part `φ⁺ ∈ (L^∞(μ))*`. -/
def posPart (φ : LpInf μ →L[ℝ] ℝ) : LpInf μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => posPartRaw φ (lpPos x) - posPartRaw φ (lpNeg x)
      map_add' := fun x y => by
        have hEq : lpPos (x + y) + lpNeg x + lpNeg y = lpNeg (x + y) + lpPos x + lpPos y := by
          calc lpPos (x + y) + lpNeg x + lpNeg y
              = (lpPos (x + y) - lpNeg (x + y)) + lpNeg (x + y) + lpNeg x + lpNeg y := by abel
            _ = (x + y) + lpNeg (x + y) + lpNeg x + lpNeg y := by rw [lpPos_sub_lpNeg]
            _ = (lpPos x - lpNeg x) + (lpPos y - lpNeg y) + lpNeg (x + y) + lpNeg x + lpNeg y := by
                rw [lpPos_sub_lpNeg, lpPos_sub_lpNeg]
            _ = lpNeg (x + y) + lpPos x + lpPos y := by abel
        have hl := posPartRaw_add φ (lpNonneg_add (lpNonneg_lpPos (x + y)) (lpNonneg_lpNeg x))
          (lpNonneg_lpNeg y)
        rw [posPartRaw_add φ (lpNonneg_lpPos (x + y)) (lpNonneg_lpNeg x)] at hl
        have hr := posPartRaw_add φ (lpNonneg_add (lpNonneg_lpNeg (x + y)) (lpNonneg_lpPos x))
          (lpNonneg_lpPos y)
        rw [posPartRaw_add φ (lpNonneg_lpNeg (x + y)) (lpNonneg_lpPos x)] at hr
        rw [hEq] at hl
        linarith
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have hp : lpPos (c • x) = c • lpPos x := by
            apply lp_ext_ae
            filter_upwards [lpPos_coeFn (c • x), Lp.coeFn_smul c x,
              Lp.coeFn_smul c (lpPos x), lpPos_coeFn x] with ω h1 h2 h3 h4
            simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
            rw [h1, h2, h3, h4, mul_max_of_nonneg _ _ hc, mul_zero]
          have hn : lpNeg (c • x) = c • lpNeg x := by
            apply lp_ext_ae
            filter_upwards [lpNeg_coeFn (c • x), Lp.coeFn_smul c x,
              Lp.coeFn_smul c (lpNeg x), lpNeg_coeFn x] with ω h1 h2 h3 h4
            simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
            rw [h1, h2, h3, h4, ← mul_neg, mul_max_of_nonneg _ _ hc, mul_zero]
          rw [hp, hn, posPartRaw_smul φ hc (lpNonneg_lpPos x),
            posPartRaw_smul φ hc (lpNonneg_lpNeg x)]
          ring
        · have hc' : 0 ≤ -c := by linarith
          have hp : lpPos (c • x) = (-c) • lpNeg x := by
            apply lp_ext_ae
            filter_upwards [lpPos_coeFn (c • x), Lp.coeFn_smul c x,
              Lp.coeFn_smul (-c) (lpNeg x), lpNeg_coeFn x] with ω h1 h2 h3 h4
            simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
            rw [h1, h2, h3, h4, mul_max_of_nonneg _ _ hc', mul_zero, neg_mul_neg]
          have hn : lpNeg (c • x) = (-c) • lpPos x := by
            apply lp_ext_ae
            filter_upwards [lpNeg_coeFn (c • x), Lp.coeFn_smul c x,
              Lp.coeFn_smul (-c) (lpPos x), lpPos_coeFn x] with ω h1 h2 h3 h4
            simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
            rw [h1, h2, h3, h4, mul_max_of_nonneg _ _ hc', mul_zero, neg_mul]
          rw [hp, hn, posPartRaw_smul φ hc' (lpNonneg_lpNeg x),
            posPartRaw_smul φ hc' (lpNonneg_lpPos x)]
          ring }
    ‖φ‖ (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have h1 := posPartRaw_nonneg φ (lpNonneg_lpPos x)
      have h2 := posPartRaw_nonneg φ (lpNonneg_lpNeg x)
      have hnorm_pos : ∀ u : LpInf μ, ‖lpPos u‖ ≤ ‖u‖ := fun u =>
        mkLp_norm_le _ _ (norm_nonneg u) (by
          filter_upwards [lp_ae_abs_le_norm u] with ω hω
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_trans (le_abs_self _) hω) (norm_nonneg u))
      have h3 : posPartRaw φ (lpPos x) ≤ ‖φ‖ * ‖x‖ := by
        calc posPartRaw φ (lpPos x) ≤ ‖φ‖ * ‖lpPos x‖ := posPartRaw_le_norm φ (lpNonneg_lpPos x)
          _ ≤ ‖φ‖ * ‖x‖ := mul_le_mul_of_nonneg_left (hnorm_pos x) (norm_nonneg φ)
      have h4 : posPartRaw φ (lpNeg x) ≤ ‖φ‖ * ‖x‖ := by
        calc posPartRaw φ (lpNeg x) ≤ ‖φ‖ * ‖lpNeg x‖ := posPartRaw_le_norm φ (lpNonneg_lpNeg x)
          _ ≤ ‖φ‖ * ‖-x‖ := mul_le_mul_of_nonneg_left (hnorm_pos (-x)) (norm_nonneg φ)
          _ = ‖φ‖ * ‖x‖ := by rw [norm_neg]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩)

lemma posPart_apply_of_nonneg (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    posPart φ x = posPartRaw φ x := by
  have hp : lpPos x = x := by
    apply lp_ext_ae
    filter_upwards [lpPos_coeFn x, hx] with ω h1 h2
    rw [h1, max_eq_left h2]
  have hn : lpNeg x = 0 := by
    apply lp_ext_ae
    filter_upwards [lpNeg_coeFn x, Lp.coeFn_zero ℝ ⊤ μ, hx] with ω h1 h2 h3
    simp only [Pi.zero_apply] at h2
    rw [h1, h2, max_eq_right (by linarith)]
  change posPartRaw φ (lpPos x) - posPartRaw φ (lpNeg x) = posPartRaw φ x
  rw [hp, hn]
  have h0 : posPartRaw φ (0 : LpInf μ) = 0 := by
    apply le_antisymm
    · simpa using posPartRaw_le_norm φ (x := (0 : LpInf μ)) lpNonneg_zero
    · exact posPartRaw_nonneg φ lpNonneg_zero
  linarith

/-- Total variation functional `|φ| = 2 φ⁺ - φ ∈ (L^∞(μ))*`. -/
def absFunc (φ : LpInf μ →L[ℝ] ℝ) : LpInf μ →L[ℝ] ℝ :=
  (2 : ℝ) • posPart φ - φ

lemma absFunc_apply_of_nonneg (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    absFunc φ x = 2 * posPartRaw φ x - φ x := by
  simp [absFunc, posPart_apply_of_nonneg φ hx]

lemma absFunc_nonneg (φ : LpInf μ →L[ℝ] ℝ) {x : LpInf μ} (hx : lpNonneg x) :
    0 ≤ absFunc φ x := by
  rw [absFunc_apply_of_nonneg φ hx]
  linarith [posPartRaw_nonneg φ hx, apply_le_posPartRaw φ hx]

lemma absFunc_mono (φ : LpInf μ →L[ℝ] ℝ) {x y : LpInf μ} (hxy : lpLe x y) :
    absFunc φ x ≤ absFunc φ y := by
  have h := absFunc_nonneg φ (lpLe_iff_lpNonneg_sub.mp hxy)
  rw [map_sub] at h
  linarith

lemma abs_apply_le_absFunc (φ : LpInf μ →L[ℝ] ℝ) (x : LpInf μ) :
    |φ x| ≤ absFunc φ (lpAbs x) := by
  have h1 : ∀ y : LpInf μ, lpNonneg y → φ y ≤ absFunc φ y := fun y hy => by
    rw [absFunc_apply_of_nonneg φ hy]
    linarith [apply_le_posPartRaw φ hy]
  have h2 : ∀ y : LpInf μ, lpNonneg y → -φ y ≤ absFunc φ y := fun y hy => by
    rw [absFunc_apply_of_nonneg φ hy]
    linarith [posPartRaw_nonneg φ hy]
  have hp := lpNonneg_lpPos x
  have hn := lpNonneg_lpNeg x
  have hsub : φ x = φ (lpPos x) - φ (lpNeg x) := by
    rw [← map_sub, lpPos_sub_lpNeg]
  have hadd : absFunc φ (lpAbs x) = absFunc φ (lpPos x) + absFunc φ (lpNeg x) := by
    rw [← map_add, lpPos_add_lpNeg]
  rw [hsub, hadd, abs_le]
  exact ⟨by linarith [h2 (lpPos x) hp, h1 (lpNeg x) hn],
         by linarith [h1 (lpPos x) hp, h2 (lpNeg x) hn]⟩

lemma absFunc_lpInd_eq_var (φ : LpInf μ →L[ℝ] ℝ) (E : Set Ω) (hE : MeasurableSet E) :
    absFunc φ (lpInd μ E hE) = var φ E hE := by
  rw [absFunc_apply_of_nonneg φ (lpNonneg_lpInd E hE)]
  apply le_antisymm
  · have hle : posPartRaw φ (lpInd μ E hE) ≤ (var φ E hE + φ (lpInd μ E hE)) / 2 := by
      apply csSup_le (posPartRaw_nonempty φ (lpNonneg_lpInd E hE))
      rintro r ⟨y, hy0, hyE, rfl⟩
      let z := (2 : ℝ) • y - lpInd μ E hE
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [lp_norm_le_iff zero_le_one]
        filter_upwards [Lp.coeFn_sub ((2 : ℝ) • y) (lpInd μ E hE), Lp.coeFn_smul (2 : ℝ) y,
          hy0, hyE, lpInd_coeFn (μ := μ) E hE] with ω hsub hsm hy0ω hyEω hEω
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
        rw [hsub, hsm, hEω]
        rw [hEω] at hyEω
        by_cases hmem : ω ∈ E
        · simp only [Set.indicator_of_mem hmem] at hyEω ⊢
          rw [abs_le]; constructor <;> linarith
        · simp only [Set.indicator_of_notMem hmem] at hyEω ⊢
          have hyz : y ω = 0 := le_antisymm hyEω hy0ω
          simp [hyz]
      have hz_supp : lpRestr μ E hE z = z := by
        apply lp_ext_ae
        filter_upwards [lpRestr_coeFn E hE z, Lp.coeFn_sub ((2 : ℝ) • y) (lpInd μ E hE),
          Lp.coeFn_smul (2 : ℝ) y, hy0, hyE, lpInd_coeFn (μ := μ) E hE]
          with ω hr hsub hsm hy0ω hyEω hEω
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
        rw [hr, hsub, hsm, hEω]
        rw [hEω] at hyEω
        by_cases hmem : ω ∈ E
        · simp [Set.indicator_of_mem hmem]
        · simp only [Set.indicator_of_notMem hmem] at hyEω ⊢
          have hyz : y ω = 0 := le_antisymm hyEω hy0ω
          simp [hyz]
      have hφz : φ z ≤ var φ E hE := by
        have h := ContinuousLinearMap.le_opNorm (dualRestr E hE φ) z
        rw [dualRestr_apply, hz_supp, Real.norm_eq_abs] at h
        calc φ z ≤ |φ z| := le_abs_self _
          _ ≤ var φ E hE * ‖z‖ := h
          _ ≤ var φ E hE * 1 := mul_le_mul_of_nonneg_left hz_norm (var_nonneg _ _ _)
          _ = var φ E hE := mul_one _
      have hzval : φ z = 2 * φ y - φ (lpInd μ E hE) := by
        simp [z, map_sub, map_smul, smul_eq_mul]
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨z, hz_norm, hz_supp, hz_val⟩ :=
      exists_unit_witness_of_lt_var φ E hE (t := 2 * posPartRaw φ (lpInd μ E hE) - φ (lpInd μ E hE)) hlt
    let y := ((2 : ℝ)⁻¹) • (z + lpInd μ E hE)
    have hy0 : lpNonneg y := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (z + lpInd μ E hE), Lp.coeFn_add z (lpInd μ E hE),
        lp_ae_abs_le_norm z, lpRestr_coeFn E hE z,
        lpInd_coeFn (μ := μ) E hE] with ω hsm hadd hza hzr hEω
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsm hadd
      have hzeq : (lpRestr μ E hE z : Ω → ℝ) ω = z ω := by rw [hz_supp]
      rw [hzeq] at hzr
      rw [hsm, hadd, hEω]
      by_cases hmem : ω ∈ E
      · simp only [Set.indicator_of_mem hmem]
        have : -1 ≤ z ω := by linarith [(abs_le.mp (le_trans hza hz_norm)).1]
        linarith
      · simp only [Set.indicator_of_notMem hmem, zero_mul] at hzr ⊢
        rw [hzr]; norm_num
    have hyE : lpLe y (lpInd μ E hE) := by
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (z + lpInd μ E hE), Lp.coeFn_add z (lpInd μ E hE),
        lp_ae_abs_le_norm z, lpRestr_coeFn E hE z,
        lpInd_coeFn (μ := μ) E hE] with ω hsm hadd hza hzr hEω
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsm hadd
      have hzeq : (lpRestr μ E hE z : Ω → ℝ) ω = z ω := by rw [hz_supp]
      rw [hzeq] at hzr
      rw [hsm, hadd, hEω]
      by_cases hmem : ω ∈ E
      · simp only [Set.indicator_of_mem hmem]
        have : z ω ≤ 1 := le_trans (le_abs_self _) (le_trans hza hz_norm)
        linarith
      · simp only [Set.indicator_of_notMem hmem, zero_mul] at hzr ⊢
        rw [hzr]; norm_num
    have hyle : φ y ≤ posPartRaw φ (lpInd μ E hE) :=
      le_csSup (posPartRaw_bddAbove φ (lpInd μ E hE)) ⟨y, hy0, hyE, rfl⟩
    have hyval : φ y = (φ z + φ (lpInd μ E hE)) / 2 := by
      simp [y, map_smul, map_add, smul_eq_mul]; ring
    linarith

lemma norm_absFunc_le (φ : LpInf μ →L[ℝ] ℝ) : ‖absFunc φ‖ ≤ ‖φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ)
  intro x
  rw [Real.norm_eq_abs]
  have hle1 : lpLe x (‖x‖ • lpOne μ) := by
    filter_upwards [lp_ae_abs_le_norm x, Lp.coeFn_smul ‖x‖ (lpOne μ), lpOne_coeFn (μ := μ)]
      with ω hxa hsm h1
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, h1, mul_one]
    exact le_trans (le_abs_self _) hxa
  have hle2 : lpLe (-(‖x‖ • lpOne μ)) x := by
    filter_upwards [lp_ae_abs_le_norm x, Lp.coeFn_neg (‖x‖ • lpOne μ),
      Lp.coeFn_smul ‖x‖ (lpOne μ), lpOne_coeFn (μ := μ)] with ω hxa hneg hsm h1
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hneg hsm
    rw [hneg, hsm, h1, mul_one]
    linarith [(abs_le.mp hxa).1]
  have hone : absFunc φ (lpOne μ) = ‖φ‖ := by
    rw [← lpInd_univ, absFunc_lpInd_eq_var, var_univ]
  have hu : absFunc φ x ≤ ‖φ‖ * ‖x‖ := by
    calc absFunc φ x ≤ absFunc φ (‖x‖ • lpOne μ) := absFunc_mono φ hle1
      _ = ‖x‖ * absFunc φ (lpOne μ) := by simp [map_smul, smul_eq_mul]
      _ = ‖φ‖ * ‖x‖ := by rw [hone, mul_comm]
  have hl : -(‖φ‖ * ‖x‖) ≤ absFunc φ x := by
    have h := absFunc_mono φ hle2
    rw [map_neg, map_smul, smul_eq_mul, hone, mul_comm] at h
    exact h
  exact abs_le.mpr ⟨hl, hu⟩

end DualAndVariation

end MO161475

-- ===== MO161475/Rosenthal.lean =====
namespace MO161475

section RosenthalLemma

private def eUnion {Ω : Type} (E : ℕ → Set Ω) (S : Set ℕ) : Set Ω := ⋃ j ∈ S, E j

private lemma eUnion_subset_of_subset {Ω : Type} {E : ℕ → Set Ω} {S T : Set ℕ} (hST : S ⊆ T) :
    eUnion E S ⊆ eUnion E T :=
  Set.biUnion_subset_biUnion_left hST

private lemma disjoint_eUnion_of_disjoint {Ω : Type} {E : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on E)) {S T : Set ℕ} (hST : Disjoint S T) :
    Disjoint (eUnion E S) (eUnion E T) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases Set.mem_iUnion₂.mp h1 with ⟨i, hi, hωi⟩
  rcases Set.mem_iUnion₂.mp h2 with ⟨j, hj, hωj⟩
  have hij : i ≠ j := fun h => Set.disjoint_left.mp hST hi (h ▸ hj)
  exact Set.disjoint_left.mp (hdisj hij) hωi hωj

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measurableSet_eUnion {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (S : Set ℕ) :
    MeasurableSet (eUnion E S) :=
  MeasurableSet.biUnion (Set.to_countable S) (fun j _ => hE j)

/-- One induction step of Rosenthal's Lemma (1970) for finitely additive total variations. -/
private lemma rosenthal_step {M : ℝ} (_hM : 0 < M)
    (f : ℕ → (LpInf μ →L[ℝ] ℝ)) (hf : ∀ n, ‖f n‖ ≤ M)
    (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (hdisj : Pairwise (Disjoint on E))
    {A : Set ℕ} (hA : A.Infinite) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (B : Set ℕ), n ∈ A ∧ B ⊆ A ∧ B.Infinite ∧ (∀ m ∈ B, n < m) ∧
      var (f n) (eUnion E B) (measurableSet_eUnion hE B) < η ∧
      ∀ m ∈ B, var (f m) (E n) (hE n) < η := by
  classical
  let K : ℕ := Nat.ceil (M / η) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hMK : M < (K : ℝ) * η := by
    have h1 : M / η ≤ (Nat.ceil (M / η) : ℝ) := Nat.le_ceil _
    have h2 : M / η < (K : ℝ) := by
      have : (K : ℝ) = (Nat.ceil (M / η) : ℝ) + 1 := by simp [K]
      linarith
    exact (div_lt_iff₀ hη).mp h2
  obtain ⟨s, hsA, hscard⟩ := hA.exists_subset_card_eq K
  let e : Fin K ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
  let p : Fin K → ℕ := fun r => (e r).1
  have hp_inj : Function.Injective p := fun r₁ r₂ h => e.injective (Subtype.ext h)
  have hp_mem : ∀ r, p r ∈ A := fun r => hsA (e r).2
  let A' : Set ℕ := A \ (s : Set ℕ)
  have hA' : A'.Infinite := hA.sdiff s.finite_toSet
  have hcover : A' ⊆ ⋃ r : Fin K, { m ∈ A' | var (f m) (E (p r)) (hE (p r)) < η } := by
    intro m hm
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hno
    have hsum_ge : (K : ℝ) * η ≤ ∑ r : Fin K, var (f m) (E (p r)) (hE (p r)) := by
      calc (K : ℝ) * η = ∑ _r : Fin K, η := by simp
        _ ≤ ∑ r : Fin K, var (f m) (E (p r)) (hE (p r)) :=
            Finset.sum_le_sum fun r _ => hno r hm
    have hpd : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint (fun r => E (p r)) := by
      intro r₁ _ r₂ _ hne
      exact hdisj (fun h => hne (hp_inj h))
    have hsum_le : ∑ r : Fin K, var (f m) (E (p r)) (hE (p r)) ≤ M := by
      rw [← var_biUnion_finset (f m) Finset.univ (fun r => E (p r)) (fun r => hE (p r)) hpd]
      exact le_trans (var_le_norm (f m) _ _) (hf m)
    linarith
  have hfin_union : (⋃ r : Fin K, { m ∈ A' | var (f m) (E (p r)) (hE (p r)) < η }).Infinite :=
    hA'.mono hcover
  have hex_r : ∃ r : Fin K, ({ m ∈ A' | var (f m) (E (p r)) (hE (p r)) < η }).Infinite := by
    by_contra hno
    push Not at hno
    exact hfin_union (Set.finite_iUnion hno)
  obtain ⟨r, hr_inf⟩ := hex_r
  let B₀ : Set ℕ := { m ∈ A' | var (f m) (E (p r)) (hE (p r)) < η }
  let B₁ : Set ℕ := B₀ \ Set.Iic (p r)
  have hB₁_inf : B₁.Infinite := hr_inf.sdiff (Set.finite_Iic (p r))
  have hB₁_gt : ∀ m ∈ B₁, p r < m := fun m hm => by
    have hnot : ¬ m ≤ p r := hm.2
    omega
  have hB₁_sub : B₁ ⊆ A := fun m hm => hm.1.1.1
  have hB₁_var : ∀ m ∈ B₁, var (f m) (E (p r)) (hE (p r)) < η := fun m hm => hm.1.2
  let enum : ℕ → ℕ := Nat.nth (· ∈ B₁)
  have henum_mem : ∀ t, enum t ∈ B₁ := fun t => Nat.nth_mem_of_infinite hB₁_inf t
  have henum_inj : Function.Injective enum := (Nat.nth_strictMono hB₁_inf).injective
  let C : Fin K → Set ℕ := fun q => Set.range (fun t : ℕ => enum (K * t + q.1))
  have hC_sub : ∀ q, C q ⊆ B₁ := by
    rintro q _ ⟨t, rfl⟩
    exact henum_mem _
  have hC_inf : ∀ q, (C q).Infinite := by
    intro q
    apply Set.infinite_range_of_injective
    intro t₁ t₂ ht
    have h1 := henum_inj ht
    have h2 : K * t₁ = K * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hK_pos h2
  have hC_disj : Pairwise (Disjoint on C) := by
    intro q₁ q₂ hq
    change Disjoint (C q₁) (C q₂)
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, hEq⟩
    have h1 := henum_inj hEq
    have hmod : (K * t₂ + q₂.1) % K = (K * t₁ + q₁.1) % K := congrArg (· % K) h1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.2, Nat.mod_eq_of_lt q₁.2] at hmod
    exact hq (Fin.ext hmod.symm)
  have hCE_disj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun q => eUnion E (C q)) := by
    intro q₁ _ q₂ _ hq
    exact disjoint_eUnion_of_disjoint hdisj (hC_disj hq)
  have hex_q : ∃ q : Fin K, var (f (p r)) (eUnion E (C q)) (measurableSet_eUnion hE (C q)) < η := by
    by_contra hno
    push Not at hno
    have hsum_ge : (K : ℝ) * η ≤
        ∑ q : Fin K, var (f (p r)) (eUnion E (C q)) (measurableSet_eUnion hE (C q)) := by
      calc (K : ℝ) * η = ∑ _q : Fin K, η := by simp
        _ ≤ ∑ q : Fin K, var (f (p r)) (eUnion E (C q)) (measurableSet_eUnion hE (C q)) :=
            Finset.sum_le_sum fun q _ => hno q
    have hsum_le :
        ∑ q : Fin K, var (f (p r)) (eUnion E (C q)) (measurableSet_eUnion hE (C q)) ≤ M := by
      rw [← var_biUnion_finset (f (p r)) Finset.univ (fun q => eUnion E (C q))
        (fun q => measurableSet_eUnion hE (C q)) hCE_disj]
      exact le_trans (var_le_norm (f (p r)) _ _) (hf (p r))
    linarith
  obtain ⟨q, hq_lt⟩ := hex_q
  exact ⟨p r, C q, hp_mem r, (hC_sub q).trans hB₁_sub, hC_inf q,
    fun m hm => hB₁_gt m (hC_sub q hm), hq_lt, fun m hm => hB₁_var m (hC_sub q hm)⟩

/-- Rosenthal's Lemma (1970) for finitely additive total variations on disjoint measurable sets. -/
theorem rosenthal_lemma {M : ℝ} (hM : 0 < M)
    (f : ℕ → (LpInf μ →L[ℝ] ℝ)) (hf : ∀ n, ‖f n‖ ≤ M)
    (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (hdisj : Pairwise (Disjoint on E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k : ℕ, var (f (σ k)) (eUnion E { m | ∃ j, j ≠ k ∧ m = σ j })
        (measurableSet_eUnion hE _) < ε := by
  let StepData (k : ℕ) :=
    { p : ℕ × Set ℕ //
      p.2.Infinite ∧ (∀ m ∈ p.2, p.1 < m) ∧
      var (f p.1) (eUnion E p.2) (measurableSet_eUnion hE p.2) < ε / (2 : ℝ) ^ (k + 2) ∧
      ∀ m ∈ p.2, var (f m) (E p.1) (hE p.1) < ε / (2 : ℝ) ^ (k + 2) }
  let stepFn : ∀ k, { A : Set ℕ // A.Infinite } →
      { d : StepData k // d.1.1 ∈ (Set.univ : Set ℕ) } := fun k A =>
    let hex := rosenthal_step hM f hf E hE hdisj A.2 (η := ε / (2 : ℝ) ^ (k + 2)) (by positivity)
    let n := Classical.choose hex
    let hex1 := Classical.choose_spec hex
    let B := Classical.choose hex1
    let hB := Classical.choose_spec hex1
    ⟨⟨(n, B), hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩, trivial⟩
  let nextStep : ∀ (k : ℕ) (prev : StepData k),
      { cur : StepData (k + 1) // cur.1.1 ∈ prev.1.2 ∧ cur.1.2 ⊆ prev.1.2 } := fun k prev =>
    let hex := rosenthal_step hM f hf E hE hdisj prev.2.1
      (η := ε / (2 : ℝ) ^ (k + 1 + 2)) (by positivity)
    let n := Classical.choose hex
    let hex1 := Classical.choose_spec hex
    let B := Classical.choose hex1
    let hB := Classical.choose_spec hex1
    ⟨⟨(n, B), hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩, hB.1, hB.2.1⟩
  let build0 : StepData 0 := (stepFn 0 ⟨Set.univ, Set.infinite_univ⟩).1
  let build : (k : ℕ) → StepData k :=
    Nat.rec build0 (fun k prev => (nextStep k prev).1)
  have hstep_mem : ∀ k, (build (k + 1)).1.1 ∈ (build k).1.2 :=
    fun k => (nextStep k (build k)).2.1
  have hstep_sub : ∀ k, (build (k + 1)).1.2 ⊆ (build k).1.2 :=
    fun k => (nextStep k (build k)).2.2
  let σ : ℕ → ℕ := fun k => (build k).1.1
  have hsub_le : ∀ {j k}, j ≤ k → (build k).1.2 ⊆ (build j).1.2 := by
    intro j k hjk
    induction hjk with
    | refl => exact Subset.rfl
    | step _ ih => exact (hstep_sub _).trans ih
  have hmem_gt : ∀ {j k}, j < k → σ k ∈ (build j).1.2 := by
    intro j k hjk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hsub_le (Nat.lt_succ_iff.mp hjk) (hstep_mem m)
  have hσ_mono : StrictMono σ := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (build k).2.2.1 (σ (k + 1)) (hstep_mem k)
  refine ⟨σ, hσ_mono, fun k => ?_⟩
  let S_gt : Set ℕ := { m | ∃ j, k < j ∧ m = σ j }
  let S_ne : Set ℕ := { m | ∃ j, j ≠ k ∧ m = σ j }
  have hSne_eq : eUnion E S_ne =
      (⋃ j ∈ Finset.range k, E (σ j)) ∪ eUnion E S_gt := by
    ext ω
    simp only [eUnion, S_ne, S_gt, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, ⟨j, hjk, rfl⟩, hω⟩
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · left; exact ⟨j, hlt, hω⟩
      · right; exact ⟨σ j, ⟨j, hgt, rfl⟩, hω⟩
    · rintro (⟨j, hlt, hω⟩ | ⟨m, ⟨j, hgt, rfl⟩, hω⟩)
      · exact ⟨σ j, ⟨j, ne_of_lt hlt, rfl⟩, hω⟩
      · exact ⟨σ j, ⟨j, ne_of_gt hgt, rfl⟩, hω⟩
  have hdisj_split : Disjoint (⋃ j ∈ Finset.range k, E (σ j)) (eUnion E S_gt) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases Set.mem_iUnion₂.mp h1 with ⟨j₁, hj₁, hω₁⟩
    rcases Set.mem_iUnion₂.mp h2 with ⟨m, ⟨j₂, hj₂, rfl⟩, hω₂⟩
    have hlt : j₁ < j₂ := lt_trans (Finset.mem_range.mp hj₁) hj₂
    exact Set.disjoint_left.mp (hdisj (ne_of_lt (hσ_mono hlt))) hω₁ hω₂
  have hms_lt : MeasurableSet (⋃ j ∈ Finset.range k, E (σ j)) :=
    Finset.measurableSet_biUnion (Finset.range k) fun j _ => hE (σ j)
  have hms_gt : MeasurableSet (eUnion E S_gt) := measurableSet_eUnion hE S_gt
  have hvar_split : var (f (σ k)) (eUnion E S_ne) (measurableSet_eUnion hE S_ne) =
      var (f (σ k)) (⋃ j ∈ Finset.range k, E (σ j)) hms_lt +
      var (f (σ k)) (eUnion E S_gt) hms_gt := by
    have h1 : var (f (σ k)) (eUnion E S_ne) (measurableSet_eUnion hE S_ne) =
        var (f (σ k)) ((⋃ j ∈ Finset.range k, E (σ j)) ∪ eUnion E S_gt) (hms_lt.union hms_gt) := by
      congr 1
    rw [h1, var_union_disjoint (f (σ k)) hms_lt hms_gt hdisj_split]
  have hpd_lt : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => E (σ j)) := by
    intro j₁ _ j₂ _ hne
    exact hdisj (fun h => hne (hσ_mono.injective h))
  have hsum_lt : var (f (σ k)) (⋃ j ∈ Finset.range k, E (σ j)) hms_lt ≤ ε / 2 := by
    rw [var_biUnion_finset (f (σ k)) (Finset.range k) (fun j => E (σ j)) (fun j => hE (σ j)) hpd_lt]
    have hterm : ∀ j ∈ Finset.range k,
        var (f (σ k)) (E (σ j)) (hE (σ j)) ≤ ε / (2 : ℝ) ^ (j + 2) := fun j hj =>
      le_of_lt ((build j).2.2.2.2 (σ k) (hmem_gt (Finset.mem_range.mp hj)))
    calc ∑ j ∈ Finset.range k, var (f (σ k)) (E (σ j)) (hE (σ j))
        ≤ ∑ j ∈ Finset.range k, ε / (2 : ℝ) ^ (j + 2) := Finset.sum_le_sum hterm
      _ = (ε / 4) * ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add, one_div, inv_pow]
          ring
      _ ≤ (ε / 4) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hg := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) k
          rw [hg]
          have hdiv : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
          rw [hdiv]
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
      _ = ε / 2 := by ring
  have hgt_sub : S_gt ⊆ (build k).1.2 := by
    rintro m ⟨j, hkj, rfl⟩
    exact hmem_gt hkj
  have hvar_gt : var (f (σ k)) (eUnion E S_gt) hms_gt < ε / 4 := by
    calc var (f (σ k)) (eUnion E S_gt) hms_gt
        ≤ var (f (σ k)) (eUnion E (build k).1.2) (measurableSet_eUnion hE _) :=
          var_mono (f (σ k)) hms_gt (measurableSet_eUnion hE _) (eUnion_subset_of_subset hgt_sub)
      _ < ε / (2 : ℝ) ^ (k + 2) := (build k).2.2.2.1
      _ ≤ ε / 4 := by
          apply div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num)
          have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          rw [h4]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- For a single functional `φ`, `var φ (E k) → 0` on pairwise disjoint measurable sets `E k`. -/
lemma var_tendsto_zero_of_disjoint (φ : LpInf μ →L[ℝ] ℝ)
    (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (hdisj : Pairwise (Disjoint on E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, var φ (E k) (hE k) < ε := by
  by_contra hno
  push Not at hno
  let N : ℕ := Nat.ceil (‖φ‖ / ε) + 1
  have hN : ‖φ‖ < (N : ℝ) * ε := by
    have h1 : ‖φ‖ / ε ≤ (Nat.ceil (‖φ‖ / ε) : ℝ) := Nat.le_ceil _
    have h2 : ‖φ‖ / ε < (N : ℝ) := by
      have : (N : ℝ) = (Nat.ceil (‖φ‖ / ε) : ℝ) + 1 := by simp [N]
      linarith
    exact (div_lt_iff₀ hε).mp h2
  let IdxData := { k : ℕ // ε ≤ var φ (E k) (hE k) }
  let idxSeq : ℕ → IdxData :=
    Nat.rec ⟨Classical.choose (hno 0), (Classical.choose_spec (hno 0)).2⟩
      (fun _ prev => ⟨Classical.choose (hno (prev.1 + 1)),
        (Classical.choose_spec (hno (prev.1 + 1))).2⟩)
  let idx : ℕ → ℕ := fun j => (idxSeq j).1
  have hidx_mono : StrictMono idx := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hge : (idxSeq j).1 + 1 ≤ Classical.choose (hno ((idxSeq j).1 + 1)) :=
      (Classical.choose_spec (hno ((idxSeq j).1 + 1))).1
    exact Nat.lt_of_succ_le hge
  have hidx_ge : ∀ j, ε ≤ var φ (E (idx j)) (hE (idx j)) := fun j => (idxSeq j).2
  have hpd : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => E (idx j)) := by
    intro i _ j _ hij
    exact hdisj (fun h => hij (hidx_mono.injective h))
  have hsum_ge : (N : ℝ) * ε ≤ ∑ j ∈ Finset.range N, var φ (E (idx j)) (hE (idx j)) := by
    calc (N : ℝ) * ε = ∑ _j ∈ Finset.range N, ε := by simp
      _ ≤ ∑ j ∈ Finset.range N, var φ (E (idx j)) (hE (idx j)) :=
          Finset.sum_le_sum fun j _ => hidx_ge j
  have hsum_le : ∑ j ∈ Finset.range N, var φ (E (idx j)) (hE (idx j)) ≤ ‖φ‖ := by
    rw [← var_biUnion_finset φ (Finset.range N) (fun j => E (idx j)) (fun j => hE (idx j)) hpd]
    exact var_le_norm φ _ _
  linarith

/-- Uniform boundedness for a weak*-null sequence in `(L^∞(μ))*`. -/
theorem uniform_norm_bound_of_weakStar_tendsto_zero
    (f : ℕ → (LpInf μ →L[ℝ] ℝ))
    (hf_ws : ∀ x : LpInf μ, Tendsto (fun n => f n x) atTop (nhds 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖f n‖ ≤ M := by
  have hpt : ∀ x : LpInf μ, ∃ C, ∀ n, ‖f n x‖ ≤ C := by
    intro x
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hf_ws x)) 1 zero_lt_one
    have hne : (Finset.range (N + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    refine ⟨max ((Finset.range (N + 1)).sup' hne (fun n => ‖f n x‖)) 1, fun n => ?_⟩
    by_cases hlt : n < N + 1
    · exact le_trans (Finset.le_sup' (f := fun n => ‖f n x‖) (Finset.mem_range.mpr hlt))
        (le_max_left _ _)
    · push Not at hlt
      have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans (le_of_lt h1) (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun n => le_trans (hC n) (le_max_left C 1)⟩

/-- Uniform exhaustivity (Claim A): any weak*-null sequence in `(L^∞(μ))*` vanishes uniformly
on any sequence of pairwise disjoint measurable sets. -/
theorem uniform_exhaustive_of_weakStar_tendsto_zero
    (f : ℕ → (LpInf μ →L[ℝ] ℝ))
    (hf_ws : ∀ x : LpInf μ, Tendsto (fun n => f n x) atTop (nhds 0))
    (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (hdisj : Pairwise (Disjoint on E)) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, var (f n) (E k) (hE k) < ε := by
  obtain ⟨M, hM, hfM⟩ := uniform_norm_bound_of_weakStar_tendsto_zero f hf_ws
  intro ε hε
  by_contra hno
  push Not at hno
  have hstep : ∀ K0 N0 : ℕ, ∃ k n : ℕ, K0 < k ∧ N0 < n ∧ ε ≤ var (f n) (E k) (hE k) := by
    intro K0 N0
    choose Km hKm using fun n : Fin (N0 + 1) =>
      var_tendsto_zero_of_disjoint (f n.1) E hE hdisj hε
    let Kbig : ℕ := max (K0 + 1) (Finset.univ.sup Km)
    obtain ⟨k, hk_ge, n, hn_ge⟩ := hno Kbig
    have hk_gt : K0 < k := by
      have : K0 + 1 ≤ Kbig := le_max_left _ _
      omega
    have hn_gt : N0 < n := by
      by_contra hle
      push Not at hle
      have hk_m : Km ⟨n, Nat.lt_succ_of_le hle⟩ ≤ k :=
        le_trans (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _)) hk_ge
      have hlt := hKm ⟨n, Nat.lt_succ_of_le hle⟩ k hk_m
      linarith
    exact ⟨k, n, hk_gt, hn_gt, hn_ge⟩
  let PairData := { p : ℕ × ℕ // ε ≤ var (f p.2) (E p.1) (hE p.1) }
  let pairStep : PairData → PairData := fun prev =>
    let h := hstep prev.1.1 prev.1.2
    let k := Classical.choose h
    let h1 := Classical.choose_spec h
    let n := Classical.choose h1
    let h2 := Classical.choose_spec h1
    ⟨(k, n), h2.2.2⟩
  let pair0 : PairData :=
    let h := hstep 0 0
    let k := Classical.choose h
    let h1 := Classical.choose_spec h
    let n := Classical.choose h1
    let h2 := Classical.choose_spec h1
    ⟨(k, n), h2.2.2⟩
  let pair : ℕ → PairData := Nat.rec pair0 (fun _ prev => pairStep prev)
  let kk : ℕ → ℕ := fun j => (pair j).1.1
  let nn : ℕ → ℕ := fun j => (pair j).1.2
  have hkk_mono : StrictMono kk := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact (Classical.choose_spec (Classical.choose_spec (hstep (pair j).1.1 (pair j).1.2))).1
  have hnn_mono : StrictMono nn := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact (Classical.choose_spec (Classical.choose_spec (hstep (pair j).1.1 (pair j).1.2))).2.1
  have hpair_ge : ∀ j, ε ≤ var (f (nn j)) (E (kk j)) (hE (kk j)) := fun j => (pair j).2
  have hEk_disj : Pairwise (Disjoint on fun j => E (kk j)) := fun i j hij =>
    hdisj (fun h => hij (hkk_mono.injective h))
  obtain ⟨σ, hσ_mono, hσ_ros⟩ :=
    rosenthal_lemma hM (fun j => f (nn j)) (fun j => hfM (nn j))
      (fun j => E (kk j)) (fun j => hE (kk j)) hEk_disj (ε := ε / 3) (by linarith)
  choose x hx_norm hx_supp hx_val using fun j =>
    exists_unit_witness_of_lt_var (f (nn (σ j))) (E (kk (σ j))) (hE (kk (σ j)))
      (t := 2 * ε / 3) (by linarith [hpair_ge (σ j)])
  have hEσ_disj : Pairwise (Disjoint on fun j => E (kk (σ j))) := fun i j hij =>
    hEk_disj (fun h => hij (hσ_mono.injective h))
  obtain ⟨z, hz_norm, hz_supp, hz_restr⟩ :=
    lpDisjointGlue (fun j => E (kk (σ j))) (fun j => hE (kk (σ j))) hEσ_disj x hx_norm hx_supp
  have hge_all : ∀ j : ℕ, ε / 3 ≤ f (nn (σ j)) z := by
    intro j
    let T_ne : Set ℕ := { m | ∃ i, i ≠ j ∧ m = σ i }
    have hdisj_j : Disjoint (E (kk (σ j))) (eUnion (fun m => E (kk m)) T_ne) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      rcases Set.mem_iUnion₂.mp h2 with ⟨m, ⟨i, hij, rfl⟩, hω2⟩
      exact Set.disjoint_left.mp (hEσ_disj hij.symm) h1 hω2
    have hunion_eq : (⋃ i, E (kk (σ i))) = E (kk (σ j)) ∪ eUnion (fun m => E (kk m)) T_ne := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_union, eUnion, T_ne, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hij : i = j
        · left; exact hij ▸ hi
        · right; exact ⟨σ i, ⟨i, hij, rfl⟩, hi⟩
      · rintro (hj | ⟨m, ⟨i, _, rfl⟩, hi⟩)
        · exact ⟨j, hj⟩
        · exact ⟨i, hi⟩
    have hms_ne : MeasurableSet (eUnion (fun m => E (kk m)) T_ne) :=
      measurableSet_eUnion (fun m => hE (kk m)) T_ne
    have hz_split : z = x j + lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z := by
      have h1 : lpRestr μ (⋃ i, E (kk (σ i))) (MeasurableSet.iUnion fun i => hE (kk (σ i))) z =
          lpRestr μ (E (kk (σ j)) ∪ eUnion (fun m => E (kk m)) T_ne)
            ((hE (kk (σ j))).union hms_ne) z :=
        lpRestr_eq_of_ae_eq _ _ (by rw [hunion_eq, symmDiff_self]; simp) z
      calc z = lpRestr μ (⋃ i, E (kk (σ i))) (MeasurableSet.iUnion fun i => hE (kk (σ i))) z :=
            hz_supp.symm
        _ = lpRestr μ (E (kk (σ j)) ∪ eUnion (fun m => E (kk m)) T_ne)
            ((hE (kk (σ j))).union hms_ne) z := h1
        _ = lpRestr μ (E (kk (σ j))) (hE (kk (σ j))) z +
            lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z :=
            lpRestr_union_disjoint _ _ (hE (kk (σ j))) hms_ne hdisj_j z
        _ = x j + lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z := by rw [hz_restr j]
    have htail : |f (nn (σ j)) (lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z)| < ε / 3 := by
      have h1 : |dualRestr (eUnion (fun m => E (kk m)) T_ne) hms_ne (f (nn (σ j))) z| ≤
          var (f (nn (σ j))) (eUnion (fun m => E (kk m)) T_ne) hms_ne * ‖z‖ := by
        simpa [var, Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (dualRestr (eUnion (fun m => E (kk m)) T_ne) hms_ne (f (nn (σ j)))) z
      rw [dualRestr_apply] at h1
      calc |f (nn (σ j)) (lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z)|
          ≤ var (f (nn (σ j))) (eUnion (fun m => E (kk m)) T_ne) hms_ne * ‖z‖ := h1
        _ ≤ var (f (nn (σ j))) (eUnion (fun m => E (kk m)) T_ne) hms_ne * 1 :=
            mul_le_mul_of_nonneg_left hz_norm (var_nonneg _ _ _)
        _ = var (f (nn (σ j))) (eUnion (fun m => E (kk m)) T_ne) hms_ne := mul_one _
        _ < ε / 3 := hσ_ros j
    have hval : f (nn (σ j)) z =
        f (nn (σ j)) (x j) + f (nn (σ j)) (lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z) := by
      conv_lhs => rw [hz_split]
      exact map_add _ _ _
    have hneg_tail : -(ε / 3) < f (nn (σ j)) (lpRestr μ (eUnion (fun m => E (kk m)) T_ne) hms_ne z) :=
      (abs_lt.mp htail).1
    linarith [hx_val j]
  have htend : Tendsto (fun j => f (nn (σ j)) z) atTop (nhds 0) :=
    (hf_ws z).comp (hnn_mono.comp hσ_mono).tendsto_atTop
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) (ε / 3) (by linarith)
  have hlt := hJ J le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  have h1 := (abs_lt.mp hlt).2
  linarith [hge_all J]

end RosenthalLemma

end MO161475

-- ===== MO161475/StoneRegularity.lean =====
namespace MO161475

section ControlFunctional

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma summable_control_term (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (hfM : ∀ n, ‖f n‖ ≤ M)
    (x : LpInf μ) :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x) := by
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹ ^ (n + 1)) * (M * ‖x‖)) := by
    have hg : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      (hg.mul_right ((2 : ℝ)⁻¹ * (M * ‖x‖)))
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 : ℝ)⁻¹ ^ (n + 1)) * (M * ‖x‖)) hgeom ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc |absFunc (f n) x|
      ≤ ‖absFunc (f n)‖ * ‖x‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (absFunc (f n)) x
    _ ≤ ‖f n‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_absFunc_le (f n)) (norm_nonneg x)
    _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hfM n) (norm_nonneg x)

/-- Control positive functional `λ = ∑_{n=0}^∞ 2^{-(n+1)} |f n|` in `(L^∞(μ))*`. -/
def controlFunc (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (_hM : 0 ≤ M) (hfM : ∀ n, ‖f n‖ ≤ M) :
    LpInf μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x
      map_add' := fun x y => by
        simp_rw [map_add, mul_add]
        exact (summable_control_term f hfM x).tsum_add (summable_control_term f hfM y)
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul, map_smul]
        simp_rw [show ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (c * absFunc (f n) x) =
            c * ((2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x) from fun _ => by ring]
        exact tsum_mul_left }
    M (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹ ^ (n + 1)) * (M * ‖x‖)) := by
        have hg : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
          (hg.mul_right ((2 : ℝ)⁻¹ * (M * ‖x‖)))
      have htsum_geom : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
        have hg := tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        calc (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1))
            = (∑' n : ℕ, (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) := by
                congr 1; ext n; rw [pow_succ']
          _ = (2 : ℝ)⁻¹ * (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) := tsum_mul_left
          _ = (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ := by rw [hg]
          _ = 1 := by norm_num
      have habs : |∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x| ≤
          ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1)) * (M * ‖x‖) := by
        calc |∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x|
            ≤ ∑' n : ℕ, |(2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x| := by
              simpa [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm (summable_control_term f hfM x).norm
          _ ≤ ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1)) * (M * ‖x‖) := by
              apply Summable.tsum_le_tsum _ (summable_control_term f hfM x).abs hgeom
              intro n
              rw [abs_mul, abs_of_nonneg (by positivity)]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc |absFunc (f n) x|
                  ≤ ‖absFunc (f n)‖ * ‖x‖ := by
                    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (absFunc (f n)) x
                _ ≤ ‖f n‖ * ‖x‖ := mul_le_mul_of_nonneg_right (norm_absFunc_le (f n)) (norm_nonneg x)
                _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hfM n) (norm_nonneg x)
      rw [tsum_mul_right, htsum_geom, one_mul] at habs
      exact habs)

lemma controlFunc_apply (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n, ‖f n‖ ≤ M)
    (x : LpInf μ) :
    controlFunc f hM hfM x = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x := rfl

lemma controlFunc_nonneg (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n, ‖f n‖ ≤ M)
    {x : LpInf μ} (hx : lpNonneg x) :
    0 ≤ controlFunc f hM hfM x := by
  rw [controlFunc_apply]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (absFunc_nonneg (f n) hx)

lemma absFunc_le_controlFunc (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ n, ‖f n‖ ≤ M) (n : ℕ) {x : LpInf μ} (hx : lpNonneg x) :
    absFunc (f n) x ≤ (2 : ℝ) ^ (n + 1) * controlFunc f hM hfM x := by
  rw [controlFunc_apply]
  have hle : (2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x ≤
      ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * absFunc (f m) x :=
    Summable.le_tsum (summable_control_term f hfM x) n
      (fun m _ => mul_nonneg (by positivity) (absFunc_nonneg (f m) hx))
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
  have hcancel : (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) * absFunc (f n) x) =
      absFunc (f n) x := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  rwa [hcancel] at hmul

lemma controlFunc_lpInd (f : ℕ → (LpInf μ →L[ℝ] ℝ)) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n, ‖f n‖ ≤ M)
    (E : Set Ω) (hE : MeasurableSet E) :
    controlFunc f hM hfM (lpInd μ E hE) = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * var (f n) E hE := by
  rw [controlFunc_apply]
  congr 1
  ext n
  rw [absFunc_lpInd_eq_var]

end ControlFunctional

section StoneSpace

variable {Ω : Type} [MeasurableSpace Ω]

/-- Subtype of measurable sets in `Ω`. -/
abbrev MeasSet (Ω : Type) [MeasurableSpace Ω] := { E : Set Ω // MeasurableSet E }

/-- Underlying set of Boolean algebra homomorphisms on `Σ / N_μ`. -/
def stonePtSet (μ : Measure Ω) : Set (MeasSet Ω → Bool) :=
  { p |
    p ⟨∅, MeasurableSet.empty⟩ = false ∧
    p ⟨Set.univ, MeasurableSet.univ⟩ = true ∧
    (∀ A B : MeasSet Ω, p ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (p A || p B)) ∧
    (∀ A B : MeasSet Ω, p ⟨A.1 ∩ B.1, A.2.inter B.2⟩ = (p A && p B)) ∧
    (∀ A : MeasSet Ω, p ⟨A.1ᶜ, A.2.compl⟩ = !(p A)) ∧
    (∀ A : MeasSet Ω, μ A.1 = 0 → p A = false) }

/-- Stone space of the measure algebra `Σ / N_μ`. -/
abbrev StonePt (μ : Measure Ω) := stonePtSet μ

private lemma isClosed_stonePtSet (μ : Measure Ω) : IsClosed (stonePtSet μ) := by
  have heq : ∀ (f g : (MeasSet Ω → Bool) → Bool), Continuous f → Continuous g →
      IsClosed { p : MeasSet Ω → Bool | f p = g p } :=
    fun _ _ hf hg => isClosed_eq hf hg
  have h1 : IsClosed { p : MeasSet Ω → Bool | p ⟨∅, MeasurableSet.empty⟩ = false } :=
    heq _ _ (continuous_apply _) continuous_const
  have h2 : IsClosed { p : MeasSet Ω → Bool | p ⟨Set.univ, MeasurableSet.univ⟩ = true } :=
    heq _ _ (continuous_apply _) continuous_const
  have h3 : IsClosed { p : MeasSet Ω → Bool |
      ∀ A B : MeasSet Ω, p ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (p A || p B) } := by
    rw [show { p : MeasSet Ω → Bool |
        ∀ A B : MeasSet Ω, p ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (p A || p B) } =
        ⋂ A : MeasSet Ω, ⋂ B : MeasSet Ω,
          { p | p ⟨A.1 ∪ B.1, A.2.union B.2⟩ = (p A || p B) } by ext p; simp]
    exact isClosed_iInter fun A => isClosed_iInter fun B =>
      heq _ _ (continuous_apply _) (by
        have hc : Continuous (fun p : MeasSet Ω → Bool => (p A, p B)) :=
          (continuous_apply A).prodMk (continuous_apply B)
        exact (continuous_of_discreteTopology (f := fun xy : Bool × Bool => xy.1 || xy.2)).comp hc)
  have h4 : IsClosed { p : MeasSet Ω → Bool |
      ∀ A B : MeasSet Ω, p ⟨A.1 ∩ B.1, A.2.inter B.2⟩ = (p A && p B) } := by
    rw [show { p : MeasSet Ω → Bool |
        ∀ A B : MeasSet Ω, p ⟨A.1 ∩ B.1, A.2.inter B.2⟩ = (p A && p B) } =
        ⋂ A : MeasSet Ω, ⋂ B : MeasSet Ω,
          { p | p ⟨A.1 ∩ B.1, A.2.inter B.2⟩ = (p A && p B) } by ext p; simp]
    exact isClosed_iInter fun A => isClosed_iInter fun B =>
      heq _ _ (continuous_apply _) (by
        have hc : Continuous (fun p : MeasSet Ω → Bool => (p A, p B)) :=
          (continuous_apply A).prodMk (continuous_apply B)
        exact (continuous_of_discreteTopology (f := fun xy : Bool × Bool => xy.1 && xy.2)).comp hc)
  have h5 : IsClosed { p : MeasSet Ω → Bool |
      ∀ A : MeasSet Ω, p ⟨A.1ᶜ, A.2.compl⟩ = !(p A) } := by
    rw [show { p : MeasSet Ω → Bool |
        ∀ A : MeasSet Ω, p ⟨A.1ᶜ, A.2.compl⟩ = !(p A) } =
        ⋂ A : MeasSet Ω, { p | p ⟨A.1ᶜ, A.2.compl⟩ = !(p A) } by ext p; simp]
    exact isClosed_iInter fun A =>
      heq _ _ (continuous_apply _)
        ((continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply A))
  have h6 : IsClosed { p : MeasSet Ω → Bool | ∀ A : MeasSet Ω, μ A.1 = 0 → p A = false } := by
    rw [show { p : MeasSet Ω → Bool | ∀ A : MeasSet Ω, μ A.1 = 0 → p A = false } =
        ⋂ A : MeasSet Ω, ⋂ (_ : μ A.1 = 0), { p | p A = false } by ext p; simp]
    exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      heq _ _ (continuous_apply A) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

instance instCompactSpaceStonePt (μ : Measure Ω) : CompactSpace (StonePt μ) :=
  isCompact_iff_compactSpace.mp (isClosed_stonePtSet μ).isCompact

/-- Basic clopen set associated to a measurable set `E`. -/
def clopen (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) : Set (StonePt μ) :=
  { p | p.1 ⟨E, hE⟩ = true }

lemma clopen_congr (μ : Measure Ω) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E = F) : clopen μ E hE = clopen μ F hF := by
  subst h; rfl

lemma isClopen_clopen (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) :
    IsClopen (clopen μ E hE) := by
  have hcont : Continuous (fun p : StonePt μ => p.1 ⟨E, hE⟩) :=
    (continuous_apply (⟨E, hE⟩ : MeasSet Ω)).comp continuous_subtype_val
  have heq : clopen μ E hE = (fun p : StonePt μ => p.1 ⟨E, hE⟩) ⁻¹' {true} := rfl
  rw [heq]
  exact ⟨(isClosed_discrete ({true} : Set Bool)).preimage hcont,
         (isOpen_discrete ({true} : Set Bool)).preimage hcont⟩

lemma clopen_empty (μ : Measure Ω) : clopen μ ∅ MeasurableSet.empty = ∅ := by
  ext p
  change p.1 ⟨∅, MeasurableSet.empty⟩ = true ↔ False
  rw [p.2.1]
  simp

lemma clopen_univ (μ : Measure Ω) : clopen μ Set.univ MeasurableSet.univ = Set.univ := by
  ext p
  change p.1 ⟨Set.univ, MeasurableSet.univ⟩ = true ↔ True
  rw [p.2.2.1]
  simp

lemma clopen_union (μ : Measure Ω) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    clopen μ (E ∪ F) (hE.union hF) = clopen μ E hE ∪ clopen μ F hF := by
  ext p
  change p.1 ⟨E ∪ F, hE.union hF⟩ = true ↔ p.1 ⟨E, hE⟩ = true ∨ p.1 ⟨F, hF⟩ = true
  rw [p.2.2.2.1 ⟨E, hE⟩ ⟨F, hF⟩, Bool.or_eq_true]

lemma clopen_inter (μ : Measure Ω) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    clopen μ (E ∩ F) (hE.inter hF) = clopen μ E hE ∩ clopen μ F hF := by
  ext p
  change p.1 ⟨E ∩ F, hE.inter hF⟩ = true ↔ p.1 ⟨E, hE⟩ = true ∧ p.1 ⟨F, hF⟩ = true
  rw [p.2.2.2.2.1 ⟨E, hE⟩ ⟨F, hF⟩, Bool.and_eq_true]

lemma clopen_compl (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    clopen μ Eᶜ hE.compl = (clopen μ E hE)ᶜ := by
  ext p
  change p.1 ⟨Eᶜ, hE.compl⟩ = true ↔ ¬ p.1 ⟨E, hE⟩ = true
  rw [p.2.2.2.2.2.1 ⟨E, hE⟩]
  cases p.1 ⟨E, hE⟩ <;> simp

lemma clopen_sdiff (μ : Measure Ω) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    clopen μ (E \ F) (hE.diff hF) = clopen μ E hE \ clopen μ F hF := by
  rw [clopen_congr μ (hE.diff hF) (hE.inter hF.compl) rfl, clopen_inter μ hE hF.compl, clopen_compl μ hF]
  rfl

lemma clopen_biUnion_finset {ι : Type*} (μ : Measure Ω) (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    clopen μ (⋃ i ∈ s, E i) (Finset.measurableSet_biUnion s fun i _ => hE i) =
      ⋃ i ∈ s, clopen μ (E i) (hE i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [clopen_congr μ _ MeasurableSet.empty (by simp), clopen_empty]
    simp
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext ω; simp
    have hms_s : MeasurableSet (⋃ i ∈ s, E i) :=
      Finset.measurableSet_biUnion s fun i _ => hE i
    rw [clopen_congr μ _ ((hE a).union hms_s) hunion, clopen_union μ (hE a) hms_s, ih]
    ext p; simp

/-- Nonzero measure implies nonempty clopen set in `StonePt μ` (via `Ultrafilter.exists_le`). -/
lemma clopen_nonempty_of_measure_ne_zero {μ : Measure Ω} {E : Set Ω} (hE : MeasurableSet E)
    (hμ : μ E ≠ 0) : (clopen μ E hE).Nonempty := by
  classical
  let F : Filter Ω :=
    { sets := { S : Set Ω | ∃ A : Set Ω, MeasurableSet A ∧ A ⊆ S ∧ μ (E \ A) = 0 }
      univ_sets := ⟨Set.univ, MeasurableSet.univ, Subset.rfl, by simp⟩
      sets_of_superset := fun ⟨A, hA, hAS, h0⟩ hST => ⟨A, hA, hAS.trans hST, h0⟩
      inter_sets := fun ⟨A, hA, hAS, h0A⟩ ⟨B, hB, hBT, h0B⟩ =>
        ⟨A ∩ B, hA.inter hB, Set.inter_subset_inter hAS hBT,
          measure_mono_null (fun ω hω => by
            simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and] at hω
            by_cases hAω : ω ∈ A
            · right; exact ⟨hω.1, hω.2 hAω⟩
            · left; exact ⟨hω.1, hAω⟩)
            (measure_union_null h0A h0B)⟩ }
  have hne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : (∅ : Set Ω) ∈ F := by rw [hbot]; trivial
    rcases hmem with ⟨A, _, hAsub, h0⟩
    have hA0 : A = ∅ := Set.subset_empty_iff.mp hAsub
    rw [hA0, Set.sdiff_empty] at h0
    exact hμ h0
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le F
  let p : MeasSet Ω → Bool := fun A => decide (A.1 ∈ 𝒰)
  have hp : p ∈ stonePtSet μ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [p, Ultrafilter.empty_notMem]
    · have huniv : (Set.univ : Set Ω) ∈ (𝒰 : Filter Ω) := Filter.univ_mem
      change decide ((Set.univ : Set Ω) ∈ 𝒰) = true
      rw [decide_eq_true_eq]
      exact huniv
    · intro A B
      simp only [p]
      by_cases hA : A.1 ∈ 𝒰 <;> by_cases hB : B.1 ∈ 𝒰 <;>
        simp [Ultrafilter.union_mem_iff, hA, hB]
    · intro A B
      have hinter : A.1 ∩ B.1 ∈ 𝒰 ↔ A.1 ∈ 𝒰 ∧ B.1 ∈ 𝒰 :=
        Filter.inter_mem_iff (f := (𝒰 : Filter Ω))
      simp only [p]
      by_cases hA : A.1 ∈ 𝒰 <;> by_cases hB : B.1 ∈ 𝒰 <;>
        simp [hinter, hA, hB]
    · intro A
      simp only [p]
      by_cases hA : A.1 ∈ 𝒰 <;> simp [Ultrafilter.compl_mem_iff_notMem, hA]
    · intro A hμA
      have hAcF : A.1ᶜ ∈ F :=
        ⟨A.1ᶜ, A.2.compl, Subset.rfl,
          measure_mono_null (fun ω hω => by simpa using hω.2) hμA⟩
      have hAcU : A.1ᶜ ∈ 𝒰 := h𝒰 hAcF
      have hAnot : A.1 ∉ 𝒰 := (Ultrafilter.compl_mem_iff_notMem).mp hAcU
      simp [p, hAnot]
  refine ⟨⟨p, hp⟩, ?_⟩
  have hEF : E ∈ F := ⟨E, hE, Subset.rfl, by simp⟩
  have hEU : E ∈ 𝒰 := h𝒰 hEF
  simp [clopen, p, hEU]

lemma measure_eq_zero_of_clopen_empty {μ : Measure Ω} {E : Set Ω} (hE : MeasurableSet E)
    (h : clopen μ E hE = ∅) : μ E = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := clopen_nonempty_of_measure_ne_zero hE hne
  rw [h] at hp
  exact hp

/-- Basic clopen sets form a topological basis for `StonePt μ`. -/
lemma exists_clopen_subset_of_isOpen {μ : Measure Ω} {U : Set (StonePt μ)} (hU : IsOpen U)
    {p : StonePt μ} (hp : p ∈ U) :
    ∃ (E : Set Ω) (hE : MeasurableSet E), p ∈ clopen μ E hE ∧ clopen μ E hE ⊆ U := by
  classical
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hVopen, rfl⟩
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨s, t, hst, hsub⟩ := hVopen p.1 hp
  let piece : MeasSet Ω → Set Ω := fun A => if p.1 A = true then A.1 else A.1ᶜ
  have hpiece_ms : ∀ A : MeasSet Ω, MeasurableSet (piece A) := fun A => by
    dsimp [piece]
    split_ifs
    · exact A.2
    · exact A.2.compl
  let E : Set Ω := ⋂ A ∈ s, piece A
  have hE : MeasurableSet E := Finset.measurableSet_biInter s fun A _ => hpiece_ms A
  have hclopen_iInter : ∀ (u : Finset (MeasSet Ω)),
      clopen μ (⋂ A ∈ u, piece A) (Finset.measurableSet_biInter u fun A _ => hpiece_ms A) =
        ⋂ A ∈ u, clopen μ (piece A) (hpiece_ms A) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      rw [clopen_congr μ _ MeasurableSet.univ (by simp), clopen_univ]
      simp
    | insert A u hAu ih =>
      have hinter : (⋂ B ∈ insert A u, piece B) = piece A ∩ ⋂ B ∈ u, piece B := by ext ω; simp
      have hms_u : MeasurableSet (⋂ B ∈ u, piece B) :=
        Finset.measurableSet_biInter u fun B _ => hpiece_ms B
      rw [clopen_congr μ _ ((hpiece_ms A).inter hms_u) hinter,
        clopen_inter μ (hpiece_ms A) hms_u, ih]
      ext q; simp
  refine ⟨E, hE, ?_, ?_⟩
  · rw [hclopen_iInter s]
    simp only [Set.mem_iInter]
    intro A _
    by_cases hAt : p.1 A = true
    · have hpeq : piece A = A.1 := if_pos hAt
      rw [clopen_congr μ (hpiece_ms A) A.2 hpeq]
      exact hAt
    · have hpeq : piece A = A.1ᶜ := if_neg hAt
      rw [clopen_congr μ (hpiece_ms A) A.2.compl hpeq, clopen_compl μ A.2]
      exact hAt
  · intro q hq
    rw [hclopen_iInter s] at hq
    simp only [Set.mem_iInter] at hq
    apply hsub
    intro A hAs
    have hqA := hq A hAs
    have hEq : q.1 A = p.1 A := by
      by_cases hAt : p.1 A = true
      · have hpeq : piece A = A.1 := if_pos hAt
        rw [clopen_congr μ (hpiece_ms A) A.2 hpeq] at hqA
        rw [hAt]; exact hqA
      · have hpeq : piece A = A.1ᶜ := if_neg hAt
        rw [clopen_congr μ (hpiece_ms A) A.2.compl hpeq, clopen_compl μ A.2] at hqA
        cases hq_val : q.1 A <;> cases hp_val : p.1 A <;> simp_all [clopen]
    rw [hEq]
    exact (hst A hAs).2

/-- Any compact subset of an open set in `StonePt μ` is sandwiched by a basic clopen set. -/
lemma exists_clopen_between {μ : Measure Ω} {F U : Set (StonePt μ)}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ (E : Set Ω) (hE : MeasurableSet E), F ⊆ clopen μ E hE ∧ clopen μ E hE ⊆ U := by
  classical
  have hcov : ∀ p : StonePt μ, ∃ (E : Set Ω) (hE : MeasurableSet E),
      p ∈ U → p ∈ clopen μ E hE ∧ clopen μ E hE ⊆ U := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨E, hE, hpE, hEU⟩ := exists_clopen_subset_of_isOpen hU hp
      exact ⟨E, hE, fun _ => ⟨hpE, hEU⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hp⟩
  choose E hE hprop using hcov
  have hopen : ∀ p : StonePt μ, IsOpen (clopen μ (E p) (hE p)) := fun p => (isClopen_clopen μ _ _).2
  have hFcov : F ⊆ ⋃ p ∈ F, clopen μ (E p) (hE p) := fun p hp =>
    Set.mem_biUnion hp (hprop p (hFU hp)).1
  obtain ⟨s, hsF, hsfin, hscov⟩ := hF.elim_finite_subcover_image (fun p _ => hopen p) hFcov
  let sf : Finset (StonePt μ) := hsfin.toFinset
  refine ⟨⋃ p ∈ sf, E p, Finset.measurableSet_biUnion sf fun p _ => hE p, ?_, ?_⟩
  · rw [clopen_biUnion_finset μ sf E hE]
    intro q hq
    rcases Set.mem_iUnion₂.mp (hscov hq) with ⟨p, hps, hqp⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hsfin.mem_toFinset.mpr hps, hqp⟩
  · rw [clopen_biUnion_finset μ sf E hE]
    exact Set.iUnion₂_subset fun p hp => (hprop p (hFU (hsF (hsfin.mem_toFinset.mp hp)))).2

end StoneSpace

section StoneEmbedding

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma lpSum_coeFn {k : ℕ} (c : Fin k → ℝ) (B : Fin k → Set Ω)
    (hB : ∀ i, MeasurableSet (B i)) :
    ((∑ i : Fin k, c i • lpInd μ (B i) (hB i) : LpInf μ) : Ω → ℝ) =ᵐ[μ]
      fun ω => ∑ i : Fin k, c i * (B i).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hgen : ∀ s : Finset (Fin k),
      ((∑ i ∈ s, c i • lpInd μ (B i) (hB i) : LpInf μ) : Ω → ℝ) =ᵐ[μ]
        fun ω => ∑ i ∈ s, c i * (B i).indicator (fun _ => (1 : ℝ)) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ ⊤ μ] with ω h0
      simp only [Finset.sum_empty, Pi.zero_apply] at h0 ⊢
      exact h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • lpInd μ (B a) (hB a))
        (∑ i ∈ s, c i • lpInd μ (B i) (hB i)),
        Lp.coeFn_smul (c a) (lpInd μ (B a) (hB a)),
        lpInd_coeFn (μ := μ) (B a) (hB a), ih] with ω hadd hsm hind hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm
      rw [hadd, hsm, hind, hs, Finset.sum_insert ha]
  exact hgen Finset.univ

/-- A finite measurable step approximation to `g : C(StonePt μ, ℝ)` within `ε`. -/
private def IsStepApprox (μ : Measure Ω) (g : C(StonePt μ, ℝ)) (ε : ℝ) (x : LpInf μ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (B : Fin k → Set Ω) (hB : ∀ i, MeasurableSet (B i)),
    Pairwise (Disjoint on B) ∧ μ ((⋃ i, B i)ᶜ) = 0 ∧
    (∀ i, ∀ p ∈ clopen μ (B i) (hB i), |g p - c i| ≤ ε) ∧
    x = ∑ i : Fin k, c i • lpInd μ (B i) (hB i)

private lemma exists_stepApprox (g : C(StonePt μ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : LpInf μ, IsStepApprox μ g ε x ∧
      ((∀ p, 0 ≤ g p) → lpNonneg x) := by
  classical
  have hcov : ∀ p : StonePt μ, ∃ (A : Set Ω) (hA : MeasurableSet A),
      p ∈ clopen μ A hA ∧ ∀ q ∈ clopen μ A hA, |g q - g p| < ε := by
    intro p
    have hopen : IsOpen { q : StonePt μ | |g q - g p| < ε } :=
      isOpen_lt ((g.continuous.sub continuous_const).abs) continuous_const
    have hmem : p ∈ { q : StonePt μ | |g q - g p| < ε } := by simp [hε]
    obtain ⟨A, hA, hpA, hAsub⟩ := exists_clopen_subset_of_isOpen hopen hmem
    exact ⟨A, hA, hpA, hAsub⟩
  choose A hA hpA hAbound using hcov
  obtain ⟨s, hscov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : StonePt μ => clopen μ (A p) (hA p))
    (fun p => (isClopen_clopen μ _ _).2)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hpA p⟩)
  let k := s.card
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let pt : Fin k → StonePt μ := fun i => (e i).1
  let B : Fin k → Set Ω := fun i => A (pt i) \ ⋃ j : Fin k, ⋃ (_ : j.1 < i.1), A (pt j)
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    (hA (pt i)).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA (pt j))
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hωj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hωi.1⟩)
    · exact hωi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hωj.1⟩)
  have hB_union : (⋃ i : Fin k, B i) = ⋃ i : Fin k, A (pt i) := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, hi.1⟩
    · rintro ⟨i₀, hi₀⟩
      have hex : ∃ n : ℕ, ∃ h : n < k, ω ∈ A (pt ⟨n, h⟩) := ⟨i₀.1, i₀.2, hi₀⟩
      let m := Nat.find hex
      have hm := Nat.find_spec hex
      obtain ⟨hmk, hωm⟩ := hm
      refine ⟨⟨m, hmk⟩, hωm, ?_⟩
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨j, hjm, hωj⟩
      exact Nat.find_min hex hjm ⟨j.2, hωj⟩
  have hB_clopen_cov : (⋃ i : Fin k, clopen μ (B i) (hB i)) = Set.univ := by
    have h1 : clopen μ (⋃ i ∈ (Finset.univ : Finset (Fin k)), B i)
        (Finset.measurableSet_biUnion Finset.univ fun i _ => hB i) =
        clopen μ (⋃ i ∈ (Finset.univ : Finset (Fin k)), A (pt i))
        (Finset.measurableSet_biUnion Finset.univ fun i _ => hA (pt i)) :=
      clopen_congr μ _ _ (by simpa using hB_union)
    rw [clopen_biUnion_finset μ Finset.univ B hB,
      clopen_biUnion_finset μ Finset.univ (fun i => A (pt i)) (fun i => hA (pt i))] at h1
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hp : p ∈ ⋃ q ∈ s, clopen μ (A q) (hA q) := hscov (Set.mem_univ p)
    rcases Set.mem_iUnion₂.mp hp with ⟨q, hqs, hpq⟩
    let i := e.symm ⟨q, hqs⟩
    have hpt_i : pt i = q := by simp [pt, i]
    have hp_rhs : p ∈ ⋃ i ∈ (Finset.univ : Finset (Fin k)), clopen μ (A (pt i)) (hA (pt i)) := by
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rw [clopen_congr μ (hA (pt i)) (hA q) (congrArg A hpt_i)]
      exact hpq
    rw [← h1] at hp_rhs
    rcases Set.mem_iUnion₂.mp hp_rhs with ⟨j, _, hpj⟩
    exact ⟨j, hpj⟩
  have hB_null : μ ((⋃ i, B i)ᶜ) = 0 := by
    apply measure_eq_zero_of_clopen_empty (MeasurableSet.iUnion hB).compl
    rw [clopen_compl μ (MeasurableSet.iUnion hB)]
    have h2 : clopen μ (⋃ i, B i) (MeasurableSet.iUnion hB) =
        clopen μ (⋃ i ∈ (Finset.univ : Finset (Fin k)), B i)
        (Finset.measurableSet_biUnion Finset.univ fun i _ => hB i) :=
      clopen_congr μ _ _ (by ext ω; simp)
    rw [h2, clopen_biUnion_finset μ Finset.univ B hB]
    have h3 : (⋃ i ∈ (Finset.univ : Finset (Fin k)), clopen μ (B i) (hB i)) =
        ⋃ i : Fin k, clopen μ (B i) (hB i) := by ext p; simp
    rw [h3, hB_clopen_cov, Set.compl_univ]
  let c : Fin k → ℝ := fun i => g (pt i)
  let x : LpInf μ := ∑ i : Fin k, c i • lpInd μ (B i) (hB i)
  refine ⟨x, ⟨k, c, B, hB, hB_disj, hB_null, ?_, rfl⟩, ?_⟩
  · intro i p hp
    have hpA_mem : p ∈ clopen μ (A (pt i)) (hA (pt i)) := by
      have hsub : clopen μ (B i) (hB i) ⊆ clopen μ (A (pt i)) (hA (pt i)) := by
        rw [clopen_congr μ (hB i)
          ((hA (pt i)).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA (pt j))) rfl,
          clopen_sdiff μ (hA (pt i))
            (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA (pt j))]
        exact Set.sdiff_subset
      exact hsub hp
    exact le_of_lt (hAbound (pt i) p hpA_mem)
  · intro hg_nn
    filter_upwards [lpSum_coeFn c B hB] with ω hω
    rw [hω]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hg_nn (pt i))
    by_cases h : ω ∈ B i <;> simp [Set.indicator, h]

private lemma norm_sub_stepApprox_le {g₁ g₂ : C(StonePt μ, ℝ)} {ε₁ ε₂ : ℝ} {x₁ x₂ : LpInf μ}
    (h1 : IsStepApprox μ g₁ ε₁ x₁) (h2 : IsStepApprox μ g₂ ε₂ x₂) (hε : 0 ≤ ‖g₁ - g₂‖ + ε₁ + ε₂) :
    ‖x₁ - x₂‖ ≤ ‖g₁ - g₂‖ + ε₁ + ε₂ := by
  rcases h1 with ⟨k₁, c₁, B₁, hB₁, hdisj₁, hnull₁, hbound₁, rfl⟩
  rcases h2 with ⟨k₂, c₂, B₂, hB₂, hdisj₂, hnull₂, hbound₂, rfl⟩
  rw [lp_norm_le_iff hε]
  have hae₁ : ∀ᵐ ω ∂μ, ω ∈ ⋃ i, B₁ i := by
    rw [ae_iff]
    exact hnull₁
  have hae₂ : ∀ᵐ ω ∂μ, ω ∈ ⋃ j, B₂ j := by
    rw [ae_iff]
    exact hnull₂
  have hnull_pairs : ∀ᵐ ω ∂μ, ∀ (i : Fin k₁) (j : Fin k₂),
      μ (B₁ i ∩ B₂ j) = 0 → ω ∉ B₁ i ∩ B₂ j := by
    have hfin : ∀ (i : Fin k₁) (j : Fin k₂), ∀ᵐ ω ∂μ, μ (B₁ i ∩ B₂ j) = 0 → ω ∉ B₁ i ∩ B₂ j := by
      intro i j
      by_cases h0 : μ (B₁ i ∩ B₂ j) = 0
      · rw [ae_iff]
        have : { ω | ¬ (μ (B₁ i ∩ B₂ j) = 0 → ω ∉ B₁ i ∩ B₂ j) } = B₁ i ∩ B₂ j := by
          ext ω; simp [h0]
        rw [this]; exact h0
      · exact Eventually.of_forall fun _ h => absurd h h0
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j => hfin i j
  filter_upwards [Lp.coeFn_sub (∑ i : Fin k₁, c₁ i • lpInd μ (B₁ i) (hB₁ i))
      (∑ j : Fin k₂, c₂ j • lpInd μ (B₂ j) (hB₂ j)),
    lpSum_coeFn c₁ B₁ hB₁, lpSum_coeFn c₂ B₂ hB₂,
    hae₁, hae₂, hnull_pairs] with ω hsub hs₁ hs₂ hω₁ hω₂ hnp
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hs₁, hs₂]
  rcases Set.mem_iUnion.mp hω₁ with ⟨i, hωi⟩
  rcases Set.mem_iUnion.mp hω₂ with ⟨j, hωj⟩
  have hsum₁ : (∑ i' : Fin k₁, c₁ i' * (B₁ i').indicator (fun _ => (1 : ℝ)) ω) = c₁ i := by
    rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hωi]
    · intro i' _ hi'
      have hnot : ω ∉ B₁ i' := Set.disjoint_left.mp (hdisj₁ hi'.symm) hωi
      simp [Set.indicator_of_notMem hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum₂ : (∑ j' : Fin k₂, c₂ j' * (B₂ j').indicator (fun _ => (1 : ℝ)) ω) = c₂ j := by
    rw [Finset.sum_eq_single j]
    · simp [Set.indicator_of_mem hωj]
    · intro j' _ hj'
      have hnot : ω ∉ B₂ j' := Set.disjoint_left.mp (hdisj₂ hj'.symm) hωj
      simp [Set.indicator_of_notMem hnot]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum₁, hsum₂]
  have hpos : μ (B₁ i ∩ B₂ j) ≠ 0 := fun h0 => hnp i j h0 ⟨hωi, hωj⟩
  obtain ⟨p, hp⟩ := clopen_nonempty_of_measure_ne_zero ((hB₁ i).inter (hB₂ j)) hpos
  rw [clopen_inter μ (hB₁ i) (hB₂ j)] at hp
  have hd1 := hbound₁ i p hp.1
  have hd2 := hbound₂ j p hp.2
  have hd12 : |g₁ p - g₂ p| ≤ ‖g₁ - g₂‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g₁ - g₂) p
  calc |c₁ i - c₂ j|
      = |(c₁ i - g₁ p) + (g₁ p - g₂ p) + (g₂ p - c₂ j)| := by ring_nf
    _ ≤ |(c₁ i - g₁ p) + (g₁ p - g₂ p)| + |g₂ p - c₂ j| := abs_add_le _ _
    _ ≤ |c₁ i - g₁ p| + |g₁ p - g₂ p| + |g₂ p - c₂ j| := by linarith [abs_add_le (c₁ i - g₁ p) (g₁ p - g₂ p)]
    _ = |g₁ p - c₁ i| + |g₁ p - g₂ p| + |g₂ p - c₂ j| := by rw [abs_sub_comm (c₁ i) (g₁ p)]
    _ ≤ ε₁ + ‖g₁ - g₂‖ + ε₂ := by linarith
    _ = ‖g₁ - g₂‖ + ε₁ + ε₂ := by ring

private lemma norm_add_sub_stepApprox_le {g₁ g₂ : C(StonePt μ, ℝ)} {ε₁ ε₂ ε₃ : ℝ}
    {x₁ x₂ x₃ : LpInf μ}
    (h1 : IsStepApprox μ g₁ ε₁ x₁) (h2 : IsStepApprox μ g₂ ε₂ x₂)
    (h3 : IsStepApprox μ (g₁ + g₂) ε₃ x₃) (hε : 0 ≤ ε₁ + ε₂ + ε₃) :
    ‖(x₁ + x₂) - x₃‖ ≤ ε₁ + ε₂ + ε₃ := by
  rcases h1 with ⟨k₁, c₁, B₁, hB₁, hdisj₁, hnull₁, hbound₁, rfl⟩
  rcases h2 with ⟨k₂, c₂, B₂, hB₂, hdisj₂, hnull₂, hbound₂, rfl⟩
  rcases h3 with ⟨k₃, c₃, B₃, hB₃, hdisj₃, hnull₃, hbound₃, rfl⟩
  rw [lp_norm_le_iff hε]
  have hae₁ : ∀ᵐ ω ∂μ, ω ∈ ⋃ i, B₁ i := by rw [ae_iff]; exact hnull₁
  have hae₂ : ∀ᵐ ω ∂μ, ω ∈ ⋃ j, B₂ j := by rw [ae_iff]; exact hnull₂
  have hae₃ : ∀ᵐ ω ∂μ, ω ∈ ⋃ l, B₃ l := by rw [ae_iff]; exact hnull₃
  have hnull_triples : ∀ᵐ ω ∂μ, ∀ (i : Fin k₁) (j : Fin k₂) (l : Fin k₃),
      μ (B₁ i ∩ B₂ j ∩ B₃ l) = 0 → ω ∉ B₁ i ∩ B₂ j ∩ B₃ l := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro l
    by_cases h0 : μ (B₁ i ∩ B₂ j ∩ B₃ l) = 0
    · rw [ae_iff]
      have : { ω | ¬ (μ (B₁ i ∩ B₂ j ∩ B₃ l) = 0 → ω ∉ B₁ i ∩ B₂ j ∩ B₃ l) } =
          B₁ i ∩ B₂ j ∩ B₃ l := by ext ω; simp [h0]; tauto
      rw [this]; exact h0
    · exact Eventually.of_forall fun _ h => absurd h h0
  filter_upwards [Lp.coeFn_sub ((∑ i : Fin k₁, c₁ i • lpInd μ (B₁ i) (hB₁ i)) +
        ∑ j : Fin k₂, c₂ j • lpInd μ (B₂ j) (hB₂ j))
      (∑ l : Fin k₃, c₃ l • lpInd μ (B₃ l) (hB₃ l)),
    Lp.coeFn_add (∑ i : Fin k₁, c₁ i • lpInd μ (B₁ i) (hB₁ i))
      (∑ j : Fin k₂, c₂ j • lpInd μ (B₂ j) (hB₂ j)),
    lpSum_coeFn c₁ B₁ hB₁, lpSum_coeFn c₂ B₂ hB₂, lpSum_coeFn c₃ B₃ hB₃,
    hae₁, hae₂, hae₃, hnull_triples] with ω hsub hadd hs₁ hs₂ hs₃ hω₁ hω₂ hω₃ hnt
  simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
  rw [hsub, hadd, hs₁, hs₂, hs₃]
  rcases Set.mem_iUnion.mp hω₁ with ⟨i, hωi⟩
  rcases Set.mem_iUnion.mp hω₂ with ⟨j, hωj⟩
  rcases Set.mem_iUnion.mp hω₃ with ⟨l, hωl⟩
  have hsum₁ : (∑ i' : Fin k₁, c₁ i' * (B₁ i').indicator (fun _ => (1 : ℝ)) ω) = c₁ i := by
    rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hωi]
    · intro i' _ hi'; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj₁ hi'.symm) hωi)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum₂ : (∑ j' : Fin k₂, c₂ j' * (B₂ j').indicator (fun _ => (1 : ℝ)) ω) = c₂ j := by
    rw [Finset.sum_eq_single j]
    · simp [Set.indicator_of_mem hωj]
    · intro j' _ hj'; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj₂ hj'.symm) hωj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum₃ : (∑ l' : Fin k₃, c₃ l' * (B₃ l').indicator (fun _ => (1 : ℝ)) ω) = c₃ l := by
    rw [Finset.sum_eq_single l]
    · simp [Set.indicator_of_mem hωl]
    · intro l' _ hl'; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj₃ hl'.symm) hωl)]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hsum₁, hsum₂, hsum₃]
  have hpos : μ (B₁ i ∩ B₂ j ∩ B₃ l) ≠ 0 := fun h0 => hnt i j l h0 ⟨⟨hωi, hωj⟩, hωl⟩
  obtain ⟨p, hp⟩ := clopen_nonempty_of_measure_ne_zero (((hB₁ i).inter (hB₂ j)).inter (hB₃ l)) hpos
  rw [clopen_inter μ ((hB₁ i).inter (hB₂ j)) (hB₃ l), clopen_inter μ (hB₁ i) (hB₂ j)] at hp
  have hd1 := hbound₁ i p hp.1.1
  have hd2 := hbound₂ j p hp.1.2
  have hd3 := hbound₃ l p hp.2
  have hsum_g : (g₁ + g₂) p = g₁ p + g₂ p := rfl
  rw [hsum_g] at hd3
  calc |c₁ i + c₂ j - c₃ l|
      = |(c₁ i - g₁ p) + (c₂ j - g₂ p) + ((g₁ p + g₂ p) - c₃ l)| := by ring_nf
    _ ≤ |(c₁ i - g₁ p) + (c₂ j - g₂ p)| + |(g₁ p + g₂ p) - c₃ l| := abs_add_le _ _
    _ ≤ |c₁ i - g₁ p| + |c₂ j - g₂ p| + |(g₁ p + g₂ p) - c₃ l| := by
        linarith [abs_add_le (c₁ i - g₁ p) (c₂ j - g₂ p)]
    _ = |g₁ p - c₁ i| + |g₂ p - c₂ j| + |(g₁ p + g₂ p) - c₃ l| := by
        rw [abs_sub_comm (c₁ i) (g₁ p), abs_sub_comm (c₂ j) (g₂ p)]
    _ ≤ ε₁ + ε₂ + ε₃ := by linarith

private def stepSeq (μ : Measure Ω) (g : C(StonePt μ, ℝ)) (m : ℕ) : LpInf μ :=
  Classical.choose (exists_stepApprox g (ε := 1 / ((m : ℝ) + 1)) (by positivity))

private lemma stepSeq_spec (g : C(StonePt μ, ℝ)) (m : ℕ) :
    IsStepApprox μ g (1 / ((m : ℝ) + 1)) (stepSeq μ g m) :=
  (Classical.choose_spec (exists_stepApprox g (ε := 1 / ((m : ℝ) + 1)) (by positivity))).1

private lemma stepSeq_cauchy (g : C(StonePt μ, ℝ)) : CauchySeq (stepSeq μ g) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hle := norm_sub_stepApprox_le (stepSeq_spec g m) (stepSeq_spec g n) (by simp; positivity)
  rw [sub_self, norm_zero, zero_add] at hle
  have h1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
    have hm1 : (2 / ε) < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hm1
    linarith
  have h2 : 1 / ((n : ℝ) + 1) < ε / 2 := by
    have hn1 : (2 / ε) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hn1
    linarith
  linarith

/-- Embedding `C(StonePt μ, ℝ) → L^∞(μ)` via uniform step approximation. -/
private def stoneEmbedFun (μ : Measure Ω) (g : C(StonePt μ, ℝ)) : LpInf μ :=
  Classical.choose (cauchySeq_tendsto_of_complete (stepSeq_cauchy g))

private lemma stoneEmbedFun_spec (g : C(StonePt μ, ℝ)) :
    ∀ {ε : ℝ} {x : LpInf μ}, 0 ≤ ε → IsStepApprox μ g ε x → ‖stoneEmbedFun μ g - x‖ ≤ ε := by
  intro ε x hε hx
  have htend : Tendsto (stepSeq μ g) atTop (nhds (stoneEmbedFun μ g)) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (stepSeq_cauchy g))
  have hnorm_tend : Tendsto (fun m => ‖stepSeq μ g m - x‖) atTop (nhds ‖stoneEmbedFun μ g - x‖) :=
    (htend.sub tendsto_const_nhds).norm
  have hbound : ∀ m : ℕ, ‖stepSeq μ g m - x‖ ≤ 1 / ((m : ℝ) + 1) + ε := fun m => by
    have h := norm_sub_stepApprox_le (stepSeq_spec g m) hx (by simp; positivity)
    simpa using h
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) + ε) atTop (nhds (0 + ε)) := by
    have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h0.add tendsto_const_nhds
  rw [zero_add] at hlim
  exact le_of_tendsto_of_tendsto hnorm_tend hlim (Eventually.of_forall hbound)

private lemma stoneEmbedFun_add (g₁ g₂ : C(StonePt μ, ℝ)) :
    stoneEmbedFun μ (g₁ + g₂) = stoneEmbedFun μ g₁ + stoneEmbedFun μ g₂ := by
  apply eq_of_dist_eq_zero
  rw [dist_eq_norm]
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  set δ := ‖stoneEmbedFun μ (g₁ + g₂) - (stoneEmbedFun μ g₁ + stoneEmbedFun μ g₂)‖ / 10 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  obtain ⟨x₁, hx₁, _⟩ := exists_stepApprox g₁ hδ
  obtain ⟨x₂, hx₂, _⟩ := exists_stepApprox g₂ hδ
  obtain ⟨x₃, hx₃, _⟩ := exists_stepApprox (g₁ + g₂) hδ
  have h1 := stoneEmbedFun_spec g₁ (le_of_lt hδ) hx₁
  have h2 := stoneEmbedFun_spec g₂ (le_of_lt hδ) hx₂
  have h3 := stoneEmbedFun_spec (g₁ + g₂) (le_of_lt hδ) hx₃
  have h4 := norm_add_sub_stepApprox_le hx₁ hx₂ hx₃ (by linarith)
  have htri : ‖stoneEmbedFun μ (g₁ + g₂) - (stoneEmbedFun μ g₁ + stoneEmbedFun μ g₂)‖ ≤
      ‖stoneEmbedFun μ (g₁ + g₂) - x₃‖ + ‖x₃ - (x₁ + x₂)‖ +
      ‖x₁ - stoneEmbedFun μ g₁‖ + ‖x₂ - stoneEmbedFun μ g₂‖ := by
    have hsplit : stoneEmbedFun μ (g₁ + g₂) - (stoneEmbedFun μ g₁ + stoneEmbedFun μ g₂) =
        (stoneEmbedFun μ (g₁ + g₂) - x₃) + (x₃ - (x₁ + x₂)) +
        (x₁ - stoneEmbedFun μ g₁) + (x₂ - stoneEmbedFun μ g₂) := by abel
    rw [hsplit]
    calc ‖(stoneEmbedFun μ (g₁ + g₂) - x₃) + (x₃ - (x₁ + x₂)) +
            (x₁ - stoneEmbedFun μ g₁) + (x₂ - stoneEmbedFun μ g₂)‖
        ≤ ‖(stoneEmbedFun μ (g₁ + g₂) - x₃) + (x₃ - (x₁ + x₂)) +
            (x₁ - stoneEmbedFun μ g₁)‖ + ‖x₂ - stoneEmbedFun μ g₂‖ := norm_add_le _ _
      _ ≤ ‖(stoneEmbedFun μ (g₁ + g₂) - x₃) + (x₃ - (x₁ + x₂))‖ +
            ‖x₁ - stoneEmbedFun μ g₁‖ + ‖x₂ - stoneEmbedFun μ g₂‖ := by
          linarith [norm_add_le ((stoneEmbedFun μ (g₁ + g₂) - x₃) + (x₃ - (x₁ + x₂)))
            (x₁ - stoneEmbedFun μ g₁)]
      _ ≤ ‖stoneEmbedFun μ (g₁ + g₂) - x₃‖ + ‖x₃ - (x₁ + x₂)‖ +
            ‖x₁ - stoneEmbedFun μ g₁‖ + ‖x₂ - stoneEmbedFun μ g₂‖ := by
          linarith [norm_add_le (stoneEmbedFun μ (g₁ + g₂) - x₃) (x₃ - (x₁ + x₂))]
  rw [norm_sub_rev x₃ (x₁ + x₂), norm_sub_rev x₁ _, norm_sub_rev x₂ _] at htri
  rw [hδ_def] at h1 h2 h3 h4
  linarith

private lemma stoneEmbedFun_smul (a : ℝ) (g : C(StonePt μ, ℝ)) :
    stoneEmbedFun μ (a • g) = a • stoneEmbedFun μ g := by
  apply eq_of_dist_eq_zero
  rw [dist_eq_norm]
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  set C := |a| + 1 with hC_def
  have hC : 0 < C := by rw [hC_def]; linarith [abs_nonneg a]
  set δ := ‖stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g‖ / (4 * C) with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  obtain ⟨x, hx, _⟩ := exists_stepApprox g hδ
  have hax : IsStepApprox μ (a • g) (|a| * δ) (a • x) := by
    rcases hx with ⟨k, c, B, hB, hdisj, hnull, hbound, rfl⟩
    refine ⟨k, fun i => a * c i, B, hB, hdisj, hnull, ?_, ?_⟩
    · intro i p hp
      change |a * g p - a * c i| ≤ |a| * δ
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound i p hp) (abs_nonneg a)
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
  have h1 := stoneEmbedFun_spec g (le_of_lt hδ) hx
  have h2 := stoneEmbedFun_spec (a • g) (mul_nonneg (abs_nonneg a) (le_of_lt hδ)) hax
  have htri : ‖stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g‖ ≤
      ‖stoneEmbedFun μ (a • g) - a • x‖ + ‖a • (x - stoneEmbedFun μ g)‖ := by
    have hsplit : stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g =
        (stoneEmbedFun μ (a • g) - a • x) + a • (x - stoneEmbedFun μ g) := by
      rw [smul_sub]; abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [norm_smul, Real.norm_eq_abs, norm_sub_rev x _] at htri
  have hle3 : |a| * ‖stoneEmbedFun μ g - x‖ ≤ |a| * δ :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have h4 : 2 * |a| * δ < ‖stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g‖ := by
    rw [hδ_def]
    have hlt : 2 * |a| < 4 * C := by rw [hC_def]; linarith [abs_nonneg a]
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    have : 2 * |a| * (‖stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g‖ / (4 * C)) =
        (2 * |a| * ‖stoneEmbedFun μ (a • g) - a • stoneEmbedFun μ g‖) / (4 * C) := by ring
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  linarith

private lemma stoneEmbedFun_nonneg {g : C(StonePt μ, ℝ)} (hg : ∀ p, 0 ≤ g p) :
    lpNonneg (stoneEmbedFun μ g) := by
  have hstep : ∀ m : ℕ, ∃ x : LpInf μ, IsStepApprox μ g (1 / ((m : ℝ) + 1)) x ∧ lpNonneg x := by
    intro m
    obtain ⟨x, hx, hnn⟩ := exists_stepApprox g (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, hnn hg⟩
  choose x hx hnn using hstep
  have hdiff : ∀ m : ℕ, ∀ᵐ ω ∂μ, -(1 / ((m : ℝ) + 1)) ≤ (stoneEmbedFun μ g : Ω → ℝ) ω := by
    intro m
    have hle := stoneEmbedFun_spec g (by positivity) (hx m)
    have hae := (lp_norm_le_iff (by positivity)).mp hle
    filter_upwards [hae, Lp.coeFn_sub (stoneEmbedFun μ g) (x m), hnn m] with ω habs hsub hxm
    simp only [Pi.sub_apply] at hsub
    rw [hsub] at habs
    linarith [(abs_le.mp habs).1]
  have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, -(1 / ((m : ℝ) + 1)) ≤ (stoneEmbedFun μ g : Ω → ℝ) ω :=
    ae_all_iff.mpr hdiff
  filter_upwards [hall] with ω hω
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-(stoneEmbedFun μ g : Ω → ℝ) ω))
  have hneg : 0 < -(stoneEmbedFun μ g : Ω → ℝ) ω := by linarith
  have h1 : 1 / ((m : ℝ) + 1) < -(stoneEmbedFun μ g : Ω → ℝ) ω := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hneg).mp hm
    linarith
  linarith [hω m]

/-- Continuous indicator function of a basic clopen set in `StonePt μ`. -/
def clopenCont (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) : C(StonePt μ, ℝ) :=
  ⟨fun p => if p.1 ⟨E, hE⟩ = true then (1 : ℝ) else 0, by
    have hcont : Continuous (fun p : StonePt μ => p.1 ⟨E, hE⟩) :=
      (continuous_apply (⟨E, hE⟩ : MeasSet Ω)).comp continuous_subtype_val
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp hcont⟩

/-- Compactly supported continuous indicator function of a basic clopen set. -/
def clopenCc (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) :
    CompactlySupportedContinuousMap (StonePt μ) ℝ :=
  ⟨clopenCont μ E hE, HasCompactSupport.of_compactSpace _⟩

private lemma stoneEmbedFun_clopenCont (E : Set Ω) (hE : MeasurableSet E) :
    stoneEmbedFun μ (clopenCont μ E hE) = lpInd μ E hE := by
  have hstep : IsStepApprox μ (clopenCont μ E hE) 0 (lpInd μ E hE) := by
    let c : Fin 2 → ℝ := ![1, 0]
    let B : Fin 2 → Set Ω := ![E, Eᶜ]
    have hB : ∀ i : Fin 2, MeasurableSet (B i) := fun i => by fin_cases i <;> simp [B, hE, hE.compl]
    refine ⟨2, c, B, hB, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      change Disjoint (B i) (B j)
      fin_cases i <;> fin_cases j <;> simp_all [B, disjoint_compl_right, disjoint_compl_left]
    · have hun : (⋃ i : Fin 2, B i) = Set.univ := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hω : ω ∈ E
        · exact ⟨0, hω⟩
        · exact ⟨1, hω⟩
      rw [hun, Set.compl_univ, measure_empty]
    · intro i p hp
      fin_cases i
      · have hpE : p.1 ⟨E, hE⟩ = true := hp
        simp [clopenCont, c, hpE]
      · have hpEc : p.1 ⟨Eᶜ, hE.compl⟩ = true := hp
        rw [p.2.2.2.2.2.1 ⟨E, hE⟩] at hpEc
        cases hval : p.1 ⟨E, hE⟩ <;> simp_all [clopenCont, c]
    · simp [Fin.sum_univ_two, c, B]
  have h0 := stoneEmbedFun_spec (clopenCont μ E hE) le_rfl hstep
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Turn a positive continuous linear functional on `L^∞(μ)` into a `PositiveLinearMap` on `C_c(StonePt μ)`. -/
def toPosLin (φ : LpInf μ →L[ℝ] ℝ) (hφ : ∀ x : LpInf μ, lpNonneg x → 0 ≤ φ x) :
    CompactlySupportedContinuousMap (StonePt μ) ℝ →ₚ[ℝ] ℝ :=
  { toFun := fun g => φ (stoneEmbedFun μ g.toContinuousMap)
    map_add' := fun g₁ g₂ => by
      change φ (stoneEmbedFun μ (g₁.toContinuousMap + g₂.toContinuousMap)) = _
      rw [stoneEmbedFun_add, map_add]
    map_smul' := fun c g => by
      change φ (stoneEmbedFun μ (c • g.toContinuousMap)) = _
      rw [stoneEmbedFun_smul, map_smul, RingHom.id_apply]
    monotone' := fun g₁ g₂ hle => by
      have hsub : 0 ≤ φ (stoneEmbedFun μ (g₂.toContinuousMap - g₁.toContinuousMap)) :=
        hφ _ (stoneEmbedFun_nonneg fun p => sub_nonneg.mpr (hle p))
      have heq : g₂.toContinuousMap - g₁.toContinuousMap =
          g₂.toContinuousMap + (-1 : ℝ) • g₁.toContinuousMap := by ext p; simp [sub_eq_add_neg]
      rw [heq, stoneEmbedFun_add, stoneEmbedFun_smul, map_add, map_smul] at hsub
      simp only [smul_eq_mul, neg_mul, one_mul] at hsub
      linarith }

/-- Regular Borel measure on `StonePt μ` associated to a positive functional `φ ∈ (L^∞(μ))*`. -/
def stoneMeasure (φ : LpInf μ →L[ℝ] ℝ) (hφ : ∀ x : LpInf μ, lpNonneg x → 0 ≤ φ x) :
    @Measure (StonePt μ) (borel (StonePt μ)) :=
  letI : MeasurableSpace (StonePt μ) := borel (StonePt μ)
  haveI : BorelSpace (StonePt μ) := ⟨rfl⟩
  RealRMK.rieszMeasure (toPosLin φ hφ)

lemma stoneMeasure_clopen (φ : LpInf μ →L[ℝ] ℝ) (hφ : ∀ x : LpInf μ, lpNonneg x → 0 ≤ φ x)
    (E : Set Ω) (hE : MeasurableSet E) :
    (stoneMeasure φ hφ (clopen μ E hE)).toReal = φ (lpInd μ E hE) := by
  let _ : MeasurableSpace (StonePt μ) := borel (StonePt μ)
  have _ : BorelSpace (StonePt μ) := ⟨rfl⟩
  have hint := RealRMK.integral_rieszMeasure (toPosLin φ hφ) (clopenCc μ E hE)
  have hfun : (fun p : StonePt μ => (clopenCc μ E hE) p) =
      (clopen μ E hE).indicator (fun _ => (1 : ℝ)) := by
    ext p
    change (if p.1 ⟨E, hE⟩ = true then (1 : ℝ) else 0) = _
    by_cases hp : p ∈ clopen μ E hE
    · have hp' : p.1 ⟨E, hE⟩ = true := hp
      simp [Set.indicator_of_mem hp, hp']
    · have hp' : p.1 ⟨E, hE⟩ ≠ true := hp
      simp [Set.indicator_of_notMem hp, hp']
  have hms : MeasurableSet (clopen μ E hE) := (isClopen_clopen μ E hE).2.measurableSet
  rw [hfun, integral_indicator_const _ hms, smul_eq_mul, mul_one] at hint
  change (stoneMeasure φ hφ (clopen μ E hE)).toReal = φ (lpInd μ E hE)
  rw [show stoneMeasure φ hφ = RealRMK.rieszMeasure (toPosLin φ hφ) from rfl,
    Measure.real_def] at *
  calc (RealRMK.rieszMeasure (toPosLin φ hφ) (clopen μ E hE)).toReal
      = (toPosLin φ hφ) (clopenCc μ E hE) := hint
    _ = φ (stoneEmbedFun μ (clopenCont μ E hE)) := rfl
    _ = φ (lpInd μ E hE) := by rw [stoneEmbedFun_clopenCont]

lemma stoneMeasure_null_of_le {φ ψ : LpInf μ →L[ℝ] ℝ}
    (hφ : ∀ x : LpInf μ, lpNonneg x → 0 ≤ φ x)
    (hψ : ∀ x : LpInf μ, lpNonneg x → 0 ≤ ψ x)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x : LpInf μ, lpNonneg x → φ x ≤ C * ψ x)
    {F : Set (StonePt μ)} (hF : IsCompact F) (hψ0 : stoneMeasure ψ hψ F = 0) :
    stoneMeasure φ hφ F = 0 := by
  let _ : MeasurableSpace (StonePt μ) := borel (StonePt μ)
  have _ : BorelSpace (StonePt μ) := ⟨rfl⟩
  let νφ := RealRMK.rieszMeasure (toPosLin φ hφ)
  let νψ := RealRMK.rieszMeasure (toPosLin ψ hψ)
  change νφ F = 0
  change νψ F = 0 at hψ0
  have hfin : νφ F ≠ ⊤ := measure_ne_top νφ F
  by_contra hne
  have hpos : 0 < (νφ F).toReal := ENNReal.toReal_pos hne hfin
  have hε : 0 < (νφ F).toReal / (2 * (C + 1)) := by positivity
  obtain ⟨U, hFU, hUopen, hU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt F (r := ENNReal.ofReal ((νφ F).toReal / (2 * (C + 1))))
      (by rw [hψ0]; exact ENNReal.ofReal_pos.mpr hε)
  obtain ⟨E, hE, hFE, hEU⟩ := exists_clopen_between hF hUopen hFU
  have h1 : (νφ F).toReal ≤ (νφ (clopen μ E hE)).toReal :=
    ENNReal.toReal_mono (measure_ne_top νφ _) (measure_mono hFE)
  have h2 : (νφ (clopen μ E hE)).toReal = φ (lpInd μ E hE) := stoneMeasure_clopen φ hφ E hE
  have h3 : (νψ (clopen μ E hE)).toReal = ψ (lpInd μ E hE) := stoneMeasure_clopen ψ hψ E hE
  have h4 : (νψ (clopen μ E hE)).toReal ≤ (νψ U).toReal :=
    ENNReal.toReal_mono (measure_ne_top νψ _) (measure_mono hEU)
  have h5 : (νψ U).toReal < (νφ F).toReal / (2 * (C + 1)) := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hU_lt
    rwa [ENNReal.toReal_ofReal (le_of_lt hε)] at this
  have h6 : φ (lpInd μ E hE) ≤ C * ψ (lpInd μ E hE) := hle _ (lpNonneg_lpInd E hE)
  have h7 : C * ψ (lpInd μ E hE) ≤ (C + 1) * ((νφ F).toReal / (2 * (C + 1))) := by
    have hψnn : 0 ≤ ψ (lpInd μ E hE) := hψ _ (lpNonneg_lpInd E hE)
    have hlt' : ψ (lpInd μ E hE) ≤ (νφ F).toReal / (2 * (C + 1)) := by linarith
    calc C * ψ (lpInd μ E hE) ≤ (C + 1) * ψ (lpInd μ E hE) :=
          mul_le_mul_of_nonneg_right (by linarith) hψnn
      _ ≤ (C + 1) * ((νφ F).toReal / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hlt' (by linarith)
  have h8 : (C + 1) * ((νφ F).toReal / (2 * (C + 1))) = (νφ F).toReal / 2 := by
    field_simp [show C + 1 ≠ 0 by linarith]
  linarith

end StoneEmbedding

section UniformAbsCont

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform inner regularity of `(stoneMeasure (absFunc (f n)))` on every open set `U ⊆ StonePt μ`. -/
private lemma uniform_regular_on_open
    (f : ℕ → (LpInf μ →L[ℝ] ℝ))
    (hf_ws : ∀ x : LpInf μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {U : Set (StonePt μ)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Set Ω) (hE : MeasurableSet E), clopen μ E hE ⊆ U ∧
      ∀ n : ℕ, (stoneMeasure (absFunc (f n)) (fun _ => absFunc_nonneg (f n))
        (U \ clopen μ E hE)).toReal < ε := by
  let _ : MeasurableSpace (StonePt μ) := borel (StonePt μ)
  have _ : BorelSpace (StonePt μ) := ⟨rfl⟩
  let ν : ℕ → Measure (StonePt μ) :=
    fun n => RealRMK.rieszMeasure (toPosLin (absFunc (f n)) (fun _ => absFunc_nonneg (f n)))
  by_contra hno
  push Not at hno
  -- Inductively pick pairwise disjoint basic clopen sets `clopen (E k) ⊆ U` with `ν (n_k) (clopen (E k)) ≥ ε / 2`.
  have hstep : ∀ (H : Set Ω) (hH : MeasurableSet H), clopen μ H hH ⊆ U →
      ∃ (E : Set Ω) (hE : MeasurableSet E) (n : ℕ),
        clopen μ E hE ⊆ U ∧ Disjoint (clopen μ E hE) (clopen μ H hH) ∧
        ε / 2 ≤ (ν n (clopen μ E hE)).toReal := by
    intro H hH hHU
    obtain ⟨n, hn⟩ := hno H hH hHU
    let V : Set (StonePt μ) := U \ clopen μ H hH
    have hVopen : IsOpen V := hU.sdiff (isClopen_clopen μ H hH).1
    obtain ⟨F, hFV, hFcomp, hFdiff⟩ :=
      hVopen.measurableSet.exists_isCompact_sdiff_lt (μ := ν n) (measure_ne_top (ν n) V)
        (ENNReal.ofReal_pos.mpr (show 0 < ε / 2 by linarith)).ne'
    obtain ⟨E, hE, hFE, hEV⟩ := exists_clopen_between hFcomp hVopen hFV
    have hVsplit : ν n V = ν n F + ν n (V \ F) := by
      rw [← measure_union disjoint_sdiff_self_right (hVopen.measurableSet.diff hFcomp.measurableSet),
        Set.union_sdiff_cancel hFV]
    have hFge : ε / 2 ≤ (ν n F).toReal := by
      have hsum : (ν n V).toReal = (ν n F).toReal + (ν n (V \ F)).toReal := by
        rw [hVsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hdiff_lt : (ν n (V \ F)).toReal < ε / 2 := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hFdiff
        rwa [ENNReal.toReal_ofReal (by linarith)] at this
      have hn' : ε ≤ (ν n V).toReal := hn
      linarith
    have hEge : ε / 2 ≤ (ν n (clopen μ E hE)).toReal :=
      le_trans hFge (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hFE))
    refine ⟨E, hE, n, hEV.trans Set.sdiff_subset, ?_, hEge⟩
    rw [Set.disjoint_left]
    intro p hpE hpH
    exact (hEV hpE).2 hpH
  let Acc := { p : (Set Ω × Set Ω) × ℕ //
    ∃ (hE : MeasurableSet p.1.1) (hH : MeasurableSet p.1.2),
      clopen μ p.1.2 hH ⊆ U ∧ clopen μ p.1.1 hE ⊆ clopen μ p.1.2 hH ∧
      ε / 2 ≤ (ν p.2 (clopen μ p.1.1 hE)).toReal }
  let acc0 : Acc :=
    let h := hstep ∅ MeasurableSet.empty (by simp [clopen_empty])
    let E := Classical.choose h
    let h1 := Classical.choose_spec h
    let hE := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let n := Classical.choose h2
    let h3 := Classical.choose_spec h2
    ⟨((E, E), n), hE, hE, h3.1, Subset.rfl, h3.2.2⟩
  let accStep : Acc → Acc := fun prev =>
    let hEprev := Classical.choose prev.2
    let h1p := Classical.choose_spec prev.2
    let hHprev := Classical.choose h1p
    let h2p := Classical.choose_spec h1p
    let h := hstep prev.1.1.2 hHprev h2p.1
    let E := Classical.choose h
    let h1 := Classical.choose_spec h
    let hE := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let n := Classical.choose h2
    let h3 := Classical.choose_spec h2
    ⟨((E, prev.1.1.2 ∪ E), n), hE, hHprev.union hE,
      by rw [clopen_union μ hHprev hE]; exact Set.union_subset h2p.1 h3.1,
      by rw [clopen_union μ hHprev hE]; exact Set.subset_union_right,
      h3.2.2⟩
  let seq : ℕ → Acc := Nat.rec acc0 (fun _ prev => accStep prev)
  let Eraw : ℕ → Set Ω := fun k => (seq k).1.1.1
  let Hraw : ℕ → Set Ω := fun k => (seq k).1.1.2
  let nseq : ℕ → ℕ := fun k => (seq k).1.2
  have hEraw : ∀ k, MeasurableSet (Eraw k) := fun k => Classical.choose (seq k).2
  have hHraw : ∀ k, MeasurableSet (Hraw k) := fun k => Classical.choose (Classical.choose_spec (seq k).2)
  have hHmono : ∀ {j k}, j ≤ k → clopen μ (Hraw j) (hHraw j) ⊆ clopen μ (Hraw k) (hHraw k) := by
    intro j k hjk
    induction hjk with
    | refl => exact Subset.rfl
    | step _ ih =>
      refine ih.trans ?_
      rename_i m _
      have hHm : Hraw (m + 1) = Hraw m ∪ Eraw (m + 1) := rfl
      rw [clopen_congr μ (hHraw (m + 1)) ((hHraw m).union (hEraw (m + 1))) hHm,
        clopen_union μ (hHraw m) (hEraw (m + 1))]
      exact Set.subset_union_left
  have hE_in_H : ∀ k, clopen μ (Eraw k) (hEraw k) ⊆ clopen μ (Hraw k) (hHraw k) := fun k =>
    (Classical.choose_spec (Classical.choose_spec (seq k).2)).2.1
  have hE_disj_prev : ∀ k, Disjoint (clopen μ (Eraw (k + 1)) (hEraw (k + 1)))
      (clopen μ (Hraw k) (hHraw k)) := fun k => by
    have h2p := Classical.choose_spec (Classical.choose_spec (seq k).2)
    have h := hstep (seq k).1.1.2 (hHraw k) h2p.1
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1
  have hclopen_disj : Pairwise (Disjoint on fun k => clopen μ (Eraw k) (hEraw k)) := by
    intro i j hij
    change Disjoint (clopen μ (Eraw i) (hEraw i)) (clopen μ (Eraw j) (hEraw j))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hsub := (hE_in_H i).trans (hHmono (Nat.lt_succ_iff.mp hlt))
      exact (hE_disj_prev m).symm.mono_left hsub
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hsub := (hE_in_H j).trans (hHmono (Nat.lt_succ_iff.mp hgt))
      exact (hE_disj_prev m).mono_right hsub
  let Edisj : ℕ → Set Ω := fun k => Eraw k \ ⋃ j ∈ Finset.range k, Eraw j
  have hEdisj_ms : ∀ k, MeasurableSet (Edisj k) := fun k =>
    (hEraw k).diff (Finset.measurableSet_biUnion (Finset.range k) fun j _ => hEraw j)
  have hEdisj_pw : Pairwise (Disjoint on Edisj) := by
    intro i j hij
    change Disjoint (Edisj i) (Edisj j)
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hωj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hωi.1⟩)
    · exact hωi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hgt, hωj.1⟩)
  have hEdisj_ae : ∀ k, μ (symmDiff (Edisj k) (Eraw k)) = 0 := by
    intro k
    apply measure_eq_zero_of_clopen_empty ((hEdisj_ms k).symmDiff (hEraw k))
    have hsd : symmDiff (Edisj k) (Eraw k) = Eraw k ∩ ⋃ j ∈ Finset.range k, Eraw j := by
      ext ω
      simp only [Edisj, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hms_u : MeasurableSet (⋃ j ∈ Finset.range k, Eraw j) :=
      Finset.measurableSet_biUnion (Finset.range k) fun j _ => hEraw j
    rw [clopen_congr μ ((hEdisj_ms k).symmDiff (hEraw k)) ((hEraw k).inter hms_u) hsd,
      clopen_inter μ (hEraw k) hms_u, clopen_biUnion_finset μ (Finset.range k) Eraw hEraw]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp1, j, hjk, hp2⟩
    exact Set.disjoint_left.mp (hclopen_disj (ne_of_gt hjk)) hp1 hp2
  obtain ⟨K, hK⟩ := uniform_exhaustive_of_weakStar_tendsto_zero f hf_ws Edisj hEdisj_ms hEdisj_pw
    (ε / 2) (by linarith)
  have hlt := hK K le_rfl (nseq K)
  rw [var_eq_of_ae_eq (f (nseq K)) (hEdisj_ms K) (hEraw K) (hEdisj_ae K)] at hlt
  have hge : ε / 2 ≤ (ν (nseq K) (clopen μ (Eraw K) (hEraw K))).toReal :=
    (Classical.choose_spec (Classical.choose_spec (seq K).2)).2.2
  have heq_var : (ν (nseq K) (clopen μ (Eraw K) (hEraw K))).toReal =
      var (f (nseq K)) (Eraw K) (hEraw K) := by
    rw [← absFunc_lpInd_eq_var]
    exact stoneMeasure_clopen (absFunc (f (nseq K))) (fun _ => absFunc_nonneg (f (nseq K)))
      (Eraw K) (hEraw K)
  linarith

/-- Uniform absolute continuity of `(f n)` with respect to `controlFunc f`:
`∀ ε > 0, ∃ δ > 0, λ(1_E) < δ → ∀ n, var (f n) E < ε`. -/
theorem uniform_absCont_of_weakStar_tendsto_zero
    (f : ℕ → (LpInf μ →L[ℝ] ℝ))
    (hf_ws : ∀ x : LpInf μ, Tendsto (fun n => f n x) atTop (nhds 0))
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ n, ‖f n‖ ≤ M) :
    ∀ ε > 0, ∃ δ > 0, ∀ (E : Set Ω) (hE : MeasurableSet E),
      controlFunc f hM hfM (lpInd μ E hE) < δ → ∀ n : ℕ, var (f n) E hE < ε := by
  let _ : MeasurableSpace (StonePt μ) := borel (StonePt μ)
  have _ : BorelSpace (StonePt μ) := ⟨rfl⟩
  let lam := controlFunc f hM hfM
  have hlam_nn : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x := fun _ => controlFunc_nonneg f hM hfM
  let ν : ℕ → Measure (StonePt μ) :=
    fun n => RealRMK.rieszMeasure (toPosLin (absFunc (f n)) (fun _ => absFunc_nonneg (f n)))
  let νlam : Measure (StonePt μ) := RealRMK.rieszMeasure (toPosLin lam hlam_nn)
  intro ε hε
  by_contra hno
  push Not at hno
  have hpick : ∀ k : ℕ, ∃ (A : Set Ω) (hA : MeasurableSet A) (n : ℕ),
      lam (lpInd μ A hA) < (4 : ℝ)⁻¹ ^ (k + 1) ∧ ε ≤ var (f n) A hA := by
    intro k
    obtain ⟨A, hA, hlt, n, hge⟩ := hno ((4 : ℝ)⁻¹ ^ (k + 1)) (by positivity)
    exact ⟨A, hA, n, hlt, hge⟩
  choose A hA nk hlam_lt hvar_ge using hpick
  let U : ℕ → Set (StonePt μ) := fun k => clopen μ (A k) (hA k)
  let W : ℕ → Set (StonePt μ) := fun m => ⋃ k : ℕ, U (m + k)
  have hW_open : ∀ m, IsOpen (W m) := fun m =>
    isOpen_iUnion fun k => (isClopen_clopen μ (A (m + k)) (hA (m + k))).2
  have hW_lam_le : ∀ m, νlam (W m) ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := by
    intro m
    calc νlam (W m)
        ≤ ∑' k : ℕ, νlam (U (m + k)) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + k + 1)) := by
          apply ENNReal.tsum_le_tsum
          intro k
          have hcl : (νlam (U (m + k))).toReal = lam (lpInd μ (A (m + k)) (hA (m + k))) :=
            stoneMeasure_clopen lam hlam_nn (A (m + k)) (hA (m + k))
          rw [← ENNReal.ofReal_toReal (measure_ne_top νlam _), hcl]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hlam_lt (m + k)))
      _ = ENNReal.ofReal (∑' k : ℕ, (4 : ℝ)⁻¹ ^ (m + k + 1)) := by
          have hsum : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ (m + k + 1)) := by
            have hg : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ k) :=
              summable_geometric_of_lt_one (by norm_num) (by norm_num)
            have : (fun k : ℕ => (4 : ℝ)⁻¹ ^ (m + k + 1)) =
                fun k => (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ k := by
              ext k; rw [← pow_add]; ring_nf
            rw [this]
            exact hg.mul_left _
          exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
      _ ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := by
          apply ENNReal.ofReal_le_ofReal
          have hg := tsum_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
          have hval : (∑' k : ℕ, (4 : ℝ)⁻¹ ^ (m + k + 1)) =
              (4 : ℝ)⁻¹ ^ (m + 1) * (∑' k : ℕ, (4 : ℝ)⁻¹ ^ k) := by
            rw [← tsum_mul_left]
            congr 1; ext k; rw [← pow_add]; ring_nf
          rw [hval, hg, pow_succ]
          have hpow : 0 ≤ (4 : ℝ)⁻¹ ^ m := by positivity
          have : (4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ = 1 / 3 := by norm_num
          nlinarith
  -- Apply uniform regularity to each `W m` with `ε / (4 * 2^{m+1})` to get clopen `C m ⊆ W m`.
  have hreg : ∀ m : ℕ, ∃ (Cm : Set Ω) (hCm : MeasurableSet Cm),
      clopen μ Cm hCm ⊆ W m ∧
      ∀ n : ℕ, (ν n (W m \ clopen μ Cm hCm)).toReal < ε / (4 * (2 : ℝ) ^ (m + 1)) :=
    fun m => uniform_regular_on_open f hf_ws (hW_open m) (by positivity)
  choose Cm hCm hCm_sub hCm_err using hreg
  let C : ℕ → Set (StonePt μ) := fun m => clopen μ (Cm m) (hCm m)
  let D : ℕ → Set (StonePt μ) := fun m => ⋂ j ∈ Finset.range (m + 1), C j
  let Dinf : Set (StonePt μ) := ⋂ m : ℕ, D m
  have hD_closed : ∀ m, IsClosed (D m) := fun m =>
    isClosed_biInter fun j _ => (isClopen_clopen μ (Cm j) (hCm j)).1
  have hDinf_closed : IsClosed Dinf := isClosed_iInter hD_closed
  have hDinf_compact : IsCompact Dinf := hDinf_closed.isCompact
  have hD_lam_zero : νlam Dinf = 0 := by
    have hle_all : ∀ m : ℕ, νlam Dinf ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) := fun m => by
      have hsub1 : Dinf ⊆ D m := Set.iInter_subset D m
      have hsub2 : D m ⊆ C m := Set.biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact le_trans (measure_mono (hsub1.trans (hsub2.trans (hCm_sub m)))) (hW_lam_le m)
    have hfin : νlam Dinf ≠ ⊤ := measure_ne_top νlam Dinf
    have htr : (νlam Dinf).toReal = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      have hlim : Tendsto (fun m : ℕ => (4 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact ge_of_tendsto hlim (Eventually.of_forall fun m => by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_all m)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h)
    rcases (ENNReal.toReal_eq_zero_iff (νlam Dinf)).mp htr with h0 | htop
    · exact h0
    · exact absurd htop hfin
  have hD_null : ∀ n : ℕ, ν n Dinf = 0 := fun n =>
    stoneMeasure_null_of_le (fun _ => absFunc_nonneg (f n)) hlam_nn (by positivity)
      (fun _ => absFunc_le_controlFunc f hM hfM n) hDinf_compact hD_lam_zero
  -- For each `m`, `ν (nk m) (D m) ≥ (3/4) ε`.
  have hD_ge : ∀ m : ℕ, 3 * ε / 4 ≤ (ν (nk m) (D m)).toReal := by
    intro m
    have hU_in_W : U m ⊆ W m := Set.subset_iUnion_of_subset 0 (by simp [U])
    have hW_ge : ε ≤ (ν (nk m) (W m)).toReal := by
      have h1 : (ν (nk m) (U m)).toReal = var (f (nk m)) (A m) (hA m) := by
        rw [← absFunc_lpInd_eq_var]
        exact stoneMeasure_clopen (absFunc (f (nk m))) (fun _ => absFunc_nonneg (f (nk m)))
          (A m) (hA m)
      calc ε ≤ var (f (nk m)) (A m) (hA m) := hvar_ge m
        _ = (ν (nk m) (U m)).toReal := h1.symm
        _ ≤ (ν (nk m) (W m)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hU_in_W)
    have hW_diff_sub : W m \ D m ⊆ ⋃ j ∈ Finset.range (m + 1), (W j \ C j) := by
      intro p hp
      simp only [Set.mem_sdiff, D, Set.mem_iInter, Finset.mem_range, not_forall] at hp
      rcases hp.2 with ⟨j, hjm, hpCj⟩
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjm, ?_, hpCj⟩
      have hWm_sub_Wj : W m ⊆ W j := by
        intro q hq
        rcases Set.mem_iUnion.mp hq with ⟨r, hr⟩
        refine Set.mem_iUnion.mpr ⟨(m - j) + r, ?_⟩
        have heq : j + ((m - j) + r) = m + r := by omega
        rwa [heq]
      exact hWm_sub_Wj hp.1
    have hW_diff_le : (ν (nk m) (W m \ D m)).toReal ≤ ε / 4 := by
      have h1 : ν (nk m) (W m \ D m) ≤ ∑ j ∈ Finset.range (m + 1), ν (nk m) (W j \ C j) :=
        le_trans (measure_mono hW_diff_sub) (measure_biUnion_finset_le _ _)
      have h2 : (ν (nk m) (W m \ D m)).toReal ≤
          ∑ j ∈ Finset.range (m + 1), (ν (nk m) (W j \ C j)).toReal := by
        have hfin_sum : (∑ j ∈ Finset.range (m + 1), ν (nk m) (W j \ C j)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top _ _
        calc (ν (nk m) (W m \ D m)).toReal
            ≤ (∑ j ∈ Finset.range (m + 1), ν (nk m) (W j \ C j)).toReal :=
              ENNReal.toReal_mono hfin_sum h1
          _ = ∑ j ∈ Finset.range (m + 1), (ν (nk m) (W j \ C j)).toReal :=
              ENNReal.toReal_sum fun j _ => measure_ne_top _ _
      calc (ν (nk m) (W m \ D m)).toReal
          ≤ ∑ j ∈ Finset.range (m + 1), (ν (nk m) (W j \ C j)).toReal := h2
        _ ≤ ∑ j ∈ Finset.range (m + 1), ε / (4 * (2 : ℝ) ^ (j + 1)) :=
            Finset.sum_le_sum fun j _ => le_of_lt (hCm_err j (nk m))
        _ = (ε / 8) * ∑ j ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_succ, one_div, inv_pow]
            ring
        _ ≤ (ε / 8) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hg := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) (m + 1)
            rw [hg]
            have hdiv : ((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1) =
                2 * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by ring
            rw [hdiv]
            have hpow : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
            linarith
        _ = ε / 4 := by ring
    have hD_sub_W : D m ⊆ W m :=
      (Set.biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hCm_sub m)
    have hsplit : ν (nk m) (W m) = ν (nk m) (D m) + ν (nk m) (W m \ D m) := by
      rw [← measure_union disjoint_sdiff_self_right ((hW_open m).measurableSet.diff (hD_closed m).measurableSet),
        Set.union_sdiff_cancel hD_sub_W]
    have hsplit_r : (ν (nk m) (W m)).toReal =
        (ν (nk m) (D m)).toReal + (ν (nk m) (W m \ D m)).toReal := by
      rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  -- Apply uniform regularity to the open set `Dinfᶜ = ⋃ m, (D m)ᶜ` with `ε / 4`!
  obtain ⟨H, hH, hHsub, hHerr⟩ := uniform_regular_on_open f hf_ws hDinf_closed.isOpen_compl
    (ε := ε / 4) (by linarith)
  have hHcomp : IsCompact (clopen μ H hH) := (isClopen_clopen μ H hH).1.isCompact
  have hHcov : clopen μ H hH ⊆ ⋃ m : ℕ, (D m)ᶜ := by
    intro p hp
    have h1 : p ∈ Dinfᶜ := hHsub hp
    simpa [Dinf] using h1
  obtain ⟨s, hs⟩ := hHcomp.elim_finite_subcover (fun m => (D m)ᶜ)
    (fun m => (hD_closed m).isOpen_compl) hHcov
  let M0 : ℕ := s.sup id
  have hH_in_DM : clopen μ H hH ⊆ (D M0)ᶜ := by
    intro p hp
    rcases Set.mem_iUnion₂.mp (hs hp) with ⟨j, hjs, hpj⟩
    have hjM : j ≤ M0 := Finset.le_sup (f := id) hjs
    intro hpM
    apply hpj
    simp only [D, Set.mem_iInter, Finset.mem_range] at hpM ⊢
    intro r hr
    exact hpM r (by omega)
  have hDM_sub : D M0 \ Dinf ⊆ Dinfᶜ \ clopen μ H hH := by
    intro p ⟨hpM, hpnot⟩
    refine ⟨hpnot, fun hpH => hH_in_DM hpH hpM⟩
  have hDM_le : (ν (nk M0) (D M0)).toReal < ε / 4 := by
    have hsplit : ν (nk M0) (D M0) = ν (nk M0) Dinf + ν (nk M0) (D M0 \ Dinf) := by
      rw [← measure_union disjoint_sdiff_self_right
        ((hD_closed M0).measurableSet.diff hDinf_closed.measurableSet),
        Set.union_sdiff_cancel (Set.iInter_subset D M0)]
    rw [hsplit, hD_null (nk M0), zero_add]
    calc (ν (nk M0) (D M0 \ Dinf)).toReal
        ≤ (ν (nk M0) (Dinfᶜ \ clopen μ H hH)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hDM_sub)
      _ < ε / 4 := hHerr (nk M0)
  linarith [hD_ge M0]

end UniformAbsCont

end MO161475

-- ===== MO161475/HilbertRiesz.lean =====
namespace MO161475

section HilbertRiesz

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Multiplication-by-density map `J_lam : L^∞(μ) →L[ℝ] (L^∞(μ))*` defined by `(J y) x = lam (y · x)`. -/
def mulDual (lam : LpInf μ →L[ℝ] ℝ) (y : LpInf μ) : LpInf μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => lam (lpMul y x)
      map_add' := fun x₁ x₂ => by rw [lpMul_add_right, map_add]
      map_smul' := fun c x => by simp [lpMul_smul_right, map_smul] }
    (‖lam‖ * ‖y‖) (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |lam (lpMul y x)|
          ≤ ‖lam‖ * ‖lpMul y x‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm lam (lpMul y x)
        _ ≤ ‖lam‖ * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_lpMul_le y x) (norm_nonneg lam)
        _ = ‖lam‖ * ‖y‖ * ‖x‖ := by ring)

lemma mulDual_apply (lam : LpInf μ →L[ℝ] ℝ) (y x : LpInf μ) :
    mulDual lam y x = lam (lpMul y x) := rfl

lemma mulDual_add (lam : LpInf μ →L[ℝ] ℝ) (y₁ y₂ : LpInf μ) :
    mulDual lam (y₁ + y₂) = mulDual lam y₁ + mulDual lam y₂ := by
  ext x
  simp [mulDual_apply, lpMul_add_left, map_add]

lemma mulDual_smul (lam : LpInf μ →L[ℝ] ℝ) (c : ℝ) (y : LpInf μ) :
    mulDual lam (c • y) = c • mulDual lam y := by
  ext x
  simp [mulDual_apply, lpMul_smul_left, map_smul]

lemma norm_mulDual_eq (lam : LpInf μ →L[ℝ] ℝ) (hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x)
    (y : LpInf μ) : ‖mulDual lam y‖ = lam (lpAbs y) := by
  have hlam_mono : ∀ {a b : LpInf μ}, lpLe a b → lam a ≤ lam b := by
    intro a b hab
    have h := hlam (b - a) (lpLe_iff_lpNonneg_sub.mp hab)
    rw [map_sub] at h
    linarith
  have hlam_abs : ∀ z : LpInf μ, |lam z| ≤ lam (lpAbs z) := by
    intro z
    have h1 : lpLe z (lpAbs z) := by
      filter_upwards [lpAbs_coeFn z] with ω hω
      rw [hω]; exact le_abs_self _
    have h2 : lpLe (-lpAbs z) z := by
      filter_upwards [Lp.coeFn_neg (lpAbs z), lpAbs_coeFn z] with ω hneg hω
      simp only [Pi.neg_apply] at hneg
      rw [hneg, hω]; linarith [neg_abs_le (z ω)]
    rw [abs_le]
    exact ⟨by have := hlam_mono h2; rwa [map_neg] at this, hlam_mono h1⟩
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (hlam _ (lpNonneg_lpAbs y))
    intro x
    rw [Real.norm_eq_abs, mulDual_apply]
    have hle : lpLe (lpAbs (lpMul y x)) (‖x‖ • lpAbs y) := by
      filter_upwards [lpAbs_coeFn (lpMul y x), lpMul_coeFn y x,
        Lp.coeFn_smul ‖x‖ (lpAbs y), lpAbs_coeFn y, lp_ae_abs_le_norm x]
        with ω ha hm hsm hay hax
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [ha, hm, hsm, hay, abs_mul, mul_comm ‖x‖]
      exact mul_le_mul_of_nonneg_left hax (abs_nonneg _)
    calc |lam (lpMul y x)|
        ≤ lam (lpAbs (lpMul y x)) := hlam_abs _
      _ ≤ lam (‖x‖ • lpAbs y) := hlam_mono hle
      _ = lam (lpAbs y) * ‖x‖ := by rw [map_smul, smul_eq_mul, mul_comm]
  · have h := ContinuousLinearMap.le_opNorm (mulDual lam y) (lpSign y)
    rw [mulDual_apply, lpMul_lpSign, Real.norm_eq_abs] at h
    calc lam (lpAbs y) ≤ |lam (lpAbs y)| := le_abs_self _
      _ ≤ ‖mulDual lam y‖ * ‖lpSign y‖ := h
      _ ≤ ‖mulDual lam y‖ * 1 := mul_le_mul_of_nonneg_left (norm_lpSign_le y) (norm_nonneg _)
      _ = ‖mulDual lam y‖ := mul_one _

lemma var_mulDual_eq (lam : LpInf μ →L[ℝ] ℝ) (hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x)
    (y : LpInf μ) (E : Set Ω) (hE : MeasurableSet E) :
    var (mulDual lam y) E hE = lam (lpAbs (lpRestr μ E hE y)) := by
  have heq : dualRestr E hE (mulDual lam y) = mulDual lam (lpRestr μ E hE y) := by
    ext x
    rw [dualRestr_apply, mulDual_apply, mulDual_apply, lpRestr_apply, lpRestr_apply,
      ← lpMul_assoc, lpMul_comm y (lpInd μ E hE), lpMul_assoc]
  rw [var, heq, norm_mulDual_eq lam hlam]

/-- Wrapper carrying the `L^2(lam)` pre-Hilbert structure with zero diamond against `LpInf μ`. -/
structure L2Pre (μ : Measure Ω) (lam : LpInf μ →L[ℝ] ℝ) where
  val : LpInf μ

namespace L2Pre

variable {lam : LpInf μ →L[ℝ] ℝ}

instance : Zero (L2Pre μ lam) := ⟨⟨0⟩⟩
instance : Add (L2Pre μ lam) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (L2Pre μ lam) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (L2Pre μ lam) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (L2Pre μ lam) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (L2Pre μ lam) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℝ (L2Pre μ lam) := ⟨fun c x => ⟨c • x.val⟩⟩

private lemma ext_val {x y : L2Pre μ lam} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (L2Pre μ lam) where
  add_assoc a b c := ext_val (add_assoc a.val b.val c.val)
  zero_add a := ext_val (zero_add a.val)
  add_zero a := ext_val (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := ext_val (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ext_val (neg_add_cancel a.val)
  add_comm a b := ext_val (add_comm a.val b.val)

instance : Module ℝ (L2Pre μ lam) where
  one_smul a := ext_val (one_smul ℝ a.val)
  mul_smul r s a := ext_val (mul_smul r s a.val)
  smul_zero r := ext_val (smul_zero r)
  smul_add r a b := ext_val (smul_add r a.val b.val)
  add_smul r s a := ext_val (add_smul r s a.val)
  zero_smul a := ext_val (zero_smul ℝ a.val)

/-- Pre-inner-product core `⟨x, y⟩_lam = lam (x · y)`. -/
abbrev core (lam : LpInf μ →L[ℝ] ℝ) (hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x) :
    PreInnerProductSpace.Core ℝ (L2Pre μ lam) where
  inner x y := lam (lpMul x.val y.val)
  conj_inner_symm x y := by simp [lpMul_comm]
  re_inner_nonneg x := hlam (lpMul x.val x.val) (lpNonneg_lpMul_self x.val)
  add_left x y z := by
    change lam (lpMul (x.val + y.val) z.val) = lam (lpMul x.val z.val) + lam (lpMul y.val z.val)
    rw [lpMul_add_left, map_add]
  smul_left x y r := by
    change lam (lpMul (r • x.val) y.val) = r * lam (lpMul x.val y.val)
    rw [lpMul_smul_left, map_smul, smul_eq_mul]

end L2Pre

/-- Continuous linear map `mulDualMap lam : L^∞(μ) →L[ℝ] (L^∞(μ))*`. -/
def mulDualMap (lam : LpInf μ →L[ℝ] ℝ) : LpInf μ →L[ℝ] (LpInf μ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := mulDual lam
      map_add' := mulDual_add lam
      map_smul' := fun c y => by simp [mulDual_smul] }
    ‖lam‖ (fun y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg lam) (norm_nonneg y))
      intro x
      rw [Real.norm_eq_abs, mulDual_apply]
      calc |lam (lpMul y x)|
          ≤ ‖lam‖ * ‖lpMul y x‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm lam (lpMul y x)
        _ ≤ ‖lam‖ * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_lpMul_le y x) (norm_nonneg lam)
        _ = ‖lam‖ * ‖y‖ * ‖x‖ := by ring)

/-- Von Neumann Hilbert-space Riesz–Radon–Nikodym density approximation:
if `|φ x| ≤ C * lam(|x|)` for all `x ∈ L^∞(μ)`, then for every `ε > 0` there exists `y ∈ L^∞(μ)`
with `‖φ - mulDual lam y‖ < ε`. -/
theorem exists_mulDual_approx
    (lam : LpInf μ →L[ℝ] ℝ) (hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x)
    (φ : LpInf μ →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ x : LpInf μ, |φ x| ≤ C * lam (lpAbs x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : LpInf μ, ‖φ - mulDual lam y‖ < ε := by
  let core := L2Pre.core lam hlam
  let _ : SeminormedAddCommGroup (L2Pre μ lam) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (L2Pre μ lam) _ _ _ core
  let _ : InnerProductSpace ℝ (L2Pre μ lam) := InnerProductSpace.ofCore core
  let H := UniformSpace.Completion (L2Pre μ lam)
  let ι : L2Pre μ lam → H := UniformSpace.Completion.coe'
  have hlam1_nn : 0 ≤ lam (lpOne μ) := hlam _ (by
    filter_upwards [lpOne_coeFn (μ := μ)] with ω hω; rw [hω]; norm_num)
  have hnorm_sq : ∀ x : LpInf μ, ‖(⟨x⟩ : L2Pre μ lam)‖ ^ 2 = lam (lpMul x x) := fun x => by
    have h := @real_inner_self_eq_norm_sq (L2Pre μ lam) _ _ ⟨x⟩
    exact h.symm
  have hlam_abs_le : ∀ x : LpInf μ, lam (lpAbs x) ≤ Real.sqrt (lam (lpOne μ)) * ‖(⟨x⟩ : L2Pre μ lam)‖ := by
    intro x
    have hcs := real_inner_le_norm (⟨lpOne μ⟩ : L2Pre μ lam) (⟨lpAbs x⟩ : L2Pre μ lam)
    have hinner : inner ℝ (⟨lpOne μ⟩ : L2Pre μ lam) (⟨lpAbs x⟩ : L2Pre μ lam) = lam (lpAbs x) := by
      change lam (lpMul (lpOne μ) (lpAbs x)) = lam (lpAbs x)
      rw [lpMul_one_left]
    have hnorm1 : ‖(⟨lpOne μ⟩ : L2Pre μ lam)‖ = Real.sqrt (lam (lpOne μ)) := by
      have hsq : ‖(⟨lpOne μ⟩ : L2Pre μ lam)‖ ^ 2 = lam (lpOne μ) := by
        rw [hnorm_sq, lpMul_one_left]
      have hnn := norm_nonneg (⟨lpOne μ⟩ : L2Pre μ lam)
      rw [← Real.sqrt_sq hnn, hsq]
    have hnormx : ‖(⟨lpAbs x⟩ : L2Pre μ lam)‖ = ‖(⟨x⟩ : L2Pre μ lam)‖ := by
      have hmul : lpMul (lpAbs x) (lpAbs x) = lpMul x x := by
        apply lp_ext_ae
        filter_upwards [lpMul_coeFn (lpAbs x) (lpAbs x), lpAbs_coeFn x, lpMul_coeFn x x]
          with ω h1 h2 h3
        rw [h1, h2, h3, abs_mul_abs_self]
      have hsq : ‖(⟨lpAbs x⟩ : L2Pre μ lam)‖ ^ 2 = ‖(⟨x⟩ : L2Pre μ lam)‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq, hmul]
      nlinarith [norm_nonneg (⟨lpAbs x⟩ : L2Pre μ lam), norm_nonneg (⟨x⟩ : L2Pre μ lam)]
    rw [hinner, hnorm1, hnormx] at hcs
    exact hcs
  let φPre : L2Pre μ lam →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x => φ x.val
        map_add' := fun x y => map_add φ x.val y.val
        map_smul' := fun c x => by
          change φ (c • x.val) = c * φ x.val
          rw [map_smul, smul_eq_mul] }
      (C * Real.sqrt (lam (lpOne μ))) (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |φ x.val| ≤ C * lam (lpAbs x.val) := hdom x.val
          _ ≤ C * (Real.sqrt (lam (lpOne μ)) * ‖x‖) :=
              mul_le_mul_of_nonneg_left (hlam_abs_le x.val) hC
          _ = C * Real.sqrt (lam (lpOne μ)) * ‖x‖ := by ring)
  have hdense : DenseRange (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H) :=
    UniformSpace.Completion.denseRange_coe
  have hisom : IsUniformInducing (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H) :=
    UniformSpace.Completion.isUniformInducing_coe _
  let φExt : H →L[ℝ] ℝ := φPre.extend (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H)
  let z : H := (InnerProductSpace.toDual ℝ H).symm φExt
  have hz_eq : ∀ x : LpInf μ, inner ℝ z (ι ⟨x⟩) = φ x := by
    intro x
    have h1 : inner ℝ z (ι ⟨x⟩) = φExt (ι ⟨x⟩) := by
      simp [z, InnerProductSpace.toDual_symm_apply]
    have h2 : φExt (ι ⟨x⟩) = φPre ⟨x⟩ :=
      ContinuousLinearMap.extend_eq φPre hdense hisom ⟨x⟩
    exact h1.trans h2
  have hη : 0 < ε / (2 * (Real.sqrt (lam (lpOne μ)) + 1)) := by positivity
  obtain ⟨_, ⟨yPre, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    (UniformSpace.Completion.denseRange_coe z) (ε / (2 * (Real.sqrt (lam (lpOne μ)) + 1))) hη
  refine ⟨yPre.val, ?_⟩
  have hle : ‖φ - mulDual lam yPre.val‖ ≤ ‖z - ι yPre‖ * Real.sqrt (lam (lpOne μ)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    intro x
    rw [Real.norm_eq_abs, sub_apply, mulDual_apply]
    have hinner_diff : φ x - lam (lpMul yPre.val x) = inner ℝ (z - ι yPre) (ι ⟨x⟩) := by
      rw [inner_sub_left, hz_eq x, UniformSpace.Completion.inner_coe]
      rfl
    have hnorm_x : ‖ι ⟨x⟩‖ ≤ Real.sqrt (lam (lpOne μ)) * ‖x‖ := by
      rw [UniformSpace.Completion.norm_coe]
      have hsq : ‖(⟨x⟩ : L2Pre μ lam)‖ ^ 2 ≤ lam (lpOne μ) * ‖x‖ ^ 2 := by
        rw [hnorm_sq]
        have hle2 : lpLe (lpMul x x) ((‖x‖ ^ 2) • lpOne μ) := by
          filter_upwards [lpMul_coeFn x x, Lp.coeFn_smul (‖x‖ ^ 2) (lpOne μ),
            lpOne_coeFn (μ := μ), lp_ae_abs_le_norm x] with ω hm hsm h1 hax
          simp only [Pi.smul_apply, smul_eq_mul] at hsm
          rw [hm, hsm, h1, mul_one]
          have hsq' : x ω * x ω = |x ω| * |x ω| := (abs_mul_abs_self _).symm
          rw [hsq', sq]
          exact mul_le_mul hax hax (abs_nonneg _) (norm_nonneg x)
        have hm := hlam ((‖x‖ ^ 2) • lpOne μ - lpMul x x) (lpLe_iff_lpNonneg_sub.mp hle2)
        rw [map_sub, map_smul, smul_eq_mul] at hm
        linarith
      have h1 : 0 ≤ ‖(⟨x⟩ : L2Pre μ lam)‖ := norm_nonneg _
      have h2 : 0 ≤ Real.sqrt (lam (lpOne μ)) * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
      have hsq2 : (Real.sqrt (lam (lpOne μ)) * ‖x‖) ^ 2 = lam (lpOne μ) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam1_nn]
      nlinarith
    rw [hinner_diff]
    calc |inner ℝ (z - ι yPre) (ι ⟨x⟩)|
        ≤ ‖z - ι yPre‖ * ‖ι ⟨x⟩‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z - ι yPre‖ * (Real.sqrt (lam (lpOne μ)) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hnorm_x (norm_nonneg _)
      _ = ‖z - ι yPre‖ * Real.sqrt (lam (lpOne μ)) * ‖x‖ := by ring
  have hdist_lt : ‖z - ι yPre‖ < ε / (2 * (Real.sqrt (lam (lpOne μ)) + 1)) := by
    simpa [dist_eq_norm] using hy_dist
  have hprod_lt : ‖z - ι yPre‖ * Real.sqrt (lam (lpOne μ)) < ε := by
    calc ‖z - ι yPre‖ * Real.sqrt (lam (lpOne μ))
        ≤ ‖z - ι yPre‖ * (Real.sqrt (lam (lpOne μ)) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (Real.sqrt (lam (lpOne μ)) + 1))) * (Real.sqrt (lam (lpOne μ)) + 1) :=
          mul_lt_mul_of_pos_right hdist_lt (by positivity)
      _ = ε / 2 := by
          field_simp [show Real.sqrt (lam (lpOne μ)) + 1 ≠ 0 by positivity]
      _ < ε := by linarith
  linarith

/-- Truncated second-dual Riesz approximation:
given `Φ : (L^∞(μ))* →L[ℝ] ℝ`, `C = ‖Φ‖`, and any `η > 0`, there exists `z̃ ∈ L^∞(μ)` with
`‖z̃‖ ≤ C` such that for every `y ∈ L^∞(μ)` and every `T ≥ 0`,
`|Φ (mulDual lam y) - (mulDual lam y) z̃| ≤ η * T * √(lam 1) + 2 * C * lam (|lpRestr E_T y|)`
where `y = y_bdd + y_tail` with `‖y_bdd‖ ≤ T`!
We package the clean direct form for ANY decomposition `y = y₁ + y₂`. -/
theorem exists_truncated_bidual_approx
    (lam : LpInf μ →L[ℝ] ℝ) (hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x)
    (Φ : (LpInf μ →L[ℝ] ℝ) →L[ℝ] ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ zT : LpInf μ, ‖zT‖ ≤ ‖Φ‖ ∧
      ∀ (y₁ y₂ : LpInf μ),
        |Φ (mulDual lam (y₁ + y₂)) - mulDual lam (y₁ + y₂) zT| ≤
          η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖ + 2 * ‖Φ‖ * lam (lpAbs y₂) := by
  let core := L2Pre.core lam hlam
  let _ : SeminormedAddCommGroup (L2Pre μ lam) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (L2Pre μ lam) _ _ _ core
  let _ : InnerProductSpace ℝ (L2Pre μ lam) := InnerProductSpace.ofCore core
  let H := UniformSpace.Completion (L2Pre μ lam)
  let ι : L2Pre μ lam → H := UniformSpace.Completion.coe'
  let C : ℝ := ‖Φ‖
  have hC : 0 ≤ C := norm_nonneg Φ
  have hlam1_nn : 0 ≤ lam (lpOne μ) := hlam _ (by
    filter_upwards [lpOne_coeFn (μ := μ)] with ω hω; rw [hω]; norm_num)
  have hnorm_sq : ∀ x : LpInf μ, ‖(⟨x⟩ : L2Pre μ lam)‖ ^ 2 = lam (lpMul x x) := fun x => by
    have h := @real_inner_self_eq_norm_sq (L2Pre μ lam) _ _ ⟨x⟩
    exact h.symm
  have hlam_abs_le : ∀ x : LpInf μ, lam (lpAbs x) ≤ Real.sqrt (lam (lpOne μ)) * ‖(⟨x⟩ : L2Pre μ lam)‖ := by
    intro x
    have hcs := real_inner_le_norm (⟨lpOne μ⟩ : L2Pre μ lam) (⟨lpAbs x⟩ : L2Pre μ lam)
    have hinner : inner ℝ (⟨lpOne μ⟩ : L2Pre μ lam) (⟨lpAbs x⟩ : L2Pre μ lam) = lam (lpAbs x) := by
      change lam (lpMul (lpOne μ) (lpAbs x)) = lam (lpAbs x)
      rw [lpMul_one_left]
    have hnorm1 : ‖(⟨lpOne μ⟩ : L2Pre μ lam)‖ = Real.sqrt (lam (lpOne μ)) := by
      have hsq : ‖(⟨lpOne μ⟩ : L2Pre μ lam)‖ ^ 2 = lam (lpOne μ) := by
        rw [hnorm_sq, lpMul_one_left]
      have hnn := norm_nonneg (⟨lpOne μ⟩ : L2Pre μ lam)
      rw [← Real.sqrt_sq hnn, hsq]
    have hnormx : ‖(⟨lpAbs x⟩ : L2Pre μ lam)‖ = ‖(⟨x⟩ : L2Pre μ lam)‖ := by
      have hmul : lpMul (lpAbs x) (lpAbs x) = lpMul x x := by
        apply lp_ext_ae
        filter_upwards [lpMul_coeFn (lpAbs x) (lpAbs x), lpAbs_coeFn x, lpMul_coeFn x x]
          with ω h1 h2 h3
        rw [h1, h2, h3, abs_mul_abs_self]
      have hsq : ‖(⟨lpAbs x⟩ : L2Pre μ lam)‖ ^ 2 = ‖(⟨x⟩ : L2Pre μ lam)‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq, hmul]
      nlinarith [norm_nonneg (⟨lpAbs x⟩ : L2Pre μ lam), norm_nonneg (⟨x⟩ : L2Pre μ lam)]
    rw [hinner, hnorm1, hnormx] at hcs
    exact hcs
  have hψ_bound : ∀ y : LpInf μ, |Φ (mulDual lam y)| ≤ C * lam (lpAbs y) := fun y => by
    calc |Φ (mulDual lam y)|
        ≤ C * ‖mulDual lam y‖ := by
          simpa [C, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm Φ (mulDual lam y)
      _ = C * lam (lpAbs y) := by rw [norm_mulDual_eq lam hlam]
  let ψPre : L2Pre μ lam →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y => Φ (mulDual lam y.val)
        map_add' := fun y₁ y₂ => by
          change Φ (mulDual lam (y₁.val + y₂.val)) = _
          rw [mulDual_add, map_add]
        map_smul' := fun r y => by
          change Φ (mulDual lam (r • y.val)) = _
          rw [mulDual_smul, map_smul]; simp }
      (C * Real.sqrt (lam (lpOne μ))) (fun y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |Φ (mulDual lam y.val)| ≤ C * lam (lpAbs y.val) := hψ_bound y.val
          _ ≤ C * (Real.sqrt (lam (lpOne μ)) * ‖y‖) :=
              mul_le_mul_of_nonneg_left (hlam_abs_le y.val) hC
          _ = C * Real.sqrt (lam (lpOne μ)) * ‖y‖ := by ring)
  have hdense : DenseRange (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H) :=
    UniformSpace.Completion.denseRange_coe
  have hisom : IsUniformInducing (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H) :=
    UniformSpace.Completion.isUniformInducing_coe _
  let ψExt : H →L[ℝ] ℝ := ψPre.extend (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H)
  let z : H := (InnerProductSpace.toDual ℝ H).symm ψExt
  have hz_eq : ∀ y : LpInf μ, inner ℝ z (ι ⟨y⟩) = Φ (mulDual lam y) := by
    intro y
    have h1 : inner ℝ z (ι ⟨y⟩) = ψExt (ι ⟨y⟩) := by
      simp [z, InnerProductSpace.toDual_symm_apply]
    have h2 : ψExt (ι ⟨y⟩) = ψPre ⟨y⟩ :=
      ContinuousLinearMap.extend_eq ψPre hdense hisom ⟨y⟩
    exact h1.trans h2
  obtain ⟨_, ⟨wPre, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp
    (UniformSpace.Completion.denseRange_coe z) η hη
  let w : LpInf μ := wPre.val
  let zT : LpInf μ := lpTrunc C hC w
  have hzT_norm : ‖zT‖ ≤ C := norm_lpTrunc_le C hC w
  have hzT_dist : ‖z - ι ⟨zT⟩‖ ≤ η := by
    have hw_lt : ‖z - ι ⟨w⟩‖ < η := by simpa [w, dist_eq_norm] using hw_dist
    have hdiff_sq : ‖z - ι ⟨w⟩‖ ^ 2 - ‖z - ι ⟨zT⟩‖ ^ 2 =
        ‖ι ⟨w - zT⟩‖ ^ 2 + 2 * inner ℝ (ι ⟨w - zT⟩) (ι ⟨zT⟩ - z) := by
      have hdecomp : z - ι ⟨w⟩ = (z - ι ⟨zT⟩) - ι ⟨w - zT⟩ := by
        have hsub : ι ⟨w - zT⟩ = ι ⟨w⟩ - ι ⟨zT⟩ := by
          change (UniformSpace.Completion.toComplL : L2Pre μ lam →L[ℝ] H) (⟨w⟩ - ⟨zT⟩) = _
          exact map_sub _ _ _
        rw [hsub]; abel
      rw [hdecomp, norm_sub_sq_real]
      have hsym : inner ℝ (z - ι ⟨zT⟩) (ι ⟨w - zT⟩) = -inner ℝ (ι ⟨w - zT⟩) (ι ⟨zT⟩ - z) := by
        rw [real_inner_comm, show z - ι ⟨zT⟩ = -(ι ⟨zT⟩ - z) by abel, inner_neg_right]
      rw [hsym]
      ring
    have hcross_nn : 0 ≤ inner ℝ (ι ⟨w - zT⟩) (ι ⟨zT⟩ - z) := by
      have hcomm : inner ℝ (ι ⟨w - zT⟩) z = Φ (mulDual lam (w - zT)) := by
        rw [real_inner_comm]
        exact hz_eq (w - zT)
      rw [inner_sub_right, UniformSpace.Completion.inner_coe, hcomm]
      have h1 : inner ℝ (⟨w - zT⟩ : L2Pre μ lam) (⟨zT⟩ : L2Pre μ lam) =
          C * lam (lpAbs (w - zT)) := by
        change lam (lpMul (w - zT) zT) = C * lam (lpAbs (w - zT))
        rw [lpMul_sub_lpTrunc C hC w, map_smul, smul_eq_mul]
      rw [h1]
      have h2 := hψ_bound (w - zT)
      linarith [(abs_le.mp h2).2]
    have hsq_le : ‖z - ι ⟨zT⟩‖ ^ 2 ≤ ‖z - ι ⟨w⟩‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ι ⟨w - zT⟩‖]
    have hle : ‖z - ι ⟨zT⟩‖ ≤ ‖z - ι ⟨w⟩‖ := by
      nlinarith [norm_nonneg (z - ι ⟨zT⟩), norm_nonneg (z - ι ⟨w⟩)]
    exact le_trans hle (le_of_lt hw_lt)
  refine ⟨zT, hzT_norm, fun y₁ y₂ => ?_⟩
  rw [mulDual_add, map_add, add_apply]
  have hsplit : (Φ (mulDual lam y₁) + Φ (mulDual lam y₂)) -
      (mulDual lam y₁ zT + mulDual lam y₂ zT) =
      (Φ (mulDual lam y₁) - mulDual lam y₁ zT) + (Φ (mulDual lam y₂) - mulDual lam y₂ zT) := by
    ring
  rw [hsplit]
  have hpart1 : |Φ (mulDual lam y₁) - mulDual lam y₁ zT| ≤
      η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖ := by
    have heq1 : Φ (mulDual lam y₁) - mulDual lam y₁ zT = inner ℝ (z - ι ⟨zT⟩) (ι ⟨y₁⟩) := by
      rw [inner_sub_left, hz_eq y₁, UniformSpace.Completion.inner_coe]
      change Φ (mulDual lam y₁) - lam (lpMul y₁ zT) = Φ (mulDual lam y₁) - lam (lpMul zT y₁)
      rw [lpMul_comm]
    have hnorm_y1 : ‖ι ⟨y₁⟩‖ ≤ Real.sqrt (lam (lpOne μ)) * ‖y₁‖ := by
      rw [UniformSpace.Completion.norm_coe]
      have hsq : ‖(⟨y₁⟩ : L2Pre μ lam)‖ ^ 2 ≤ lam (lpOne μ) * ‖y₁‖ ^ 2 := by
        rw [hnorm_sq]
        have hle2 : lpLe (lpMul y₁ y₁) ((‖y₁‖ ^ 2) • lpOne μ) := by
          filter_upwards [lpMul_coeFn y₁ y₁, Lp.coeFn_smul (‖y₁‖ ^ 2) (lpOne μ),
            lpOne_coeFn (μ := μ), lp_ae_abs_le_norm y₁] with ω hm hsm h1 hay
          simp only [Pi.smul_apply, smul_eq_mul] at hsm
          rw [hm, hsm, h1, mul_one]
          have hsq' : y₁ ω * y₁ ω = |y₁ ω| * |y₁ ω| := (abs_mul_abs_self _).symm
          rw [hsq', sq]
          exact mul_le_mul hay hay (abs_nonneg _) (norm_nonneg y₁)
        have hm := hlam ((‖y₁‖ ^ 2) • lpOne μ - lpMul y₁ y₁) (lpLe_iff_lpNonneg_sub.mp hle2)
        rw [map_sub, map_smul, smul_eq_mul] at hm
        linarith
      have h1 : 0 ≤ ‖(⟨y₁⟩ : L2Pre μ lam)‖ := norm_nonneg _
      have h2 : 0 ≤ Real.sqrt (lam (lpOne μ)) * ‖y₁‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y₁)
      have hsq2 : (Real.sqrt (lam (lpOne μ)) * ‖y₁‖) ^ 2 = lam (lpOne μ) * ‖y₁‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlam1_nn]
      nlinarith
    rw [heq1]
    calc |inner ℝ (z - ι ⟨zT⟩) (ι ⟨y₁⟩)|
        ≤ ‖z - ι ⟨zT⟩‖ * ‖ι ⟨y₁⟩‖ := abs_real_inner_le_norm _ _
      _ ≤ η * (Real.sqrt (lam (lpOne μ)) * ‖y₁‖) :=
          mul_le_mul hzT_dist hnorm_y1 (norm_nonneg _) (le_of_lt hη)
      _ = η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖ := by ring
  have hpart2 : |Φ (mulDual lam y₂) - mulDual lam y₂ zT| ≤ 2 * C * lam (lpAbs y₂) := by
    have ha : |Φ (mulDual lam y₂)| ≤ C * lam (lpAbs y₂) := hψ_bound y₂
    have hb : |mulDual lam y₂ zT| ≤ C * lam (lpAbs y₂) := by
      calc |mulDual lam y₂ zT|
          ≤ ‖mulDual lam y₂‖ * ‖zT‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (mulDual lam y₂) zT
        _ = lam (lpAbs y₂) * ‖zT‖ := by rw [norm_mulDual_eq lam hlam]
        _ ≤ lam (lpAbs y₂) * C := mul_le_mul_of_nonneg_left hzT_norm (hlam _ (lpNonneg_lpAbs y₂))
        _ = C * lam (lpAbs y₂) := mul_comm _ _
    calc |Φ (mulDual lam y₂) - mulDual lam y₂ zT|
        ≤ |Φ (mulDual lam y₂)| + |mulDual lam y₂ zT| := abs_sub _ _
      _ ≤ C * lam (lpAbs y₂) + C * lam (lpAbs y₂) := add_le_add ha hb
      _ = 2 * C * lam (lpAbs y₂) := by ring
  calc |(Φ (mulDual lam y₁) - mulDual lam y₁ zT) + (Φ (mulDual lam y₂) - mulDual lam y₂ zT)|
      ≤ |Φ (mulDual lam y₁) - mulDual lam y₁ zT| + |Φ (mulDual lam y₂) - mulDual lam y₂ zT| :=
        abs_add_le _ _
    _ ≤ η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖ + 2 * C * lam (lpAbs y₂) :=
        add_le_add hpart1 hpart2

end HilbertRiesz

end MO161475

-- ===== MO161475/Main.lean =====
namespace MO161475

/-- Main Grothendieck property theorem for an arbitrary `L^∞(μ)` space. -/
theorem grothendieck_lpInf (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) :
    OMA.S_mo_161475.HasGrothendieckProperty (MeasureTheory.Lp ℝ ⊤ μ) := by
  intro f g hf Φ
  let d : ℕ → (LpInf μ →L[ℝ] ℝ) := fun n => f n - g
  have hd : ∀ x : LpInf μ, Tendsto (fun n => d n x) atTop (nhds 0) := by
    intro x
    have h := (hf x).sub (tendsto_const_nhds (x := g x))
    simpa [d, sub_apply] using h
  suffices hzero : Tendsto (fun n => Φ (d n)) atTop (nhds 0) by
    have hadd := hzero.add (tendsto_const_nhds (x := Φ g))
    rw [zero_add] at hadd
    refine hadd.congr fun n => ?_
    change Φ (f n - g) + Φ g = Φ (f n)
    rw [map_sub, sub_add_cancel]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hdM⟩ := uniform_norm_bound_of_weakStar_tendsto_zero d hd
  let lam := controlFunc d (le_of_lt hM) hdM
  have hlam : ∀ x : LpInf μ, lpNonneg x → 0 ≤ lam x := fun _ =>
    controlFunc_nonneg d (le_of_lt hM) hdM
  have hlam_mono : ∀ {a b : LpInf μ}, lpLe a b → lam a ≤ lam b := by
    intro a b hab
    have h := hlam (b - a) (lpLe_iff_lpNonneg_sub.mp hab)
    rw [map_sub] at h
    linarith
  let C : ℝ := ‖Φ‖ + 1
  have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg Φ]
  have hC_pos : 0 < C := by linarith
  have hΦ_le : ‖Φ‖ ≤ C := by dsimp [C]; linarith
  let ε₁ : ℝ := ε / (10 * C)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hAC⟩ :=
    uniform_absCont_of_weakStar_tendsto_zero d hd (le_of_lt hM) hdM ε₁ hε₁
  let T : ℝ := (M + ε₁ + 1) / δ
  have hT_pos : 0 < T := by positivity
  let η : ℝ := ε₁ / (T * (Real.sqrt (lam (lpOne μ)) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨zT, hzT_norm, hzT_approx⟩ := exists_truncated_bidual_approx lam hlam Φ hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hd zT)) (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hdn_dom : ∀ x : LpInf μ, |d n x| ≤ (2 : ℝ) ^ (n + 1) * lam (lpAbs x) := fun x =>
    le_trans (abs_apply_le_absFunc (d n) x)
      (absFunc_le_controlFunc d (le_of_lt hM) hdM n (lpNonneg_lpAbs x))
  obtain ⟨y, hy_close⟩ :=
    exists_mulDual_approx lam hlam (d n) (by positivity) hdn_dom hε₁
  let gy : Ω → ℝ := (Lp.aestronglyMeasurable y).mk (y : Ω → ℝ)
  have hgy_meas : Measurable gy := (Lp.aestronglyMeasurable y).measurable_mk
  have hgy_ae : (y : Ω → ℝ) =ᵐ[μ] gy := (Lp.aestronglyMeasurable y).ae_eq_mk
  let E : Set Ω := { ω : Ω | T < |gy ω| }
  have hE : MeasurableSet E := measurableSet_lt measurable_const hgy_meas.abs
  let y₁ : LpInf μ := lpRestr μ Eᶜ hE.compl y
  let y₂ : LpInf μ := lpRestr μ E hE y
  have hy_split : y₁ + y₂ = y := by
    have hu := lpRestr_union_disjoint Eᶜ E hE.compl hE disjoint_compl_left y
    have heq : lpRestr μ (Eᶜ ∪ E) (hE.compl.union hE) y = lpRestr μ Set.univ MeasurableSet.univ y :=
      lpRestr_eq_of_ae_eq (hE.compl.union hE) MeasurableSet.univ
        (by rw [Set.compl_union_self, symmDiff_self]; simp) y
    rw [← hu, heq, lpRestr_univ]
  have hy₁_norm : ‖y₁‖ ≤ T := by
    rw [lp_norm_le_iff (le_of_lt hT_pos)]
    filter_upwards [lpRestr_coeFn Eᶜ hE.compl y, hgy_ae] with ω hr hae
    rw [hr, hae]
    by_cases hmem : ω ∈ Eᶜ
    · have hle : |gy ω| ≤ T := by
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hmem
        exact hmem
      simp [Set.indicator_of_mem hmem, hle]
    · simp [Set.indicator_of_notMem hmem, le_of_lt hT_pos]
  have hmarkov : lpLe (T • lpInd μ E hE) (lpAbs y) := by
    filter_upwards [Lp.coeFn_smul T (lpInd μ E hE), lpInd_coeFn (μ := μ) E hE,
      lpAbs_coeFn y, hgy_ae] with ω hsm hEi ha hae
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hEi, ha, hae]
    by_cases hmem : ω ∈ E
    · have hgt : T < |gy ω| := hmem
      simp only [Set.indicator_of_mem hmem, mul_one]
      exact le_of_lt hgt
    · simp [Set.indicator_of_notMem hmem]
  have hJy_norm : ‖mulDual lam y‖ < M + ε₁ := by
    have htri : ‖mulDual lam y‖ ≤ ‖d n‖ + ‖d n - mulDual lam y‖ := by
      have heq : mulDual lam y = d n - (d n - mulDual lam y) := by abel
      calc ‖mulDual lam y‖ = ‖d n - (d n - mulDual lam y)‖ := congrArg norm heq
        _ ≤ ‖d n‖ + ‖d n - mulDual lam y‖ := norm_sub_le _ _
    linarith [hdM n]
  have hlamE_lt : lam (lpInd μ E hE) < δ := by
    have h1 : T * lam (lpInd μ E hE) ≤ lam (lpAbs y) := by
      have hm := hlam_mono hmarkov
      rwa [map_smul, smul_eq_mul] at hm
    rw [← norm_mulDual_eq lam hlam y] at h1
    have h2 : T * lam (lpInd μ E hE) < M + ε₁ := lt_of_le_of_lt h1 hJy_norm
    have hTδ : T * δ = M + ε₁ + 1 := by
      dsimp [T]
      field_simp [hδ.ne']
    have h3 : T * lam (lpInd μ E hE) < T * δ := by linarith
    exact lt_of_mul_lt_mul_left h3 (le_of_lt hT_pos)
  have hvar_dn : var (d n) E hE < ε₁ := hAC E hE hlamE_lt n
  have hlam_y2 : lam (lpAbs y₂) < 2 * ε₁ := by
    rw [← var_mulDual_eq lam hlam y E hE]
    have hsplit_dr : dualRestr E hE (mulDual lam y) =
        dualRestr E hE (d n) - dualRestr E hE (d n - mulDual lam y) := by
      ext x
      simp [dualRestr_apply, sub_apply]
    have hle : var (mulDual lam y) E hE ≤ var (d n) E hE + var (d n - mulDual lam y) E hE := by
      unfold var
      rw [hsplit_dr]
      exact norm_sub_le _ _
    have hle2 : var (d n - mulDual lam y) E hE ≤ ‖d n - mulDual lam y‖ :=
      var_le_norm _ E hE
    linarith
  have ht1 : |Φ (d n) - Φ (mulDual lam y)| ≤ C * ε₁ := by
    rw [← map_sub]
    calc |Φ (d n - mulDual lam y)|
        ≤ ‖Φ‖ * ‖d n - mulDual lam y‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm Φ (d n - mulDual lam y)
      _ ≤ C * ε₁ := mul_le_mul hΦ_le (le_of_lt hy_close) (norm_nonneg _) (le_of_lt hC_pos)
  have ht2 : |Φ (mulDual lam y) - mulDual lam y zT| ≤ ε₁ + 4 * C * ε₁ := by
    have ha := hzT_approx y₁ y₂
    rw [hy_split] at ha
    have hη_term : η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖ ≤ ε₁ := by
      calc η * Real.sqrt (lam (lpOne μ)) * ‖y₁‖
          ≤ η * (Real.sqrt (lam (lpOne μ)) + 1) * T := by
            apply mul_le_mul _ hy₁_norm (norm_nonneg y₁) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hη)
        _ = ε₁ := by
            dsimp [η]
            field_simp [hT_pos.ne', show Real.sqrt (lam (lpOne μ)) + 1 ≠ 0 by positivity]
    have h2nd : 2 * ‖Φ‖ * lam (lpAbs y₂) ≤ 4 * C * ε₁ := by
      have hnn : 0 ≤ lam (lpAbs y₂) := hlam _ (lpNonneg_lpAbs y₂)
      calc 2 * ‖Φ‖ * lam (lpAbs y₂)
          ≤ 2 * C * (2 * ε₁) := by
            apply mul_le_mul (by linarith) (le_of_lt hlam_y2) hnn (by linarith)
        _ = 4 * C * ε₁ := by ring
    linarith
  have ht3 : |mulDual lam y zT - d n zT| ≤ C * ε₁ := by
    have heq : mulDual lam y zT - d n zT = -(d n - mulDual lam y) zT := by
      simp [sub_apply]
    rw [heq, abs_neg]
    calc |(d n - mulDual lam y) zT|
        ≤ ‖d n - mulDual lam y‖ * ‖zT‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (d n - mulDual lam y) zT
      _ ≤ ε₁ * C := mul_le_mul (le_of_lt hy_close) (le_trans hzT_norm hΦ_le)
          (norm_nonneg zT) (le_of_lt hε₁)
      _ = C * ε₁ := mul_comm _ _
  have ht4 : |d n zT| < ε / 4 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero] at h
  have htotal : |Φ (d n)| ≤
      |Φ (d n) - Φ (mulDual lam y)| + |Φ (mulDual lam y) - mulDual lam y zT| +
      |mulDual lam y zT - d n zT| + |d n zT| := by
    have hdecomp : Φ (d n) =
        (Φ (d n) - Φ (mulDual lam y)) + (Φ (mulDual lam y) - mulDual lam y zT) +
        (mulDual lam y zT - d n zT) + d n zT := by ring
    conv_lhs => rw [hdecomp]
    calc |(Φ (d n) - Φ (mulDual lam y)) + (Φ (mulDual lam y) - mulDual lam y zT) +
            (mulDual lam y zT - d n zT) + d n zT|
        ≤ |(Φ (d n) - Φ (mulDual lam y)) + (Φ (mulDual lam y) - mulDual lam y zT) +
            (mulDual lam y zT - d n zT)| + |d n zT| := abs_add_le _ _
      _ ≤ |(Φ (d n) - Φ (mulDual lam y)) + (Φ (mulDual lam y) - mulDual lam y zT)| +
            |mulDual lam y zT - d n zT| + |d n zT| := by
          linarith [abs_add_le ((Φ (d n) - Φ (mulDual lam y)) +
            (Φ (mulDual lam y) - mulDual lam y zT)) (mulDual lam y zT - d n zT)]
      _ ≤ |Φ (d n) - Φ (mulDual lam y)| + |Φ (mulDual lam y) - mulDual lam y zT| +
            |mulDual lam y zT - d n zT| + |d n zT| := by
          linarith [abs_add_le (Φ (d n) - Φ (mulDual lam y))
            (Φ (mulDual lam y) - mulDual lam y zT)]
  have hCε₁ : C * ε₁ = ε / 10 := by
    dsimp [ε₁]
    field_simp [hC_pos.ne']
  have hε₁_le : ε₁ ≤ C * ε₁ := by
    calc ε₁ = 1 * ε₁ := (one_mul _).symm
      _ ≤ C * ε₁ := mul_le_mul_of_nonneg_right hC_ge1 (le_of_lt hε₁)
  linarith

end MO161475

theorem OMA.solution : type_of% @OMA.S_mo_161475.main :=
  MO161475.grothendieck_lpInf
