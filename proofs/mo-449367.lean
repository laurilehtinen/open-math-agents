import OMAStatements.S_mo_449367

/-!
# Disproof of `mo-449367`: no complete Kähler metric on the spherical shell in `ℂ²`

We refute `OMA.S_mo_449367.main` on the bounded open connected spherical shell
`Ω = {z ∈ ℂ² | 1 < |z₀|² + |z₁|² < 4}`.

For any smooth positive Hermitian Kähler metric `A` on `Ω`, the vector field
`v(z) = (A₀₀ + A₁₁) z - A z` satisfies `div_ℝ v = 2 Re (A₀₀ + A₁₁)` because the Kähler
condition cancels all first derivatives of `A`. Integrating the exact orthogonal
Hopf-coordinate divergence identity over `[r₁, r₂] × [0, π/2] × [0, 2π] × [0, 2π]`
gives `r₂⁴ F(r₂) - r₁⁴ F(r₁) = 2 ∫_{r₁}^{r₂} r³ (F(r) + G(r)) dr`, where `F` and `G` are
the normalized spherical averages of the tangential and radial quadratic forms of `A`.
Differentiating gives `r₂² F(r₂) - r₁² F(r₁) = 2 ∫_{r₁}^{r₂} r G(r) dr`, so
`∫_{r₁}^{3/2} G(r) dr ≤ (9/8) F(3/2)` uniformly as `r₁ → 1⁺`. By Cauchy-Schwarz and
Cantor intersection on the compact parameter box, some radial direction `u₀` has finite
total `A`-length down to radius `1`. The sequence `x_n = (1 + 1/(n+2)) u₀` is Cauchy in
the length metric, yet local uniform positivity of `A` around any limit `x* ∈ Ω` forces
`‖x_n - x*‖ → 0` and hence `|x*|² = 1`, contradicting `x* ∈ Ω`.
-/

namespace OMA.P_mo_449367

open scoped BigOperators ComplexConjugate Topology
open Filter MeasureTheory Set Real

abbrev S2 := OMA.S_mo_449367.Space 2
abbrev MC2 := OMA.S_mo_449367.MetricCoefficients 2
abbrev Box4 := (ℝ × ℝ) × (ℝ × ℝ)

def slab (a b : ℝ) : Set Box4 := {q | q.1.1 ∈ Icc a b}

/-! ## Section 0: Two tiny interval-integral helpers -/

private lemma swap_ii {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hint : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hint

private lemma contOn_ii {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    {s : Set X} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (s ×ˢ Icc c d)) :
    ContinuousOn (fun x => ∫ y in c..d, f x y) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let clamp : ℝ → ℝ := fun y => max c (min d y)
  have hcl_mem : ∀ y, clamp y ∈ Icc c d := fun y =>
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hcl_eq : ∀ y ∈ Icc c d, clamp y = y := fun y hy => by
    simp [clamp, min_eq_right hy.2, max_eq_right hy.1]
  have hcl_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hg_cont : Continuous (fun p : s × ℝ => f p.1.1 (clamp p.2)) :=
    hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (hcl_cont.comp continuous_snd)) (fun p => ⟨p.1.2, hcl_mem p.2⟩)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : s) (y : ℝ) => f x.1 (clamp y)) hg_cont c d
  refine hcont.congr fun x => intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hcd] at hy
  rw [hcl_eq y hy]

private lemma ii_zero_of_eq {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, f x = 0) :
    (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

private lemma cont_ii {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} {c d : ℝ}
    (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) :
    Continuous (fun x => ∫ y in c..d, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf c d

/-! ## Section 1: The spherical shell `Ω = {z ∈ ℂ² | 1 < |z|² < 4}` -/

noncomputable def normSq (x : S2) : ℝ :=
  (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2

def shellΩ : Set S2 :=
  {x : S2 | 1 < normSq x ∧ normSq x < 4}

private lemma continuous_normSq : Continuous normSq := by
  unfold normSq; fun_prop

private lemma normSq_smul_real (c : ℝ) (x : S2) :
    normSq ((c : ℂ) • x) = c ^ 2 * normSq x := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_sq_le_normSq (x : S2) : ‖x‖ ^ 2 ≤ normSq x := by
  rw [Pi.norm_def]
  have h0 : ‖x 0‖ ^ 2 = (x 0).re ^ 2 + (x 0).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : ‖x 1‖ ^ 2 = (x 1).re ^ 2 + (x 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  have hm : ((max ‖x 0‖₊ ‖x 1‖₊ : NNReal) : ℝ) = max ‖x 0‖ ‖x 1‖ := by
    simp [NNReal.coe_max]
  rw [hm]
  rcases max_cases ‖x 0‖ ‖x 1‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rw [h0]; unfold normSq; linarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  · rw [h1]; unfold normSq; linarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]

private lemma normSq_le_two_norm_sq (x : S2) : normSq x ≤ 2 * ‖x‖ ^ 2 := by
  have h0 : (x 0).re ^ 2 + (x 0).im ^ 2 = ‖x 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : (x 1).re ^ 2 + (x 1).im ^ 2 = ‖x 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hb0 : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
  have hb1 : ‖x 1‖ ≤ ‖x‖ := norm_le_pi_norm x 1
  unfold normSq
  nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]

private lemma shellΩ_isOpen : IsOpen shellΩ :=
  (isOpen_lt continuous_const continuous_normSq).inter
    (isOpen_lt continuous_normSq continuous_const)

private lemma shellΩ_isBounded : Bornology.IsBounded shellΩ := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := norm_sq_le_normSq x
  nlinarith [norm_nonneg x, hx.2]

private lemma normSq_exp_mul (c : ℂ) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * c).re ^ 2 +
    (Complex.exp ((θ : ℂ) * Complex.I) * c).im ^ 2 = c.re ^ 2 + c.im ^ 2 := by
  have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I θ
  have h2 : (Complex.exp ((θ : ℂ) * Complex.I) * c).re ^ 2 +
      (Complex.exp ((θ : ℂ) * Complex.I) * c).im ^ 2 =
      ‖Complex.exp ((θ : ℂ) * Complex.I) * c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h2, norm_mul, h1, one_mul, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_exp_I_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma joined_phase0 (a b : ℂ) (θ : ℝ)
    (h : 1 < a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 ∧
         a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 < 4) :
    JoinedIn shellΩ ![a, b] ![Complex.exp ((θ : ℂ) * Complex.I) * a, b] := by
  let γ : Path (![a, b] : S2) ![Complex.exp ((θ : ℂ) * Complex.I) * a, b] :=
    { toFun := fun t => ![Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * a, b]
      continuous_toFun := by
        apply continuous_pi; intro i; fin_cases i
        · dsimp; fun_prop
        · dsimp; exact continuous_const
      source' := by ext i; fin_cases i <;> simp
      target' := by ext i; fin_cases i <;> simp }
  refine ⟨γ, fun t => ?_⟩
  change 1 < normSq ![Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * a, b] ∧
    normSq ![Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * a, b] < 4
  have heq : normSq ![Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * a, b] =
      a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
    unfold normSq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [normSq_exp_mul]
  rw [heq]; exact h

private lemma joined_phase1 (a b : ℂ) (θ : ℝ)
    (h : 1 < a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 ∧
         a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 < 4) :
    JoinedIn shellΩ ![a, b] ![a, Complex.exp ((θ : ℂ) * Complex.I) * b] := by
  let γ : Path (![a, b] : S2) ![a, Complex.exp ((θ : ℂ) * Complex.I) * b] :=
    { toFun := fun t => ![a, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * b]
      continuous_toFun := by
        apply continuous_pi; intro i; fin_cases i
        · dsimp; exact continuous_const
        · dsimp; fun_prop
      source' := by ext i; fin_cases i <;> simp
      target' := by ext i; fin_cases i <;> simp }
  refine ⟨γ, fun t => ?_⟩
  change 1 < normSq ![a, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * b] ∧
    normSq ![a, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * b] < 4
  have heq : normSq ![a, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) * b] =
      a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
    unfold normSq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm := normSq_exp_mul b ((t : ℝ) * θ)
    linarith
  rw [heq]; exact h

private lemma exists_rot_to_nonneg (z : ℂ) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨-Complex.arg z, ?_⟩
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    calc Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z
        = Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by rw [hpolar]
      _ = (‖z‖ : ℂ) * (Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp ((((-Complex.arg z : ℝ) : ℂ) * Complex.I) +
            ((Complex.arg z : ℂ) * Complex.I)) := by rw [← Complex.exp_add]
      _ = (‖z‖ : ℂ) := by simp

private lemma shellΩ_isConnected : IsConnected shellΩ := by
  let x0 : S2 := ![(3 / 2 : ℂ), 0]
  have hx0 : x0 ∈ shellΩ := by
    show 1 < normSq x0 ∧ normSq x0 < 4
    unfold normSq; norm_num [x0]
  have hjoin : ∀ x ∈ shellΩ, JoinedIn shellΩ x x0 := by
    intro x hx
    have hns_pos : 0 < normSq x := by linarith [hx.1]
    set r : ℝ := Real.sqrt (normSq x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
    have hr_sq : r ^ 2 = normSq x := Real.sq_sqrt hns_pos.le
    have hr_gt : 1 < r := by nlinarith [hx.1]
    have hr_lt : r < 2 := by nlinarith [hx.2]
    let y : S2 := ((3 / (2 * r) : ℝ) : ℂ) • x
    have hrad : JoinedIn shellΩ x y := by
      let γ : Path x y :=
        { toFun := fun t => ((1 + (t : ℝ) * (3 / (2 * r) - 1) : ℝ) : ℂ) • x
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by dsimp [y]; congr 1; ring }
      refine ⟨γ, fun t => ?_⟩
      change 1 < normSq (((1 + (t : ℝ) * (3 / (2 * r) - 1) : ℝ) : ℂ) • x) ∧
        normSq (((1 + (t : ℝ) * (3 / (2 * r) - 1) : ℝ) : ℂ) • x) < 4
      rw [normSq_smul_real]
      set s : ℝ := (1 + (t : ℝ) * (3 / (2 * r) - 1)) * r
      have hs_eq : (1 + (t : ℝ) * (3 / (2 * r) - 1)) ^ 2 * normSq x = s ^ 2 := by
        rw [← hr_sq]; ring
      rw [hs_eq]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hs_lin : s = (1 - (t : ℝ)) * r + (t : ℝ) * (3 / 2) := by
        have hr0 : r ≠ 0 := hr_pos.ne'
        dsimp [s]; field_simp; ring
      have hs_gt : 1 < s := by rw [hs_lin]; nlinarith
      have hs_lt : s < 2 := by rw [hs_lin]; nlinarith
      constructor <;> nlinarith
    have hy_ns : (y 0).re ^ 2 + (y 0).im ^ 2 + (y 1).re ^ 2 + (y 1).im ^ 2 = 9 / 4 := by
      have := normSq_smul_real (3 / (2 * r)) x
      change normSq y = 9 / 4
      rw [this, ← hr_sq]
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp; ring
    have h94 : 1 < (9 : ℝ) / 4 ∧ (9 : ℝ) / 4 < 4 := by norm_num
    obtain ⟨θ0, hθ0⟩ := exists_rot_to_nonneg (y 0)
    obtain ⟨θ1, hθ1⟩ := exists_rot_to_nonneg (y 1)
    set r0 : ℝ := ‖y 0‖
    set r1 : ℝ := ‖y 1‖
    have hp0 : JoinedIn shellΩ y ![((r0 : ℝ) : ℂ), y 1] := by
      have h0 := joined_phase0 (y 0) (y 1) θ0 (by rw [hy_ns]; exact h94)
      have hyeq : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
      rw [hyeq, hθ0] at h0
      exact h0
    have hns0 : ((r0 : ℝ) : ℂ).re ^ 2 + ((r0 : ℝ) : ℂ).im ^ 2 +
        (y 1).re ^ 2 + (y 1).im ^ 2 = 9 / 4 := by
      have h0 : r0 ^ 2 = (y 0).re ^ 2 + (y 0).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith
    have hp1 : JoinedIn shellΩ ![((r0 : ℝ) : ℂ), y 1] ![((r0 : ℝ) : ℂ), ((r1 : ℝ) : ℂ)] := by
      have h1 := joined_phase1 ((r0 : ℝ) : ℂ) (y 1) θ1 (by rw [hns0]; exact h94)
      rw [hθ1] at h1
      exact h1
    have hr01 : r0 ^ 2 + r1 ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      have h0 : r0 ^ 2 = (y 0).re ^ 2 + (y 0).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1 : r1 ^ 2 = (y 1).re ^ 2 + (y 1).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      linarith
    have hcos_mem : r0 / (3 / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have : 0 ≤ r0 := norm_nonneg _; linarith
      · have : r0 ≤ 3 / 2 := by nlinarith [norm_nonneg (y 0), sq_nonneg r1]
        linarith
    set α : ℝ := Real.arccos (r0 / (3 / 2))
    have hcos_α : (3 / 2) * Real.cos α = r0 := by
      rw [Real.cos_arccos hcos_mem.1 hcos_mem.2]; ring
    have hsin_α : (3 / 2) * Real.sin α = r1 := by
      have hs_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      have hsq : ((3 / 2) * Real.sin α) ^ 2 = r1 ^ 2 := by
        have h1 : ((3 / 2) * Real.cos α) ^ 2 = r0 ^ 2 := by rw [hcos_α]
        nlinarith
      have h1_nn : 0 ≤ r1 := norm_nonneg _
      nlinarith
    have hp2 : JoinedIn shellΩ ![((r0 : ℝ) : ℂ), ((r1 : ℝ) : ℂ)] x0 := by
      let γ : Path (![((r0 : ℝ) : ℂ), ((r1 : ℝ) : ℂ)] : S2) x0 :=
        { toFun := fun t => ![(((3 / 2) * Real.cos ((1 - (t : ℝ)) * α) : ℝ) : ℂ),
            (((3 / 2) * Real.sin ((1 - (t : ℝ)) * α) : ℝ) : ℂ)]
          continuous_toFun := by
            apply continuous_pi; intro i; fin_cases i <;> (dsimp; fun_prop)
          source' := by ext i; fin_cases i <;> simp [hcos_α, hsin_α]
          target' := by ext i; fin_cases i <;> simp [x0] }
      refine ⟨γ, fun t => ?_⟩
      change 1 < normSq ![(((3 / 2) * Real.cos ((1 - (t : ℝ)) * α) : ℝ) : ℂ),
          (((3 / 2) * Real.sin ((1 - (t : ℝ)) * α) : ℝ) : ℂ)] ∧
        normSq ![(((3 / 2) * Real.cos ((1 - (t : ℝ)) * α) : ℝ) : ℂ),
          (((3 / 2) * Real.sin ((1 - (t : ℝ)) * α) : ℝ) : ℂ)] < 4
      have heq : normSq ![(((3 / 2) * Real.cos ((1 - (t : ℝ)) * α) : ℝ) : ℂ),
          (((3 / 2) * Real.sin ((1 - (t : ℝ)) * α) : ℝ) : ℂ)] = 9 / 4 := by
        unfold normSq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [Real.sin_sq_add_cos_sq ((1 - (t : ℝ)) * α)]
      rw [heq]; norm_num
    exact hrad.trans (hp0.trans (hp1.trans hp2))
  exact (show IsPathConnected shellΩ from ⟨x0, hx0, fun x hx => (hjoin x hx).symm⟩).isConnected

/-! ## Section 2: `partialZ` calculus and divergence of the Kähler vector field -/

private lemma partialZ_eq_fderiv {f : S2 → ℂ} {x : S2} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) :
    OMA.S_mo_449367.partialZ f x i =
      (fderiv ℝ f x (Pi.single i (1 : ℂ)) -
        Complex.I * fderiv ℝ f x (Pi.single i Complex.I)) / 2 := by
  have hd : ∀ v : ℂ,
      HasDerivAt (fun t : ℝ => f (x + Pi.single i ((t : ℂ) * v)))
        (fderiv ℝ f x (Pi.single i v)) 0 := by
    intro v
    have hlin : HasDerivAt (fun t : ℝ => x + Pi.single i ((t : ℂ) * v))
        (Pi.single i v) 0 := by
      rw [hasDerivAt_pi]; intro j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Pi.single_eq_same]
        have hre : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).ofReal_comp
        simpa using (hre.mul_const v).const_add (x j)
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hji]
        simpa using hasDerivAt_const (0 : ℝ) (x j)
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + Pi.single i (((0 : ℝ) : ℂ) * v)) := by
      simpa using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hlin
  unfold OMA.S_mo_449367.partialZ
  have h1 := hd 1
  simp only [mul_one] at h1
  rw [h1.deriv, (hd Complex.I).deriv]

private lemma partialZ_sub {f g : S2 → ℂ} {x : S2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    OMA.S_mo_449367.partialZ (fun y => f y - g y) x i =
      OMA.S_mo_449367.partialZ f x i - OMA.S_mo_449367.partialZ g x i := by
  have hsub : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [partialZ_eq_fderiv (f := fun y => f y - g y) (hf.sub hg) i,
      partialZ_eq_fderiv hf i, partialZ_eq_fderiv hg i, hsub]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma partialZ_mul {f g : S2 → ℂ} {x : S2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    OMA.S_mo_449367.partialZ (fun y => f y * g y) x i =
      OMA.S_mo_449367.partialZ f x i * g x + f x * OMA.S_mo_449367.partialZ g x i := by
  have hmul : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [partialZ_eq_fderiv (f := fun y => f y * g y) (hf.mul hg) i,
      partialZ_eq_fderiv hf i, partialZ_eq_fderiv hg i, hmul]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma partialZ_coord (x : S2) (i j : Fin 2) :
    OMA.S_mo_449367.partialZ (fun y : S2 => y j) x i = if i = j then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun y : S2 => y j) x :=
    (ContinuousLinearMap.proj j : S2 →L[ℝ] ℂ).differentiableAt
  have hf : fderiv ℝ (fun y : S2 => y j) x = (ContinuousLinearMap.proj j : S2 →L[ℝ] ℂ) :=
    (ContinuousLinearMap.proj j : S2 →L[ℝ] ℂ).fderiv
  rw [partialZ_eq_fderiv hd, hf]
  by_cases h : i = j
  · subst h
    simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, ite_true]
    rw [← sq, Complex.I_sq]; norm_num
  · simp [ContinuousLinearMap.proj_apply, h]

private def kahlerVec (A : MC2) (x : S2) : S2 :=
  ![A x 1 1 * x 0 - A x 0 1 * x 1, A x 0 0 * x 1 - A x 1 0 * x 0]

private def rDot (a b : S2) : ℝ :=
  (a 0).re * (b 0).re + (a 0).im * (b 0).im + (a 1).re * (b 1).re + (a 1).im * (b 1).im

private lemma rDot_comm (a b : S2) : rDot a b = rDot b a := by unfold rDot; ring
private lemma rDot_add_left (a b c : S2) : rDot (a + b) c = rDot a c + rDot b c := by
  unfold rDot; simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring
private lemma rDot_smul_left (t : ℝ) (a b : S2) : rDot (t • a) b = t * rDot a b := by
  unfold rDot; simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
private lemma rDot_add_right (a b c : S2) : rDot a (b + c) = rDot a b + rDot a c := by
  rw [rDot_comm, rDot_add_left, rDot_comm, rDot_comm c a]
private lemma rDot_smul_right (t : ℝ) (a b : S2) : rDot a (t • b) = t * rDot a b := by
  rw [rDot_comm, rDot_smul_left, rDot_comm]
private lemma rDot_neg_right (a b : S2) : rDot a (-b) = -rDot a b := by
  unfold rDot; simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im]; ring

private lemma kahlerVec_differentiableAt {A : MC2} {x : S2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ) (hx : x ∈ shellΩ) :
    DifferentiableAt ℝ (kahlerVec A) x := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x := fun i j =>
    ((hA i j).differentiableOn (by simp)).differentiableAt (shellΩ_isOpen.mem_nhds hx)
  have hc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : S2 => y j) x := fun j =>
    (ContinuousLinearMap.proj j : S2 →L[ℝ] ℂ).differentiableAt
  rw [differentiableAt_pi]
  intro i; fin_cases i
  · exact ((hd 1 1).mul (hc 0)).sub ((hd 0 1).mul (hc 1))
  · exact ((hd 0 0).mul (hc 1)).sub ((hd 1 0).mul (hc 0))

private lemma kahlerVec_contDiffOn {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ) :
    ContDiffOn ℝ ⊤ (kahlerVec A) shellΩ := by
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact ((hA 1 1).mul (contDiff_apply ℝ ℂ 0).contDiffOn).sub
      ((hA 0 1).mul (contDiff_apply ℝ ℂ 1).contDiffOn)
  · exact ((hA 0 0).mul (contDiff_apply ℝ ℂ 1).contDiffOn).sub
      ((hA 1 0).mul (contDiff_apply ℝ ℂ 0).contDiffOn)

private lemma div_kahlerVec {A : MC2} {x : S2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    (hk : ∀ x ∈ shellΩ, ∀ i j k : Fin 2,
      OMA.S_mo_449367.partialZ (fun y => A y k j) x i =
      OMA.S_mo_449367.partialZ (fun y => A y k i) x j)
    (hx : x ∈ shellΩ) :
    let L := fderiv ℝ (kahlerVec A) x
    rDot (L (Pi.single 0 1)) (Pi.single 0 1) +
    rDot (L (Pi.single 0 Complex.I)) (Pi.single 0 Complex.I) +
    rDot (L (Pi.single 1 1)) (Pi.single 1 1) +
    rDot (L (Pi.single 1 Complex.I)) (Pi.single 1 Complex.I) =
      2 * (A x 0 0 + A x 1 1).re := by
  have hdv := kahlerVec_differentiableAt hA hx
  have hdA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x := fun i j =>
    ((hA i j).differentiableOn (by simp)).differentiableAt (shellΩ_isOpen.mem_nhds hx)
  have hdc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : S2 => y j) x := fun j =>
    (ContinuousLinearMap.proj j : S2 →L[ℝ] ℂ).differentiableAt
  have hproj : ∀ (i : Fin 2) (v : S2),
      fderiv ℝ (kahlerVec A) x v i = fderiv ℝ (fun y => kahlerVec A y i) x v := by
    intro i v
    have heq := ((ContinuousLinearMap.proj i : S2 →L[ℝ] ℂ).hasFDerivAt.comp x hdv.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun M : S2 →L[ℝ] ℂ => M v) heq.symm
  have hpair : ∀ i : Fin 2,
      (fderiv ℝ (kahlerVec A) x (Pi.single i 1) i).re +
      (fderiv ℝ (kahlerVec A) x (Pi.single i Complex.I) i).im =
        2 * (OMA.S_mo_449367.partialZ (fun y => kahlerVec A y i) x i).re := by
    intro i
    have hdi : DifferentiableAt ℝ (fun y => kahlerVec A y i) x :=
      (ContinuousLinearMap.proj i : S2 →L[ℝ] ℂ).differentiableAt.comp x hdv
    rw [hproj i, hproj i, partialZ_eq_fderiv hdi i]
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add]
    ring
  have hlhs :
      rDot (fderiv ℝ (kahlerVec A) x (Pi.single 0 1)) (Pi.single 0 1) +
      rDot (fderiv ℝ (kahlerVec A) x (Pi.single 0 Complex.I)) (Pi.single 0 Complex.I) +
      rDot (fderiv ℝ (kahlerVec A) x (Pi.single 1 1)) (Pi.single 1 1) +
      rDot (fderiv ℝ (kahlerVec A) x (Pi.single 1 Complex.I)) (Pi.single 1 Complex.I) =
      2 * (OMA.S_mo_449367.partialZ (fun y => kahlerVec A y 0) x 0 +
           OMA.S_mo_449367.partialZ (fun y => kahlerVec A y 1) x 1).re := by
    have h0 := hpair 0; have h1 := hpair 1
    unfold rDot
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.add_re]
    linarith
  dsimp only
  rw [hlhs]
  have hp0 : OMA.S_mo_449367.partialZ (fun y => kahlerVec A y 0) x 0 =
      OMA.S_mo_449367.partialZ (fun y => A y 1 1) x 0 * x 0 + A x 1 1 -
      OMA.S_mo_449367.partialZ (fun y => A y 0 1) x 0 * x 1 := by
    have hsub := partialZ_sub (f := fun y => A y 1 1 * y 0) (g := fun y => A y 0 1 * y 1)
      ((hdA 1 1).mul (hdc 0)) ((hdA 0 1).mul (hdc 1)) (0 : Fin 2)
    have hm1 := partialZ_mul (f := fun y => A y 1 1) (g := fun y => y 0) (hdA 1 1) (hdc 0) (0 : Fin 2)
    have hm2 := partialZ_mul (f := fun y => A y 0 1) (g := fun y => y 1) (hdA 0 1) (hdc 1) (0 : Fin 2)
    have hkv0 : (fun y => kahlerVec A y 0) = fun y => A y 1 1 * y 0 - A y 0 1 * y 1 := by
      ext y; rfl
    rw [hkv0, hsub, hm1, hm2, partialZ_coord, partialZ_coord]; simp
  have hp1 : OMA.S_mo_449367.partialZ (fun y => kahlerVec A y 1) x 1 =
      OMA.S_mo_449367.partialZ (fun y => A y 0 0) x 1 * x 1 + A x 0 0 -
      OMA.S_mo_449367.partialZ (fun y => A y 1 0) x 1 * x 0 := by
    have hsub := partialZ_sub (f := fun y => A y 0 0 * y 1) (g := fun y => A y 1 0 * y 0)
      ((hdA 0 0).mul (hdc 1)) ((hdA 1 0).mul (hdc 0)) (1 : Fin 2)
    have hm1 := partialZ_mul (f := fun y => A y 0 0) (g := fun y => y 1) (hdA 0 0) (hdc 1) (1 : Fin 2)
    have hm2 := partialZ_mul (f := fun y => A y 1 0) (g := fun y => y 0) (hdA 1 0) (hdc 0) (1 : Fin 2)
    have hkv1 : (fun y => kahlerVec A y 1) = fun y => A y 0 0 * y 1 - A y 1 0 * y 0 := by
      ext y; rfl
    rw [hkv1, hsub, hm1, hm2, partialZ_coord, partialZ_coord]; simp
  rw [hp0, hp1, hk x hx 0 1 0, hk x hx 1 0 1]
  congr 1; ring

/-! ## Section 3: Hopf coordinates and exact orthogonal divergence identity -/

private noncomputable def eu (θ φ ψ : ℝ) : S2 :=
  ![((Real.cos θ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I),
    ((Real.sin θ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)]

private noncomputable def ew (θ φ ψ : ℝ) : S2 :=
  ![-((Real.sin θ : ℝ) : ℂ) * Complex.exp (-(ψ : ℂ) * Complex.I),
    ((Real.cos θ : ℝ) : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)]

private noncomputable def et (θ φ ψ : ℝ) : S2 :=
  ![-((Real.sin θ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I),
    ((Real.cos θ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)]

private noncomputable def ep (φ : ℝ) : S2 :=
  ![Complex.I * Complex.exp ((φ : ℂ) * Complex.I), 0]

private noncomputable def es (ψ : ℝ) : S2 :=
  ![0, Complex.I * Complex.exp ((ψ : ℂ) * Complex.I)]

private noncomputable def hopf (r θ φ ψ : ℝ) : S2 :=
  (r : ℂ) • eu θ φ ψ

private lemma eu_normSq (θ φ ψ : ℝ) : normSq (eu θ φ ψ) = 1 := by
  unfold normSq eu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_exp_I_eq,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ]

private lemma hopf_mem_shellΩ {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (θ φ ψ : ℝ) :
    hopf r θ φ ψ ∈ shellΩ := by
  show 1 < normSq (hopf r θ φ ψ) ∧ normSq (hopf r θ φ ψ) < 4
  unfold hopf
  rw [normSq_smul_real, eu_normSq, mul_one]
  constructor <;> nlinarith

private lemma rDot_kahlerVec_eu (A : MC2) (r θ φ ψ : ℝ) :
    rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) =
      r * OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) := by
  unfold rDot kahlerVec OMA.S_mo_449367.formValue hopf eu ew
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    show -(ψ : ℂ) * Complex.I = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_exp_I_eq, Real.cos_neg, Real.sin_neg,
    Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_ofReal, map_mul, map_neg, Complex.conj_re, Complex.conj_im]
  ring

private lemma formValue_eu_add_ew (A : MC2) (z : S2) (θ φ ψ : ℝ) :
    OMA.S_mo_449367.formValue (A z) (eu θ φ ψ) +
    OMA.S_mo_449367.formValue (A z) (ew θ φ ψ) = (A z 0 0 + A z 1 1).re := by
  unfold OMA.S_mo_449367.formValue eu ew
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show -(ψ : ℂ) * Complex.I = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_exp_I_eq, Real.cos_neg, Real.sin_neg,
    Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_ofReal, map_mul, map_neg, Complex.conj_re, Complex.conj_im]
  ring_nf
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
      show Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ]]
  ring

private lemma trace_onb_eq (L : S2 →L[ℝ] S2) (θ φ ψ : ℝ) :
    rDot (L (eu θ φ ψ)) (eu θ φ ψ) + rDot (L (et θ φ ψ)) (et θ φ ψ) +
    rDot (L (ep φ)) (ep φ) + rDot (L (es ψ)) (es ψ) =
    rDot (L (Pi.single 0 1)) (Pi.single 0 1) +
    rDot (L (Pi.single 0 Complex.I)) (Pi.single 0 Complex.I) +
    rDot (L (Pi.single 1 1)) (Pi.single 1 1) +
    rDot (L (Pi.single 1 Complex.I)) (Pi.single 1 Complex.I) := by
  let e0 : S2 := Pi.single 0 1
  let e0i : S2 := Pi.single 0 Complex.I
  let e1 : S2 := Pi.single 1 1
  let e1i : S2 := Pi.single 1 Complex.I
  have hexp : ∀ b : S2,
      b = (b 0).re • e0 + (b 0).im • e0i + (b 1).re • e1 + (b 1).im • e1i := by
    intro b; ext i; fin_cases i
    · apply Complex.ext <;> simp [e0, e0i, e1, e1i]
    · apply Complex.ext <;> simp [e0, e0i, e1, e1i]
  have hbil : ∀ b : S2,
      rDot (L b) b =
        (b 0).re * (b 0).re * rDot (L e0) e0 + (b 0).re * (b 0).im * rDot (L e0) e0i +
        (b 0).re * (b 1).re * rDot (L e0) e1 + (b 0).re * (b 1).im * rDot (L e0) e1i +
        (b 0).im * (b 0).re * rDot (L e0i) e0 + (b 0).im * (b 0).im * rDot (L e0i) e0i +
        (b 0).im * (b 1).re * rDot (L e0i) e1 + (b 0).im * (b 1).im * rDot (L e0i) e1i +
        (b 1).re * (b 0).re * rDot (L e1) e0 + (b 1).re * (b 0).im * rDot (L e1) e0i +
        (b 1).re * (b 1).re * rDot (L e1) e1 + (b 1).re * (b 1).im * rDot (L e1) e1i +
        (b 1).im * (b 0).re * rDot (L e1i) e0 + (b 1).im * (b 0).im * rDot (L e1i) e0i +
        (b 1).im * (b 1).re * rDot (L e1i) e1 + (b 1).im * (b 1).im * rDot (L e1i) e1i := by
    intro b; conv_lhs => rw [hexp b]
    simp only [map_add, map_smul, rDot_add_left, rDot_add_right, rDot_smul_left, rDot_smul_right]
    ring
  rw [hbil (eu θ φ ψ), hbil (et θ φ ψ), hbil (ep φ), hbil (es ψ)]
  unfold eu et ep es
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_exp_I_eq,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im]
  change _ = rDot (L e0) e0 + rDot (L e0i) e0i + rDot (L e1) e1 + rDot (L e1i) e1i
  have hcθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hcφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hcψ : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
  ring_nf
  rw [hcθ, hcφ, hcψ]; ring

private lemma hasDerivAt_exp_I_real (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
  have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).scomp t h1
  exact h2.congr_deriv (by rw [smul_eq_mul])

private lemma hasDerivAt_eu_theta (θ φ ψ : ℝ) :
    HasDerivAt (fun t : ℝ => eu t φ ψ) (et θ φ ψ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [eu, et] using ((Real.hasDerivAt_cos θ).ofReal_comp).mul_const
      (Complex.exp ((φ : ℂ) * Complex.I))
  · simpa [eu, et] using ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const
      (Complex.exp ((ψ : ℂ) * Complex.I))

private lemma hasDerivAt_et_theta (θ φ ψ : ℝ) :
    HasDerivAt (fun t : ℝ => et t φ ψ) (-eu θ φ ψ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [et, eu] using (((Real.hasDerivAt_sin θ).ofReal_comp).neg).mul_const
      (Complex.exp ((φ : ℂ) * Complex.I))
  · simpa [et, eu] using ((Real.hasDerivAt_cos θ).ofReal_comp).mul_const
      (Complex.exp ((ψ : ℂ) * Complex.I))

private lemma hasDerivAt_eu_phi (θ φ ψ : ℝ) :
    HasDerivAt (fun t : ℝ => eu θ t ψ) (((Real.cos θ : ℝ) : ℂ) • ep φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [eu, ep, mul_assoc] using
      (hasDerivAt_exp_I_real φ).const_mul ((Real.cos θ : ℝ) : ℂ)
  · simpa [eu, ep] using hasDerivAt_const φ
      (((Real.sin θ : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))

private lemma hasDerivAt_eu_psi (θ φ ψ : ℝ) :
    HasDerivAt (fun t : ℝ => eu θ φ t) (((Real.sin θ : ℝ) : ℂ) • es ψ) ψ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [eu, es] using hasDerivAt_const ψ
      (((Real.cos θ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  · simpa [eu, es, mul_assoc] using
      (hasDerivAt_exp_I_real ψ).const_mul ((Real.sin θ : ℝ) : ℂ)

private lemma hasDerivAt_rDot {a b : ℝ → S2} {a' b' : S2} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => rDot (a s) (b s)) (rDot a' (b t) + rDot (a t) b') t := by
  have hr : ∀ (f : ℝ → S2) (f' : S2) (i : Fin 2), HasDerivAt f f' t →
      HasDerivAt (fun s => (f s i).re) (f' i).re t ∧
      HasDerivAt (fun s => (f s i).im) (f' i).im t := by
    intro f f' i hf
    have hi : HasDerivAt (fun s => f s i) (f' i) t := (hasDerivAt_pi.mp hf) i
    exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi,
           Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi⟩
  have ⟨ha0r, ha0i⟩ := hr a a' 0 ha
  have ⟨ha1r, ha1i⟩ := hr a a' 1 ha
  have ⟨hb0r, hb0i⟩ := hr b b' 0 hb
  have ⟨hb1r, hb1i⟩ := hr b b' 1 hb
  have h := (((ha0r.mul hb0r).add (ha0i.mul hb0i)).add (ha1r.mul hb1r)).add (ha1i.mul hb1i)
  exact h.congr_deriv (by unfold rDot; ring)

private lemma rDot_ep_deriv (φ θ ψ : ℝ) (v : S2) :
    rDot v ![-Complex.exp ((φ : ℂ) * Complex.I), 0] =
      -Real.cos θ * rDot v (eu θ φ ψ) + Real.sin θ * rDot v (et θ φ ψ) := by
  unfold rDot eu et
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_exp_I_eq,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  ring_nf
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]; ring

private lemma rDot_es_deriv (ψ θ φ : ℝ) (v : S2) :
    rDot v ![0, -Complex.exp ((ψ : ℂ) * Complex.I)] =
      -Real.sin θ * rDot v (eu θ φ ψ) - Real.cos θ * rDot v (et θ φ ψ) := by
  unfold rDot eu et
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_exp_I_eq,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  ring_nf
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]; ring

private noncomputable def Fr (A : MC2) (r θ φ ψ : ℝ) : ℝ :=
  r ^ 3 * Real.sin θ * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ)

private noncomputable def Ft (A : MC2) (r θ φ ψ : ℝ) : ℝ :=
  r ^ 2 * Real.sin θ * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ)

private noncomputable def Fp (A : MC2) (r θ φ ψ : ℝ) : ℝ :=
  r ^ 2 * Real.sin θ * rDot (kahlerVec A (hopf r θ φ ψ)) (ep φ)

private noncomputable def Fs (A : MC2) (r θ φ ψ : ℝ) : ℝ :=
  r ^ 2 * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (es ψ)

private lemma hasDerivAt_Fr {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (θ φ ψ : ℝ) :
    HasDerivAt (fun t => Fr A t θ φ ψ)
      (3 * r ^ 2 * Real.sin θ * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
       r ^ 3 * Real.sin θ * Real.cos θ *
         rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (eu θ φ ψ)) (eu θ φ ψ)) r := by
  have hx := hopf_mem_shellΩ hr1 hr2 θ φ ψ
  have hv := (kahlerVec_differentiableAt hA hx).hasFDerivAt
  have hhopf : HasDerivAt (fun t : ℝ => hopf t θ φ ψ) (eu θ φ ψ) r := by
    rw [hasDerivAt_pi]; intro i
    simpa [hopf] using (hasDerivAt_id r).ofReal_comp.mul_const (eu θ φ ψ i)
  have hd_dot := hasDerivAt_rDot (hv.comp_hasDerivAt r hhopf) (hasDerivAt_const r (eu θ φ ψ))
  have hd_pow : HasDerivAt (fun t : ℝ => t ^ 3 * Real.sin θ * Real.cos θ)
      (3 * r ^ 2 * Real.sin θ * Real.cos θ) r :=
    (((hasDerivAt_pow 3 r).mul_const (Real.sin θ)).mul_const (Real.cos θ)).congr_deriv (by ring)
  exact (hd_pow.mul hd_dot).congr_deriv (by
    have h0 : rDot (kahlerVec A (hopf r θ φ ψ)) 0 = 0 := by unfold rDot; simp
    dsimp [Function.comp_def]; rw [h0]; ring)

private lemma hasDerivAt_Ft {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (θ φ ψ : ℝ) :
    HasDerivAt (fun t => Ft A r t φ ψ)
      (r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) *
         rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ) -
       r ^ 2 * Real.sin θ * Real.cos θ *
         rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
       r ^ 3 * Real.sin θ * Real.cos θ *
         rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (et θ φ ψ)) (et θ φ ψ)) θ := by
  have hx := hopf_mem_shellΩ hr1 hr2 θ φ ψ
  have hv := (kahlerVec_differentiableAt hA hx).hasFDerivAt
  have hhopf : HasDerivAt (fun t : ℝ => hopf r t φ ψ) (r • et θ φ ψ) θ := by
    rw [hasDerivAt_pi]; intro i
    have h1 := ((hasDerivAt_pi.mp (hasDerivAt_eu_theta θ φ ψ)) i).const_mul (r : ℂ)
    exact h1.congr_deriv (by simp [Complex.real_smul])
  have hd_dot := hasDerivAt_rDot (hv.comp_hasDerivAt θ hhopf) (hasDerivAt_et_theta θ φ ψ)
  have hd_sc : HasDerivAt (fun t : ℝ => r ^ 2 * Real.sin t * Real.cos t)
      (r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ :=
    (((Real.hasDerivAt_sin θ).const_mul (r ^ 2)).mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
  exact (hd_sc.mul hd_dot).congr_deriv (by
    dsimp [Function.comp_def]; rw [map_smul, rDot_smul_left, rDot_neg_right]; ring)

private lemma hasDerivAt_Fp {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (θ φ ψ : ℝ) :
    HasDerivAt (fun t => Fp A r θ t ψ)
      (r ^ 2 * Real.sin θ * (-Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
         Real.sin θ * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ)) +
       r ^ 3 * Real.sin θ * Real.cos θ *
         rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (ep φ)) (ep φ)) φ := by
  have hx := hopf_mem_shellΩ hr1 hr2 θ φ ψ
  have hv := (kahlerVec_differentiableAt hA hx).hasFDerivAt
  have hhopf : HasDerivAt (fun t : ℝ => hopf r θ t ψ) ((r * Real.cos θ) • ep φ) φ := by
    rw [hasDerivAt_pi]; intro i
    have h1 := ((hasDerivAt_pi.mp (hasDerivAt_eu_phi θ φ ψ)) i).const_mul (r : ℂ)
    exact h1.congr_deriv (by simp [Complex.real_smul, mul_assoc])
  have hep_d : HasDerivAt ep ![-Complex.exp ((φ : ℂ) * Complex.I), 0] φ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · have h1 := (hasDerivAt_exp_I_real φ).const_mul Complex.I
      exact h1.congr_deriv (by
        change Complex.I * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) =
          -Complex.exp ((φ : ℂ) * Complex.I)
        rw [← mul_assoc, Complex.I_mul_I]; ring)
    · exact hasDerivAt_const φ 0
  have hd_dot := hasDerivAt_rDot (hv.comp_hasDerivAt φ hhopf) hep_d
  exact (hd_dot.const_mul (r ^ 2 * Real.sin θ)).congr_deriv (by
    dsimp [Function.comp_def]; rw [map_smul, rDot_smul_left, rDot_ep_deriv φ θ ψ]; ring)

private lemma hasDerivAt_Fs {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (θ φ ψ : ℝ) :
    HasDerivAt (fun t => Fs A r θ φ t)
      (r ^ 2 * Real.cos θ * (-Real.sin θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) -
         Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ)) +
       r ^ 3 * Real.sin θ * Real.cos θ *
         rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (es ψ)) (es ψ)) ψ := by
  have hx := hopf_mem_shellΩ hr1 hr2 θ φ ψ
  have hv := (kahlerVec_differentiableAt hA hx).hasFDerivAt
  have hhopf : HasDerivAt (fun t : ℝ => hopf r θ φ t) ((r * Real.sin θ) • es ψ) ψ := by
    rw [hasDerivAt_pi]; intro i
    have h1 := ((hasDerivAt_pi.mp (hasDerivAt_eu_psi θ φ ψ)) i).const_mul (r : ℂ)
    exact h1.congr_deriv (by simp [Complex.real_smul, mul_assoc])
  have hes_d : HasDerivAt es ![0, -Complex.exp ((ψ : ℂ) * Complex.I)] ψ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const ψ 0
    · have h1 := (hasDerivAt_exp_I_real ψ).const_mul Complex.I
      exact h1.congr_deriv (by
        change Complex.I * (Complex.I * Complex.exp ((ψ : ℂ) * Complex.I)) =
          -Complex.exp ((ψ : ℂ) * Complex.I)
        rw [← mul_assoc, Complex.I_mul_I]; ring)
  have hd_dot := hasDerivAt_rDot (hv.comp_hasDerivAt ψ hhopf) hes_d
  exact (hd_dot.const_mul (r ^ 2 * Real.cos θ)).congr_deriv (by
    dsimp [Function.comp_def]; rw [map_smul, rDot_smul_left, rDot_es_deriv ψ θ φ]; ring)

/-! ## Section 4: Box integration and monotonicity of `r² F(r)` -/

private noncomputable def avgBox (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) *
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          g θ φ ψ * (Real.sin θ * Real.cos θ)

private lemma avgBox_const_one : avgBox (fun _ _ _ => 1) = 1 := by
  unfold avgBox
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsc : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ = 1 / 2 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ :=
      fun θ _ => (((Real.hasDerivAt_sin θ).pow 2).div_const 2).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.sin t * Real.cos t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two]
  have hpull : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (2 * Real.pi) * ((2 * Real.pi) * (Real.sin θ * Real.cos θ))) =
      ((2 * Real.pi) * (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hpull, hsc]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

private lemma avgBox_mono {g h : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hh : Continuous (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2))
    (hle : ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ φ ∈ Icc 0 (2 * Real.pi), ∀ ψ ∈ Icc 0 (2 * Real.pi),
      g θ φ ψ ≤ h θ φ ψ) :
    avgBox g ≤ avgBox h := by
  unfold avgBox
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep1 : ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ φ ∈ Icc 0 (2 * Real.pi),
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) ≤
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) := by
    intro θ hθ φ hφ
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous fun ψ => g θ φ ψ * (Real.sin θ * Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun ψ => h θ φ ψ * (Real.sin θ * Real.cos θ)).intervalIntegrable _ _)
      fun ψ hψ => mul_le_mul_of_nonneg_right (hle θ hθ φ hφ ψ hψ)
        (mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
  have hcg2 : ∀ θ, Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ => cont_ii (by fun_prop : Continuous fun p : ℝ × ℝ => g θ p.1 p.2 * (Real.sin θ * Real.cos θ))
  have hch2 : ∀ θ, Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ => cont_ii (by fun_prop : Continuous fun p : ℝ × ℝ => h θ p.1 p.2 * (Real.sin θ * Real.cos θ))
  have hstep2 : ∀ θ ∈ Icc 0 (Real.pi / 2),
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) ≤
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ hθ => intervalIntegral.integral_mono_on (by positivity)
      ((hcg2 θ).intervalIntegrable _ _) ((hch2 θ).intervalIntegrable _ _) (hstep1 θ hθ)
  have hcg3 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    cont_ii (cont_ii (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2 * (Real.sin p.1.1 * Real.cos p.1.1)))
  have hch3 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    cont_ii (cont_ii (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => h p.1.1 p.1.2 p.2 * (Real.sin p.1.1 * Real.cos p.1.1)))
  exact intervalIntegral.integral_mono_on (by positivity)
    (hcg3.intervalIntegrable _ _) (hch3.intervalIntegrable _ _) hstep2

private lemma avgBox_mul_const (c : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    avgBox (fun θ φ ψ => c * g θ φ ψ) = c * avgBox g := by
  unfold avgBox
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  ring

private lemma avgBox_add {g h : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hh : Continuous (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2)) :
    avgBox (fun θ φ ψ => g θ φ ψ + h θ φ ψ) = avgBox g + avgBox h := by
  unfold avgBox
  have h1 : ∀ θ φ,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), (g θ φ ψ + h θ φ ψ) * (Real.sin θ * Real.cos θ)) =
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) := by
    intro θ φ; simp_rw [add_mul]
    exact intervalIntegral.integral_add
      ((by fun_prop : Continuous fun ψ => g θ φ ψ * (Real.sin θ * Real.cos θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun ψ => h θ φ ψ * (Real.sin θ * Real.cos θ)).intervalIntegrable _ _)
  simp_rw [h1]
  have hcg2 : ∀ θ, Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ => cont_ii (by fun_prop : Continuous fun p : ℝ × ℝ => g θ p.1 p.2 * (Real.sin θ * Real.cos θ))
  have hch2 : ∀ θ, Continuous (fun φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ => cont_ii (by fun_prop : Continuous fun p : ℝ × ℝ => h θ p.1 p.2 * (Real.sin θ * Real.cos θ))
  have h2 : ∀ θ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) +
         (∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)))) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    fun θ => intervalIntegral.integral_add ((hcg2 θ).intervalIntegrable _ _) ((hch2 θ).intervalIntegrable _ _)
  simp_rw [h2]
  have hcg3 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    cont_ii (cont_ii (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2 * (Real.sin p.1.1 * Real.cos p.1.1)))
  have hch3 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), h θ φ ψ * (Real.sin θ * Real.cos θ)) :=
    cont_ii (cont_ii (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => h p.1.1 p.1.2 p.2 * (Real.sin p.1.1 * Real.cos p.1.1)))
  rw [intervalIntegral.integral_add (hcg3.intervalIntegrable _ _) (hch3.intervalIntegrable _ _)]
  ring

private lemma avgBox_sq_le {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    avgBox g ^ 2 ≤ avgBox (fun θ φ ψ => g θ φ ψ ^ 2) := by
  set μ : ℝ := avgBox g
  have hnn : 0 ≤ avgBox (fun θ φ ψ => (g θ φ ψ - μ) ^ 2) := by
    have h0 : avgBox (fun _ _ _ => (0 : ℝ)) = 0 := by
      simpa using avgBox_mul_const 0 (fun _ _ _ => (1 : ℝ))
    rw [← h0]
    exact avgBox_mono continuous_const (by fun_prop) fun _ _ _ _ _ _ => sq_nonneg _
  have hexp : (fun θ φ ψ => (g θ φ ψ - μ) ^ 2) =
      (fun θ φ ψ => (g θ φ ψ ^ 2 + (-2 * μ) * g θ φ ψ) + μ ^ 2 * 1) := by ext θ φ ψ; ring
  rw [hexp, avgBox_add (by fun_prop) continuous_const,
    avgBox_add (by fun_prop) (by fun_prop), avgBox_mul_const, avgBox_mul_const, avgBox_const_one] at hnn
  nlinarith

private lemma avgBox_contOn_r {g : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn (fun q : Box4 => g q.1.1 q.1.2 q.2.1 q.2.2) (slab a b)) :
    ContinuousOn (fun r => avgBox (g r)) (Icc a b) := by
  have hc1 : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      g p.1.1.1 p.1.1.2 p.1.2 p.2 * (Real.sin p.1.1.2 * Real.cos p.1.1.2))
      (((Icc a b ×ˢ Icc 0 (Real.pi / 2)) ×ˢ Icc 0 (2 * Real.pi)) ×ˢ Icc 0 (2 * Real.pi)) :=
    (hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      (fun _ hp => hp.1.1.1)).mul (by fun_prop)
  have hc2 := contOn_ii (f := fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) =>
    g p.1.1 p.1.2 p.2 ψ * (Real.sin p.1.2 * Real.cos p.1.2))
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc1
  have hc3 := contOn_ii (f := fun (p : ℝ × ℝ) (φ : ℝ) =>
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), g p.1 p.2 φ ψ * (Real.sin p.2 * Real.cos p.2))
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc2
  have hc4 := contOn_ii (f := fun (r : ℝ) (θ : ℝ) =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      g r θ φ ψ * (Real.sin θ * Real.cos θ))
    (by positivity : (0 : ℝ) ≤ Real.pi / 2) hc3
  exact continuousOn_const.mul hc4

private lemma avgBox_swap_interval {g : ℝ → ℝ → ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn (fun q : Box4 => g q.1.1 q.1.2 q.2.1 q.2.2) (slab a b)) :
    (∫ r in a..b, avgBox (g r)) = avgBox (fun θ φ ψ => ∫ r in a..b, g r θ φ ψ) := by
  unfold avgBox
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hc1 : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      g p.1.1.1 p.1.1.2 p.1.2 p.2 * (Real.sin p.1.1.2 * Real.cos p.1.1.2))
      (((Icc a b ×ˢ Icc 0 (Real.pi / 2)) ×ˢ Icc 0 (2 * Real.pi)) ×ˢ Icc 0 (2 * Real.pi)) :=
    (hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      (fun _ hp => hp.1.1.1)).mul (by fun_prop)
  have hc2 := contOn_ii (f := fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) =>
    g p.1.1 p.1.2 p.2 ψ * (Real.sin p.1.2 * Real.cos p.1.2))
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc1
  have hc3 := contOn_ii (f := fun (p : ℝ × ℝ) (φ : ℝ) =>
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), g p.1 p.2 φ ψ * (Real.sin p.2 * Real.cos p.2))
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc2
  rw [swap_ii hab (by positivity) hc3]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (by positivity)] at hθ
  have hc2' : ContinuousOn (fun p : ℝ × ℝ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), g p.1 θ p.2 ψ * (Real.sin θ * Real.cos θ))
      (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    hc2.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨⟨hp.1, hθ⟩, hp.2⟩)
  rw [swap_ii hab (by positivity) hc2']
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [uIcc_of_le (by positivity)] at hφ
  have hc1' : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 θ φ p.2 * (Real.sin θ * Real.cos θ))
      (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    hc1.comp (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨⟨⟨hp.1, hθ⟩, hφ⟩, hp.2⟩)
  rw [swap_ii hab (by positivity) hc1']
  refine intervalIntegral.integral_congr fun ψ _ => intervalIntegral.integral_mul_const _ _

private lemma continuous_eu4 : Continuous (fun q : Box4 => eu q.1.2 q.2.1 q.2.2) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold eu; dsimp; fun_prop)
private lemma continuous_ew4 : Continuous (fun q : Box4 => ew q.1.2 q.2.1 q.2.2) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold ew; dsimp; fun_prop)
private lemma continuous_et4 : Continuous (fun q : Box4 => et q.1.2 q.2.1 q.2.2) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold et; dsimp; fun_prop)
private lemma continuous_ep4 : Continuous (fun q : Box4 => ep q.2.1) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold ep; dsimp; fun_prop)
private lemma continuous_es4 : Continuous (fun q : Box4 => es q.2.2) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold es; dsimp; fun_prop)
private lemma continuous_hopf4 : Continuous (fun q : Box4 => hopf q.1.1 q.1.2 q.2.1 q.2.2) := by
  apply continuous_pi; intro k; fin_cases k <;> (unfold hopf eu; dsimp; fun_prop)

private lemma continuousOn_A_hopf {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {a b : ℝ} (ha : 1 < a) (hb : b < 2) (i j : Fin 2) :
    ContinuousOn (fun q : Box4 => A (hopf q.1.1 q.1.2 q.2.1 q.2.2) i j) (slab a b) :=
  (hA i j).continuousOn.comp continuous_hopf4.continuousOn fun _ hq =>
    hopf_mem_shellΩ (lt_of_lt_of_le ha hq.1) (lt_of_le_of_lt hq.2 hb) _ _ _

private lemma continuousOn_form_hopf {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    {a b : ℝ} (ha : 1 < a) (hb : b < 2) (v : Box4 → S2) (hv : Continuous v) :
    ContinuousOn (fun q : Box4 =>
      OMA.S_mo_449367.formValue (A (hopf q.1.1 q.1.2 q.2.1 q.2.2)) (v q)) (slab a b) := by
  have hAij := fun i j => continuousOn_A_hopf hA ha hb i j
  have hv0 : ContinuousOn (fun q => v q 0) (slab a b) := ((continuous_apply 0).comp hv).continuousOn
  have hv1 : ContinuousOn (fun q => v q 1) (slab a b) := ((continuous_apply 1).comp hv).continuousOn
  have hsum : (fun q : Box4 =>
      OMA.S_mo_449367.formValue (A (hopf q.1.1 q.1.2 q.2.1 q.2.2)) (v q)) =
      fun q => (conj (v q 0) * A (hopf q.1.1 q.1.2 q.2.1 q.2.2) 0 0 * v q 0 +
                conj (v q 0) * A (hopf q.1.1 q.1.2 q.2.1 q.2.2) 0 1 * v q 1 +
                conj (v q 1) * A (hopf q.1.1 q.1.2 q.2.1 q.2.2) 1 0 * v q 0 +
                conj (v q 1) * A (hopf q.1.1 q.1.2 q.2.1 q.2.2) 1 1 * v q 1).re := by
    ext q; unfold OMA.S_mo_449367.formValue
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; congr 1; ring
  rw [hsum]
  exact Complex.continuous_re.comp_continuousOn
    (((((Complex.continuous_conj.comp_continuousOn hv0).mul (hAij 0 0)).mul hv0).add
      (((Complex.continuous_conj.comp_continuousOn hv0).mul (hAij 0 1)).mul hv1)).add
     (((Complex.continuous_conj.comp_continuousOn hv1).mul (hAij 1 0)).mul hv0) |>.add
     (((Complex.continuous_conj.comp_continuousOn hv1).mul (hAij 1 1)).mul hv1))

set_option maxHeartbeats 800000 in
private lemma radial_weighted_eq {A : MC2}
    (hA : ∀ i j, ContDiffOn ℝ ⊤ (fun y => A y i j) shellΩ)
    (hk : ∀ x ∈ shellΩ, ∀ i j k : Fin 2,
      OMA.S_mo_449367.partialZ (fun y => A y k j) x i =
      OMA.S_mo_449367.partialZ (fun y => A y k i) x j)
    {r₁ r₂ : ℝ} (hr1 : 1 < r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ < 2) :
    let F : ℝ → ℝ := fun r => avgBox (fun θ φ ψ =>
      OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ))
    let G : ℝ → ℝ := fun r => avgBox (fun θ φ ψ =>
      OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ))
    r₂ ^ 2 * F r₂ - r₁ ^ 2 * F r₁ = 2 * ∫ r in r₁..r₂, r * G r := by
  intro F G
  have hFcont : ∀ a b, 1 < a → b < 2 → ContinuousOn F (Icc a b) := fun a b ha hb =>
    avgBox_contOn_r (continuousOn_form_hopf hA ha hb _ continuous_ew4)
  have hGcont : ∀ a b, 1 < a → b < 2 → ContinuousOn G (Icc a b) := fun a b ha hb =>
    avgBox_contOn_r (continuousOn_form_hopf hA ha hb _ continuous_eu4)
  have hdiv_eq : ∀ a b, 1 < a → a ≤ b → b < 2 →
      b ^ 4 * F b - a ^ 4 * F a = 2 * ∫ r in a..b, r ^ 3 * (F r + G r) := by
    intro a b ha hab hb
    have hcont_kv : ContinuousOn
        (fun q : Box4 => kahlerVec A (hopf q.1.1 q.1.2 q.2.1 q.2.2)) (slab a b) :=
      (kahlerVec_contDiffOn hA).continuousOn.comp continuous_hopf4.continuousOn fun _ hq =>
        hopf_mem_shellΩ (lt_of_lt_of_le ha hq.1) (lt_of_le_of_lt hq.2 hb) _ _ _
    have hcont_L : ContinuousOn
        (fun q : Box4 => fderiv ℝ (kahlerVec A) (hopf q.1.1 q.1.2 q.2.1 q.2.2)) (slab a b) :=
      ((kahlerVec_contDiffOn hA).continuousOn_fderiv_of_isOpen shellΩ_isOpen (by simp)).comp
        continuous_hopf4.continuousOn fun _ hq =>
          hopf_mem_shellΩ (lt_of_lt_of_le ha hq.1) (lt_of_le_of_lt hq.2 hb) _ _ _
    have hcrdot : ∀ (u : Box4 → S2) (w : Box4 → S2),
        ContinuousOn u (slab a b) → Continuous w →
        ContinuousOn (fun q : Box4 => rDot (u q) (w q)) (slab a b) := by
      intro u w hu hw; unfold rDot
      have ur : ∀ i, ContinuousOn (fun q => (u q i).re) (slab a b) :=
        fun i => Complex.continuous_re.comp_continuousOn ((continuous_apply i).comp_continuousOn hu)
      have ui : ∀ i, ContinuousOn (fun q => (u q i).im) (slab a b) :=
        fun i => Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn hu)
      have wr : ∀ i, ContinuousOn (fun q => (w q i).re) (slab a b) :=
        fun i => (Complex.continuous_re.comp ((continuous_apply i).comp hw)).continuousOn
      have wi : ∀ i, ContinuousOn (fun q => (w q i).im) (slab a b) :=
        fun i => (Complex.continuous_im.comp ((continuous_apply i).comp hw)).continuousOn
      exact ((((ur 0).mul (wr 0)).add ((ui 0).mul (wi 0))).add ((ur 1).mul (wr 1))).add
        ((ui 1).mul (wi 1))
    have hckv := fun w hw => hcrdot _ w hcont_kv hw
    have hcL := fun w hw => hcrdot _ w
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hcont_L.prodMk hw.continuousOn)) hw
    let dr_fn (r θ φ ψ : ℝ) : ℝ :=
      3 * r ^ 2 * Real.sin θ * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
      r ^ 3 * Real.sin θ * Real.cos θ * rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (eu θ φ ψ)) (eu θ φ ψ)
    let dt_fn (r θ φ ψ : ℝ) : ℝ :=
      r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ) -
      r ^ 2 * Real.sin θ * Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
      r ^ 3 * Real.sin θ * Real.cos θ * rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (et θ φ ψ)) (et θ φ ψ)
    let dp_fn (r θ φ ψ : ℝ) : ℝ :=
      r ^ 2 * Real.sin θ * (-Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) +
        Real.sin θ * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ)) +
      r ^ 3 * Real.sin θ * Real.cos θ * rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (ep φ)) (ep φ)
    let ds_fn (r θ φ ψ : ℝ) : ℝ :=
      r ^ 2 * Real.cos θ * (-Real.sin θ * rDot (kahlerVec A (hopf r θ φ ψ)) (eu θ φ ψ) -
        Real.cos θ * rDot (kahlerVec A (hopf r θ φ ψ)) (et θ φ ψ)) +
      r ^ 3 * Real.sin θ * Real.cos θ * rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (es ψ)) (es ψ)
    have hcd_r : ContinuousOn (fun q : Box4 => dr_fn q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) :=
      ((by fun_prop : Continuous fun q : Box4 => 3 * q.1.1 ^ 2 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hckv _ continuous_eu4)).add
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 3 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hcL _ continuous_eu4))
    have hcd_t : ContinuousOn (fun q : Box4 => dt_fn q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) :=
      (((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 2 * (Real.cos q.1.2 ^ 2 - Real.sin q.1.2 ^ 2)).continuousOn.mul
        (hckv _ continuous_et4)).sub
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 2 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hckv _ continuous_eu4))).add
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 3 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hcL _ continuous_et4))
    have hcd_p : ContinuousOn (fun q : Box4 => dp_fn q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) :=
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 2 * Real.sin q.1.2).continuousOn.mul
        (((by fun_prop : Continuous fun q : Box4 => -Real.cos q.1.2).continuousOn.mul (hckv _ continuous_eu4)).add
         ((by fun_prop : Continuous fun q : Box4 => Real.sin q.1.2).continuousOn.mul (hckv _ continuous_et4)))).add
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 3 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hcL _ continuous_ep4))
    have hcd_s : ContinuousOn (fun q : Box4 => ds_fn q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) :=
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 2 * Real.cos q.1.2).continuousOn.mul
        (((by fun_prop : Continuous fun q : Box4 => -Real.sin q.1.2).continuousOn.mul (hckv _ continuous_eu4)).sub
         ((by fun_prop : Continuous fun q : Box4 => Real.cos q.1.2).continuousOn.mul (hckv _ continuous_et4)))).add
      ((by fun_prop : Continuous fun q : Box4 => q.1.1 ^ 3 * Real.sin q.1.2 * Real.cos q.1.2).continuousOn.mul
        (hcL _ continuous_es4))
    have hcont3 : ∀ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (r : ℝ), r ∈ Icc a b →
        ContinuousOn (fun q : Box4 => f q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) →
        Continuous (fun p : ℝ × ℝ × ℝ => f r p.1 p.2.1 p.2.2) := fun f r hr hf =>
      continuousOn_univ.mp (hf.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        (fun _ _ => hr))
    have hzero_t : ∀ r ∈ Icc a b,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), dt_fn r θ φ ψ) = 0 := by
      intro r hr
      have hc := hcont3 dt_fn r hr hcd_t
      have hc2 : Continuous (fun p : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), dt_fn r p.1 p.2 ψ) :=
        cont_ii (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => dt_fn r q.1.1 q.1.2 q.2)
      rw [swap_ii (by positivity) (by positivity) hc2.continuousOn]
      refine ii_zero_of_eq fun φ _ => ?_
      have hc3 : Continuous (fun p : ℝ × ℝ => dt_fn r p.1 φ p.2) := by fun_prop
      rw [swap_ii (by positivity) (by positivity) hc3.continuousOn]
      refine ii_zero_of_eq fun ψ _ => ?_
      have hd := fun θ (_ : θ ∈ uIcc (0 : ℝ) (Real.pi / 2)) =>
        hasDerivAt_Ft hA (lt_of_lt_of_le ha hr.1) (lt_of_le_of_lt hr.2 hb) θ φ ψ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun θ => dt_fn r θ φ ψ).intervalIntegrable _ _)]
      unfold Ft; simp [Real.sin_zero, Real.cos_pi_div_two]
    have hzero_p : ∀ r ∈ Icc a b,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), dp_fn r θ φ ψ) = 0 := by
      intro r hr
      have hc := hcont3 dp_fn r hr hcd_p
      refine ii_zero_of_eq fun θ _ => ?_
      have hc3 : Continuous (fun p : ℝ × ℝ => dp_fn r θ p.1 p.2) := by fun_prop
      rw [swap_ii (by positivity) (by positivity) hc3.continuousOn]
      refine ii_zero_of_eq fun ψ _ => ?_
      have hd := fun φ (_ : φ ∈ uIcc (0 : ℝ) (2 * Real.pi)) =>
        hasDerivAt_Fp hA (lt_of_lt_of_le ha hr.1) (lt_of_le_of_lt hr.2 hb) θ φ ψ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun φ => dp_fn r θ φ ψ).intervalIntegrable _ _)]
      unfold Fp hopf eu ep
      simp
    have hzero_s : ∀ r ∈ Icc a b,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), ds_fn r θ φ ψ) = 0 := by
      intro r hr
      have hc := hcont3 ds_fn r hr hcd_s
      refine ii_zero_of_eq fun θ _ => ii_zero_of_eq fun φ _ => ?_
      have hd := fun ψ (_ : ψ ∈ uIcc (0 : ℝ) (2 * Real.pi)) =>
        hasDerivAt_Fs hA (lt_of_lt_of_le ha hr.1) (lt_of_le_of_lt hr.2 hb) θ φ ψ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun ψ => ds_fn r θ φ ψ).intervalIntegrable _ _)]
      unfold Fs hopf eu es
      simp
    have hbox_add : ∀ (f g : ℝ → ℝ → ℝ → ℝ),
        Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) →
        Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (f θ φ ψ + g θ φ ψ)) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), f θ φ ψ) +
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ) := by
      intro f g hf hg
      have h1 : ∀ θ φ,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), (f θ φ ψ + g θ φ ψ)) =
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), f θ φ ψ) + (∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ) :=
        fun θ φ => intervalIntegral.integral_add
          ((by fun_prop : Continuous fun ψ => f θ φ ψ).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun ψ => g θ φ ψ).intervalIntegrable _ _)
      simp_rw [h1]
      have h2 : ∀ θ,
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), f θ φ ψ) + (∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ))) =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), f θ φ ψ) +
          (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), g θ φ ψ) :=
        fun θ => intervalIntegral.integral_add
          ((cont_ii (by fun_prop : Continuous fun q : ℝ × ℝ => f θ q.1 q.2)).intervalIntegrable _ _)
          ((cont_ii (by fun_prop : Continuous fun q : ℝ × ℝ => g θ q.1 q.2)).intervalIntegrable _ _)
      simp_rw [h2]
      exact intervalIntegral.integral_add
        ((cont_ii (cont_ii (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2))).intervalIntegrable _ _)
        ((cont_ii (cont_ii (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2))).intervalIntegrable _ _)
    have hmain_r : ∀ r ∈ Icc a b,
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn r θ φ ψ) =
        2 * (2 * Real.pi ^ 2) * r ^ 3 * (F r + G r) := by
      intro r hr
      have hr' := hcont3 dr_fn r hr hcd_r
      have ht' := hcont3 dt_fn r hr hcd_t
      have hp' := hcont3 dp_fn r hr hcd_p
      have hs' := hcont3 ds_fn r hr hcd_s
      have heq_int :
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn r θ φ ψ) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi),
              (dr_fn r θ φ ψ + dt_fn r θ φ ψ + dp_fn r θ φ ψ + ds_fn r θ φ ψ) := by
        rw [hbox_add _ _ ((hr'.add ht').add hp') hs',
            hbox_add _ _ (hr'.add ht') hp', hbox_add _ _ hr' ht',
            hzero_t r hr, hzero_p r hr, hzero_s r hr]; ring
      rw [heq_int]
      have hD : ∀ θ φ ψ,
          dr_fn r θ φ ψ + dt_fn r θ φ ψ + dp_fn r θ φ ψ + ds_fn r θ φ ψ =
          2 * r ^ 3 * (OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) +
            OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) *
            (Real.sin θ * Real.cos θ) := by
        intro θ φ ψ
        have hx := hopf_mem_shellΩ (lt_of_lt_of_le ha hr.1) (lt_of_le_of_lt hr.2 hb) θ φ ψ
        have hlin : rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (eu θ φ ψ)) (eu θ φ ψ) +
            rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (et θ φ ψ)) (et θ φ ψ) +
            rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (ep φ)) (ep φ) +
            rDot (fderiv ℝ (kahlerVec A) (hopf r θ φ ψ) (es ψ)) (es ψ) =
            2 * (OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) +
                 OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) := by
          rw [trace_onb_eq, div_kahlerVec hA hk hx, ← formValue_eu_add_ew]; ring
        dsimp only [dr_fn, dt_fn, dp_fn, ds_fn]
        linear_combination r ^ 3 * Real.sin θ * Real.cos θ * hlin
      simp_rw [hD]
      have hcf : Continuous (fun p : ℝ × ℝ × ℝ =>
          OMA.S_mo_449367.formValue (A (hopf r p.1 p.2.1 p.2.2)) (ew p.1 p.2.1 p.2.2)) :=
        hcont3 (fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ)) r hr
          (continuousOn_form_hopf hA ha hb _ continuous_ew4)
      have hcg : Continuous (fun p : ℝ × ℝ × ℝ =>
          OMA.S_mo_449367.formValue (A (hopf r p.1 p.2.1 p.2.2)) (eu p.1 p.2.1 p.2.2)) :=
        hcont3 (fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) r hr
          (continuousOn_form_hopf hA ha hb _ continuous_eu4)
      have havg : 2 * (2 * Real.pi ^ 2) * r ^ 3 * (F r + G r) =
          2 * (2 * Real.pi ^ 2) * r ^ 3 * avgBox (fun θ φ ψ =>
            OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) +
            OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) := by
        rw [avgBox_add hcf hcg]
      rw [havg]; unfold avgBox
      have hpull_eq : ∀ (θ φ ψ : ℝ),
          2 * r ^ 3 * (OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) +
            OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) *
            (Real.sin θ * Real.cos θ) =
          (2 * r ^ 3) * ((OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) +
            OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ)) *
            (Real.sin θ * Real.cos θ)) := fun _ _ _ => by ring
      simp_rw [hpull_eq, intervalIntegral.integral_const_mul]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    have hlhs_int :
        (∫ r in a..b, ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn r θ φ ψ) =
        (2 * Real.pi ^ 2) * (b ^ 4 * F b - a ^ 4 * F a) := by
      have hmap : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => ((p.1.1.1, p.1.1.2), (p.1.2, p.2))) := by
        fun_prop
      have hc1 : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ => dr_fn p.1.1.1 p.1.1.2 p.1.2 p.2)
          (((Icc a b ×ˢ Icc 0 (Real.pi / 2)) ×ˢ Icc 0 (2 * Real.pi)) ×ˢ Icc 0 (2 * Real.pi)) :=
        ContinuousOn.comp (f := fun p : ((ℝ × ℝ) × ℝ) × ℝ => ((p.1.1.1, p.1.1.2), (p.1.2, p.2)))
          (g := fun q : Box4 => dr_fn q.1.1 q.1.2 q.2.1 q.2.2) hcd_r hmap.continuousOn (fun _ hp => hp.1.1.1)
      have hc2 := contOn_ii (f := fun (p : (ℝ × ℝ) × ℝ) (ψ : ℝ) => dr_fn p.1.1 p.1.2 p.2 ψ)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc1
      have hc3 := contOn_ii (f := fun (p : ℝ × ℝ) (φ : ℝ) =>
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn p.1 p.2 φ ψ)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc2
      rw [swap_ii hab (by positivity) hc3]
      have hsw : ∀ θ φ ψ, (∫ r in a..b, dr_fn r θ φ ψ) = Fr A b θ φ ψ - Fr A a θ φ ψ := by
        intro θ φ ψ
        have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun t => Fr A t θ φ ψ) (dr_fn r θ φ ψ) r := by
          intro r hr; rw [uIcc_of_le hab] at hr
          exact hasDerivAt_Fr hA (lt_of_lt_of_le ha hr.1) (lt_of_le_of_lt hr.2 hb) θ φ ψ
        have hci : IntervalIntegrable (fun r => dr_fn r θ φ ψ) volume a b :=
          (ContinuousOn.comp (f := fun r : ℝ => ((r, θ), (φ, ψ)))
            (g := fun q : Box4 => dr_fn q.1.1 q.1.2 q.2.1 q.2.2) hcd_r
            ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
            (fun _ hr => hr)).intervalIntegrable_of_Icc hab
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
      have hstep :
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ r in a..b, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn r θ φ ψ) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Fr A b θ φ ψ - Fr A a θ φ ψ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by positivity)] at hθ
        have hmap2 : Continuous (fun p : ℝ × ℝ => ((p.1, θ), p.2)) := by fun_prop
        have hc2' : ContinuousOn (fun p : ℝ × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn p.1 θ p.2 ψ)
            (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
          ContinuousOn.comp (f := fun p : ℝ × ℝ => ((p.1, θ), p.2))
            (g := fun q : (ℝ × ℝ) × ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), dr_fn q.1.1 q.1.2 q.2 ψ)
            hc2 hmap2.continuousOn (fun _ hp => ⟨⟨hp.1, hθ⟩, hp.2⟩)
        rw [swap_ii hab (by positivity) hc2']
        refine intervalIntegral.integral_congr fun φ hφ => ?_
        rw [uIcc_of_le (by positivity)] at hφ
        have hmap1 : Continuous (fun p : ℝ × ℝ => (((p.1, θ), φ), p.2)) := by fun_prop
        have hc1' : ContinuousOn (fun p : ℝ × ℝ => dr_fn p.1 θ φ p.2)
            (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
          ContinuousOn.comp (f := fun p : ℝ × ℝ => (((p.1, θ), φ), p.2))
            (g := fun q : ((ℝ × ℝ) × ℝ) × ℝ => dr_fn q.1.1.1 q.1.1.2 q.1.2 q.2)
            hc1 hmap1.continuousOn (fun _ hp => ⟨⟨⟨hp.1, hθ⟩, hφ⟩, hp.2⟩)
        rw [swap_ii hab (by positivity) hc1']
        exact intervalIntegral.integral_congr fun ψ _ => hsw θ φ ψ
      rw [hstep]
      have hFr_eq : ∀ r, Fr A r = fun θ φ ψ =>
          r ^ 4 * (OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ) *
            (Real.sin θ * Real.cos θ)) := fun r => by
        ext θ φ ψ; unfold Fr; rw [rDot_kahlerVec_eu]; ring
      have hcb : Continuous (fun p : ℝ × ℝ × ℝ => Fr A b p.1 p.2.1 p.2.2) := by
        rw [hFr_eq b]
        have hf := hcont3 (fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ))
          b ⟨hab, le_rfl⟩ (continuousOn_form_hopf hA ha hb _ continuous_ew4)
        fun_prop
      have hca : Continuous (fun p : ℝ × ℝ × ℝ => Fr A a p.1 p.2.1 p.2.2) := by
        rw [hFr_eq a]
        have hf := hcont3 (fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ))
          a ⟨le_rfl, hab⟩ (continuousOn_form_hopf hA ha hb _ continuous_ew4)
        fun_prop
      have hsub :
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), (Fr A b θ φ ψ - Fr A a θ φ ψ)) =
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), Fr A b θ φ ψ) -
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), Fr A a θ φ ψ) := by
        have h := hbox_add (fun θ φ ψ => Fr A b θ φ ψ) (fun θ φ ψ => -Fr A a θ φ ψ) hcb hca.neg
        simp only [sub_eq_add_neg, intervalIntegral.integral_neg] at h ⊢
        exact h
      have hF_rw : ∀ r,
          (∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ∫ ψ in (0 : ℝ)..(2 * Real.pi), Fr A r θ φ ψ) =
          (2 * Real.pi ^ 2) * (r ^ 4 * F r) := fun r => by
        rw [hFr_eq r]; dsimp only [F]; unfold avgBox
        simp_rw [intervalIntegral.integral_const_mul]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      rw [hsub, hF_rw b, hF_rw a]; ring
    have heq_main : (∫ r in a..b, 2 * (2 * Real.pi ^ 2) * r ^ 3 * (F r + G r)) =
        (2 * Real.pi ^ 2) * (b ^ 4 * F b - a ^ 4 * F a) := by
      rw [← hlhs_int]
      exact intervalIntegral.integral_congr fun r hr =>
        (hmain_r r (by rwa [uIcc_of_le hab] at hr)).symm
    have hpull : (∫ r in a..b, 2 * (2 * Real.pi ^ 2) * r ^ 3 * (F r + G r)) =
        (2 * Real.pi ^ 2) * (2 * ∫ r in a..b, r ^ 3 * (F r + G r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hpull] at heq_main
    exact (mul_left_cancel₀ (by positivity : 2 * Real.pi ^ 2 ≠ 0) heq_main).symm
  -- Differentiate `H(r) = r^4 F(r)` on `(a0, b0) ⊃ [r₁, r₂]` and apply FTC to `H(r) / r^2`
  set a0 : ℝ := (1 + r₁) / 2
  set b0 : ℝ := (r₂ + 2) / 2
  have ha01 : 1 < a0 := by dsimp [a0]; linarith
  have hb02 : b0 < 2 := by dsimp [b0]; linarith
  have hcont_big : ContinuousOn (fun s => s ^ 3 * (F s + G s)) (Icc a0 b0) :=
    (continuousOn_pow 3).mul ((hFcont a0 b0 ha01 hb02).add (hGcont a0 b0 ha01 hb02))
  have hderiv_quot : ∀ r ∈ uIcc r₁ r₂,
      HasDerivAt (fun t => (t ^ 4 * F t) / t ^ 2) (2 * r * G r) r := by
    intro r hr; rw [uIcc_of_le hr12] at hr
    have hr_in : r ∈ Ioo a0 b0 := ⟨by dsimp [a0]; linarith [hr.1], by dsimp [b0]; linarith [hr.2]⟩
    have hd_int : HasDerivAt (fun t => ∫ s in a0..t, s ^ 3 * (F s + G s)) (r ^ 3 * (F r + G r)) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont_big.mono (Icc_subset_Icc le_rfl hr_in.2.le)).intervalIntegrable_of_Icc hr_in.1.le)
        ((hcont_big.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr_in)
        (hcont_big.continuousAt (Icc_mem_nhds hr_in.1 hr_in.2))
    have hd_full : HasDerivAt (fun t => a0 ^ 4 * F a0 + 2 * ∫ s in a0..t, s ^ 3 * (F s + G s))
        (2 * r ^ 3 * (F r + G r)) r := by
      simpa [mul_assoc] using (hd_int.const_mul 2).const_add (a0 ^ 4 * F a0)
    have hcongr_ev : (fun t => t ^ 4 * F t) =ᶠ[𝓝 r]
        (fun t => a0 ^ 4 * F a0 + 2 * ∫ s in a0..t, s ^ 3 * (F s + G s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_in] with t ht
      linarith [hdiv_eq a0 t ha01 ht.1.le (lt_trans ht.2 hb02)]
    have hdH := hd_full.congr_of_eventuallyEq hcongr_ev
    have hr0 : r ≠ 0 := by linarith [hr.1]
    exact (hdH.div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)).congr_deriv (by
      field_simp; ring)
  have hcont_2rG : ContinuousOn (fun r => 2 * r * G r) (Icc r₁ r₂) :=
    ((continuousOn_const.mul continuousOn_id).mul (hGcont r₁ r₂ hr1 hr2))
  have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_quot
    (hcont_2rG.intervalIntegrable_of_Icc hr12)
  have hq : ∀ r : ℝ, r ≠ 0 → (r ^ 4 * F r) / r ^ 2 = r ^ 2 * F r := fun r hr => by field_simp
  rw [hq r₂ (by linarith), hq r₁ (by linarith)] at hftc_q
  have hp2 : (∫ y in r₁..r₂, 2 * y * G y) = 2 * ∫ r in r₁..r₂, r * G r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  linarith

/-! ## Section 5: Cauchy-Schwarz, Cantor intersection, and completeness contradiction -/

private lemma formValue_smul_real (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (v : S2) :
    OMA.S_mo_449367.formValue M ((c : ℂ) • v) = c ^ 2 * OMA.S_mo_449367.formValue M v := by
  unfold OMA.S_mo_449367.formValue
  have heq : (∑ i : Fin 2, ∑ j : Fin 2, conj (((c : ℂ) • v) i) * M i j * ((c : ℂ) • v) j) =
      ((c ^ 2 : ℝ) : ℂ) * (∑ i : Fin 2, ∑ j : Fin 2, conj (v i) * M i j * v j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma formValue_nonneg {A : MC2}
    (hpos : ∀ x ∈ shellΩ, ∀ v : S2, v ≠ 0 → 0 < OMA.S_mo_449367.formValue (A x) v)
    {x : S2} (hx : x ∈ shellΩ) (v : S2) : 0 ≤ OMA.S_mo_449367.formValue (A x) v := by
  by_cases hv : v = 0
  · subst hv; unfold OMA.S_mo_449367.formValue; simp
  · exact (hpos x hx v hv).le

set_option maxHeartbeats 800000 in
/-- Genuine disproof for any metric structure `hMetric` on `shellΩ` equal to `lengthDistance`. -/
private lemma no_complete_kahler_on_shell
    (A : MC2)
    (hAsmooth : ∀ i j, ContDiffOn ℝ ⊤ (fun x => A x i j) shellΩ)
    (hApos : ∀ x ∈ shellΩ, (∀ i j, A x i j = conj (A x j i)) ∧
      ∀ v : S2, v ≠ 0 → 0 < OMA.S_mo_449367.formValue (A x) v)
    (hAkahler : ∀ x ∈ shellΩ, ∀ i j k : Fin 2,
      OMA.S_mo_449367.partialZ (fun y => A y k j) x i =
      OMA.S_mo_449367.partialZ (fun y => A y k i) x j)
    (hMetric : MetricSpace shellΩ)
    (hComplete : @CompleteSpace shellΩ hMetric.toUniformSpace)
    (hDist : ∀ x y : shellΩ, @dist shellΩ hMetric.toDist x y =
      OMA.S_mo_449367.lengthDistance shellΩ A x y) : False := by
  letI : MetricSpace shellΩ := hMetric
  have hpos : ∀ x ∈ shellΩ, ∀ v : S2, v ≠ 0 → 0 < OMA.S_mo_449367.formValue (A x) v :=
    fun x hx v hv => (hApos x hx).2 v hv
  let F : ℝ → ℝ := fun r => avgBox (fun θ φ ψ =>
    OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (ew θ φ ψ))
  let G : ℝ → ℝ := fun r => avgBox (fun θ φ ψ =>
    OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ))
  have havg_nn : ∀ (v : Box4 → S2), Continuous v →
      ∀ r : ℝ, 1 < r → r < 2 →
      0 ≤ avgBox (fun θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (v ((r, θ), (φ, ψ)))) := by
    intro v hv r hr1 hr2
    have h0 : avgBox (fun _ _ _ => (0 : ℝ)) = 0 := by
      simpa using avgBox_mul_const 0 (fun _ _ _ => (1 : ℝ))
    rw [← h0]
    have hc : Continuous (fun p : ℝ × ℝ × ℝ =>
        OMA.S_mo_449367.formValue (A (hopf r p.1 p.2.1 p.2.2)) (v ((r, p.1), (p.2.1, p.2.2)))) :=
      continuousOn_univ.mp (ContinuousOn.comp
        (f := fun p : ℝ × ℝ × ℝ => ((r, p.1), (p.2.1, p.2.2)))
        (g := fun q : Box4 => OMA.S_mo_449367.formValue (A (hopf q.1.1 q.1.2 q.2.1 q.2.2)) (v q))
        (continuousOn_form_hopf hAsmooth hr1 hr2 v hv)
        (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((r, p.1), (p.2.1, p.2.2))).continuousOn
        (fun _ _ => ⟨le_rfl, le_rfl⟩))
    exact avgBox_mono continuous_const hc fun θ _ φ _ ψ _ =>
      formValue_nonneg hpos (hopf_mem_shellΩ hr1 hr2 θ φ ψ) _
  have hF_nn : ∀ r, 1 < r → r < 2 → 0 ≤ F r :=
    havg_nn (fun q => ew q.1.2 q.2.1 q.2.2) continuous_ew4
  have hG_nn : ∀ r, 1 < r → r < 2 → 0 ≤ G r :=
    havg_nn (fun q => eu q.1.2 q.2.1 q.2.2) continuous_eu4
  set C : ℝ := (9 / 8) * F (3 / 2)
  have hG_bound : ∀ r₁ : ℝ, 1 < r₁ → r₁ ≤ 3 / 2 → (∫ r in r₁..(3 / 2), G r) ≤ C := by
    intro r₁ hr1 hr12
    have heq := radial_weighted_eq hAsmooth hAkahler hr1 hr12 (by norm_num)
    have hGc := avgBox_contOn_r
      (g := fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ))
      (continuousOn_form_hopf hAsmooth hr1 (b := 3 / 2) (by norm_num) (fun q => eu q.1.2 q.2.1 q.2.2) continuous_eu4)
    have hmono : (∫ r in r₁..(3 / 2), G r) ≤ ∫ r in r₁..(3 / 2), r * G r :=
      intervalIntegral.integral_mono_on hr12 (hGc.intervalIntegrable_of_Icc hr12)
        ((continuousOn_id.mul hGc).intervalIntegrable_of_Icc hr12) fun r hr => by
          nlinarith [hr1, hr.1, hG_nn r (lt_of_lt_of_le hr1 hr.1) (lt_of_le_of_lt hr.2 (by norm_num))]
    have hFr1 : 0 ≤ r₁ ^ 2 * F r₁ := mul_nonneg (sq_nonneg r₁) (hF_nn r₁ hr1 (by linarith))
    dsimp [C]; linarith
  let rSeq (n : ℕ) : ℝ := 1 + 1 / ((n + 2 : ℕ) : ℝ)
  have hrSeq_gt : ∀ n, 1 < rSeq n := fun n => by
    dsimp [rSeq]; linarith [show (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) by positivity]
  have hrSeq_le : ∀ n, rSeq n ≤ 3 / 2 := fun n => by
    dsimp [rSeq]
    have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]
  have hrSeq_anti : ∀ m n, m ≤ n → rSeq n ≤ rSeq m := fun m n hmn => by
    dsimp [rSeq]
    have h : ((m + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 2)
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ)) h]
  let gSqrt (r θ φ ψ : ℝ) : ℝ :=
    Real.sqrt (OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ))
  let fLen (n : ℕ) (θ φ ψ : ℝ) : ℝ := ∫ r in rSeq n..(3 / 2), gSqrt r θ φ ψ
  have hcont_g : ∀ a b, 1 < a → b < 2 →
      ContinuousOn (fun q : Box4 => gSqrt q.1.1 q.1.2 q.2.1 q.2.2) (slab a b) :=
    fun a b ha hb => Real.continuous_sqrt.comp_continuousOn
      (continuousOn_form_hopf hAsmooth ha hb (fun q => eu q.1.2 q.2.1 q.2.2) continuous_eu4)
  have hcont_fLen : ∀ n, Continuous (fun p : ℝ × ℝ × ℝ => fLen n p.1 p.2.1 p.2.2) := by
    intro n
    have hc : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × ℝ => gSqrt p.2 p.1.1 p.1.2.1 p.1.2.2)
        (univ ×ˢ Icc (rSeq n) (3 / 2)) :=
      ContinuousOn.comp
        (f := fun p : (ℝ × ℝ × ℝ) × ℝ => ((p.2, p.1.1), (p.1.2.1, p.1.2.2)))
        (g := fun q : Box4 => gSqrt q.1.1 q.1.2 q.2.1 q.2.2)
        (hcont_g (rSeq n) (3 / 2) (hrSeq_gt n) (by norm_num))
        (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => ((p.2, p.1.1), (p.1.2.1, p.1.2.2))).continuousOn
        (fun _ hp => hp.2)
    exact continuousOn_univ.mp (contOn_ii (f := fun (p : ℝ × ℝ × ℝ) (r : ℝ) => gSqrt r p.1 p.2.1 p.2.2)
      (hrSeq_le n) hc)
  set M : ℝ := Real.sqrt (C / 2)
  have havg_fLen : ∀ n, avgBox (fLen n) ≤ M := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hz : fLen 0 = fun _ _ _ => 0 := by ext θ φ ψ; dsimp [fLen, rSeq]; norm_num
      rw [hz]
      have h0 : avgBox (fun _ _ _ => (0 : ℝ)) = 0 := by
        simpa using avgBox_mul_const 0 (fun _ _ _ => (1 : ℝ))
      rw [h0]; exact Real.sqrt_nonneg _
    have hsw := avgBox_swap_interval (hrSeq_le n) (hcont_g (rSeq n) (3 / 2) (hrSeq_gt n) (by norm_num))
    rw [← hsw]
    have hGc := avgBox_contOn_r
      (g := fun r θ φ ψ => OMA.S_mo_449367.formValue (A (hopf r θ φ ψ)) (eu θ φ ψ))
      (continuousOn_form_hopf hAsmooth (hrSeq_gt n) (b := 3 / 2) (by norm_num) (fun q => eu q.1.2 q.2.1 q.2.2) continuous_eu4)
    have havg_c := avgBox_contOn_r (hcont_g (rSeq n) (3 / 2) (hrSeq_gt n) (by norm_num))
    have hstep1 : (∫ r in rSeq n..(3 / 2), avgBox (gSqrt r)) ≤
        ∫ r in rSeq n..(3 / 2), Real.sqrt (G r) :=
      intervalIntegral.integral_mono_on (hrSeq_le n)
        (havg_c.intervalIntegrable_of_Icc (hrSeq_le n))
        ((Real.continuous_sqrt.comp_continuousOn hGc).intervalIntegrable_of_Icc (hrSeq_le n))
        fun r hr => by
          have hcg : Continuous (fun p : ℝ × ℝ × ℝ => gSqrt r p.1 p.2.1 p.2.2) :=
            continuousOn_univ.mp (ContinuousOn.comp
              (f := fun p : ℝ × ℝ × ℝ => ((r, p.1), (p.2.1, p.2.2)))
              (g := fun q : Box4 => gSqrt q.1.1 q.1.2 q.2.1 q.2.2)
              (hcont_g (rSeq n) (3 / 2) (hrSeq_gt n) (by norm_num))
              (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((r, p.1), (p.2.1, p.2.2))).continuousOn
              (fun _ _ => hr))
          have hsq := avgBox_sq_le hcg
          have heq : avgBox (fun θ φ ψ => gSqrt r θ φ ψ ^ 2) = G r := by
            dsimp [G, gSqrt]; refine congrArg avgBox ?_; ext θ φ ψ
            exact Real.sq_sqrt (formValue_nonneg hpos
              (hopf_mem_shellΩ (lt_of_lt_of_le (hrSeq_gt n) hr.1) (lt_of_le_of_lt hr.2 (by norm_num)) θ φ ψ) _)
          rw [heq] at hsq
          exact Real.le_sqrt_of_sq_le hsq
    set L : ℝ := 3 / 2 - rSeq n
    have hL_pos : 0 < L := by
      dsimp [L, rSeq]
      have h2 : (2 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < n + 2)
      linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h2]
    have hL_le : L ≤ 1 / 2 := by dsimp [L]; linarith [hrSeq_gt n]
    set I1 : ℝ := ∫ r in rSeq n..(3 / 2), Real.sqrt (G r)
    set I2 : ℝ := ∫ r in rSeq n..(3 / 2), G r
    have hI2_le : I2 ≤ C := hG_bound (rSeq n) (hrSeq_gt n) (hrSeq_le n)
    have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg (hrSeq_le n) fun r hr =>
      hG_nn r (lt_of_lt_of_le (hrSeq_gt n) hr.1) (lt_of_le_of_lt hr.2 (by norm_num))
    set t : ℝ := I1 / L
    have hnn : 0 ≤ ∫ r in rSeq n..(3 / 2), (Real.sqrt (G r) - t) ^ 2 :=
      intervalIntegral.integral_nonneg (hrSeq_le n) fun _ _ => sq_nonneg _
    have hcongr : (∫ r in rSeq n..(3 / 2), (Real.sqrt (G r) - t) ^ 2) =
        ∫ r in rSeq n..(3 / 2), (G r + (-2 * t) * Real.sqrt (G r) + t ^ 2) :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le (hrSeq_le n)] at hr
        have := Real.sq_sqrt (hG_nn r (lt_of_lt_of_le (hrSeq_gt n) hr.1) (lt_of_le_of_lt hr.2 (by norm_num)))
        nlinarith
    have hiG : IntervalIntegrable G volume (rSeq n) (3 / 2) :=
      hGc.intervalIntegrable_of_Icc (hrSeq_le n)
    have hiSG : IntervalIntegrable (fun r => (-2 * t) * Real.sqrt (G r)) volume (rSeq n) (3 / 2) :=
      (((Real.continuous_sqrt.comp_continuousOn hGc).const_mul (-2 * t)).intervalIntegrable_of_Icc (hrSeq_le n))
    have hsplit : (∫ r in rSeq n..(3 / 2), (G r + (-2 * t) * Real.sqrt (G r) + t ^ 2)) =
        I2 + (-2 * t) * I1 + t ^ 2 * L := by
      rw [intervalIntegral.integral_add (hiG.add hiSG) intervalIntegrable_const,
          intervalIntegral.integral_add hiG hiSG,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [I1, I2, L]; ring
    rw [hcongr, hsplit] at hnn
    have hcs1d : I1 ^ 2 ≤ L * I2 := by
      have hid : L * I2 - I1 ^ 2 = L * (I2 + (-2 * t) * I1 + t ^ 2 * L) := by
        dsimp [t]; field_simp [hL_pos.ne']; ring
      nlinarith
    exact le_trans hstep1 (Real.le_sqrt_of_sq_le (by nlinarith))
  -- Cantor intersection finds a finite-length radial ray `p0`
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 (Real.pi / 2) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let E (n : ℕ) : Set (ℝ × ℝ × ℝ) := K ∩ {p | fLen n p.1 p.2.1 p.2.2 ≤ M + 1}
  have hE_closed : ∀ n, IsClosed (E n) := fun n =>
    hK_comp.isClosed.inter (isClosed_le (hcont_fLen n) continuous_const)
  have hE_comp : ∀ n, IsCompact (E n) := fun n =>
    hK_comp.of_isClosed_subset (hE_closed n) inter_subset_left
  have hcont_g_ray : ∀ a b θ φ ψ, 1 < a → b < 2 →
      ContinuousOn (fun r : ℝ => gSqrt r θ φ ψ) (Icc a b) := fun a b θ φ ψ ha hb =>
    ContinuousOn.comp (f := fun r : ℝ => ((r, θ), (φ, ψ)))
      (g := fun q : Box4 => gSqrt q.1.1 q.1.2 q.2.1 q.2.2)
      (hcont_g a b ha hb)
      (by fun_prop : Continuous fun r : ℝ => ((r, θ), (φ, ψ))).continuousOn
      (fun _ hr => hr)
  have hE_anti : ∀ n, E (n + 1) ⊆ E n := fun n p hp =>
    ⟨hp.1, le_trans (intervalIntegral.integral_mono_interval (hrSeq_anti n (n + 1) (Nat.le_succ n))
      (hrSeq_le n) le_rfl (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      ((hcont_g_ray (rSeq (n + 1)) (3 / 2) p.1 p.2.1 p.2.2 (hrSeq_gt (n + 1)) (by norm_num)).intervalIntegrable_of_Icc (hrSeq_le (n + 1)))) hp.2⟩
  have hE_ne : ∀ n, (E n).Nonempty := by
    intro n; by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hgt : ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ φ ∈ Icc 0 (2 * Real.pi), ∀ ψ ∈ Icc 0 (2 * Real.pi),
        M + 1 ≤ fLen n θ φ ψ := fun θ hθ φ hφ ψ hψ => by
      by_contra hlt
      have : (θ, φ, ψ) ∈ E n := ⟨⟨hθ, hφ, hψ⟩, le_of_not_ge hlt⟩
      rw [hempty] at this; exact this
    have hmono := avgBox_mono continuous_const (hcont_fLen n) hgt
    have hc : avgBox (fun _ _ _ => M + 1) = M + 1 := by
      simpa [avgBox_const_one] using avgBox_mul_const (M + 1) (fun _ _ _ => (1 : ℝ))
    rw [hc] at hmono
    linarith [havg_fLen n]
  obtain ⟨p0, hp0⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
    hE_anti hE_ne (hE_comp 0) hE_closed
  set θ0 := p0.1; set φ0 := p0.2.1; set ψ0 := p0.2.2
  have hfLen_bdd : ∀ n, fLen n θ0 φ0 ψ0 ≤ M + 1 := fun n => (mem_iInter.mp hp0 n).2
  have hfLen_mono : Monotone (fun n => fLen n θ0 φ0 ψ0) := fun m n hmn =>
    intervalIntegral.integral_mono_interval (hrSeq_anti m n hmn) (hrSeq_le m) le_rfl
      (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      ((hcont_g_ray (rSeq n) (3 / 2) θ0 φ0 ψ0 (hrSeq_gt n) (by norm_num)).intervalIntegrable_of_Icc (hrSeq_le n))
  let xSeq (n : ℕ) : shellΩ :=
    ⟨hopf (rSeq n) θ0 φ0 ψ0,
      hopf_mem_shellΩ (hrSeq_gt n) (lt_of_le_of_lt (hrSeq_le n) (by norm_num)) θ0 φ0 ψ0⟩
  have hdist_le : ∀ m n, m ≤ n →
      @dist shellΩ hMetric.toDist (xSeq m) (xSeq n) ≤ fLen n θ0 φ0 ψ0 - fLen m θ0 φ0 ψ0 := by
    intro m n hmn; rw [hDist]
    let d : ℝ := rSeq m - rSeq n
    have hd_nn : 0 ≤ d := sub_nonneg.mpr (hrSeq_anti m n hmn)
    let γ : ℝ → S2 := fun t => hopf (rSeq m - t * d) θ0 φ0 ψ0
    have hγ0 : γ 0 = (xSeq m : S2) := by simp [γ, xSeq]
    have hγ1 : γ 1 = (xSeq n : S2) := by simp [γ, xSeq, d]
    have hγ_cd : ContDiffOn ℝ 1 γ (Icc 0 1) := by
      rw [contDiffOn_pi]; intro i
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))).mul
        contDiff_const).contDiffOn
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ shellΩ := fun t ht =>
      hopf_mem_shellΩ (lt_of_lt_of_le (hrSeq_gt n) (by dsimp [d]; nlinarith [ht.2]))
        (lt_of_le_of_lt (le_trans (by dsimp [d]; nlinarith [ht.1] : rSeq m - t * d ≤ rSeq m)
          (hrSeq_le m)) (by norm_num)) θ0 φ0 ψ0
    have hγ_len : OMA.S_mo_449367.pathLength A γ = fLen n θ0 φ0 ψ0 - fLen m θ0 φ0 ψ0 := by
      have hderiv : ∀ t : ℝ, deriv γ t = ((-d : ℝ) : ℂ) • eu θ0 φ0 ψ0 := fun t =>
        (by rw [hasDerivAt_pi]; intro i
            have hlin : HasDerivAt (fun s : ℝ => rSeq m - s * d) (-d) t :=
              (((hasDerivAt_id t).mul_const d).const_sub (rSeq m)).congr_deriv (by ring)
            exact (hlin.ofReal_comp.mul_const (eu θ0 φ0 ψ0 i)) :
          HasDerivAt γ (((-d : ℝ) : ℂ) • eu θ0 φ0 ψ0) t).deriv
      unfold OMA.S_mo_449367.pathLength
      simp_rw [hderiv, formValue_smul_real, Real.sqrt_mul (sq_nonneg (-d)),
        Real.sqrt_sq_eq_abs, abs_neg, abs_of_nonneg hd_nn]
      by_cases hd0 : d = 0
      · have heq_r : rSeq m = rSeq n := by linarith [show rSeq m - rSeq n = 0 from hd0]
        simp [hd0, heq_r, fLen]
      · have hcomp := intervalIntegral.integral_comp_mul_add (fun r => gSqrt r θ0 φ0 ψ0)
          (a := (0 : ℝ)) (b := 1) (c := -d) (d := rSeq m) (neg_ne_zero.mpr hd0)
        simp only [mul_zero, zero_add, mul_one, neg_add_eq_sub, smul_eq_mul] at hcomp
        have hsub : (∫ t in (0 : ℝ)..1, d * gSqrt (rSeq m - t * d) θ0 φ0 ψ0) =
            ∫ r in rSeq n..rSeq m, gSqrt r θ0 φ0 ψ0 := by
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_congr (fun t _ => by congr 1; ring :
                ∀ t ∈ uIcc (0 : ℝ) 1, gSqrt (rSeq m - t * d) θ0 φ0 ψ0 = gSqrt (-d * t + rSeq m) θ0 φ0 ψ0),
              hcomp, show rSeq m - d = rSeq n by dsimp [d]; ring, intervalIntegral.integral_symm]
          field_simp [hd0]
        change (∫ t in (0 : ℝ)..1, d * gSqrt (rSeq m - t * d) θ0 φ0 ψ0) = _
        rw [hsub]; dsimp [fLen]
        have hi1 : IntervalIntegrable (fun r => gSqrt r θ0 φ0 ψ0) volume (rSeq n) (rSeq m) :=
          ((hcont_g_ray (rSeq n) (3 / 2) θ0 φ0 ψ0 (hrSeq_gt n) (by norm_num)).mono
            (Icc_subset_Icc le_rfl (hrSeq_le m))).intervalIntegrable_of_Icc (hrSeq_anti m n hmn)
        have hi2 : IntervalIntegrable (fun r => gSqrt r θ0 φ0 ψ0) volume (rSeq m) (3 / 2) :=
          (hcont_g_ray (rSeq m) (3 / 2) θ0 φ0 ψ0 (hrSeq_gt m) (by norm_num)).intervalIntegrable_of_Icc (hrSeq_le m)
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    unfold OMA.S_mo_449367.lengthDistance
    refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ0, hγ1, hγ_cd, hγ_mem, hγ_len.symm⟩
    rintro _ ⟨_, _, _, _, _, rfl⟩
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.sqrt_nonneg _
  have hL_cauchy : CauchySeq (fun n => fLen n θ0 φ0 ψ0) :=
    (tendsto_atTop_ciSup hfLen_mono ⟨M + 1, by rintro _ ⟨n, rfl⟩; exact hfLen_bdd n⟩).cauchySeq
  have hx_cauchy : @CauchySeq shellΩ ℕ hMetric.toUniformSpace _ xSeq := by
    rw [@Metric.cauchySeq_iff shellΩ ℕ hMetric.toPseudoMetricSpace]
    rw [Metric.cauchySeq_iff] at hL_cauchy
    intro ε hε; obtain ⟨N, hN⟩ := hL_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · have h2 := hN n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfLen_mono hmn))] at h2
      linarith [hdist_le m n hmn]
    · rw [@dist_comm shellΩ hMetric.toPseudoMetricSpace]
      have h2 := hN m hm n hn
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfLen_mono hnm))] at h2
      linarith [hdist_le n m hnm]
  obtain ⟨xStar, hxStar_tend⟩ := @cauchySeq_tendsto_of_complete shellΩ ℕ hMetric.toUniformSpace _ hComplete xSeq hx_cauchy
  -- Local Euclidean lower bound around `xStar ∈ Ω`
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp shellΩ_isOpen (xStar : S2) xStar.2
  set δ0 : ℝ := δ / 2
  have hδ0_pos : 0 < δ0 := half_pos hδ_pos
  have hcball_sub : Metric.closedBall (xStar : S2) δ0 ⊆ shellΩ :=
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hδ_pos)) hball_sub
  let Pset : Set (S2 × S2) := Metric.closedBall (xStar : S2) δ0 ×ˢ Metric.sphere (0 : S2) 1
  have hP_comp : IsCompact Pset := (isCompact_closedBall (xStar : S2) δ0).prod (isCompact_sphere 0 1)
  have hP_ne : Pset.Nonempty := ⟨((xStar : S2), ![1, 0]), Metric.mem_closedBall_self hδ0_pos.le, by
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 := norm_sq_le_normSq (![1, 0] : S2)
    have hns : normSq (![1, 0] : S2) = 1 := by unfold normSq; simp
    have hge : 1 ≤ ‖(![1, 0] : S2)‖ := by simpa using norm_le_pi_norm (![1, 0] : S2) 0
    nlinarith [norm_nonneg (![1, 0] : S2)]⟩
  have hfv_cont : ContinuousOn (fun p : S2 × S2 => OMA.S_mo_449367.formValue (A p.1) p.2) Pset := by
    have hAij : ∀ i j, ContinuousOn (fun p : S2 × S2 => A p.1 i j) Pset := fun i j =>
      (hAsmooth i j).continuousOn.comp continuous_fst.continuousOn fun _ hp => hcball_sub hp.1
    have hv0 : ContinuousOn (fun p : S2 × S2 => p.2 0) Pset := ((continuous_apply 0).comp continuous_snd).continuousOn
    have hv1 : ContinuousOn (fun p : S2 × S2 => p.2 1) Pset := ((continuous_apply 1).comp continuous_snd).continuousOn
    have hsum : (fun p : S2 × S2 => OMA.S_mo_449367.formValue (A p.1) p.2) =
        fun p => (conj (p.2 0) * A p.1 0 0 * p.2 0 + conj (p.2 0) * A p.1 0 1 * p.2 1 +
                  conj (p.2 1) * A p.1 1 0 * p.2 0 + conj (p.2 1) * A p.1 1 1 * p.2 1).re := by
      ext p; unfold OMA.S_mo_449367.formValue
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; congr 1; ring
    rw [hsum]
    exact Complex.continuous_re.comp_continuousOn
      (((((Complex.continuous_conj.comp_continuousOn hv0).mul (hAij 0 0)).mul hv0).add
        (((Complex.continuous_conj.comp_continuousOn hv0).mul (hAij 0 1)).mul hv1)).add
       (((Complex.continuous_conj.comp_continuousOn hv1).mul (hAij 1 0)).mul hv0) |>.add
       (((Complex.continuous_conj.comp_continuousOn hv1).mul (hAij 1 1)).mul hv1))
  obtain ⟨⟨px, pv⟩, hp_mem, hp_min⟩ := hP_comp.exists_isMinOn hP_ne hfv_cont
  have hpv_ne : pv ≠ 0 := fun h0 => by have := hp_mem.2; simp [h0] at this
  set c : ℝ := Real.sqrt (OMA.S_mo_449367.formValue (A px) pv)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (hpos px (hcball_sub hp_mem.1) pv hpv_ne)
  have hlower_pt : ∀ x ∈ Metric.closedBall (xStar : S2) δ0, ∀ v : S2,
      c * ‖v‖ ≤ Real.sqrt (OMA.S_mo_449367.formValue (A x) v) := by
    intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : S2 := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_mem : u ∈ Metric.sphere (0 : S2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      have hge : OMA.S_mo_449367.formValue (A px) pv ≤ OMA.S_mo_449367.formValue (A x) u := by
        exact (isMinOn_iff.mp hp_min) (x, u) (show (x, u) ∈ Pset from ⟨hx, hu_mem⟩)
      have hsc : OMA.S_mo_449367.formValue (A x) v = ‖v‖ ^ 2 * OMA.S_mo_449367.formValue (A x) u := by
        have hv_eq : v = ((‖v‖ : ℝ) : ℂ) • u := by
          ext i; simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne', Complex.ofReal_one, one_mul]
        conv_lhs => rw [hv_eq]
        exact formValue_smul_real (A x) ‖v‖ u
      rw [hsc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvn.le]
      exact (mul_comm c ‖v‖).trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hge) hvn.le)
  have hpath_lower : ∀ (y : shellΩ) (p : ℝ → S2),
      p 0 = (xStar : S2) → p 1 = (y : S2) → ContDiffOn ℝ 1 p (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ shellΩ) →
      c * min δ0 ‖(y : S2) - (xStar : S2)‖ ≤ OMA.S_mo_449367.pathLength A p := by
    intro y p hp0 hp1 hpcd hpmem
    let g (t : ℝ) : S2 := derivWithin p (Icc 0 1) t
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      hpcd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) le_rfl
    have hcont_int : ContinuousOn (fun t => Real.sqrt (OMA.S_mo_449367.formValue (A (p t)) (g t))) (Icc 0 1) := by
      have hAij : ∀ i j, ContinuousOn (fun t => A (p t) i j) (Icc 0 1) := fun i j =>
        (hAsmooth i j).continuousOn.comp hpcd.continuousOn hpmem
      have hg0 : ContinuousOn (fun t => g t 0) (Icc 0 1) := (continuous_apply 0).comp_continuousOn hg_cont
      have hg1 : ContinuousOn (fun t => g t 1) (Icc 0 1) := (continuous_apply 1).comp_continuousOn hg_cont
      have hsum : (fun t => OMA.S_mo_449367.formValue (A (p t)) (g t)) =
          fun t => (conj (g t 0) * A (p t) 0 0 * g t 0 + conj (g t 0) * A (p t) 0 1 * g t 1 +
                    conj (g t 1) * A (p t) 1 0 * g t 0 + conj (g t 1) * A (p t) 1 1 * g t 1).re := by
        ext t; unfold OMA.S_mo_449367.formValue
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; congr 1; ring
      refine Real.continuous_sqrt.comp_continuousOn ?_; rw [hsum]
      exact Complex.continuous_re.comp_continuousOn
        (((((Complex.continuous_conj.comp_continuousOn hg0).mul (hAij 0 0)).mul hg0).add
          (((Complex.continuous_conj.comp_continuousOn hg0).mul (hAij 0 1)).mul hg1)).add
         (((Complex.continuous_conj.comp_continuousOn hg1).mul (hAij 1 0)).mul hg0) |>.add
         (((Complex.continuous_conj.comp_continuousOn hg1).mul (hAij 1 1)).mul hg1))
    have hplen_eq : OMA.S_mo_449367.pathLength A p =
        ∫ t in (0 : ℝ)..1, Real.sqrt (OMA.S_mo_449367.formValue (A (p t)) (g t)) := by
      unfold OMA.S_mo_449367.pathLength
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine integral_congr_ae ?_
      have hne1 : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with t ht hne
      rw [(derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hne))).symm]
    have hseg : ∀ t0 ∈ Icc (0 : ℝ) 1,
        (∀ t ∈ Icc (0 : ℝ) t0, p t ∈ Metric.closedBall (xStar : S2) δ0) →
        c * ‖p t0 - (xStar : S2)‖ ≤ OMA.S_mo_449367.pathLength A p := by
      intro t0 ht0 hstay
      have hftc : (∫ t in (0 : ℝ)..t0, g t) = p t0 - p 0 :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0.1
          (hpcd.continuousOn.mono (Icc_subset_Icc le_rfl ht0.2))
          (fun t ht => by
            have hmem := Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 ht0.2)
            have hdeq : deriv p t = g t := (derivWithin_of_mem_nhds hmem).symm
            rw [← hdeq]
            exact ((hpcd.differentiableOn one_ne_zero).differentiableAt hmem).hasDerivAt.hasDerivWithinAt)
          ((hg_cont.mono (Icc_subset_Icc le_rfl ht0.2)).intervalIntegrable_of_Icc ht0.1)
      have hnorm : ‖p t0 - (xStar : S2)‖ ≤ ∫ t in (0 : ℝ)..t0, ‖g t‖ := by
        rw [← hp0, ← hftc]; exact intervalIntegral.norm_integral_le_integral_norm ht0.1
      have hmono : c * (∫ t in (0 : ℝ)..t0, ‖g t‖) ≤
          ∫ t in (0 : ℝ)..t0, Real.sqrt (OMA.S_mo_449367.formValue (A (p t)) (g t)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on ht0.1
          (((hg_cont.mono (Icc_subset_Icc le_rfl ht0.2)).norm.const_mul c).intervalIntegrable_of_Icc ht0.1)
          ((hcont_int.mono (Icc_subset_Icc le_rfl ht0.2)).intervalIntegrable_of_Icc ht0.1)
          fun t ht => hlower_pt (p t) (hstay t ht) (g t)
      have htail : (∫ t in (0 : ℝ)..t0, Real.sqrt (OMA.S_mo_449367.formValue (A (p t)) (g t))) ≤
          ∫ t in (0 : ℝ)..1, Real.sqrt (OMA.S_mo_449367.formValue (A (p t)) (g t)) :=
        intervalIntegral.integral_mono_interval le_rfl ht0.1 ht0.2
          (ae_of_all _ fun _ => Real.sqrt_nonneg _)
          (hcont_int.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      rw [hplen_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hnorm hc_pos.le) (le_trans hmono htail)
    by_cases hexit : ∃ t ∈ Icc (0 : ℝ) 1, δ0 ≤ ‖p t - (xStar : S2)‖
    · let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | δ0 ≤ ‖p t - (xStar : S2)‖}
      have hS_ne : S.Nonempty := by obtain ⟨t, ht1, ht2⟩ := hexit; exact ⟨t, ht1, ht2⟩
      have hS_closed : IsClosed S :=
        ((hpcd.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      set t0 : ℝ := sInf S
      have ht0_mem : t0 ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun t ht => ht.1.1⟩
      have hstay : ∀ t ∈ Icc (0 : ℝ) t0, p t ∈ Metric.closedBall (xStar : S2) δ0 := by
        intro t ht; rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt; push Not at hgt
        have ht_eq : t = t0 := le_antisymm ht.2
          (csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨⟨ht.1, le_trans ht.2 ht0_mem.1.2⟩, hgt.le⟩)
        subst ht_eq
        have ht0_pos : 0 < t0 := by
          by_contra h0
          have : t0 = 0 := le_antisymm (le_of_not_gt h0) ht0_mem.1.1
          rw [this, hp0, sub_self, norm_zero] at hgt; linarith
        have hc0 := ((hpcd.continuousOn.sub (continuousOn_const (c := (xStar : S2)))).norm) t0 ht0_mem.1
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp hc0
          (‖p t0 - (xStar : S2)‖ - δ0) (sub_pos.mpr hgt)
        set s : ℝ := max 0 (t0 - η / 2)
        have hs_lt : s < t0 := max_lt ht0_pos (by linarith)
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans hs_lt.le ht0_mem.1.2⟩
        have hs_val := hη hs_mem (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right (0 : ℝ) (t0 - η / 2)])
        rw [Real.dist_eq] at hs_val; dsimp only [Pi.sub_apply] at hs_val
        have hlo : -(‖p t0 - (xStar : S2)‖ - δ0) < ‖p s - (xStar : S2)‖ - ‖p t0 - (xStar : S2)‖ :=
          (abs_lt.mp hs_val).1
        have hs_mem_S : s ∈ S := ⟨hs_mem, by show δ0 ≤ ‖p s - (xStar : S2)‖; linarith⟩
        have hs_ge : t0 ≤ s := csInf_le ⟨0, fun u hu => hu.1.1⟩ hs_mem_S
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) ht0_mem.2) hc_pos.le)
        (hseg t0 ht0_mem.1 hstay)
    · push Not at hexit
      have hge := hseg 1 ⟨by norm_num, le_rfl⟩ fun t ht => by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (hexit t ht).le
      rw [hp1] at hge
      exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le) hge
  have hdist_lower : ∀ y : shellΩ,
      c * min δ0 ‖(y : S2) - (xStar : S2)‖ ≤ @dist shellΩ hMetric.toDist xStar y := by
    intro y
    by_cases hy : y = xStar
    · subst hy; rw [@dist_self shellΩ hMetric.toPseudoMetricSpace]; simp [min_eq_right hδ0_pos.le]
    · rw [hDist]
      have hpos_d : 0 < OMA.S_mo_449367.lengthDistance shellΩ A xStar y := by
        rw [← hDist]; exact (@dist_pos shellΩ hMetric).mpr (Ne.symm hy)
      have hne : {r : ℝ | ∃ p : ℝ → S2, p 0 = (xStar : S2) ∧ p 1 = (y : S2) ∧
          ContDiffOn ℝ 1 p (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ shellΩ) ∧
          r = OMA.S_mo_449367.pathLength A p}.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        unfold OMA.S_mo_449367.lengthDistance at hpos_d
        rw [he, Real.sInf_empty] at hpos_d; linarith
      exact le_csInf hne fun r ⟨p, hp0, hp1, hpcd, hpmem, hr⟩ => by
        rw [hr]; exact hpath_lower y p hp0 hp1 hpcd hpmem
  have hx_eucl : Tendsto (fun n => (xSeq n : S2)) atTop (𝓝 (xStar : S2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hmem : @Metric.ball shellΩ hMetric.toPseudoMetricSpace xStar (c * min δ0 ε) ∈
        @nhds shellΩ hMetric.toUniformSpace.toTopologicalSpace xStar :=
      @Metric.ball_mem_nhds shellΩ hMetric.toPseudoMetricSpace xStar _ (mul_pos hc_pos (lt_min hδ0_pos hε))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hxStar_tend hmem)
    refine ⟨N, fun n hn => ?_⟩
    have hd : @dist shellΩ hMetric.toDist (xSeq n) xStar < c * min δ0 ε := hN n hn
    rw [@dist_comm shellΩ hMetric.toPseudoMetricSpace] at hd
    have hlt := lt_of_mul_lt_mul_left (lt_of_le_of_lt (hdist_lower (xSeq n)) hd) hc_pos.le
    rw [dist_eq_norm]; by_contra hge; push Not at hge
    linarith [min_le_min_left δ0 hge]
  have hns_tend : Tendsto (fun n => normSq (xSeq n : S2)) atTop (𝓝 (normSq (xStar : S2))) :=
    (continuous_normSq.tendsto _).comp hx_eucl
  have hr_tend : Tendsto rSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [rSeq] using tendsto_const_nhds.add h0
  have hns_one : Tendsto (fun n => normSq (xSeq n : S2)) atTop (𝓝 1) := by
    have heq : (fun n => normSq (xSeq n : S2)) = fun n => rSeq n ^ 2 := by
      ext n; change normSq (hopf (rSeq n) θ0 φ0 ψ0) = _
      unfold hopf; rw [normSq_smul_real, eu_normSq, mul_one]
    rw [heq]; simpa using hr_tend.pow 2
  linarith [tendsto_nhds_unique hns_tend hns_one, xStar.2.1]

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_449367.main) := by
  intro hmain
  obtain ⟨A, hAsmooth, hApos, hAkahler, _, hComplete, hDist⟩ :=
    hmain 2 shellΩ shellΩ_isOpen shellΩ_isConnected shellΩ_isBounded
  exact no_complete_kahler_on_shell A hAsmooth hApos hAkahler
    (Subtype.metricSpace (α := S2)) hComplete hDist

end OMA.P_mo_449367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449367.main) :=
  OMA.P_mo_449367.main_disproof
