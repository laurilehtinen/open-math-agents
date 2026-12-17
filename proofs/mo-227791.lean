import OMAStatements.S_mo_227791

namespace MO227791

open scoped Matrix.Norms.L2Operator BigOperators
open OMA.S_mo_227791

lemma isHermitian_I_smul {n : ℕ} {C : M n} (hC : star C = -C) :
    (Complex.I • C).IsHermitian := by
  rw [Matrix.IsHermitian]
  change star (Complex.I • C) = Complex.I • C
  rw [star_smul, Complex.star_def, Complex.conj_I, hC, neg_smul, smul_neg, neg_neg]

lemma star_add_smul_eq_neg {n : ℕ} {A B : M n} (hA : IsSu A) (hB : IsSu B) (c : ℝ) :
    star (A + c • B) = -(A + c • B) := by
  rw [star_add, star_smul, hA.1, hB.1, star_trivial, smul_neg, neg_add]

lemma l2_opNorm_one_le {n : ℕ} : ‖(1 : M n)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  have hid : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (1 : M n) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
    ext x i
    simp
  rw [hid]
  exact ContinuousLinearMap.norm_id_le

noncomputable def clampIcc {T : ℝ} (hT : 0 < T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T t), le_max_left 0 _, max_le hT.le (min_le_left T t)⟩

lemma continuous_clampIcc {T : ℝ} (hT : 0 < T) : Continuous (clampIcc hT) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min continuous_id)

lemma clampIcc_eq_self {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT t = ⟨t, ht⟩ := by
  apply Subtype.ext
  simp only [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

noncomputable def diagExp {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : M n :=
  Matrix.diagonal fun k => Complex.exp (-(Complex.I * ((t : ℂ) * (μ k : ℂ))))

lemma diagExp_zero {n : ℕ} (μ : Fin n → ℝ) : diagExp μ 0 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [diagExp]
  · simp [diagExp, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma diagExp_add {n : ℕ} (μ : Fin n → ℝ) (s t : ℝ) :
    diagExp μ (s + t) = diagExp μ s * diagExp μ t := by
  rw [diagExp, diagExp, diagExp, Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma diagExp_neg_mul {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    diagExp μ (-t) * diagExp μ t = 1 := by
  rw [← diagExp_add, neg_add_cancel, diagExp_zero]

lemma diagExp_mul_neg {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    diagExp μ t * diagExp μ (-t) = 1 := by
  rw [← diagExp_add, add_neg_cancel, diagExp_zero]

lemma hasDerivAt_diagExp {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (diagExp μ)
      (diagExp μ t * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ))) t := by
  have hentry : ∀ i j : Fin n,
      HasDerivAt (fun s : ℝ => diagExp μ s i j)
        ((diagExp μ t * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ))) i j) t := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [diagExp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      have hlin : HasDerivAt (fun s : ℝ => -(Complex.I * ((s : ℂ) * (μ i : ℂ))))
          (-(Complex.I * (μ i : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        have h2 := h1.mul_const (μ i : ℂ)
        have h3 := (h2.const_mul Complex.I).neg
        have hfun : (-fun y : ℝ => Complex.I * ((y : ℂ) * (μ i : ℂ))) =
            fun s : ℝ => -(Complex.I * ((s : ℂ) * (μ i : ℂ))) := rfl
        rw [hfun, one_mul] at h3
        exact h3
      have hexp := hlin.cexp
      simpa [mul_comm] using hexp
    · simp only [diagExp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h]
      exact hasDerivAt_const t 0
  have hpi : HasDerivAt (fun s : ℝ => fun i j : Fin n => diagExp μ s i j)
      (fun i j : Fin n => (diagExp μ t * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ))) i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hentry i j
  let e : (Fin n → Fin n → ℂ) ≃L[ℝ] M n :=
    (LinearEquiv.refl ℝ (M n)).toContinuousLinearEquiv
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

lemma hasDerivAt_matExp_neg {n : ℕ} {C : M n} (hC : star C = -C) (t : ℝ) :
    let hH := isHermitian_I_smul hC
    let U : M n := (hH.eigenvectorUnitary : M n)
    let Us : M n := (star hH.eigenvectorUnitary : M n)
    let μ := hH.eigenvalues
    let E : ℝ → M n := fun s => U * diagExp μ s * Us
    HasDerivAt (fun s => E (-s)) (-(E (-t) * C)) t := by
  intro hH U Us μ E
  have hUsU : Us * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : C = U * Matrix.diagonal (fun k => -(Complex.I * (μ k : ℂ))) * Us := by
    have hs := hH.spectral_theorem
    have hH_eq : Complex.I • C = U * Matrix.diagonal (fun k => (μ k : ℂ)) * Us := by
      simpa [U, Us, μ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
    have hC_eq : C = (-Complex.I) • (Complex.I • C) := by
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [hC_eq, hH_eq]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc, mul_comm,
      mul_left_comm]
  have hd_neg : HasDerivAt (fun s : ℝ => diagExp μ (-s))
      (-(diagExp μ (-t) * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ)))) t := by
    have h1 := (hasDerivAt_diagExp μ (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h1
    exact h1
  let Lmul : M n →L[ℝ] M n :=
    (LinearMap.mul ℝ (M n) U).toContinuousLinearMap
  let Rmul : M n →L[ℝ] M n :=
    (LinearMap.mul ℝ (M n)).flip Us |>.toContinuousLinearMap
  have h2 := (Rmul.comp Lmul).hasFDerivAt.comp_hasDerivAt t hd_neg
  have hfun : (⇑(Rmul.comp Lmul) ∘ fun s => diagExp μ (-s)) = fun s => E (-s) := by
    ext s i j; simp [Rmul, Lmul, E]
  have hder : (Rmul.comp Lmul)
      (-(diagExp μ (-t) * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ)))) =
      -(E (-t) * C) := by
    simp only [ContinuousLinearMap.comp_apply, Rmul, Lmul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.flip_apply, LinearMap.mul_apply', map_neg]
    rw [hspec]
    dsimp only [E]
    have hcalc : U * (diagExp μ (-t) * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ))) * Us =
        U * diagExp μ (-t) * Us * (U * Matrix.diagonal (fun k => -(Complex.I * (μ k : ℂ))) * Us) := by
      calc
        U * (diagExp μ (-t) * Matrix.diagonal fun k => -(Complex.I * (μ k : ℂ))) * Us
            = U * diagExp μ (-t) * 1 * Matrix.diagonal (fun k => -(Complex.I * (μ k : ℂ))) * Us := by
                simp [Matrix.mul_assoc]
        _ = U * diagExp μ (-t) * (Us * U) *
              Matrix.diagonal (fun k => -(Complex.I * (μ k : ℂ))) * Us := by
                rw [hUsU]
        _ = U * diagExp μ (-t) * Us *
              (U * Matrix.diagonal (fun k => -(Complex.I * (μ k : ℂ))) * Us) := by
                simp only [Matrix.mul_assoc]
    rw [hcalc]
  rw [hfun, hder] at h2
  exact h2

lemma matExp_continuous {n : ℕ} {C : M n} (hC : star C = -C) :
    let hH := isHermitian_I_smul hC
    let U : M n := (hH.eigenvectorUnitary : M n)
    let Us : M n := (star hH.eigenvectorUnitary : M n)
    let μ := hH.eigenvalues
    Continuous (fun s : ℝ => U * diagExp μ s * Us) := by
  intro hH U Us μ
  have hd : Continuous (diagExp μ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_diagExp μ t).continuousAt
  exact (continuous_const.mul hd).mul continuous_const

lemma const_control_solution {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : IsSu A) (hB : IsSu B)
    {U_sol : Controls T → ℝ → M n}
    (hU0 : ∀ w, U_sol w 0 = 1)
    (hUderiv : ∀ w t (ht : t ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (U_sol w) ((A + w ⟨t, ht⟩ • B) * U_sol w t) (Set.Icc 0 T) t)
    (c : ℝ) :
    let hC : star (A + c • B) = -(A + c • B) := star_add_smul_eq_neg hA hB c
    let hH := isHermitian_I_smul hC
    let U : M n := (hH.eigenvectorUnitary : M n)
    let Us : M n := (star hH.eigenvectorUnitary : M n)
    let E : ℝ → M n := fun s => U * diagExp hH.eigenvalues s * Us
    ∀ t ∈ Set.Icc (0 : ℝ) T, U_sol (ContinuousMap.const _ c) t = E t := by
  intro hC hH U Us E t ht
  have hUsU : Us * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUs : U * Us = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hE0 : E 0 = 1 := by
    simp [E, diagExp_zero, hUUs]
  have hEinv : ∀ s, E s * E (-s) = 1 := by
    intro s
    calc
      E s * E (-s) = U * diagExp hH.eigenvalues s * (Us * U) *
          diagExp hH.eigenvalues (-s) * Us := by simp only [E, Matrix.mul_assoc]
      _ = U * (diagExp hH.eigenvalues s * diagExp hH.eigenvalues (-s)) * Us := by
            rw [hUsU]; simp only [Matrix.mul_assoc, mul_one]
      _ = 1 := by rw [diagExp_mul_neg, mul_one, hUUs]
  let w0 : Controls T := ContinuousMap.const _ c
  let F : ℝ → M n := fun s => E (-s) * U_sol w0 s
  have hF0 : F 0 = 1 := by simp [F, hE0, hU0 w0]
  have hFderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt F 0 (Set.Icc 0 T) s := by
    intro s hs
    have hd1 : HasDerivWithinAt (fun r => E (-r)) (-(E (-s) * (A + c • B))) (Set.Icc 0 T) s :=
      (hasDerivAt_matExp_neg hC s).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (U_sol w0) ((A + c • B) * U_sol w0 s) (Set.Icc 0 T) s := by
      simpa [w0] using hUderiv w0 s hs
    have hprod := hd1.mul hd2
    have hzero : -(E (-s) * (A + c • B)) * U_sol w0 s + E (-s) * ((A + c • B) * U_sol w0 s) = 0 := by
      simp [Matrix.mul_assoc]
    rwa [hzero] at hprod
  have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun _ => (0 : M n)) (s := Set.Icc 0 T) (x := 0) (y := t) (C := 0)
    hFderiv (fun _ _ => by simp) (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ht
  have hFt : F t = 1 := by
    have h0 : ‖F t - F 0‖ ≤ 0 := by simpa using hbd
    have heq := sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    rwa [hF0] at heq
  calc
    U_sol w0 t = 1 * U_sol w0 t := by rw [one_mul]
    _ = (E t * E (-t)) * U_sol w0 t := by rw [hEinv t]
    _ = E t * F t := by simp only [F, Matrix.mul_assoc]
    _ = E t := by rw [hFt, mul_one]

theorem hasFDerivAt_const_control {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : IsSu A) (hB : IsSu B)
    {U_sol : Controls T → ℝ → M n}
    (hU0 : ∀ w, U_sol w 0 = 1)
    (hUderiv : ∀ w t (ht : t ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (U_sol w) ((A + w ⟨t, ht⟩ • B) * U_sol w t) (Set.Icc 0 T) t)
    (c : ℝ) :
    let hC : star (A + c • B) = -(A + c • B) := star_add_smul_eq_neg hA hB c
    let hH := isHermitian_I_smul hC
    let U : M n := (hH.eigenvectorUnitary : M n)
    let Us : M n := (star hH.eigenvectorUnitary : M n)
    let E : ℝ → M n := fun s => U * diagExp hH.eigenvalues s * Us
    ∃ L : Controls T →L[ℝ] M n,
      (∀ v : Controls T, L v = E T * ∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • (E (-s) * B * E s)) ∧
      HasFDerivAt (fun w => U_sol w T) L (ContinuousMap.const _ c) := by
  intro hC hH U Us E
  have hUsU : Us * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUs : U * Us = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hE0 : E 0 = 1 := by simp [E, diagExp_zero, hUUs]
  have hEinv_r : ∀ s, E s * E (-s) = 1 := by
    intro s
    calc
      E s * E (-s) = U * diagExp hH.eigenvalues s * (Us * U) *
          diagExp hH.eigenvalues (-s) * Us := by simp only [E, Matrix.mul_assoc]
      _ = U * (diagExp hH.eigenvalues s * diagExp hH.eigenvalues (-s)) * Us := by
            rw [hUsU]; simp only [Matrix.mul_assoc, mul_one]
      _ = 1 := by rw [diagExp_mul_neg, mul_one, hUUs]
  have hEcont : Continuous E := matExp_continuous hC
  let Kmat : ℝ → M n := fun s => E (-s) * B * E s
  have hKcont : Continuous Kmat :=
    ((hEcont.comp continuous_neg).mul continuous_const).mul hEcont
  obtain ⟨K0_raw, hK0_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hKcont.continuousOn
  let K0 : ℝ := max K0_raw 0
  have hK0_nn : 0 ≤ K0 := le_max_right _ _
  have hK0_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖Kmat s‖ ≤ K0 :=
    fun s hs => (hK0_raw s hs).trans (le_max_left _ _)
  let L0_lin : Controls T →ₗ[ℝ] M n := {
    toFun := fun v => ∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • Kmat s
    map_add' := fun v1 v2 => by
      have h1 : IntervalIntegrable (fun s => (v1 (clampIcc hT s)) • Kmat s) MeasureTheory.volume 0 T :=
        ((v1.continuous.comp (continuous_clampIcc hT)).smul hKcont).intervalIntegrable 0 T
      have h2 : IntervalIntegrable (fun s => (v2 (clampIcc hT s)) • Kmat s) MeasureTheory.volume 0 T :=
        ((v2.continuous.comp (continuous_clampIcc hT)).smul hKcont).intervalIntegrable 0 T
      have hfun : (fun s => ((v1 + v2) (clampIcc hT s)) • Kmat s) =
          fun s => (v1 (clampIcc hT s)) • Kmat s + (v2 (clampIcc hT s)) • Kmat s := by
        ext s i j; simp [add_smul]
      rw [hfun, intervalIntegral.integral_add h1 h2]
    map_smul' := fun r v => by
      have hfun : (fun s => ((r • v) (clampIcc hT s)) • Kmat s) =
          fun s => r • ((v (clampIcc hT s)) • Kmat s) := by
        ext s i j; simp [mul_smul]
      rw [hfun, RingHom.id_apply, intervalIntegral.integral_smul]
  }
  have hL0_bd : ∀ v : Controls T, ‖L0_lin v‖ ≤ (K0 * T) * ‖v‖ := by
    intro v
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun s => (v (clampIcc hT s)) • Kmat s) (C := K0 * ‖v‖) (by
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) T := by
          rw [Set.uIoc_of_le hT.le] at hs
          exact ⟨hs.1.le, hs.2⟩
        rw [norm_smul, Real.norm_eq_abs]
        have hv : |v (clampIcc hT s)| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v (clampIcc hT s)
        have hK := hK0_bd s hs'
        calc
          |v (clampIcc hT s)| * ‖Kmat s‖ ≤ ‖v‖ * K0 :=
            mul_le_mul hv hK (norm_nonneg _) (norm_nonneg v)
          _ = K0 * ‖v‖ := mul_comm _ _)
    have hsub : |T - 0| = T := by rw [sub_zero, abs_of_pos hT]
    rw [hsub] at hbd_int
    change ‖∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • Kmat s‖ ≤ (K0 * T) * ‖v‖
    linarith
  let L0 : Controls T →L[ℝ] M n := L0_lin.mkContinuous (K0 * T) hL0_bd
  let LmulET : M n →L[ℝ] M n := (LinearMap.mul ℝ (M n) (E T)).toContinuousLinearMap
  let L : Controls T →L[ℝ] M n := LmulET.comp L0
  refine ⟨L, fun v => rfl, ?_⟩
  let w0 : Controls T := ContinuousMap.const _ c
  have hw0_T : U_sol w0 T = E T :=
    const_control_solution hT hA hB hU0 hUderiv c T ⟨hT.le, le_rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := min (1 / (2 * T * (K0 + 1))) (ε / (‖E T‖ * (2 * T ^ 2 * K0 ^ 2) + 1))
  have hδ_pos : 0 < δ := by
    apply lt_min
    · positivity
    · positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Controls T) hδ_pos] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv1 : ‖v‖ ≤ 1 / (2 * T * (K0 + 1)) := le_of_lt (lt_of_lt_of_le hv (min_le_left _ _))
  have hv2 : ‖v‖ ≤ ε / (‖E T‖ * (2 * T ^ 2 * K0 ^ 2) + 1) :=
    le_of_lt (lt_of_lt_of_le hv (min_le_right _ _))
  let W : ℝ → M n := fun t => E (-t) * U_sol (w0 + v) t - 1
  have hW0 : W 0 = 0 := by simp [W, hE0, hU0]
  have hWderiv : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt W ((v (clampIcc hT t)) • (Kmat t * (1 + W t))) (Set.Icc 0 T) t := by
    intro t ht
    have hd1 : HasDerivWithinAt (fun s => E (-s)) (-(E (-t) * (A + c • B))) (Set.Icc 0 T) t :=
      (hasDerivAt_matExp_neg hC t).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (U_sol (w0 + v))
        ((A + (w0 + v) ⟨t, ht⟩ • B) * U_sol (w0 + v) t) (Set.Icc 0 T) t :=
      hUderiv (w0 + v) t ht
    have hprod := (hd1.mul hd2).sub (hasDerivWithinAt_const t (Set.Icc 0 T) (1 : M n))
    have hsimp : -(E (-t) * (A + c • B)) * U_sol (w0 + v) t +
        E (-t) * ((A + (w0 + v) ⟨t, ht⟩ • B) * U_sol (w0 + v) t) - 0 =
        (v (clampIcc hT t)) • (Kmat t * (1 + W t)) := by
      rw [clampIcc_eq_self hT ht, sub_zero]
      have hAB : A + (w0 + v) ⟨t, ht⟩ • B = (A + c • B) + (v ⟨t, ht⟩) • B := by
        simp only [ContinuousMap.add_apply, w0, ContinuousMap.const_apply, add_smul]
        abel
      rw [hAB]
      have h1 : -(E (-t) * (A + c • B)) * U_sol (w0 + v) t +
          E (-t) * (((A + c • B) + (v ⟨t, ht⟩) • B) * U_sol (w0 + v) t) =
          E (-t) * (((v ⟨t, ht⟩) • B) * U_sol (w0 + v) t) := by
        noncomm_ring
      rw [h1]
      have h1W : 1 + W t = E (-t) * U_sol (w0 + v) t := by simp [W]
      rw [h1W]
      simp only [Kmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      congr 1
      calc
        E (-t) * (B * U_sol (w0 + v) t)
            = E (-t) * (B * (1 * U_sol (w0 + v) t)) := by rw [one_mul]
        _ = E (-t) * (B * ((E t * E (-t)) * U_sol (w0 + v) t)) := by rw [hEinv_r t]
        _ = E (-t) * (B * (E t * (E (-t) * U_sol (w0 + v) t))) := by simp only [Matrix.mul_assoc]
    rwa [hsimp] at hprod
  have hWcont : ContinuousOn W (Set.Icc 0 T) :=
    fun t ht => (hWderiv t ht).continuousWithinAt
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩
    (continuous_norm.comp_continuousOn hWcont)
  let S : ℝ := ‖W t0‖
  have hW_le_S : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖W t‖ ≤ S := fun t ht => hmax ht
  have hW'_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(v (clampIcc hT t)) • (Kmat t * (1 + W t))‖ ≤ ‖v‖ * K0 * (1 + S) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs]
    have hv_t : |v (clampIcc hT t)| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v (clampIcc hT t)
    have h1W : ‖(1 : M n) + W t‖ ≤ 1 + S := by
      calc
        ‖(1 : M n) + W t‖ ≤ ‖(1 : M n)‖ + ‖W t‖ := norm_add_le _ _
        _ ≤ 1 + S := add_le_add l2_opNorm_one_le (hW_le_S t ht)
    have hmul : ‖Kmat t * (1 + W t)‖ ≤ K0 * (1 + S) :=
      (norm_mul_le _ _).trans (mul_le_mul (hK0_bd t ht) h1W (norm_nonneg _) hK0_nn)
    calc
      |v (clampIcc hT t)| * ‖Kmat t * (1 + W t)‖ ≤ ‖v‖ * (K0 * (1 + S)) :=
        mul_le_mul hv_t hmul (norm_nonneg _) (norm_nonneg v)
      _ = ‖v‖ * K0 * (1 + S) := by ring
  have hS_step : S ≤ ‖v‖ * K0 * (1 + S) * T := by
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := W) (s := Set.Icc 0 T) (x := 0) (y := t0) (C := ‖v‖ * K0 * (1 + S))
      hWderiv hW'_bd (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ht0
    rw [hW0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0.1] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left ht0.2 (by positivity))
  have hTKv : ‖v‖ * K0 * T ≤ 1 / 2 := by
    have h1 : ‖v‖ * (2 * T * (K0 + 1)) ≤ 1 := by
      have hpos : (0 : ℝ) < 2 * T * (K0 + 1) := by positivity
      exact (le_div_iff₀ hpos).mp hv1
    nlinarith [norm_nonneg v]
  have hS_le_one : S ≤ 1 := by
    have : ‖v‖ * K0 * (1 + S) * T = (‖v‖ * K0 * T) * (1 + S) := by ring
    rw [this] at hS_step
    have h2 : (‖v‖ * K0 * T) * (1 + S) ≤ (1 / 2) * (1 + S) :=
      mul_le_mul_of_nonneg_right hTKv (by linarith [norm_nonneg (W t0)])
    linarith
  have hW_linear : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖W t‖ ≤ 2 * T * K0 * ‖v‖ := by
    intro t ht
    have h1 := hW_le_S t ht
    have h2 : ‖v‖ * K0 * (1 + S) * T ≤ ‖v‖ * K0 * 2 * T := by
      have : 0 ≤ ‖v‖ * K0 * T := by positivity
      nlinarith
    linarith
  let R : ℝ → M n := fun t => W t - ∫ s in (0 : ℝ)..t, (v (clampIcc hT s)) • Kmat s
  have hR0 : R 0 = 0 := by simp [R, hW0]
  have hRderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt R ((v (clampIcc hT t)) • (Kmat t * W t)) (Set.Icc 0 T) t := by
    intro t ht
    have hcont_g : Continuous (fun s => (v (clampIcc hT s)) • Kmat s) :=
      (v.continuous.comp (continuous_clampIcc hT)).smul hKcont
    have hint_deriv : HasDerivWithinAt
        (fun u => ∫ s in (0 : ℝ)..u, (v (clampIcc hT s)) • Kmat s)
        ((v (clampIcc hT t)) • Kmat t) (Set.Icc 0 T) t :=
      (intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
        (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt).hasDerivWithinAt
    have hsub := (hWderiv t ht).sub hint_deriv
    have hsimp : (v (clampIcc hT t)) • (Kmat t * (1 + W t)) - (v (clampIcc hT t)) • Kmat t =
        (v (clampIcc hT t)) • (Kmat t * W t) := by
      rw [mul_add, mul_one, smul_add, add_sub_cancel_left]
    rwa [hsimp] at hsub
  have hR'_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(v (clampIcc hT t)) • (Kmat t * W t)‖ ≤ (2 * T * K0 ^ 2) * ‖v‖ ^ 2 := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs]
    have hv_t : |v (clampIcc hT t)| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v (clampIcc hT t)
    have hmul : ‖Kmat t * W t‖ ≤ K0 * (2 * T * K0 * ‖v‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (hK0_bd t ht) (hW_linear t ht) (norm_nonneg _) hK0_nn)
    calc
      |v (clampIcc hT t)| * ‖Kmat t * W t‖ ≤ ‖v‖ * (K0 * (2 * T * K0 * ‖v‖)) :=
        mul_le_mul hv_t hmul (norm_nonneg _) (norm_nonneg v)
      _ = (2 * T * K0 ^ 2) * ‖v‖ ^ 2 := by ring
  have hRT : ‖R T‖ ≤ (2 * T ^ 2 * K0 ^ 2) * ‖v‖ ^ 2 := by
    have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R) (s := Set.Icc 0 T) (x := 0) (y := T) (C := (2 * T * K0 ^ 2) * ‖v‖ ^ 2)
      hRderiv hR'_bd (convex_Icc 0 T) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    rw [hR0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbd
    linarith
  have herr_eq : U_sol (w0 + v) T - U_sol w0 T - L v = E T * R T := by
    rw [hw0_T]
    change U_sol (w0 + v) T - E T - E T * (∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • Kmat s) =
      E T * (E (-T) * U_sol (w0 + v) T - 1 - ∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • Kmat s)
    rw [mul_sub, mul_sub, mul_one, ← Matrix.mul_assoc, hEinv_r T, one_mul]
  rw [herr_eq]
  calc
    ‖E T * R T‖ ≤ ‖E T‖ * ‖R T‖ := norm_mul_le _ _
    _ ≤ ‖E T‖ * ((2 * T ^ 2 * K0 ^ 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hRT (norm_nonneg _)
    _ = (‖E T‖ * (2 * T ^ 2 * K0 ^ 2)) * ‖v‖ * ‖v‖ := by ring
    _ ≤ (‖E T‖ * (2 * T ^ 2 * K0 ^ 2) + 1) * ‖v‖ * ‖v‖ := by
        have : 0 ≤ ‖v‖ * ‖v‖ := mul_nonneg (norm_nonneg v) (norm_nonneg v)
        nlinarith
    _ ≤ ε * ‖v‖ := by
        have hpos : (0 : ℝ) < ‖E T‖ * (2 * T ^ 2 * K0 ^ 2) + 1 := by positivity
        have h1 : (‖E T‖ * (2 * T ^ 2 * K0 ^ 2) + 1) * ‖v‖ ≤ ε := by
          have := (le_div_iff₀ hpos).mp hv2
          linarith
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

lemma exists_zero_sum_not_prop {n : ℕ} (hn : 3 ≤ n) (β : Fin n → ℝ) :
    ∃ d : Fin n → ℝ, (∑ j : Fin n, d j = 0) ∧ ∀ α : ℝ, ∃ j : Fin n, α * β j ≠ d j := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let d1 : Fin n → ℝ := fun j => if j = i0 then 1 else if j = i1 then -1 else 0
  let d2 : Fin n → ℝ := fun j => if j = i0 then 1 else if j = i2 then -1 else 0
  have hd1_sum : ∑ j : Fin n, d1 j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, d1 j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [d1, hj0, hj1]
    rw [hrest]
    simp [d1, h01.symm]
  have hd2_sum : ∑ j : Fin n, d2 j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h2mem : i2 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h2mem]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i2, d2 j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj2 : j ≠ i2 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [d2, hj0, hj2]
    rw [hrest]
    simp [d2, h02.symm]
  by_cases h1 : ∀ α : ℝ, ∃ j : Fin n, α * β j ≠ d1 j
  · exact ⟨d1, hd1_sum, h1⟩
  · push Not at h1
    obtain ⟨α1, hα1⟩ := h1
    refine ⟨d2, hd2_sum, ?_⟩
    intro α2
    by_contra hα2
    push Not at hα2
    have h1_2 : α1 * β i2 = 0 := by
      have := hα1 i2
      simp only [d1, h02.symm, h12.symm, ↓reduceIte] at this
      exact this
    have h2_2 : α2 * β i2 = -1 := by
      have := hα2 i2
      simp only [d2, h02.symm, ↓reduceIte] at this
      exact this
    have hβ2 : β i2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2_2
      norm_num at h2_2
    have hα1_zero : α1 = 0 := (mul_eq_zero.mp h1_2).resolve_right hβ2
    have h1_0 : α1 * β i0 = 1 := by
      have := hα1 i0
      simp only [d1, ↓reduceIte] at this
      exact this
    rw [hα1_zero, zero_mul] at h1_0
    norm_num at h1_0

theorem singular_and_diff_const_control {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : IsSu A) (hB : IsSu B)
    {U_sol : Controls T → ℝ → M n}
    (hU0 : ∀ w, U_sol w 0 = 1)
    (hUderiv : ∀ w t (ht : t ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (U_sol w) ((A + w ⟨t, ht⟩ • B) * U_sol w t) (Set.Icc 0 T) t)
    (c : ℝ) :
    DifferentiableAt ℝ (fun w => U_sol w T) (ContinuousMap.const _ c) ∧
    Singular (fun w => U_sol w T) (ContinuousMap.const _ c) := by
  let hC : star (A + c • B) = -(A + c • B) := star_add_smul_eq_neg hA hB c
  let hH := isHermitian_I_smul hC
  let U : M n := (hH.eigenvectorUnitary : M n)
  let Us : M n := (star hH.eigenvectorUnitary : M n)
  let μ := hH.eigenvalues
  let E : ℝ → M n := fun s => U * diagExp μ s * Us
  have hUsU : Us * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUs : U * Us = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstarU : star U = Us := rfl
  have hstarUs : star Us = U := by
    dsimp only [Us, U]
    exact star_star _
  have hEinv_l : ∀ s, E (-s) * E s = 1 := by
    intro s
    calc
      E (-s) * E s = U * diagExp μ (-s) * (Us * U) * diagExp μ s * Us := by
          simp only [E, Matrix.mul_assoc]
      _ = U * (diagExp μ (-s) * diagExp μ s) * Us := by
          rw [hUsU]; simp only [Matrix.mul_assoc, mul_one]
      _ = 1 := by rw [diagExp_neg_mul, mul_one, hUUs]
  obtain ⟨L, hL_eq, hLfderiv⟩ := hasFDerivAt_const_control hT hA hB hU0 hUderiv c
  refine ⟨hLfderiv.differentiableAt, ?_⟩
  let Btilde : M n := Us * B * U
  let β : Fin n → ℝ := fun j => (Btilde j j).im
  obtain ⟨d, hd_sum, hd_noprop⟩ := exists_zero_sum_not_prop hn β
  let DX : M n := Matrix.diagonal fun j => (d j : ℂ) * Complex.I
  let X : M n := U * DX * Us
  have hX_su : IsSu X := by
    constructor
    · change star (U * DX * Us) = -(U * DX * Us)
      rw [star_mul, star_mul, hstarUs, hstarU]
      have hstarDX : star DX = -DX := by
        ext i j
        by_cases h : i = j
        · subst h
          simp [DX]
        · simp [DX, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
      rw [hstarDX]
      simp [Matrix.mul_assoc]
    · have htr1 : Matrix.trace (U * DX * Us) = Matrix.trace (Us * (U * DX)) :=
        Matrix.trace_mul_comm (U * DX) Us
      rw [htr1, ← Matrix.mul_assoc, hUsU, one_mul]
      simp only [Matrix.trace, Matrix.diag, DX, Matrix.diagonal_apply_eq]
      rw [← Finset.sum_mul]
      have hcast : (∑ j : Fin n, (d j : ℂ)) = ((∑ j : Fin n, d j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hd_sum]
      simp
  refine ⟨X, hX_su, ?_⟩
  intro v hv_eq
  have hw0_T : U_sol (ContinuousMap.const _ c) T = E T :=
    const_control_solution hT hA hB hU0 hUderiv c T ⟨hT.le, le_rfl⟩
  dsimp only at hv_eq
  rw [hLfderiv.fderiv, hw0_T, hL_eq v] at hv_eq
  have hv_eq' : E T * (∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • (E (-s) * B * E s)) = E T * X :=
    hv_eq
  have hint_eq : (∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • (E (-s) * B * E s)) = X := by
    have hmul := congrArg (fun Z : M n => E (-T) * Z) hv_eq'
    simpa only [← Matrix.mul_assoc, hEinv_l T, one_mul] using hmul
  let α : ℝ := ∫ s in (0 : ℝ)..T, v (clampIcc hT s)
  obtain ⟨j, hj⟩ := hd_noprop α
  apply hj
  let φ : M n →L[ℝ] ℂ :=
    ({ toFun := fun Z => (Us * Z * U) j j
       map_add' := fun Z1 Z2 => by simp [mul_add, add_mul]
       map_smul' := fun r Z => by simp } :
      M n →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hEcont : Continuous E := matExp_continuous hC
  have hKcont : Continuous (fun s => E (-s) * B * E s) :=
    ((hEcont.comp continuous_neg).mul continuous_const).mul hEcont
  have hint_able : IntervalIntegrable (fun s => (v (clampIcc hT s)) • (E (-s) * B * E s))
      MeasureTheory.volume 0 T :=
    ((v.continuous.comp (continuous_clampIcc hT)).smul hKcont).intervalIntegrable 0 T
  have hφ_int := φ.intervalIntegral_comp_comm hint_able
  have hφ_const : ∀ s : ℝ, φ ((v (clampIcc hT s)) • (E (-s) * B * E s)) =
      (v (clampIcc hT s)) • Btilde j j := by
    intro s
    rw [map_smul]
    congr 1
    change (Us * (E (-s) * B * E s) * U) j j = Btilde j j
    have hconj : Us * (E (-s) * B * E s) * U = diagExp μ (-s) * Btilde * diagExp μ s := by
      calc
        Us * (E (-s) * B * E s) * U
            = (Us * U) * diagExp μ (-s) * (Us * B * U) * diagExp μ s * (Us * U) := by
                simp only [E, Matrix.mul_assoc]
        _ = diagExp μ (-s) * Btilde * diagExp μ s := by
                rw [hUsU]; simp only [Btilde, one_mul, mul_one, Matrix.mul_assoc]
    rw [hconj]
    simp only [diagExp, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_assoc, mul_comm (Btilde j j), ← mul_assoc, ← Complex.exp_add]
    have hzero : -(Complex.I * (((-s : ℝ) : ℂ) * (μ j : ℂ))) +
        -(Complex.I * ((s : ℂ) * (μ j : ℂ))) = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]
  have hφ_X : φ X = (d j : ℂ) * Complex.I := by
    change (Us * (U * DX * Us) * U) j j = (d j : ℂ) * Complex.I
    have h1 : Us * (U * DX * Us) * U = DX := by
      calc
        Us * (U * DX * Us) * U = (Us * U) * DX * (Us * U) := by simp only [Matrix.mul_assoc]
        _ = DX := by rw [hUsU, one_mul, mul_one]
    rw [h1]
    simp [DX]
  have hval : α • Btilde j j = (d j : ℂ) * Complex.I := by
    calc
      α • Btilde j j
          = ∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • Btilde j j := by
              rw [intervalIntegral.integral_smul_const]
      _ = ∫ s in (0 : ℝ)..T, φ ((v (clampIcc hT s)) • (E (-s) * B * E s)) := by
              congr 1; funext s; exact (hφ_const s).symm
      _ = φ (∫ s in (0 : ℝ)..T, (v (clampIcc hT s)) • (E (-s) * B * E s)) := hφ_int
      _ = φ X := by rw [hint_eq]
      _ = (d j : ℂ) * Complex.I := hφ_X
  have him := congrArg Complex.im hval
  simpa [β, Complex.real_smul] using him

theorem nonisolated_const_control {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T)
    {A B : M n} (hA : IsSu A) (hB : IsSu B)
    {U_sol : Controls T → ℝ → M n}
    (hU0 : ∀ w, U_sol w 0 = 1)
    (hUderiv : ∀ w t (ht : t ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (U_sol w) ((A + w ⟨t, ht⟩ • B) * U_sol w t) (Set.Icc 0 T) t)
    (c ε : ℝ) (hε : 0 < ε) :
    ∃ w : Controls T,
      0 < dist w (ContinuousMap.const _ c) ∧
      dist w (ContinuousMap.const _ c) < ε ∧
      Singular (fun v => U_sol v T) w := by
  let w : Controls T := ContinuousMap.const _ (c + ε / 2)
  let w0 : Controls T := ContinuousMap.const _ c
  let x0 : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  refine ⟨w, ?_, ?_, (singular_and_diff_const_control hn hT hA hB hU0 hUderiv (c + ε / 2)).2⟩
  · have hge : ‖(w - w0) x0‖ ≤ ‖w - w0‖ :=
      ContinuousMap.norm_coe_le_norm (w - w0) x0
    rw [← dist_eq_norm] at hge
    have hval : ‖(w - w0) x0‖ = ε / 2 := by
      simp only [ContinuousMap.sub_apply, w, w0, ContinuousMap.const_apply, add_sub_cancel_left,
        Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    linarith
  · have hle : dist w (ContinuousMap.const _ c) ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (by linarith)]
      intro x
      simp only [w, ContinuousMap.const_apply, Real.dist_eq, add_sub_cancel_left]
      exact le_of_eq (abs_of_pos (by linarith))
    linarith

end MO227791

theorem OMA.solution : type_of% @OMA.S_mo_227791.main := by
  intro n hn T hT A B hA hB _ U hU0 _ hUderiv _ c
  have hsd := MO227791.singular_and_diff_const_control hn hT hA hB hU0 hUderiv c
  exact ⟨hsd.1, hsd.2, fun ε hε => MO227791.nonisolated_const_control hn hT hA hB hU0 hUderiv c ε hε⟩
