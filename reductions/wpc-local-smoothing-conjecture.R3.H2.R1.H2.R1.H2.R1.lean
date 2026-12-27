import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.Calculus.Quaternion.Holomorphic ===
section
namespace OAI.Analysis.Calculus.Quaternion
noncomputable section
open scoped Topology
theorem hessian_norm_sq_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℝ (fderiv ℝ f) x v) w) +
        inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hf₁ := hf.differentiableAt (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu := hf.norm_sq ℝ
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun y => fderiv ℝ (fun q => ‖f q‖ ^ 2) y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [(hy.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp
  have hleft := congrArg (fun L : E →L[ℝ] ℝ => L v) heq.fderiv_eq
  rw [fderiv_clm_apply hu₂ (differentiableAt_const w)] at hleft
  have hfw := hf₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hr := (hf₁.hasFDerivAt.inner ℝ hfw).const_mul (2 : ℝ)
  rw [hr.fderiv] at hleft
  simpa [fderivInnerCLM] using hleft
theorem hessian_norm_sq_holomorphic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℂ (fderiv ℂ f) x v) w) +
        inner ℝ (fderiv ℂ f x v) (fderiv ℂ f x w)) := by
  rw [hessian_norm_sq_comp (hf.restrict_scalars ℝ)]
  have hD := ((hf.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hH := congrArg (fun L => L ![v, w])
    (hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply] at hH
  change (fderiv ℂ (fderiv ℂ f) x v) w = (fderiv ℝ (fderiv ℝ f) x v) w at hH
  rw [← hH, hD]
  rfl
public def imaginarySlot : Fin 3 → ℂ := ![0, 1, Complex.I]
public def imaginaryDirection {ι : Type*} [DecidableEq ι] (a : ι) (α : Fin 3) : ι → ℂ :=
  imaginarySlot α • Pi.single a 1
public def imaginaryHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : Matrix ι ι Q :=
  hessianMap threeSlots (fun p q =>
    (fderiv ℝ (fderiv ℝ u) z (imaginaryDirection p.1 p.2)) (imaginaryDirection q.1 q.2))
public def imaginaryGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℂ) → ℝ) (z : ι → ℂ) : ι → Q :=
  fun a => ∑ α : Fin 3, (fderiv ℝ u z (imaginaryDirection a α)) • threeSlots α
theorem imaginaryGradient_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℂ f z) (a : ι) :
    imaginaryGradient (fun y => ‖f y‖ ^ 2) z a =
      (2 : ℝ) • (OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * f z) * OAI.Analysis.Calculus.Current.qi) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv
  simp only [imaginaryGradient, hd]
  simp only [two_smul,
    imaginaryDirection]
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi,
    Fin.sum_univ_succ] ; ring
private theorem holomorphic_hessian_algebra (u ja jb h : ℂ) :
    (∑ α : Fin 3, ∑ β : Fin 3,
      (2 * (inner ℝ u (imaginarySlot α * imaginarySlot β * h) +
        inner ℝ (imaginarySlot α * ja) (imaginarySlot β * jb))) •
          (threeSlots α * star (threeSlots β))) =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star ja * jb) := by
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, Fin.sum_univ_succ] <;> ring
theorem imaginaryHessian_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : ContDiffAt ℂ 2 f z) (a b : ι) :
    imaginaryHessian (fun y => ‖f y‖ ^ 2) z a b =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * fderiv ℂ f z (Pi.single b 1)) := by
  have hD (c : ι) (α : Fin 3) :
      fderiv ℂ f z (imaginaryDirection c α) =
        imaginarySlot α * fderiv ℂ f z (Pi.single c 1) := by
    simp only [imaginaryDirection, map_smul, smul_eq_mul]
  have hH (α β : Fin 3) :
      (fderiv ℂ (fderiv ℂ f) z (imaginaryDirection a α)) (imaginaryDirection b β) =
        imaginarySlot α * imaginarySlot β *
          ((fderiv ℂ (fderiv ℂ f) z (Pi.single a 1)) (Pi.single b 1)) := by
    simp only [imaginaryDirection, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [imaginaryHessian, hessianMap, hessian_norm_sq_holomorphic hf, hD, hH]
  exact holomorphic_hessian_algebra _ _ _ _
theorem hessian_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (s : Finset κ) (f : κ → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x v) w =
      ∑ i ∈ s, (fderiv ℝ (fderiv ℝ (f i)) x v) w := by
  have heq : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ s, fderiv ℝ (f i) y) := by
    have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y := by
      apply (Filter.eventually_all_finset s).mpr
      intro i hi
      exact (hf i hi).eventually (by norm_num)
    filter_upwards [he] with y hy
    exact fderiv_fun_sum (fun i hi => (hy i hi).differentiableAt (by norm_num))
  rw [heq.fderiv_eq, fderiv_fun_sum (fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp only [sum_apply]
theorem imaginaryHessian_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, f i y) z = ∑ i, imaginaryHessian (f i) z := by
  apply Matrix.ext
  intro a b
  simp only [imaginaryHessian, hessianMap, hessian_finset_sum _ _ (fun i _ => hf i),
    Finset.sum_smul, Matrix.sum_apply]
  conv_lhs =>
    arg 2
    ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
theorem imaginaryHessian_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryHessian (fun y => f y - c) z = imaginaryHessian f z := by
  have he : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const c
  simp only [imaginaryHessian, he]
theorem imaginaryGradient_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryGradient (fun y => f y - c) z = imaginaryGradient f z := by
  funext a
  simp only [imaginaryGradient, fderiv_sub_const]
theorem imaginaryGradient_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, DifferentiableAt ℝ (f i) z) (a : ι) :
    imaginaryGradient (fun y => ∑ i, f i y) z a = ∑ i, imaginaryGradient (f i) z a := by
  simp only [imaginaryGradient, fderiv_fun_sum (fun i _ => hf i), sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
open scoped Matrix in
theorem imaginaryHessian_holomorphic_squares {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℂ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℂ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, ‖f i y‖ ^ 2) z =
      (4 : ℝ) • ((Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK
          (fderiv ℂ (f i) z (Pi.single a 1))))ᴴ *
        Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK (fderiv ℂ (f i) z (Pi.single a 1)))) := by
  rw [imaginaryHessian_sum _ (fun i => (hf i).restrict_scalars ℝ |>.norm_sq ℂ)]
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply, imaginaryHessian_norm_sq (hf _), Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, OAI.Analysis.Calculus.Current.complexK_star,
    ← map_mul, Finset.smul_sum]
end
end OAI.Analysis.Calculus.Quaternion
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.Gram ===
section
namespace OAI.Analysis.Calculus.Quaternion
noncomputable section
open scoped Matrix
theorem quaternionGram_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) :
    (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re = ∑ i, Quaternion.normSq ((J *ᵥ x) i) := by
  classical
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  change (∑ i, star ((J *ᵥ x) i) * (J *ᵥ x) i).re = _
  simp only [Quaternion.star_mul_self]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]
theorem quaternionGram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : 0 ≤ (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re := by
  rw [quaternionGram_quadratic]
  exact Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg)
theorem quaternionGram_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : (Jᴴ * J) *ᵥ x = 0 ↔ J *ᵥ x = 0 := by
  constructor
  · intro h
    have he := quaternionGram_quadratic J x
    rw [h] at he
    simp only [dotProduct_zero, Quaternion.re_zero] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq ((J *ᵥ x) i)))).mp he.symm
    funext i
    exact Quaternion.normSq_eq_zero.mp (hz i (Finset.mem_univ i))
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
theorem quaternionGram_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) (hx : J *ᵥ x ≠ 0) :
    0 < (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re := by
  rw [quaternionGram_quadratic]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg))
  intro hz
  apply hx
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    (Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq ((J *ᵥ x) i)))).mp hz.symm
  funext i
  exact Quaternion.normSq_eq_zero.mp (hi i (Finset.mem_univ i))
end
end OAI.Analysis.Calculus.Quaternion
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Hessian ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
open scoped Matrix
theorem contDiffAt_fiberMap_complex {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    ContDiffAt ℂ 2 (fun q => fiberMap w a q i) z := by
  cases i <;> unfold fiberMap phi ratio <;>
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
theorem fderiv_fiberMap {d : ℕ} (w a : ℝ) (z h : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) :
    fderiv ℂ (fun q => fiberMap w a q i) z h = (fiberJacobian w a z *ᵥ h) i := by
  have hf := (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℂ => fun b => z b + t * h b) h 0 := by
    exact ((((hasDerivAt_id (0 : ℂ)).smul_const h).const_add z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by funext b; simp)).congr_deriv (by simp)
  have hf' : HasFDerivAt (fun q => fiberMap w a q i)
      (fderiv ℂ (fun q => fiberMap w a q i) z) (fun b => z b + (0 : ℂ) * h b) := by
    simpa only [zero_mul, add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 hl
  exact hh.unique (hasDerivAt_fiberMap_complexLine w a z h hY i)
theorem fderiv_fiberMap_single {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    fderiv ℂ (fun q => fiberMap w a q i) z (Pi.single b 1) = fiberJacobian w a z i b := by
  rw [fderiv_fiberMap w a z _ hY i]
  simp only [Matrix.mulVec_single_one]
  rfl
public def quaternionFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Index d) (Quaternion ℝ) :=
  fun i b => complexK (fiberJacobian w a z i b)
public def fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fiberDefining w a) z
theorem fiberHessian_factorization {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) :
    fiberHessian w a z =
      (4 : ℝ) • ((quaternionFiberJacobian w a z)ᴴ * quaternionFiberJacobian w a z) := by
  unfold fiberHessian fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryHessian_sub_const]
  have hh := OAI.Analysis.Calculus.Quaternion.imaginaryHessian_holomorphic_squares (fun i q => fiberMap w a q i)
    (fun i => contDiffAt_fiberMap_complex w a z hY i)
  simp only [fderiv_fiberMap_single w a z hY] at hh
  exact hh
theorem quaternionFiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    quaternionFiberJacobian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  funext i
  have h := congrFun (fiberJacobian_kernel w a z) i
  have hh := congrArg complexK h
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero,
    quaternionFiberJacobian, Pi.zero_apply] using hh
theorem fiberHessian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    fiberHessian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, quaternionFiberJacobian_kernel, Matrix.mulVec_zero, smul_zero]
theorem fiberHessian_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Index d → Quaternion ℝ) : 0 ≤ (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_nonneg (quaternionFiberJacobian w a z) v)
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Quaternion ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
open scoped Matrix
public def quaternionFirst : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.re, q.imK⟩
  map_zero' := rfl
  map_add' _ _ := rfl
public def quaternionSecond : Quaternion ℝ →+ ℂ where
  toFun q := ⟨q.imI, q.imJ⟩
  map_zero' := rfl
  map_add' _ _ := rfl
theorem quaternionFirst_complexK_mul (c : ℂ) (q : Quaternion ℝ) :
    quaternionFirst (complexK c * q) = c * quaternionFirst q := by
  apply Complex.ext
  · change (complexK c * q).re = c.re * q.re - c.im * q.imK; simp [complexK]
  · change (complexK c * q).imK = c.re * q.imK + c.im * q.re; simp [complexK]
theorem quaternionSecond_complexK_mul (c : ℂ) (q : Quaternion ℝ) :
    quaternionSecond (complexK c * q) = c * quaternionSecond q := by
  apply Complex.ext
  · change (complexK c * q).imI = c.re * q.imI - c.im * q.imJ; simp [complexK]
  · change (complexK c * q).imJ = c.re * q.imJ + c.im * q.imI; simp [complexK]
theorem quaternion_eq_of_components {q r : Quaternion ℝ}
    (h₁ : quaternionFirst q = quaternionFirst r)
    (h₂ : quaternionSecond q = quaternionSecond r) : q = r := by
  apply Quaternion.ext
  · exact congrArg Complex.re h₁
  · exact congrArg Complex.re h₂
  · exact congrArg Complex.im h₂
  · exact congrArg Complex.im h₁
theorem fiberJacobian_first_of_quaternion_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    fiberJacobian w a z *ᵥ (fun b => quaternionFirst (v b)) = 0 := by
  funext i
  have h := congrArg quaternionFirst (congrFun hJ i)
  simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, map_sum,
    quaternionFirst_complexK_mul, Pi.zero_apply, map_zero] using h
theorem fiberJacobian_second_of_quaternion_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    fiberJacobian w a z *ᵥ (fun b => quaternionSecond (v b)) = 0 := by
  funext i
  have h := congrArg quaternionSecond (congrFun hJ i)
  simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, map_sum,
    quaternionSecond_complexK_mul, Pi.zero_apply, map_zero] using h
theorem quaternionFiberJacobian_kernel_unique {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) :
    v = fun b => complexK (fiberKernelVector z b) * v none := by
  have h₁ := fiberJacobian_kernel_unique w a z _ hw ha hY
    (fiberJacobian_first_of_quaternion_kernel w a z v hJ)
  have h₂ := fiberJacobian_kernel_unique w a z _ hw ha hY
    (fiberJacobian_second_of_quaternion_kernel w a z v hJ)
  funext b
  apply quaternion_eq_of_components
  · rw [quaternionFirst_complexK_mul]
    exact congrFun h₁ b
  · rw [quaternionSecond_complexK_mul]
    exact congrFun h₂ b
theorem quaternionFiberJacobian_spatial_injective {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) (htime : v none = v (some none))
    (hJ : quaternionFiberJacobian w a z *ᵥ v = 0) : v = 0 := by
  have h₁ := fiberJacobian_spatial_injective w a z _ hw ha hY hD
    (congrArg quaternionFirst htime) (fiberJacobian_first_of_quaternion_kernel w a z v hJ)
  have h₂ := fiberJacobian_spatial_injective w a z _ hw ha hY hD
    (congrArg quaternionSecond htime) (fiberJacobian_second_of_quaternion_kernel w a z v hJ)
  funext b
  apply quaternion_eq_of_components
  · exact congrFun h₁ b
  · exact congrFun h₂ b
theorem fiberHessian_spatial_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) (htime : v none = v (some none)) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  have hJ : quaternionFiberJacobian w a z *ᵥ v ≠ 0 := by
    intro h
    exact hv (quaternionFiberJacobian_spatial_injective w a z v hw ha hY hD htime h)
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_pos (by norm_num : (0 : ℝ) < 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_pos (quaternionFiberJacobian w a z) v hJ)
theorem fiberHessian_kernel_iff {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ v = 0 ↔ quaternionFiberJacobian w a z *ᵥ v = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec]
  rw [smul_eq_zero_iff_right (by norm_num : (4 : ℝ) ≠ 0)]
  exact OAI.Analysis.Calculus.Quaternion.quaternionGram_kernel _ _
theorem fiberHessian_kernel_unique {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) :
    v = fun b => complexK (fiberKernelVector z b) * v none :=
  quaternionFiberJacobian_kernel_unique w a z v hw ha hY
    ((fiberHessian_kernel_iff w a z hY v).mp hH)
theorem fiberHessian_spatial_pos_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z ≤ 0) (htime : v none = v (some none)) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ v)).re :=
  fiberHessian_spatial_pos (1 / 10) a z v (by norm_num) ha hY
    (fiberDenominator_ne_zero_on_fiber a z hr) htime hv
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Normal ===
section
namespace OAI.Analysis.Calculus.Current
noncomputable section
open scoped Matrix
public def fiberGradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : Index d → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.imaginaryGradient (fiberDefining w a) z
theorem fiberGradient_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    fiberGradient w a z b = (2 : ℝ) •
      (((quaternionFiberJacobian w a z)ᴴ *ᵥ (fun i => complexK (fiberMap w a z i))) b * qi) := by
  unfold fiberGradient fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sub_const, OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sum _ (fun i =>
    ((contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)).restrictScalars ℝ |>.norm_sq ℂ)]
  simp_rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_norm_sq
    ((contDiffAt_fiberMap_complex w a z hY _).differentiableAt (by norm_num)),
    fderiv_fiberMap_single w a z hY]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, quaternionFiberJacobian,
    complexK_star, ← map_mul, ← Finset.sum_mul, ← Finset.smul_sum]
private theorem gradient_pairing_algebra {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    (∑ b, star ((2 : ℝ) • (u b * qi)) * v b) =
      (2 : ℝ) • (star qi * (star u ⬝ᵥ v)) := by
  simp only [Quaternion.star_smul, star_mul, smul_mul_assoc, Finset.smul_sum,
    dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
theorem fiberHessian_kernel_orthogonal_gradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ)
    (hH : fiberHessian w a z *ᵥ v = 0) : star (fiberGradient w a z) ⬝ᵥ v = 0 := by
  have hJ := (fiberHessian_kernel_iff w a z hY v).mp hH
  have hp : star ((quaternionFiberJacobian w a z)ᴴ *ᵥ
      (fun i => complexK (fiberMap w a z i))) ⬝ᵥ v = 0 := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      hJ, dotProduct_zero]
  simp only [dotProduct, Pi.star_apply, fiberGradient_formula w a z hY]
  rw [gradient_pairing_algebra, hp, mul_zero, smul_zero]
theorem fiberHessian_kernel_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) :
    (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
  have hJ := congrFun ((fiberHessian_kernel_iff w a z hY v).mp hH) none
  have he : complexK (10 / (a : ℂ)) * (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, fiberJacobian,
      map_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] using hJ
  have hc : complexK (10 / (a : ℂ)) ≠ 0 := by
    intro hz
    have heq := congrArg quaternionFirst hz
    change (10 / (a : ℂ)) = 0 at heq
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    exact (div_ne_zero (by norm_num) haC) heq
  exact (mul_eq_zero.mp he).resolve_left hc
theorem fderiv_phi_single {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    fderiv ℂ (phi : (Index d → ℂ) → ℂ) z (Pi.single b 1) = phaseRow (ratio z) b := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hh := fderiv_fiberMap_single 1 10 z hY none b
  rw [he] at hh
  simpa [fiberJacobian] using hh
public def backgroundHessian {d : ℕ} (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun q => ‖phi q‖ ^ 2) z
theorem backgroundHessian_formula {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    backgroundHessian z = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (phi : (Index d → ℂ) → ℂ) z := by
    rw [← he]
    exact contDiffAt_fiberMap_complex 1 10 z hY none
  apply Matrix.ext
  intro a b
  simp only [backgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf, fderiv_phi_single z hY,
    Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, ← complexK_star, star_star, map_mul]
theorem fiberHessian_kernel_background {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) : backgroundHessian z *ᵥ v = 0 := by
  have ht := fiberHessian_kernel_tangent_phi w a z v ha hY hH
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hz : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ v = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star, ht, mul_zero, Pi.zero_apply]
  rw [hz, smul_zero]
end
end OAI.Analysis.Calculus.Current
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open OAI.Analysis.Calculus.Current
open scoped Matrix
theorem realCLM_complex_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => arg 2; rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
theorem imaginaryGradient_real_comp_holomorphic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z)) (a : ι) :
    imaginaryGradient (fun y => g (f y)) z a =
      OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1))) *
        ((fderiv ℝ g (f z) 1) • OAI.Analysis.Calculus.Current.qi + (fderiv ℝ g (f z) Complex.I) • OAI.Analysis.Calculus.Current.qj) := by
  have hd : fderiv ℝ (fun y => g (f y)) z =
      (fderiv ℝ g (f z)).comp ((fderiv ℂ f z).restrictScalars ℝ) := by
    simpa only [Function.comp_def] using
      (hg.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)).fderiv
  simp only [imaginaryGradient, hd, ContinuousLinearMap.comp_apply]
  change (∑ α : Fin 3, (fderiv ℝ g (f z))
    ((fderiv ℂ f z) (imaginarySlot α • Pi.single a 1)) • threeSlots α) = _
  rw [Fin.sum_univ_three]
  change (fderiv ℝ g (f z)) ((fderiv ℂ f z) (0 • Pi.single a 1)) • (1 : Q) +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (1 • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qi +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (Complex.I • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qj = _
  simp only [zero_smul, one_smul, map_zero, map_smul, smul_eq_mul, zero_add]
  rw [realCLM_complex_apply _ (fderiv ℂ f z (Pi.single a 1)),
    realCLM_complex_apply _ (Complex.I * fderiv ℂ f z (Pi.single a 1))]
  ext <;> simp [OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi, OAI.Analysis.Calculus.Current.qj] ; ring
theorem imaginaryGradient_real_comp_annihilates
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z))
    (A : Matrix ι ι Q)
    (htan : ∀ b, ∑ a, OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) * A a b = 0) :
    star (imaginaryGradient (fun y => g (f y)) z) ᵥ* A = 0 := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply,
    imaginaryGradient_real_comp_holomorphic hf hg, star_mul]
  have hstar (a : ι) :
      star (OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1)))) =
        OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) := by
    ext <;> simp [OAI.Analysis.Calculus.Current.complexK]
  simp only [hstar, mul_assoc, ← Finset.mul_sum, htan, mul_zero, Pi.zero_apply]
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise ContDiff
theorem currentDirection_snd {d : ℕ} (p : Index d × Fin 3) :
    (currentDirection p).2 = OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2 := by
  obtain ⟨a, α⟩ := p
  fin_cases α <;> simp [currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  funext i
  simp [Pi.single_apply]
theorem currentGradient_snd {d : ℕ} {g : (Index d → ℂ) → ℝ}
    {x : Index d → ℝ} {z : Index d → ℂ} (hg : DifferentiableAt ℝ g z) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z := by
  have hF : fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) =
      (fderiv ℝ g z).comp (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! (hg.hasFDerivAt.comp (x, z)
      (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.Calculus.Quaternion.imaginaryGradient, hF, ContinuousLinearMap.comp_apply]
  change (∑ α, fderiv ℝ g z ((currentDirection (a, α)).2) • OAI.Analysis.Calculus.Quaternion.threeSlots α) = _
  simp only [currentDirection_snd]
theorem current_smul_divergence_zero {d : ℕ}
    {g : (Index d → ℂ) → ℝ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hg : DifferentiableAt ℝ g z)
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (hG : star (OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z) ᵥ* A x z = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (fun q w => g w • A q w) x z) b = 0 := by
  have hg' : DifferentiableAt ℝ (fun p : CurrentSpace d => g p.2) (x, z) :=
    hg.comp (x, z) differentiableAt_snd
  have hweighted : DifferentiableAt ℝ
      (fun p : CurrentSpace d => g p.2 • A p.1 p.2) (x, z) := hg'.smul hA
  have hG' : star (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)))
        ᵥ* A x z = 0 := by
    rw [currentGradient_snd hg]
    exact hG
  have h := OAI.Analysis.Calculus.Quaternion.strongDivergence_current_smul_zero OAI.Analysis.Calculus.Quaternion.threeSlots currentDirection hg' hA hG'
    (fun j => by simpa only [fderiv_currentDirection hA] using hdiv j) b
  simpa only [fderiv_currentDirection (A := fun q w => g w • A q w) hweighted] using h
public def cutoffCurrent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  g (phi z / (a : ℂ)) • A x z
theorem cutoffCurrent_divergence_zero {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ} (hY : z none ≠ 0)
    (hg : DifferentiableAt ℝ g (phi z / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (htan : ∀ b, ∑ c, complexK (phaseRow (ratio z) c) * A x z c b = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative (cutoffCurrent g a A) x z) b = 0 := by
  have hφ : DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
    unfold phi
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
  have hscale : DifferentiableAt ℝ (fun q : ℂ => q / (a : ℂ)) (phi z) := by fun_prop
  have hgscale : DifferentiableAt ℝ (fun q : ℂ => g (q / (a : ℂ))) (phi z) :=
    hg.comp (phi z) hscale
  apply current_smul_divergence_zero (hgscale.comp z (hφ.restrictScalars ℝ)) hA
    _ hdiv b
  apply OAI.Analysis.Calculus.Quaternion.imaginaryGradient_real_comp_annihilates hφ hgscale
  simpa only [fderiv_phi_single z hY] using htan
theorem cutoffWaveCurrent_divergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (g : ℂ → ℝ) (a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hg : DifferentiableAt ℝ g (phi z / (a : ℂ))) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (cutoffCurrent g a (waveCurrent κ cR cI v)) x z) b = 0 := by
  apply cutoffCurrent_divergence_zero g a hY hg
  · apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    exact (contDiffAt_waveCurrent κ cR cI v x z hY i j).differentiableAt (by simp)
  · intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      waveCurrent_image_tangent κ cR cI v x z (Pi.single j 1)
  · exact waveCurrent_strongDivergence κ cR cI v x z hY
theorem cutoffCurrent_zero_of_outside {d : ℕ} (g : ℂ → ℝ) (a R : ℝ)
    (hg : ∀ q : ℂ, R ≤ ‖q‖ → g q = 0)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hz : R ≤ ‖phi z / (a : ℂ)‖) :
    cutoffCurrent g a A x z = 0 := by
  simp [cutoffCurrent, hg _ hz]
theorem cutoffCurrent_eq_of_inside {d : ℕ} (g : ℂ → ℝ) (a r : ℝ)
    (hg : ∀ q : ℂ, ‖q‖ ≤ r → g q = 1)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hz : ‖phi z / (a : ℂ)‖ ≤ r) :
    cutoffCurrent g a A x z = A x z := by
  simp [cutoffCurrent, hg _ hz]
public def phaseBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 100
  rOut := 1 / 20
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public def phaseCutoff : ℂ → ℝ := phaseBump
theorem phaseCutoff_contDiff : ContDiff ℝ ∞ phaseCutoff := phaseBump.contDiff
theorem phaseCutoff_nonneg (q : ℂ) : 0 ≤ phaseCutoff q := phaseBump.nonneg
theorem phaseCutoff_le_one (q : ℂ) : phaseCutoff q ≤ 1 := phaseBump.le_one
theorem phaseCutoff_eq_one (q : ℂ) (hq : ‖q‖ ≤ 1 / 100) : phaseCutoff q = 1 := by
  apply phaseBump.one_of_mem_closedBall
  simpa [phaseBump, Metric.mem_closedBall, dist_zero_right] using hq
theorem phaseCutoff_eq_zero (q : ℂ) (hq : 1 / 20 ≤ ‖q‖) : phaseCutoff q = 0 := by
  apply phaseBump.zero_of_le_dist
  simpa [phaseBump, dist_zero_right] using hq
theorem cutoffCurrent_isHermitian {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hA : (A x z).IsHermitian) :
    (cutoffCurrent g a A x z).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, cutoffCurrent, Matrix.smul_apply, Quaternion.star_smul]
  rw [hA.apply]
theorem cutoffCurrent_image_tangent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : ∀ v, ∑ b, complexK (phaseRow (ratio z) b) * (A x z *ᵥ v) b = 0)
    (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    ∑ b, complexK (phaseRow (ratio z) b) * (cutoffCurrent g a A x z *ᵥ v) b = 0 := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, hA, smul_zero]
theorem cutoffCurrent_quadratic_nonneg {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hg : 0 ≤ g (phi z / (a : ℂ)))
    (hA : ∀ v, 0 ≤ (∑ b, star (v b) * (A x z *ᵥ v) b).re) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    0 ≤ (∑ b, star (v b) * (cutoffCurrent g a A x z *ᵥ v) b).re := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, Quaternion.re_smul, smul_eq_mul]
  exact mul_nonneg hg (hA v)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.Polarization ===
section
namespace OAI.Analysis.Calculus.Quaternion
noncomputable section
section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly
end Trilinear
section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
public def cubicContraction (T : ι → ι → ι → ℝ) (C : ι → ι → ι → W) : W :=
  ∑ i, ∑ j, ∑ k, T i j k • C i j k
theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]
theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6
end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.ThirdTensor ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
public def coefficientTrilinear (C : ι → ι → ι → W) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] W :=
  ∑ i, ∑ j, ∑ k, (LinearMap.proj i).smulRight
    ((LinearMap.proj j).smulRight ((LinearMap.proj k).smulRight (C i j k)))
omit [DecidableEq ι] in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]
theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]
theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp
theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CofactorSymbol ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open scoped Matrix
variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
public def hessianLinearMap (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Matrix m m Q where
  toFun := hessianMap e
  map_add' := hessianMap_add e
  map_smul' c A := hessianMap_smul e A c
public def hessianSymbolComponent (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (p : m × s) (b : m) : Matrix (m × s) (m × s) ℝ →ₗ[ℝ] Q where
  toFun H := star (e p.2) * D (hessianMap e H) p.1 b
  map_add' H K := by simp [hessianMap_add, map_add, mul_add]
  map_smul' c H := by simp [hessianMap_smul, map_smul]
omit [DecidableEq m] [DecidableEq s] in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Maximum ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f a) :
    deriv (deriv f) a ≤ 0 := by
  have htaylor (x : ℝ) : taylorWithinEval f 2 univ a x =
      f a + (x - a) ^ 2 / 2 * deriv (deriv f) a := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ,
      hmax.deriv_eq_zero]
    ring_nf
    simp
  have hlim := (taylor_isLittleO_univ (x₀ := a) hf).tendsto_div_nhds_zero
  have hlim' : Tendsto (fun x ↦ (f x - f a) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (deriv (deriv f) a / 2)) := by
    have hadd := (hlim.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).add_const
      (deriv (deriv f) a / 2)
    simp only [zero_add] at hadd
    apply hadd.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hx
    rw [htaylor]
    field_simp
    ring
  have hle : ∀ᶠ x in 𝓝[≠] a, (f x - f a) / (x - a) ^ 2 ≤ 0 := by
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds] with x hx
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)
  have h := le_of_tendsto hlim' hle
  linarith
theorem hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (v : E) :
    (fderiv ℝ (fderiv ℝ f) x v) v ≤ 0 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hline t)
  have hgd : deriv g = fun t ↦ fderiv ℝ f (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsecond : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hh := hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa [Function.comp_def] using HasDerivAt.clm_apply hh (hasDerivAt_const 0 v)
  have hgcont : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinecont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hlinet : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hlinecont.tendsto 0
  have hmaxg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 0, g t ≤ g 0
    simpa [g] using hlinet.eventually hmax
  have h := second_deriv_nonpos_of_localMax hgcont hmaxg
  rw [hgd, hsecond.deriv] at h
  exact h
public def ellipticValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, a x i * ((fderiv ℝ (fderiv ℝ f) x (v x i)) (v x i))
theorem ellipticValue_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {x : E} (ha : ∀ i, 0 ≤ a x i)
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    ellipticValue a v f x ≤ 0 := by
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i)
    (hessian_nonpos_of_localMax hf hmax (v x i))
theorem strict_maximum_principle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 < ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem ellipticValue_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticValue a v (fun y ↦ f y + c • g y) x =
      ellipticValue a v f x + c * ellipticValue a v g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticValue
  rw [hD, hD₂]
  simp only [add_apply, smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem maximum_principle_of_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f b : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 2 b)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbL : ∀ x ∈ interior K, 0 < ellipticValue a v b x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    refine strict_maximum_principle (v := v) hK (hf.add (hb.const_smul ε)) ha ?_ ?_ x hx
    · intro y hy
      rw [ellipticValue_add_smul a v hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (hbL y hy))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith
theorem hessian_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) :
    (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) v = 2 * ‖v‖ ^ 2 := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v v) = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  simp [two_smul, two_mul]
theorem ellipticValue_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : E → ι → ℝ) (v : E → ι → E) (x : E) :
    ellipticValue a v (fun y : E ↦ ‖y‖ ^ 2) x = 2 * ∑ i, a x i * ‖v x i‖ ^ 2 := by
  simp only [ellipticValue, hessian_norm_sq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem maximum_principle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f : E → ℝ} {K : Set E} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) :
    ∀ x ∈ K, f x ≤ M := by
  apply maximum_principle_of_barrier hK hf (contDiff_norm_sq ℝ) ha hL ?_ hbd
  intro x hx
  rw [ellipticValue_norm_sq]
  exact mul_pos (by norm_num) (htrace x hx)
theorem dirichlet_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v g x ≤ ellipticValue a v f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) :
    ∀ x ∈ K, f x ≤ g x := by
  have hd : ∀ x ∈ K, (fun y ↦ f y + (-1 : ℝ) • g y) x ≤ 0 := by
    apply maximum_principle hK (hf.add (hg.const_smul (-1 : ℝ))) ha htrace ?_ ?_
    · intro x hx
      rw [ellipticValue_add_smul a v hf hg]
      linarith [hL x hx]
    · intro x hx hxi
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
  intro x hx
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hd x hx
theorem dirichlet_uniqueness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {f g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : ∀ x ∈ interior K, ∀ i, 0 ≤ a x i)
    (htrace : ∀ x ∈ interior K, 0 < ∑ i, a x i * ‖v x i‖ ^ 2)
    (hL : ∀ x ∈ interior K, ellipticValue a v f x = ellipticValue a v g x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) :
    EqOn f g K := by
  have hfg := dirichlet_comparison hK hf hg ha htrace
    (fun x hx ↦ (hL x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := dirichlet_comparison hK hg hf ha htrace
    (fun x hx ↦ (hL x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix
public abbrev CoordinateSpace (m s : ℕ) := EuclideanSpace ℝ (Fin m × Fin s)
public def coordinateVector {m s : ℕ} (i : Fin m × Fin s) : CoordinateSpace m s :=
  EuclideanSpace.single i 1
public def realGradient {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Fin m × Fin s → ℝ :=
  fun i ↦ fderiv ℝ f x (coordinateVector i)
public def realHessian {m s : ℕ} (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ :=
  fun i j ↦ (fderiv ℝ (fderiv ℝ f) x (coordinateVector i)) (coordinateVector j)
public def quaternionHessian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Quaternion.hessianMap e (realHessian f x)
public def quaternionGradient {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace m s → ℝ) (x : CoordinateSpace m s) : Fin m → Quaternion ℝ :=
  OAI.Analysis.Calculus.Quaternion.gradientMap e (realGradient f x)
theorem realHessian_add_smul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y + c • g y) x = realHessian f x + c • realHessian g x := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) =
      fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y := by
    funext y
    exact ((hf₁ y).hasFDerivAt.add ((hg₁ y).hasFDerivAt.const_smul c)).fderiv
  have hD₂ : fderiv ℝ (fun y ↦ fderiv ℝ f y + c • fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + c • fderiv ℝ (fderiv ℝ g) x :=
    ((hf₂ x).hasFDerivAt.add ((hg₂ x).hasFDerivAt.const_smul c)).fderiv
  apply Matrix.ext
  intro i j
  simp only [realHessian]
  rw [hD, hD₂]
  simp only [realHessian, add_apply, smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
theorem quaternionHessian_add_smul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y + c • g y) x =
      quaternionHessian e f x + c • quaternionHessian e g x := by
  simp only [quaternionHessian, realHessian_add_smul hf hg, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
theorem realHessian_isSymm {m s : ℕ} {f : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hf : ContDiffAt ℝ 2 f x) :
    (realHessian f x).IsSymm := by
  apply Matrix.ext
  intro i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)
theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e _ (realHessian_isSymm hf)
theorem realHessian_trace {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) :
    Matrix.trace (realHessian f x) = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin s) ℝ)]
  simp [Matrix.trace, Matrix.diag, realHessian, coordinateVector, iteratedFDeriv_two_apply]
theorem quaternionHessian_trace {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    Matrix.trace (quaternionHessian e f x) =
      ((Laplacian.laplacian f x : ℝ) : Quaternion ℝ) := by
  rw [quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap_trace e he _ (realHessian_isSymm hf), realHessian_trace]
theorem hessian_norm_sq_bilinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v w : E) : (fderiv ℝ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2)) x v) w =
      2 * inner ℝ v w := by
  rw [fderiv_norm_sq, fderiv_const_smul (innerSL ℝ).differentiableAt]
  simp only [ContinuousLinearMap.fderiv, smul_apply]
  change (2 : ℕ) • (inner ℝ v w) = 2 * inner ℝ v w
  simp [two_smul, two_mul]
theorem realHessian_norm_sq {m s : ℕ} (x : CoordinateSpace m s) :
    realHessian (fun y : CoordinateSpace m s ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) := by
  ext i j
  simp [realHessian, hessian_norm_sq_bilinear, coordinateVector,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
theorem hessian_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y ↦ f y * g y)) x v) w =
      f x * (fderiv ℝ (fderiv ℝ g) x v) w +
      g x * (fderiv ℝ (fderiv ℝ f) x v) w +
      fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w := by
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg₂ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun y ↦ f y * g y) =
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    funext y
    exact fderiv_fun_mul (hf₁ y) (hg₁ y)
  have hD₂ := ((hf₁ x).hasFDerivAt.smul (hg₂ x).hasFDerivAt).add
    ((hg₁ x).hasFDerivAt.smul (hf₂ x).hasFDerivAt)
  have hD₂' := hD₂.fderiv
  simp only [Pi.add_def, Pi.smul_apply'] at hD₂'
  rw [hD, hD₂']
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring
theorem realHessian_mul {m s : ℕ} {f g : CoordinateSpace m s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : CoordinateSpace m s) :
    realHessian (fun y ↦ f y * g y) x =
      f x • realHessian g x + g x • realHessian f x +
      Matrix.of (fun i j ↦ realGradient f x i * realGradient g x j) +
      Matrix.of (fun i j ↦ realGradient g x i * realGradient f x j) := by
  ext i j
  exact hessian_mul hf hg x (coordinateVector i) (coordinateVector j)
theorem quaternionHessian_mul {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : CoordinateSpace m s) :
    quaternionHessian e (fun y ↦ f y * g y) x =
      f x • quaternionHessian e g x + g x • quaternionHessian e f x +
      Matrix.of (fun i j ↦ quaternionGradient e f x i * star (quaternionGradient e g x j)) +
      Matrix.of (fun i j ↦ quaternionGradient e g x i * star (quaternionGradient e f x j)) := by
  unfold quaternionHessian quaternionGradient
  rw [realHessian_mul hf hg]
  exact OAI.Analysis.Calculus.Quaternion.hessian_product_algebra e _ _ _ _ _ _
theorem realHessian_bilinear {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x v w : CoordinateSpace m s) :
    (∑ i, ∑ j, v i * realHessian f x i j * w j) =
      (fderiv ℝ (fderiv ℝ f) x v) w := by
  have hv : (∑ i, v i • coordinateVector i) = v := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr v
  have hw : (∑ i, w i • coordinateVector i) = w := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin m × Fin s) ℝ).sum_repr w
  symm
  calc
    (fderiv ℝ (fderiv ℝ f) x v) w =
        (fderiv ℝ (fderiv ℝ f) x (∑ i, v i • coordinateVector i))
          (∑ j, w j • coordinateVector j) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold realHessian
      ring
theorem realHessian_neg_posSemidef_of_localMax {m s : ℕ}
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    (-realHessian f x).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr (realHessian_isSymm hf.contDiffAt)).neg
  · intro z
    let v : CoordinateSpace m s := WithLp.toLp 2 z
    have h := hessian_nonpos_of_localMax hf hmax v
    rw [← realHessian_bilinear f x v v] at h
    have heq : star z ⬝ᵥ (-realHessian f x *ᵥ z) =
        -(∑ i, ∑ j, v i * realHessian f x i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib]
      simp only [v, mul_assoc]
    rw [heq]
    exact neg_nonneg.mpr h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.ThirdDerivatives ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h
theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp
theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h
end General
public def thirdCoordinateTensor {m s : ℕ} (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) (p : Fin m × Fin s) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ := fun q r =>
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector p) (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)
theorem thirdCoordinateTensor_swap12 {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p q r : Fin m × Fin s) :
    thirdCoordinateTensor f x p q r = thirdCoordinateTensor f x q p r :=
  thirdDerivative_swap12 hf _ _ _
theorem thirdCoordinateTensor_swap23 {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p q r : Fin m × Fin s) :
    thirdCoordinateTensor f x p q r = thirdCoordinateTensor f x p r q :=
  thirdDerivative_swap23 hf _ _ _
theorem hasFDerivAt_realHessian {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (OAI.Analysis.PDE.Dirichlet.realHessian f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (OAI.Analysis.PDE.Dirichlet.coordinateVector q)).flip
          (OAI.Analysis.PDE.Dirichlet.coordinateVector r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [OAI.Analysis.PDE.Dirichlet.realHessian] using
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector q) x)).clm_apply
      (hasFDerivAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector r) x)
theorem fderiv_realHessian_coordinate {m s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hf : ContDiffAt ℝ 3 f x) (p : Fin m × Fin s) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = thirdCoordinateTensor f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : Fin m × Fin s) :=
    (hH.clm_apply (differentiableAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector q))).clm_apply
      (differentiableAt_const (OAI.Analysis.PDE.Dirichlet.coordinateVector r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y
      (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) :
      (Fin m × Fin s) → (Fin m × Fin s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector p) (OAI.Analysis.PDE.Dirichlet.coordinateVector q) (OAI.Analysis.PDE.Dirichlet.coordinateVector r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _
public def hessianContinuousLinearMap {m s : ℕ} (e : Fin s → Q) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ →L[ℝ] Matrix (Fin m) (Fin m) Q :=
  (hessianLinearMap e).toContinuousLinearMap
theorem hasFDerivAt_quaternionHessian {m s : ℕ} (e : Fin s → Q)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f)
      ((hessianContinuousLinearMap e).comp (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x)) x :=
  (hessianContinuousLinearMap e).hasFDerivAt.comp x
    (hasFDerivAt_realHessian hf).differentiableAt.hasFDerivAt
theorem fderiv_quaternionHessian_coordinate {m s : ℕ} (e : Fin s → Q)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}
    (hf : ContDiffAt ℝ 3 f x) (p : Fin m × Fin s) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      hessianMap e (thirdCoordinateTensor f x p) := by
  rw [(hasFDerivAt_quaternionHessian e hf).fderiv]
  change hessianMap e (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.realHessian f) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = _
  rw [fderiv_realHessian_coordinate hf]
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.DirectionalHessian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]
public def directionalRealHessian (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix (m × s) (m × s) ℝ :=
  fun p q => fderiv ℝ (fderiv ℝ f) x (d p) (d q)
public def directionalHessian (e : s → Q) (d : m × s → E) (f : E → ℝ) (x : E) :
    Matrix m m Q := hessianMap e (directionalRealHessian d f x)
public def directionalThirdTensor (d : m × s → E) (f : E → ℝ) (x : E)
    (p : m × s) : Matrix (m × s) (m × s) ℝ :=
  fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)
omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _
public def hessianCLM (e : s → Q) :
    Matrix (m × s) (m × s) ℝ →L[ℝ] Matrix m m Q :=
  (hessianLinearMap e).toContinuousLinearMap
omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt
omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.LinearAlgebra.Moore.ODE ===
section
namespace OAI.LinearAlgebra.Moore
open Set
theorem positive_of_scalar_linear_ode {f c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (c t * f t) t)
    (h0 : 0 < f 0) : 0 < f 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    let g : ℝ → ℝ := fun s ↦ f (t - s)
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hg : ContinuousOn g (Icc 0 t) :=
      hfc.comp (continuous_const.sub continuous_id).continuousOn hmem
    have hg' : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt g (-(c (t - s) * f (t - s))) (Ici s) s := by
      intro s hs
      have hd := (hf (t - s) (hmem s ⟨hs.1, hs.2.le⟩)).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert! hd.hasDerivWithinAt using 1
      simp
    have hb : ∀ s ∈ Ico 0 t, ‖-(c (t - s) * f (t - s))‖ ≤ C * ‖g s‖ := by
      intro s hs
      simpa only [norm_neg, norm_mul, g] using
        mul_le_mul_of_nonneg_right (hC (t - s) (hmem s ⟨hs.1, hs.2.le⟩))
          (norm_nonneg (f (t - s)))
    have hzall := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hg'
      (show g 0 = 0 by simpa [g] using hz) hb
    have hz0 := hzall t ⟨ht.1, le_rfl⟩
    simp only [g, sub_self] at hz0
    linarith
  by_contra hn
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hfc
    (show 0 ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt hn, h0.le⟩)
  exact hne t ht hft
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Quaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix MatrixOrder
public def quaternionForm {m : ℕ} (A : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : Quaternion ℝ :=
  ∑ i, ∑ j, star (z i) * A i j * z j
theorem quaternionForm_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Quaternion ℝ))
    (z : Fin m → Quaternion ℝ) : quaternionForm (A + B) z =
      quaternionForm A z + quaternionForm B z := by
  simp [quaternionForm, mul_add, add_mul, Finset.sum_add_distrib]
theorem quaternionForm_sum {m : ℕ} {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) (Quaternion ℝ)) (z : Fin m → Quaternion ℝ) :
    quaternionForm (∑ k ∈ t, A k) z = ∑ k ∈ t, quaternionForm (A k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quaternionForm]
  | @insert k t hk ih => simp [hk, quaternionForm_add, ih]
theorem hessianMap_sum {m s : ℕ} {ι : Type*} (t : Finset ι)
    (e : Fin s → Quaternion ℝ) (A : ι → Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (∑ k ∈ t, A k) = ∑ k ∈ t, OAI.Analysis.Calculus.Quaternion.hessianMap e (A k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Matrix.ext
    intro i j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap]
  | @insert k t hk ih => simp [hk, OAI.Analysis.Calculus.Quaternion.hessianMap_add, ih]
theorem quaternionForm_outer_nonneg {m : ℕ} (g z : Fin m → Quaternion ℝ) :
    0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer g) z).re := by
  simpa only [quaternionForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    using OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg g z
theorem hessianMap_nonneg {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ} (hH : H.PosSemidef)
    (z : Fin m → Quaternion ℝ) : 0 ≤ (quaternionForm (OAI.Analysis.Calculus.Quaternion.hessianMap e H) z).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [Matrix.star_eq_conjTranspose]
  have hC : Cᴴ * C = ∑ k, Matrix.of (fun i j ↦ C k i * C k j) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [hC, hessianMap_sum]
  have hrow (k : Fin m × Fin s) :
      OAI.Analysis.Calculus.Quaternion.hessianMap e (Matrix.of (fun i j ↦ C k i * C k j)) =
        OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i)) := OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e (fun i ↦ C k i)
  simp_rw [hrow]
  rw [quaternionForm_sum]
  have hre : (∑ k, quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re =
      ∑ k, (quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z).re := by
    let F : Fin m × Fin s → Quaternion ℝ := fun k ↦
      quaternionForm (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun i ↦ C k i))) z
    change (∑ k, F k).re = ∑ k, (F k).re
    generalize (Finset.univ : Finset (Fin m × Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih => simp [hk, ih]
  rw [hre]
  exact Finset.sum_nonneg fun k _ ↦ quaternionForm_outer_nonneg _ _
theorem quaternionHessian_nonpos_of_localMax {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) (z : Fin m → Quaternion ℝ) :
    (quaternionForm (quaternionHessian e f x) z).re ≤ 0 := by
  have h := hessianMap_nonneg e (realHessian_neg_posSemidef_of_localMax hf hmax) z
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap e (-realHessian f x) = -quaternionHessian e f x := by
    apply Matrix.ext
    intro i j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap, quaternionHessian, Finset.sum_neg_distrib]
  rw [hn] at h
  simpa [quaternionForm, mul_neg, neg_mul, Finset.sum_neg_distrib] using h
theorem hessianMap_one {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α, e α * star (e α) = 1) :
    OAI.Analysis.Calculus.Quaternion.hessianMap (m := Fin m) e (1 : Matrix (Fin m × Fin s) (Fin m × Fin s) ℝ) =
      s • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [OAI.Analysis.Calculus.Quaternion.hessianMap, Matrix.one_apply, he]
  · simp [OAI.Analysis.Calculus.Quaternion.hessianMap, hij]
theorem quaternionHessian_four_norm_sq {m : ℕ} (x : CoordinateSpace m 4) :
    quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y : CoordinateSpace m 4 ↦ ‖y‖ ^ 2) x =
      (8 : ℝ) • (1 : Matrix (Fin m) (Fin m) (Quaternion ℝ)) := by
  have he (α : Fin 4) : OAI.Analysis.Calculus.Quaternion.fourSlots α * star (OAI.Analysis.Calculus.Quaternion.fourSlots α) = 1 := by
    fin_cases α <;> ext <;> norm_num [OAI.Analysis.Calculus.Quaternion.fourSlots, Quaternion.re_mul]
  unfold quaternionHessian
  rw [realHessian_norm_sq, OAI.Analysis.Calculus.Quaternion.hessianMap_smul, hessianMap_one OAI.Analysis.Calculus.Quaternion.fourSlots he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Energy.Algebra ===
section
namespace OAI.Analysis.PDE.Energy
open _root_.MeasureTheory Matrix
open scoped MatrixOrder
theorem integral_segment (n : ℕ) (X Y : ℝ) :
    (∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      X / (n + 2) + Y / ((n + 1) * (n + 2)) := by
  have h : (fun t : ℝ => t ^ (n + 1) * X + t ^ n * (1 - t) * Y) =
      (fun t => t ^ (n + 1) * X + (t ^ n * Y - t ^ (n + 1) * Y)) := by
    funext t
    rw [pow_succ]
    ring
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
      Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
theorem segment_energy_comparison (n : ℕ) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ (n + 1) * X) :
    let E := -(∫ t in (0 : ℝ)..1, t ^ (n + 1) * X + t ^ n * (1 - t) * Y)
    (n : ℝ) / (n + 2) * X ≤ X + E ∧ X + E ≤ X := by
  dsimp only
  rw [integral_segment]
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  constructor
  · have hYdiv : Y / ((n + 1) * (n + 2)) ≤ X / (n + 2) := by
      apply (div_le_iff₀ (mul_pos hn1 hn2)).mpr
      calc
        Y ≤ (n + 1) * X := hYX
        _ = X / (n + 2) * ((n + 1) * (n + 2)) := by field_simp
    have hid : (n : ℝ) / (n + 2) * X = X - 2 * (X / (n + 2)) := by
      field_simp
      ring
    rw [hid]
    linarith
  · have : 0 ≤ X / (n + 2) + Y / ((n + 1) * (n + 2)) := by positivity
    linarith
section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem trace_mul_nonneg {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg
theorem schur_remainder_posSemidef
    (B : Matrix Unit n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) [Invertible D] :
    (fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D).PosSemidef := by
  rw [Matrix.PosDef.fromBlocks₂₂ _ _ hD, sub_self]
  exact Matrix.PosSemidef.zero
theorem schur_trace_lower_bound
    {A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hA : A.PosSemidef)
    (ℓ : ℝ) (B : Matrix Unit n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) [Invertible D] :
    A (Sum.inl ()) (Sum.inl ()) * (ℓ - (B * D⁻¹ * Bᴴ) () ()) ≤
      (A * fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).trace := by
  let s := ℓ - (B * D⁻¹ * Bᴴ) () ()
  let Q := fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D
  let E : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ := single (Sum.inl ()) (Sum.inl ()) s
  have heq : Q - E = fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Q, E, s, fromBlocks, single]
      | inr j => simp [Q, E, fromBlocks, single]
    | inr i =>
      cases j with
      | inl j => simp [Q, E, fromBlocks, single]
      | inr j => simp [Q, E, fromBlocks, single]
  have hp := trace_mul_nonneg hA (schur_remainder_posSemidef B hD)
  rw [← heq, Matrix.mul_sub, trace_sub] at hp
  have htr : (A * E).trace = A (Sum.inl ()) (Sum.inl ()) * s := by
    simp [E, trace_mul_single]
  rw [htr] at hp
  exact sub_nonneg.mp hp
theorem det_time_block (ℓ : ℝ) (B : Matrix Unit n ℝ)
    (D : Matrix n n ℝ) [Invertible D] :
    (fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).det =
      D.det * (ℓ - (B * D⁻¹ * Bᴴ) () ()) := by
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  congr 1
  rw [det_unique]
  rfl
theorem schur_energy_inequality
    {A : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hA : A.PosSemidef)
    (ℓ : ℝ) (B : Matrix Unit n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) [Invertible D] {lam : ℝ} (hlam : lam ≠ 0)
    (hdet : D.det = lam * A (Sum.inl ()) (Sum.inl ())) :
    (fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).det / lam ≤
      (A * fromBlocks (of fun _ _ : Unit => ℓ) B Bᴴ D).trace := by
  rw [det_time_block, hdet]
  convert schur_trace_lower_bound hA ℓ B hD using 1
  field_simp
end Matrices
section RankOne
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem det_add_outer {D : Matrix n n ℝ} (hD : D.det ≠ 0)
    (u v : n → ℝ) :
    (D + vecMulVec u v).det = D.det * (1 + v ⬝ᵥ (D⁻¹ *ᵥ u)) := by
  have hm : vecMulVec u v = replicateCol Unit u * replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec]
  rw [hm, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hD)]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq]
  congr 1
  simp only [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  ring
theorem det_rank_one_segment (k : ℕ)
    {D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hD : D.det ≠ 0)
    (u v : Fin (k + 2) → ℝ) (t : ℝ) :
    (t • D + (1 - t) • vecMulVec u v).det =
      t ^ (k + 2) * D.det +
        t ^ (k + 1) * (1 - t) * (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) := by
  by_cases ht : t = 0
  · subst t
    simp [det_vecMulVec]
  · have hscale : t • D + (1 - t) • vecMulVec u v =
        t • (D + vecMulVec (((1 - t) / t) • u) v) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
        Pi.smul_apply]
      field_simp
    rw [hscale, det_smul, det_add_outer hD, mulVec_smul, dotProduct_smul]
    simp only [Fintype.card_fin, smul_eq_mul]
    rw [pow_succ t (k + 1)]
    field_simp
theorem integral_det_rank_one_segment (k : ℕ)
    {D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hD : D.det ≠ 0)
    (u v : Fin (k + 2) → ℝ) :
    (∫ t in (0 : ℝ)..1, (t • D + (1 - t) • vecMulVec u v).det) =
      D.det / (k + 3) +
        (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) / ((k + 2) * (k + 3)) := by
  simp_rw [det_rank_one_segment k hD u v]
  convert integral_segment (k + 1) D.det (D.det * (v ⬝ᵥ (D⁻¹ *ᵥ u))) using 1
  push_cast
  ring
end RankOne
end OAI.Analysis.PDE.Energy
end

-- === MOD: OAI.LinearAlgebra.Moore.Basic ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
public def quaternionMatrix (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
theorem quaternionMatrix_add (p q : Quaternion ℝ) :
    quaternionMatrix (p + q) = quaternionMatrix p + quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix] <;> ring
theorem quaternionMatrix_zero : quaternionMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_one : quaternionMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_mul (p q : Quaternion ℝ) :
    quaternionMatrix (p * q) = quaternionMatrix p * quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
public def quaternionMatrixHom : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := quaternionMatrix
  map_zero' := quaternionMatrix_zero
  map_one' := quaternionMatrix_one
  map_add' := quaternionMatrix_add
  map_mul' := quaternionMatrix_mul
theorem quaternionMatrix_star (q : Quaternion ℝ) :
    quaternionMatrix (star q) = (quaternionMatrix q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem quaternionMatrix_injective : Function.Injective quaternionMatrix := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hr := congrArg Complex.re h00
  have hi := congrArg Complex.im h00
  have hj := congrArg Complex.re h01
  have hk := congrArg Complex.im h01
  exact Quaternion.ext p q hr hi hj hk
public def complexify {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  fun i j => quaternionMatrix (A i.1 j.1) i.2 j.2
theorem complexify_add {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A + B) = complexify A + complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_add (A i j) (B i j))
theorem complexify_star {m n : Type*} (A : Matrix m n (Quaternion ℝ)) :
    complexify Aᴴ = (complexify A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_star (A j i))
theorem complexify_injective {m n : Type*} :
    Function.Injective (complexify : Matrix m n (Quaternion ℝ) → _) := by
  intro A B h
  funext i j
  apply quaternionMatrix_injective
  ext a b
  exact congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ => M (i, a) (j, b)) h
theorem complexify_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n (Quaternion ℝ)) (B : Matrix n p (Quaternion ℝ)) :
    complexify (A * B) = complexify A * complexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change quaternionMatrixHom (∑ k, A i k * B k j) a b =
    ∑ k : n × Fin 2, quaternionMatrix (A i k.1) a k.2 * quaternionMatrix (B k.1 j) k.2 b
  simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl
theorem complexify_isHermitian {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (complexify A).IsHermitian := by
  rw [Matrix.IsHermitian, ← complexify_star, hA]
public def symplecticUnit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
public def skewQuaternion (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  quaternionMatrix q * symplecticUnit
theorem skewQuaternion_star (q : Quaternion ℝ) :
    skewQuaternion (star q) = -(skewQuaternion q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]
public def skewComplexify {n : Type*} (A : Matrix n n (Quaternion ℝ)) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  fun i j => skewQuaternion (A i.1 j.1) i.2 j.2
theorem skewComplexify_transpose {n : Type*} {A : Matrix n n (Quaternion ℝ)}
    (hA : A.IsHermitian) : (skewComplexify A)ᵀ = -skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hij : A j i = star (A i j) := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun M => M j i) hA.symm
  change skewQuaternion (A j i) b a = -(skewQuaternion (A i j) a b)
  rw [hij, skewQuaternion_star]
  rfl
public noncomputable def pfaffian (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))
public noncomputable def mooreDet (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffian n (skewComplexify A)).re
theorem pfaffian_smul (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (c • M) = c ^ n * pfaffian n M := by
  unfold pfaffian
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring
theorem pfaffian_zero (n : ℕ) : pfaffian (n + 1) 0 = 0 := by
  simp [pfaffian]
theorem pfaffian_reindex (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (τ : Equiv.Perm (Fin n × Fin 2)) :
    pfaffian n (M.submatrix τ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * pfaffian n M := by
  have hs : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    have hz : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  unfold pfaffian
  have he :
      (∑ σ : Equiv.Perm (Fin n × Fin 2),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (τ (σ (i, 0))) (τ (σ (i, 1)))) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin n × Fin 2),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1)) := by
    calc
      _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin n × Fin 2),
            ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) *
              ∏ i : Fin n, M ((τ * σ) (i, 0)) ((τ * σ) (i, 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
        symm
        calc
          _ = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
              (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ i : Fin n, M (τ (σ (i, 0))) (τ (σ (i, 1)))) := by ring
          _ = _ := by rw [hs, one_mul]
      _ = _ := by
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1)))
  simp only [Matrix.submatrix_apply]
  rw [he]
  ring
theorem pfaffian_diagonal_congruence (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (c : Fin n × Fin 2 → ℂ) :
    pfaffian n (of fun i j => c i * M i j * c j) =
      (∏ i, c i) * pfaffian n M := by
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) :
      (∏ i : Fin n, c (σ (i, 0))) * (∏ i : Fin n, c (σ (i, 1))) = ∏ i, c i := by
    rw [← Finset.prod_mul_distrib]
    simpa only [Fintype.prod_prod_type, Fin.prod_univ_two] using Equiv.prod_comp σ c
  unfold pfaffian
  simp only [of_apply, Finset.prod_mul_distrib]
  have ht (σ : Equiv.Perm (Fin n × Fin 2)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ i : Fin n, c (σ (i, 0))) * (∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))) *
            ∏ i : Fin n, c (σ (i, 1))) =
      (∏ i, c i) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, M (σ (i, 0)) (σ (i, 1))) := by
    rw [← hp σ]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum]
  ring
theorem pfaffian_one
    (M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
    pfaffian 1 M = (M (0, 0) (0, 1) - M (0, 1) (0, 0)) / 2 := by
  have hab : ((0, 0) : Fin 1 × Fin 2) ≠ (0, 1) := by decide
  have hp : (1 : Equiv.Perm (Fin 1 × Fin 2)) ≠ Equiv.swap (0, 0) (0, 1) := by
    intro h
    have hx := congrArg (fun e : Equiv.Perm (Fin 1 × Fin 2) => e (0, 0)) h
    simp at hx
  have hu : ({1, Equiv.swap ((0, 0) : Fin 1 × Fin 2) (0, 1)} :
      Finset (Equiv.Perm (Fin 1 × Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hp, Fintype.card_perm]
  unfold pfaffian
  rw [← hu]
  simp [hp, Equiv.Perm.sign_swap hab]
  ring
theorem mooreDet_one (A : Matrix (Fin 1) (Fin 1) (Quaternion ℝ)) :
    mooreDet 1 A = (A 0 0).re := by
  rw [mooreDet, pfaffian_one]
  simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
    Matrix.mul_apply, Fin.sum_univ_two]
theorem skewQuaternion_smul (c : ℝ) (q : Quaternion ℝ) :
    skewQuaternion (c • q) = (c : ℂ) • skewQuaternion q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [skewQuaternion, quaternionMatrix, symplecticUnit, Matrix.mul_apply,
      Fin.sum_univ_two]
theorem mooreDet_smul (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (c • A) = c ^ n * mooreDet n A := by
  have h : skewComplexify (c • A) = (c : ℂ) • skewComplexify A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (skewQuaternion_smul c (A i j))
  unfold mooreDet
  rw [h, pfaffian_smul, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
public def pairingMultilinear {I : Type*} [Fintype I] (M : Matrix I I ℂ) :
    MultilinearMap ℂ (fun _ : Fin 2 => I → ℂ) ℂ :=
  MultilinearMap.mk' (fun v => v 0 ⬝ᵥ (M *ᵥ v 1))
    (by
      intro v i x y
      fin_cases i <;>
        simp [Function.update, add_dotProduct, dotProduct_add, Matrix.mulVec_add])
    (by
      intro v i c x
      fin_cases i <;>
        simp [Function.update, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul])
public def pairProduct (n : ℕ) (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n × Fin 2 => (Fin n × Fin 2) → ℂ) ℂ :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compMultilinearMap
    (fun _ => pairingMultilinear M)).domDomCongr (Equiv.sigmaEquivProd (Fin n) (Fin 2)))
theorem pairProduct_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pairProduct n M v = ∏ i : Fin n, v (i, 0) ⬝ᵥ (M *ᵥ v (i, 1)) := by
  rfl
public noncomputable def pfaffianAlternating (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ • (pairProduct n M).alternatization
theorem pfaffianAlternating_apply (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : (Fin n × Fin 2) → (Fin n × Fin 2) → ℂ) :
    pfaffianAlternating n M v =
      pfaffian n (of fun i j => v i ⬝ᵥ (M *ᵥ v j)) := by
  simp only [pfaffianAlternating, AlternatingMap.smul_apply,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    pairProduct_apply, pfaffian, of_apply, smul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
theorem pfaffianAlternating_basis (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianAlternating n M (Pi.basisFun ℂ (Fin n × Fin 2)) = pfaffian n M := by
  rw [pfaffianAlternating_apply]
  congr 1
  ext i j
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
theorem pfaffian_congruence (n : ℕ)
    (M B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (B * M * Bᵀ) = B.det * pfaffian n M := by
  have hb : (of fun i j => B i ⬝ᵥ (M *ᵥ B j)) = B * M * Bᵀ := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ht := (pfaffianAlternating n M).eq_smul_basis_det
    (Pi.basisFun ℂ (Fin n × Fin 2))
  have he := congrArg (fun f : AlternatingMap ℂ ((Fin n × Fin 2) → ℂ) ℂ (Fin n × Fin 2) =>
    f (fun i j => B i j)) ht
  rw [AlternatingMap.smul_apply, pfaffianAlternating_basis, Pi.basisFun_det_apply,
    pfaffianAlternating_apply, hb] at he
  change pfaffian n (B * M * Bᵀ) = pfaffian n M * B.det at he
  exact he.trans (mul_comm _ _)
public def symplecticMatrix (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  of fun i j => if i.1 = j.1 then symplecticUnit i.2 j.2 else 0
theorem complexify_mul_symplectic (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify A * symplecticMatrix n = skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, complexify, symplecticMatrix,
    skewComplexify, skewQuaternion, mul_ite]
theorem symplectic_mul_transpose (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    symplecticMatrix n * (complexify A)ᵀ = complexify Aᴴ * symplecticMatrix n := by
  rw [complexify_mul_symplectic]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, symplecticMatrix, of_apply,
    Matrix.transpose_apply, complexify, skewComplexify, Matrix.conjTranspose_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (symplecticUnit * (quaternionMatrix (A j i))ᵀ) a b =
    skewQuaternion (star (A j i)) a b
  rw [skewQuaternion_star, skewQuaternion, Matrix.transpose_mul]
  have hj : symplecticUnitᵀ = -symplecticUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticUnit]
  rw [hj, Matrix.neg_mul, neg_neg]
theorem skewComplexify_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    skewComplexify (B * A * Bᴴ) =
      complexify B * skewComplexify A * (complexify B)ᵀ := by
  rw [← complexify_mul_symplectic, complexify_mul, complexify_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← symplectic_mul_transpose]
  rw [← complexify_mul_symplectic n A]
  simp only [Matrix.mul_assoc]
theorem quaternionic_pfaffian_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    pfaffian n (skewComplexify (B * A * Bᴴ)) =
      (complexify B).det * pfaffian n (skewComplexify A) := by
  rw [skewComplexify_congruence, pfaffian_congruence]
theorem det_symplecticMatrix (n : ℕ) : (symplecticMatrix n).det = 1 := by
  have hk : symplecticMatrix n =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [symplecticMatrix, Matrix.one_apply, ite_mul]
  rw [hk]
  change (Matrix.kroneckerMap (fun x y : ℂ => x * y)
    (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit).det = 1
  have hd := Matrix.det_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) symplecticUnit
  have hj : symplecticUnit.det = 1 := by norm_num [symplecticUnit, Matrix.det_fin_two]
  simpa only [Matrix.det_one, hj, one_pow, mul_one] using hd
theorem complexify_det_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).det.im = 0 := by
  have h := congrArg Matrix.det (symplectic_mul_transpose n A)
  rw [Matrix.det_mul, Matrix.det_mul, complexify_star, Matrix.det_conjTranspose,
    Matrix.det_transpose, det_symplecticMatrix, one_mul, mul_one] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith
theorem mooreDet_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * A * Bᴴ) = (complexify B).det.re * mooreDet n A := by
  unfold mooreDet
  rw [quaternionic_pfaffian_congruence, Complex.mul_re, complexify_det_real,
    zero_mul, sub_zero]
theorem pfaffian_map_star (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (M.map star) = star (pfaffian n M) := by
  change pfaffian n (M.map (starRingEnd ℂ)) = (starRingEnd ℂ) (pfaffian n M)
  simp only [pfaffian, map_mul, map_inv₀, map_pow, map_ofNat, map_natCast,
    map_sum, map_prod, map_intCast, Matrix.map_apply]
theorem symplecticMatrix_mul_transpose (n : ℕ) :
    symplecticMatrix n * (symplecticMatrix n)ᵀ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases b <;>
      simp [symplecticMatrix, symplecticUnit, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · fin_cases a <;> fin_cases b <;>
      simp [symplecticMatrix, symplecticUnit, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, hij]
theorem skewComplexify_map_star (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (skewComplexify A).map star = symplecticMatrix n * complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    symplecticMatrix, of_apply, complexify]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
      Matrix.mul_apply, Fin.sum_univ_two]
theorem quaternionic_pfaffian_real (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (pfaffian n (skewComplexify A)).im = 0 := by
  have hm : (skewComplexify A).map star =
      symplecticMatrix n * skewComplexify A * (symplecticMatrix n)ᵀ := by
    rw [skewComplexify_map_star, ← complexify_mul_symplectic]
    simp only [Matrix.mul_assoc, symplecticMatrix_mul_transpose, Matrix.mul_one]
  have h := pfaffian_congruence n (skewComplexify A) (symplecticMatrix n)
  rw [← hm, pfaffian_map_star, det_symplecticMatrix, one_mul] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Rank.One ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring
public def pairedPerturbation (n : ℕ) (k : Fin n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun i j => if i = (k, 0) ∧ j = (k, 1) then 1
    else if i = (k, 1) ∧ j = (k, 0) then -1 else 0
theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h
theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring
public noncomputable def coordinateProjector (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j => if i = k ∧ j = k then 1 else 0
theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl
theorem skewComplexify_add {I : Type*} (A B : Matrix I I (Quaternion ℝ)) :
    skewComplexify (A + B) = skewComplexify A + skewComplexify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ((quaternionMatrix (A i j + B i j)) * symplecticUnit) a b = _
  rw [quaternionMatrix_add, Matrix.add_mul]
  rfl
theorem skewComplexify_real_smul {I : Type*} (A : Matrix I I (Quaternion ℝ)) (s : ℝ) :
    skewComplexify (s • A) = (s : ℂ) • skewComplexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (skewQuaternion_smul s (A i j))
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp
theorem pfaffian_paired_zero (n : ℕ) (k : Fin (n + 2)) :
    pfaffian (n + 2) (pairedPerturbation (n + 2) k) = 0 := by
  have hp (σ : Equiv.Perm (Fin (n + 2) × Fin 2)) :
      (∏ i : Fin (n + 2), pairedPerturbation (n + 2) k (σ (i, 0)) (σ (i, 1))) = 0 := by
    rcases pairedPerturbation_sparse (n + 2) k σ 0 1 (by simp) with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) h
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) h
  simp [pfaffian, hp]
theorem mooreDet_coordinateProjector_zero (n : ℕ) (k : Fin (n + 2)) :
    mooreDet (n + 2) (coordinateProjector (n + 2) k) = 0 := by
  rw [mooreDet, skewComplexify_coordinateProjector, pfaffian_paired_zero]
  rfl
theorem mooreDet_rankOne_pencil (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) (t s : ℝ) :
    mooreDet (n + 2) (t • A + s • coordinateProjector (n + 2) k) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      s * t ^ (n + 1) *
        (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) := by
  by_cases ht : t = 0
  · simp [ht, mooreDet_smul, mooreDet_coordinateProjector_zero]
  · have hm : t • A + s • coordinateProjector (n + 2) k =
        t • (A + (s / t) • coordinateProjector (n + 2) k) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [mul_div_cancel₀ s ht]
    rw [hm, mooreDet_smul, mooreDet_add_coordinate]
    have hpow : t ^ (n + 2) = t ^ (n + 1) * t := pow_succ t (n + 1)
    rw [hpow]
    field_simp
theorem mooreDet_rankOne_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) (t : ℝ) :
    mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      (1 - t) * t ^ (n + 1) *
        (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) :=
  mooreDet_rankOne_pencil n A k t (1 - t)
theorem hasDerivAt_mooreDet_coordinate (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k))
      (mooreDet n (A + coordinateProjector n k) - mooreDet n A) t := by
  have hf : (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k)) =
      fun s => mooreDet n A + s *
        (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
    funext s
    exact mooreDet_add_coordinate n A k s
  rw [hf]
  convert! ((hasDerivAt_id t).mul_const
    (mooreDet n (A + coordinateProjector n k) - mooreDet n A)).const_add
      (mooreDet n A) using 1
  simp
theorem integral_mooreDet_rankOne_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (k : Fin (n + 2)) :
    (∫ t in (0 : ℝ)..1,
      mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k)) =
      mooreDet (n + 2) A / ((n : ℝ) + 3) +
      (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) /
        (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hf : (fun t : ℝ =>
      mooreDet (n + 2) (t • A + (1 - t) • coordinateProjector (n + 2) k)) =
      fun t => t ^ ((n + 1) + 1) * mooreDet (n + 2) A +
        t ^ (n + 1) * (1 - t) *
          (mooreDet (n + 2) (A + coordinateProjector (n + 2) k) - mooreDet (n + 2) A) := by
    funext t
    rw [mooreDet_rankOne_segment]
    ring
  rw [hf, OAI.Analysis.PDE.Energy.integral_segment]
  norm_num [Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Derivative ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
public noncomputable def pfaffianDifferential (n : ℕ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) : ℂ :=
  (2 ^ n * (n.factorial : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) *
        N (σ (i, 0)) (σ (i, 1))
theorem hasDerivAt_pfaffian_path (n : ℕ)
    (M : ℝ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => pfaffian n (M s)) (pfaffianDifferential n (M t) N) t := by
  unfold pfaffian pfaffianDifferential
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => h (σ (i, 0)) (σ (i, 1))))
theorem pfaffianDifferential_add (n : ℕ)
    (M N P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (N + P) =
      pfaffianDifferential n M N + pfaffianDifferential n M P := by
  simp [pfaffianDifferential, mul_add, Finset.sum_add_distrib]
theorem pfaffianDifferential_smul (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M (c • N) = c * pfaffianDifferential n M N := by
  have hg (a : ℂ) (f g : Fin n → ℂ) :
      a * (∑ i, f i * (c * g i)) = c * (a * ∑ i, f i * g i) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [pfaffianDifferential, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact hg _ _ _
theorem pfaffianDifferential_self (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n M M = (n : ℂ) * pfaffian n M := by
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1))) * M (σ (i, 0)) (σ (i, 1)) =
      ∏ j : Fin n, M (σ (j, 0)) (σ (j, 1)) :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  simp only [pfaffianDifferential, hp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pfaffian]
  simp_rw [mul_left_comm _ (n : ℂ), ← Finset.mul_sum]
  ring
public def skewQuaternionEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := skewQuaternion q a b
  map_add' p q := by
    unfold skewQuaternion
    rw [quaternionMatrix_add, Matrix.add_mul]
    rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b) (skewQuaternion_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
public noncomputable def skewQuaternionEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (skewQuaternionEntryLinear a b).toContinuousLinearMap
public noncomputable def mooreDifferential (n : ℕ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ :=
  (pfaffianDifferential n (skewComplexify A) (skewComplexify D)).re
theorem hasDerivAt_mooreDet_path (n : ℕ)
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    HasDerivAt (fun s => mooreDet n (A s)) (mooreDifferential n (A t) D) t := by
  have hsk : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => skewComplexify (A s) i j) (skewComplexify D i j) t := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact (skewQuaternionEntryCLM a b).hasFDerivAt.comp_hasDerivAt t (h i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pfaffian_path n (fun s => skewComplexify (A s)) (skewComplexify D) t hsk)
theorem mooreDifferential_add (n : ℕ)
    (A D E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (D + E) = mooreDifferential n A D + mooreDifferential n A E := by
  simp only [mooreDifferential, skewComplexify_add, pfaffianDifferential_add, Complex.add_re]
theorem mooreDifferential_smul (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (c • D) = c * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
theorem mooreDifferential_self (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A A = (n : ℝ) * mooreDet n A := by
  rw [mooreDifferential, pfaffianDifferential_self, mooreDet]
  simp
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Normalize ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
public def pairPermutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun _ : Fin 2 => τ) * Equiv.prodCongrRight ρ
theorem pairPermutation_apply (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) (i : Fin n) (a : Fin 2) :
    pairPermutation n τ ρ (i, a) = (τ i, ρ i a) := by
  rfl
theorem pairPermutation_sign (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (pairPermutation n τ ρ) = ∏ i, Equiv.Perm.sign (ρ i) := by
  rw [pairPermutation, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two, Int.units_mul_self, one_mul]
theorem pairPermutation_injective (n : ℕ) : Function.Injective
    (fun p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)) =>
      pairPermutation n p.1 p.2) := by
  intro ⟨τ, ρ⟩ ⟨τ', ρ'⟩ h
  have ht : τ = τ' := by
    apply Equiv.ext
    intro i
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, 0)).1) h
  have hr : ρ = ρ' := by
    funext i
    apply Equiv.ext
    intro a
    exact congrArg (fun σ : Equiv.Perm (Fin n × Fin 2) => (σ (i, a)).2) h
  exact Prod.ext ht hr
public def PreservesPairs (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2)) : Prop :=
  ∀ i : Fin n, (σ (i, 0)).1 = (σ (i, 1)).1
theorem pairPermutation_preserves (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) : PreservesPairs n (pairPermutation n τ ρ) := by
  intro i
  rfl
theorem exists_pairPermutation (n : ℕ) (σ : Equiv.Perm (Fin n × Fin 2))
    (hσ : PreservesPairs n σ) :
    ∃ (τ : Equiv.Perm (Fin n)) (ρ : Fin n → Equiv.Perm (Fin 2)),
      pairPermutation n τ ρ = σ := by
  have hf (i : Fin n) (a : Fin 2) : (σ (i, a)).1 = (σ (i, 0)).1 := by
    fin_cases a
    · rfl
    · exact (hσ i).symm
  have hinj (i : Fin n) : Function.Injective (fun a : Fin 2 => (σ (i, a)).2) := by
    intro a b hab
    have he : σ (i, a) = σ (i, b) := Prod.ext ((hf i a).trans (hf i b).symm) hab
    exact congrArg Prod.snd (σ.injective he)
  let ρ : Fin n → Equiv.Perm (Fin 2) := fun i =>
    Equiv.ofBijective (fun a : Fin 2 => (σ (i, a)).2) ((Finite.injective_iff_bijective).mp (hinj i))
  have hτ : Function.Injective (fun i : Fin n => (σ (i, 0)).1) := by
    intro i j hij
    obtain ⟨b, hb⟩ := (ρ j).surjective ((σ (i, 0)).2)
    have he : σ (i, 0) = σ (j, b) := Prod.ext (hij.trans (hf j b).symm) hb.symm
    exact congrArg Prod.fst (σ.injective he)
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i : Fin n => (σ (i, 0)).1) ((Finite.injective_iff_bijective).mp hτ)
  refine ⟨τ, ρ, ?_⟩
  apply Equiv.ext
  rintro ⟨i, a⟩
  apply Prod.ext
  · exact (hf i a).symm
  · rfl
theorem symplecticUnit_perm (ρ : Equiv.Perm (Fin 2)) :
    symplecticUnit (ρ 0) (ρ 1) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
  have hs : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hu : ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs, Fintype.card_perm]
  have hm : ρ ∈ ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) := by
    rw [hu]
    exact Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;>
    simp [symplecticUnit, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
theorem pairPermutation_summand (n : ℕ) (τ : Equiv.Perm (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin 2)) :
    ((Equiv.Perm.sign (pairPermutation n τ ρ) : ℤ) : ℂ) *
      (∏ i : Fin n, symplecticMatrix n
        (pairPermutation n τ ρ (i, 0)) (pairPermutation n τ ρ (i, 1))) = 1 := by
  simp only [pairPermutation_apply, symplecticMatrix, of_apply, ite_true,
    symplecticUnit_perm, pairPermutation_sign, Units.coe_prod, Int.cast_prod]
  rw [← Finset.prod_mul_distrib]
  have hunit (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      simp
    exact_mod_cast hz
  simp [hunit]
theorem pfaffian_symplecticMatrix (n : ℕ) : pfaffian n (symplecticMatrix n) = 1 := by
  classical
  let term (σ : Equiv.Perm (Fin n × Fin 2)) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin n, symplecticMatrix n (σ (i, 0)) (σ (i, 1))
  have hz (σ : Equiv.Perm (Fin n × Fin 2)) (hσ : ¬ PreservesPairs n σ) : term σ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hσ
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [symplecticMatrix, hi]
  have hsum : (∑ σ, term σ) =
      ∑ p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2)),
        term (pairPermutation n p.1 p.2) := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (PreservesPairs n), term σ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ _ hσ
        apply hz
        simpa using hσ
      _ = _ := by
        symm
        refine Finset.sum_bij (fun p _ => pairPermutation n p.1 p.2) ?_ ?_ ?_ ?_
        · intro p _
          simp [pairPermutation_preserves]
        · intro p _ q _ hpq
          exact pairPermutation_injective n hpq
        · intro σ hσ
          have hp : PreservesPairs n σ := (Finset.mem_filter.mp hσ).2
          obtain ⟨τ, ρ, h⟩ := exists_pairPermutation n σ hp
          exact ⟨(τ, ρ), Finset.mem_univ _, h⟩
        · intro p _
          rfl
  unfold pfaffian
  change (2 ^ n * (n.factorial : ℂ))⁻¹ * (∑ σ, term σ) = 1
  rw [hsum]
  have hterm (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin 2))) :
      term (pairPermutation n p.1 p.2) = 1 := pairPermutation_summand n p.1 p.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
  norm_num only [Nat.factorial_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
theorem complexify_one (n : ℕ) :
    complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]
theorem mooreDet_identity (n : ℕ) :
    mooreDet n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) = 1 := by
  unfold mooreDet
  rw [← complexify_mul_symplectic, complexify_one, Matrix.one_mul,
    pfaffian_symplecticMatrix]
  rfl
theorem pfaffian_scalar_blocks (n : ℕ) (d : Fin n → ℂ) :
    pfaffian n (of fun i j => if i.1 = j.1 then d i.1 * symplecticUnit i.2 j.2 else 0) =
      ∏ i, d i := by
  let c : Fin n × Fin 2 → ℂ := fun i => if i.2 = 0 then d i.1 else 1
  have hm : (of fun i j : Fin n × Fin 2 =>
      if i.1 = j.1 then d i.1 * symplecticUnit i.2 j.2 else 0) =
      (of fun i j => c i * symplecticMatrix n i j * c j) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;> simp [c, symplecticMatrix, symplecticUnit]
    · simp [symplecticMatrix, hij]
  rw [hm, pfaffian_diagonal_congruence, pfaffian_symplecticMatrix, mul_one]
  simp [c, Fintype.prod_prod_type]
theorem mooreDet_real_diagonal (n : ℕ) (d : Fin n → ℝ) :
    mooreDet n (Matrix.diagonal (fun i => (d i : Quaternion ℝ))) = ∏ i, d i := by
  have hm : skewComplexify (Matrix.diagonal (fun i => (d i : Quaternion ℝ))) =
      (of fun i j : Fin n × Fin 2 =>
        if i.1 = j.1 then (d i.1 : ℂ) * symplecticUnit i.2 j.2 else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        simp [skewComplexify, skewQuaternion, quaternionMatrix, symplecticUnit,
          Matrix.mul_apply, Fin.sum_univ_two]
    · simp [skewComplexify, skewQuaternion, hij, quaternionMatrix_zero]
  rw [mooreDet, hm]
  have he := congrArg Complex.re (pfaffian_scalar_blocks n (fun i => (d i : ℂ)))
  simpa only [← Complex.ofReal_prod, Complex.ofReal_re] using he
theorem mooreDet_gram (n : ℕ) (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (B * Bᴴ) = (complexify B).det.re := by
  simpa only [Matrix.mul_one, mooreDet_identity, mul_one] using
    mooreDet_congruence n (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) B
theorem complexify_det_of_unitary (n : ℕ)
    (B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hB : B * Bᴴ = 1) :
    (complexify B).det = 1 := by
  apply Complex.ext
  · have h := mooreDet_gram n B
    rw [hB, mooreDet_identity] at h
    exact h.symm
  · exact complexify_det_real n B
theorem mooreDet_unitary_congruence (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hB : B * Bᴴ = 1) :
    mooreDet n (B * A * Bᴴ) = mooreDet n A := by
  rw [mooreDet_congruence, complexify_det_of_unitary n B hB]
  simp
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Inverse ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
public noncomputable def complexDetDifferential {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i
theorem hasDerivAt_complexDet_path {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) (complexDetDifferential (M t) N) t := by
  simp only [Matrix.det_apply', complexDetDifferential]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h (σ i) i))
theorem complexDetDifferential_one {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) : complexDetDifferential 1 N = N.trace := by
  classical
  have hex (σ : Equiv.Perm I) (hσ : σ ≠ 1) (i : I) :
      ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra h
    push Not at h
    apply hσ
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      by_cases hi : σ i = i
      · exact hi
      · exact σ.injective (h (σ i) hi)
    · exact h j hj
  unfold complexDetDifferential
  rw [Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [Matrix.trace, Matrix.one_apply]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j, hji, hj⟩ := hex σ hσ i
    have hp : (∏ l ∈ Finset.univ.erase i, (1 : Matrix I I ℂ) (σ l) l) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      simp [hj]
    rw [hp, zero_mul]
  · simp
theorem hasDerivAt_complexDet_identity {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ) (hM : M t = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (N i j) t) :
    HasDerivAt (fun s => (M s).det) N.trace t := by
  have hd := hasDerivAt_complexDet_path M N t h
  rw [hM, complexDetDifferential_one] at hd
  exact hd
theorem hasDerivAt_quaternionMatrix_mul {I J K : Type*} [Fintype J]
    (A : ℝ → Matrix I J (Quaternion ℝ)) (B : ℝ → Matrix J K (Quaternion ℝ))
    (D : Matrix I J (Quaternion ℝ)) (E : Matrix J K (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun s => B s j k) (E j k) t) :
    ∀ i k, HasDerivAt (fun s => (A s * B s) i k)
      ((D * B t + A t * E) i k) t := by
  intro i k
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hA i j).mul (hB j k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using! h
public def quaternionStarLinear : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' s q := by
    ext <;> simp
public noncomputable def quaternionStarCLM : Quaternion ℝ →L[ℝ] Quaternion ℝ :=
  quaternionStarLinear.toContinuousLinearMap
theorem hasDerivAt_quaternionMatrix_star {I J : Type*}
    (A : ℝ → Matrix I J (Quaternion ℝ)) (D : Matrix I J (Quaternion ℝ)) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t) :
    ∀ j i, HasDerivAt (fun s => (A s)ᴴ j i) (Dᴴ j i) t := by
  intro j i
  exact quaternionStarCLM.hasFDerivAt.comp_hasDerivAt t (hA i j)
theorem quaternionMatrix_real_smul (s : ℝ) (q : Quaternion ℝ) :
    quaternionMatrix (s • q) = s • quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
theorem complexify_real_smul {I J : Type*} (s : ℝ) (A : Matrix I J (Quaternion ℝ)) :
    complexify (s • A) = s • complexify A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
    (quaternionMatrix_real_smul s (A i j))
theorem complexify_trace_real (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify A).trace.re = 2 * ∑ i : Fin n, (A i i).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, complexify, quaternionMatrix,
    Finset.mul_sum, two_mul]
theorem mooreDifferential_congruence (n : ℕ)
    (A E : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDifferential n A (E * A + A * Eᴴ) =
      (complexify E).trace.re * mooreDet n A := by
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s => 1 + s • E
  have hB0 : B 0 = 1 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0 := by
    intro i j
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j +
      s • E i j) (E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (E i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j) using 1
    simp
  have hBA : ∀ i j, HasDerivAt (fun s => (B s * A) i j) ((E * A) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul B (fun _ => A) E 0 0 hB
      (fun i j => hasDerivAt_const 0 (A i j))
    simpa only [hB0, Matrix.mul_zero, add_zero] using h
  have hF : ∀ i j, HasDerivAt (fun s => (B s * A * (B s)ᴴ) i j)
      ((E * A + A * Eᴴ) i j) 0 := by
    have h := hasDerivAt_quaternionMatrix_mul (fun s => B s * A) (fun s => (B s)ᴴ)
      (E * A) Eᴴ 0 hBA (hasDerivAt_quaternionMatrix_star B E 0 hB)
    simpa only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] using h
  have hm := hasDerivAt_mooreDet_path n (fun s => B s * A * (B s)ᴴ) (E * A + A * Eᴴ) 0 hF
  simp only [hB0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hm
  have hCB (s : ℝ) : complexify (B s) = 1 + s • complexify E := by
    dsimp only [B]
    rw [complexify_add, complexify_one, complexify_real_smul]
  have hC : ∀ i j : Fin n × Fin 2,
      HasDerivAt (fun s => complexify (B s) i j) (complexify E i j) 0 := by
    intro i j
    simp only [hCB]
    change HasDerivAt (fun s : ℝ => (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j +
      s • complexify E i j) (complexify E i j) 0
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (complexify E i j)).const_add
      ((1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i j) using 1
    simp
  have hd := hasDerivAt_complexDet_identity (fun s => complexify (B s)) (complexify E) 0
    (by rw [hB0, complexify_one]) hC
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).mul_const (mooreDet n A)
  have hf : (fun s => mooreDet n (B s * A * (B s)ᴴ)) =
      fun s => (complexify (B s)).det.re * mooreDet n A := by
    funext s
    exact mooreDet_congruence n A (B s)
  rw [hf] at hm
  exact hm.unique hr
theorem quaternionMatrix_conjTranspose_real_smul {I J : Type*}
    (s : ℝ) (A : Matrix I J (Quaternion ℝ)) : (s • A)ᴴ = s • Aᴴ := by
  apply Matrix.ext
  intro i j
  exact quaternionStarLinear.map_smul s (A j i)
theorem quaternionRealTrace_mul_comm (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (∑ i, ((A * B) i i).re) = ∑ i, ((B * A) i i).re := by
  have h := congrArg Complex.re (Matrix.trace_mul_comm (complexify A) (complexify B))
  rw [← complexify_mul, ← complexify_mul, complexify_trace_real, complexify_trace_real] at h
  linarith
theorem mooreDifferential_inverse (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hAC : A * C = 1) (hCA : C * A = 1) :
    mooreDifferential n A D = mooreDet n A * ∑ i, ((C * D) i i).re := by
  have hAe : Aᴴ = A := hA
  have hDe : Dᴴ = D := hD
  have hCe : Cᴴ = C := by
    have hleft : Cᴴ * A = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hAe] using
        congrArg Matrix.conjTranspose hAC
    calc
      Cᴴ = Cᴴ * (A * C) := by rw [hAC, Matrix.mul_one]
      _ = (Cᴴ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = C := by rw [hleft, Matrix.one_mul]
  let E : Matrix (Fin n) (Fin n) (Quaternion ℝ) := (1 / 2 : ℝ) • (D * C)
  have hEL : E * A = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hCA, Matrix.mul_one]
  have hER : A * Eᴴ = (1 / 2 : ℝ) • D := by
    dsimp only [E]
    rw [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_mul, hCe, hDe,
      Matrix.mul_smul, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  have hE : E * A + A * Eᴴ = D := by
    rw [hEL, hER, ← add_smul]
    norm_num
  have htrace : (complexify E).trace.re = ∑ i, ((C * D) i i).re := by
    rw [complexify_trace_real]
    calc
      2 * ∑ i : Fin n, (E i i).re = 2 * ∑ i : Fin n, (1 / 2 : ℝ) * ((D * C) i i).re := rfl
      _ = ∑ i : Fin n, ((D * C) i i).re := by rw [← Finset.mul_sum]; ring
      _ = _ := quaternionRealTrace_mul_comm n D C
  have h := mooreDifferential_congruence n A E
  rw [hE, htrace] at h
  exact h.trans (mul_comm _ _)
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Elliptic ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
open scoped MatrixOrder ComplexOrder
theorem isHermitian_of_complexify {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : (complexify A).IsHermitian) : A.IsHermitian := by
  apply complexify_injective
  rw [complexify_star]
  exact hA
theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv
theorem mooreDifferential_nonneg (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A) :
    0 ≤ mooreDifferential n A D := by
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    (isHermitian_of_complexify hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (complexify_inverse_posDef n A C hA hAC).posSemidef
  have h := complex_trace_mul_nonneg hC hD
  rw [← complexify_mul, complexify_trace_real] at h
  linarith
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Form ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
public def complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) : Fin n × Fin 2 → ℂ :=
  fun i ↦ quaternionMatrix (z i.1) i.2 0
public def quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) : Fin n → Quaternion ℝ :=
  fun i ↦ ⟨(v (i, 0)).re, (v (i, 0)).im, -(v (i, 1)).re, (v (i, 1)).im⟩
@[simp] theorem complexVector_quaternionVector {n : ℕ} (v : Fin n × Fin 2 → ℂ) :
    complexVector (quaternionVector v) = v := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionVector, quaternionMatrix]
@[simp] theorem quaternionVector_complexVector {n : ℕ} (z : Fin n → Quaternion ℝ) :
    quaternionVector (complexVector z) = z := by
  funext i
  ext <;> simp [complexVector, quaternionVector, quaternionMatrix]
@[simp] theorem complexVector_zero (n : ℕ) : complexVector (0 : Fin n → Quaternion ℝ) = 0 := by
  funext ⟨i, a⟩
  fin_cases a <;> apply Complex.ext <;> simp [complexVector, quaternionMatrix]
@[simp] theorem quaternionVector_zero (n : ℕ) :
    quaternionVector (0 : Fin n × Fin 2 → ℂ) = 0 := by
  funext i
  ext <;> simp [quaternionVector]
theorem complexVector_injective (n : ℕ) :
    Function.Injective (complexVector (n := n)) :=
  Function.LeftInverse.injective quaternionVector_complexVector
theorem quaternionVector_injective (n : ℕ) :
    Function.Injective (quaternionVector (n := n)) :=
  Function.LeftInverse.injective complexVector_quaternionVector
theorem quaternionMatrix_triple_entry (p q r : Quaternion ℝ) :
    quaternionMatrix (star p * q * r) 0 0 =
      ∑ a : Fin 2, ∑ b : Fin 2,
        star (quaternionMatrix p a 0) * quaternionMatrix q a b * quaternionMatrix r b 0 := by
  rw [quaternionMatrix_mul, quaternionMatrix_mul, quaternionMatrix_star]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem complexVector_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z =
      quaternionMatrix (OAI.Analysis.PDE.Dirichlet.quaternionForm A z) 0 0 := by
  change _ = quaternionMatrixHom (∑ i, ∑ j, star (z i) * A i j * z j) 0 0
  simp only [map_sum, Matrix.sum_apply]
  change _ = ∑ i, ∑ j, quaternionMatrix (star (z i) * A i j * z j) 0 0
  simp only [quaternionMatrix_triple_entry]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    complexVector, complexify, Pi.star_apply, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem complexVector_quadratic_re {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) :
    (star (complexVector z) ⬝ᵥ complexify A *ᵥ complexVector z).re =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  rw [complexVector_quadratic]
  rfl
theorem hermitian_quadratic_im {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have hself : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
    rw [hij]; ring
  have h := congrArg Complex.im hself
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith
theorem complexify_posSemidef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosSemidef ↔ ∀ z, 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z
    have hz := h.dotProduct_mulVec_nonneg (complexVector z)
    have hre := (Complex.nonneg_iff.mp hz).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (complexify_isHermitian hA) ?_
    intro v
    apply Complex.nonneg_iff.mpr
    constructor
    · have hz := h (quaternionVector v)
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm
theorem complexify_posDef_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    (complexify A).PosDef ↔ ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re := by
  constructor
  · intro h z hz
    have hcz : complexVector z ≠ 0 := by
      intro heq
      exact hz ((complexVector_injective n) (heq.trans (complexVector_zero n).symm))
    have hq := h.dotProduct_mulVec_pos hcz
    have hre := (Complex.pos_iff.mp hq).1
    simpa only [complexVector_quadratic_re] using hre
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (complexify_isHermitian hA) ?_
    intro v hv
    have hqv : quaternionVector v ≠ 0 := by
      intro heq
      exact hv ((quaternionVector_injective n) (heq.trans (quaternionVector_zero n).symm))
    apply Complex.pos_iff.mpr
    constructor
    · have hz := h (quaternionVector v) hqv
      rwa [← complexVector_quadratic_re, complexVector_quaternionVector] at hz
    · exact (hermitian_quadratic_im (complexify_isHermitian hA) v).symm
theorem complexify_hessianMap_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    (complexify (OAI.Analysis.Calculus.Quaternion.hessianMap e H)).PosSemidef := by
  apply (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e H (show H.IsSymm by change Hᵀ = H; simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian))).mpr
  exact OAI.Analysis.PDE.Dirichlet.hessianMap_nonneg e hH
theorem mooreDifferential_hessianMap_nonneg {n s : ℕ}
    (e : Fin s → Quaternion ℝ) (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A)
    {H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ} (hH : H.PosSemidef) :
    0 ≤ mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap e H) := by
  exact mooreDifferential_nonneg n A (OAI.Analysis.Calculus.Quaternion.hessianMap e H) C
    ((complexify_posDef_iff hA).mpr hpos) (complexify_hessianMap_posSemidef e hH)
    hAC hCA hdet
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.PositiveInverse ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
public def quaternionMulVecLinear {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (Fin n → Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun := A.mulVec
  map_add' := A.mulVec_add
  map_smul' := by
    intro c z
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
theorem quaternionForm_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm A z = star z ⬝ᵥ A *ᵥ z := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    mul_assoc]
theorem quaternionMulVec_injective_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) : Function.Injective A.mulVec := by
  change Function.Injective (quaternionMulVecLinear A)
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro z hz
  by_contra hne
  have hp := hpos z hne
  have hz' : A *ᵥ z = 0 := hz
  rw [quaternionForm_eq_dotProduct, hz'] at hp
  simp at hp
theorem exists_quaternion_inverse_of_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hpos : ∀ z ≠ 0, 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 := by
  have hi := quaternionMulVec_injective_of_pos A hpos
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  have hAC : A * C = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hv (Pi.single j 1)) i
    change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
    change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨C, hAC, ?_⟩
  have he : A * (C * A) = A * 1 := by rw [← Matrix.mul_assoc, hAC, one_mul, mul_one]
  apply Matrix.ext
  intro i j
  apply congrFun (hi (a₁ := fun k ↦ (C * A) k j) (a₂ := fun k ↦ (1 : Matrix _ _ _) k j) ?_) i
  funext k
  exact congrFun (congrFun he k) j
theorem exists_quaternion_inverse_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 ∧ C * A = 1 :=
  exists_quaternion_inverse_of_pos A
    ((complexify_posDef_iff (isHermitian_of_complexify hA.isHermitian)).mp hA)
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Positive ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem complexify_sub {m n : Type*} (A B : Matrix m n (Quaternion ℝ)) :
    complexify (A - B) = complexify A - complexify B := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b)
    (quaternionMatrixHom.map_sub (A i j) (B i j))
theorem mooreDifferential_eq_complex_inverse {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : D.IsHermitian) :
    mooreDifferential n A D = mooreDet n A *
      (((complexify A)⁻¹ * complexify D).trace.re / 2) := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  have hi : (complexify A)⁻¹ = complexify C := by
    apply Matrix.inv_eq_right_inv
    rw [← complexify_mul, hAC, complexify_one]
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    hD hAC hCA, hi, ← complexify_mul, complexify_trace_real]
  ring
theorem complex_posDef_segment_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • (1 : Matrix ι ι ℂ) + t • A).PosDef := by
  by_cases he : t = 1
  · simpa [he] using hA
  · exact (Matrix.PosDef.one.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 he))).add_posSemidef
      (hA.posSemidef.smul ht.1)
theorem continuousAt_complex_matrix_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  have hd : A.det ≠ 0 := hA.det_pos.ne'
  simpa only [Ring.inverse_eq_inv'] using!
    (continuousAt_id.inv₀ hd : ContinuousAt (fun z : ℂ ↦ z⁻¹) A.det)
theorem mooreDet_pos_of_complexify_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    0 < mooreDet n A := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  have hBcont : Continuous (fun t ↦ complexify (B t)) := by
    simp_rw [hBform]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let c : ℝ → ℝ := fun t ↦ (((complexify (B t))⁻¹ * complexify D).trace.re / 2)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) := by
    intro t ht
    have hi : ContinuousAt (fun s : ℝ ↦ (complexify (B s))⁻¹) t :=
      (continuousAt_complex_matrix_inverse (hBpos t ht)).comp
        (f := fun s : ℝ ↦ complexify (B s)) hBcont.continuousAt
    have htrace : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace) t := by
      exact continuous_id.matrix_trace.continuousAt.comp
        (f := fun s : ℝ ↦ (complexify (B s))⁻¹ * complexify D) (hi.mul continuousAt_const)
    have hr : ContinuousAt (fun s : ℝ ↦
        ((complexify (B s))⁻¹ * complexify D).trace.re) t :=
      Complex.continuous_re.continuousAt.comp
        (f := fun s : ℝ ↦ ((complexify (B s))⁻¹ * complexify D).trace) htrace
    exact (hr.div_const 2).continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ mooreDet n (B s)) (c t * mooreDet n (B t)) t := by
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ B s i j) (D i j) t := by
      convert! (hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (D i j)) using 1
      simp
    convert! hasDerivAt_mooreDet_path n B D t hentry using 1
    rw [mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD]
    exact mul_comm _ _
  have hp := positive_of_scalar_linear_ode hc hder
    (show 0 < mooreDet n (B 0) by simp [B, mooreDet_identity])
  simpa [B, D] using hp
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Monotone ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
theorem complexify_zero {m n : Type*} :
    complexify (0 : Matrix m n (Quaternion ℝ)) = 0 := by
  apply Matrix.ext
  intro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) quaternionMatrix_zero
theorem complex_congruence_diag {ι : Type*} [Fintype ι]
    (A C : Matrix ι ι ℂ) (i : ι) :
    (C * A * Cᴴ) i i =
      star (fun j ↦ star (C i j)) ⬝ᵥ A *ᵥ (fun j ↦ star (C i j)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem complex_trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose] at hB0 ⊢
  have hC0 : C ≠ 0 := by
    intro h
    apply hB0
    simp [h]
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (Matrix.ext h)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hP := hA.posSemidef.mul_mul_conjTranspose_same C
  have heq : (C * A * Cᴴ).trace.re = ∑ k, ((C * A * Cᴴ) k k).re := by
    simp [Matrix.trace]
  rw [heq]
  apply Finset.sum_pos'
  · intro k _
    exact (Complex.nonneg_iff.mp (hP.diag_nonneg (i := k))).1
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [complex_congruence_diag]
    apply (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos ?_)).1
    intro h
    have he := congrFun h j
    simp only [Pi.zero_apply, star_eq_zero] at he
    exact hij he
theorem mooreDifferential_nonneg_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  exact mooreDifferential_nonneg n A D C hA hD hAC hCA
    (mooreDet_pos_of_complexify_posDef A hA).le
theorem mooreDifferential_pos_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) (hD0 : D ≠ 0) :
    0 < mooreDifferential n A D := by
  rw [mooreDifferential_eq_complex_inverse A D hA (isHermitian_of_complexify hD.isHermitian)]
  apply mul_pos (mooreDet_pos_of_complexify_posDef A hA)
  apply div_pos _ (by norm_num)
  apply complex_trace_mul_pos hA.inv hD
  intro he
  apply hD0
  apply complexify_injective
  exact he.trans complexify_zero.symm
theorem hasDerivAt_mooreDet_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ mooreDet n (A + s • D)) (mooreDifferential n (A + t • D) D) t := by
  apply hasDerivAt_mooreDet_path
  intro i j
  convert! (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).smul_const (D i j)) using 1
  simp
theorem mooreDet_le_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) :
    mooreDet n A ≤ mooreDet n B := by
  let D := B - A
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_nonneg_of_posDef _ _ (hpos t (interior_subset ht)) hD)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_le_one
theorem mooreDet_lt_of_posSemidef_difference {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify (B - A)).PosSemidef) (hBA : B ≠ A) :
    mooreDet n A < mooreDet n B := by
  let D := B - A
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hBA
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (A + t • D)).PosDef := by
    rw [complexify_add, complexify_real_smul]
    exact hA.add_posSemidef (hD.smul ht.1)
  have hcont : ContinuousOn (fun t ↦ mooreDet n (A + t • D)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1) hcont
    (fun t _ ↦ (hasDerivAt_mooreDet_affine A D t).hasDerivWithinAt)
    (fun t ht ↦ mooreDifferential_pos_of_posDef _ _ (hpos t (interior_subset ht)) hD hD0)
  simpa [D] using hm (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) zero_lt_one
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Boundary ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
theorem complexify_add_pos_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (complexify (A + t • 1)).PosDef := by
  rw [complexify_add, complexify_real_smul, complexify_one]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)
theorem mooreDet_nonneg_of_complexify_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDet n A := by
  have hc := (hasDerivAt_mooreDet_affine A 1 0).continuousAt
  have ht : Tendsto (fun t : ℝ ↦ mooreDet n (A + t • 1)) (𝓝[>] 0)
      (𝓝 (mooreDet n (A + (0 : ℝ) • 1))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDet n (A + t • 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mooreDet_pos_of_complexify_posDef _ (complexify_add_pos_identity A hA ht)).le
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos
theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))
theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))
theorem continuous_mooreDifferential (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ mooreDifferential n p.1 p.2) := by
  unfold mooreDifferential pfaffianDifferential
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (continuous_skewComplexify_entry (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))).comp continuous_snd
theorem mooreDifferential_nonneg_of_posSemidef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  have hi : Continuous (fun t : ℝ ↦
      (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc : Continuous (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) :=
    (continuous_mooreDifferential n).comp
      (f := fun t : ℝ ↦ (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) hi
  have ht : Tendsto (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) (𝓝[>] 0)
      (𝓝 (mooreDifferential n (A + (0 : ℝ) • 1) D)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDifferential n (A + t • 1) D := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mooreDifferential_nonneg_of_posDef _ _ (complexify_add_pos_identity A hA ht) hD
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Cofactor ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder
public def quaternionDualVector (L : Quaternion ℝ →ₗ[ℝ] ℝ) : Quaternion ℝ :=
  OAI.QCompat.mkQ (L 1) (L (OAI.QCompat.mkQ 0 1 0 0)) (L (OAI.QCompat.mkQ 0 0 1 0)) (L (OAI.QCompat.mkQ 0 0 0 1))
theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • OAI.QCompat.mkQ 0 1 0 0 +
      q.imJ • OAI.QCompat.mkQ 0 0 1 0 + q.imK • OAI.QCompat.mkQ 0 0 0 1 := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L (OAI.QCompat.mkQ 0 1 0 0) +
      q.imJ * L (OAI.QCompat.mkQ 0 0 1 0) + q.imK * L (OAI.QCompat.mkQ 0 0 0 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring
public def quaternionEntryLinear {n : ℕ} (i j : Fin n) :
    Quaternion ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun := Matrix.single i j
  map_add' := Matrix.single_add i j
  map_smul' := fun c q ↦ (Matrix.smul_single c i j q).symm
public def mooreDifferentialLinear (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := mooreDifferential n A
  map_add' := mooreDifferential_add n A
  map_smul' := fun c D ↦ mooreDifferential_smul n c A D
public def rawCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  fun i j ↦ star (quaternionDualVector ((mooreDifferentialLinear n A).comp
    (quaternionEntryLinear j i)))
public def realTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : ℝ := A.trace.re
theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]
theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B
theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]
theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]
theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]
theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)
public def mooreCofactor (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (1 / 2 : ℝ) • (rawCofactor n A + (rawCofactor n A)ᴴ)
theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _
theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring
theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring
theorem realTrace_mul_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) : realTrace (C * OAI.Analysis.Calculus.Quaternion.outer z) = (OAI.Analysis.PDE.Dirichlet.quaternionForm C z).re := by
  change (∑ i, (C * OAI.Analysis.Calculus.Quaternion.outer z) i i).re = (∑ i, ∑ j, star (z i) * C i j * z j).re
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * z j) (star (z i))
theorem complexify_outer_posSemidef {n : ℕ} (z : Fin n → Quaternion ℝ) :
    (complexify (OAI.Analysis.Calculus.Quaternion.outer z)).PosSemidef :=
  (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)).mpr (OAI.Analysis.PDE.Dirichlet.quaternionForm_outer_nonneg z)
theorem mooreCofactor_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosSemidef) :
    (complexify (mooreCofactor n A)).PosSemidef := by
  apply (complexify_posSemidef_iff (mooreCofactor_isHermitian n A)).mpr
  intro z
  rw [← realTrace_mul_outer, mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer z) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)]
  exact mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer z) hA (complexify_outer_posSemidef z)
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Kernel ===
section
namespace OAI.LinearAlgebra.Moore
open Matrix
theorem mooreDet_zero_of_normalized_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (k : Fin n) (hvk : v k = 1)
    (hv : H *ᵥ v = 0) : mooreDet n H = 0 := by
  let e : Fin n → Quaternion ℝ := Pi.single k 1
  let R : Matrix (Fin n) (Fin n) (Quaternion ℝ) := 1 - vecMulVec v e
  have hHeq : Hᴴ = H := hH
  have hright : H * R = H := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hv]
    simp
  have hleft : Rᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hHeq] using congrArg Matrix.conjTranspose hright
  have hcong : Rᴴ * H * (Rᴴ)ᴴ = H := by
    rw [Matrix.conjTranspose_conjTranspose, hleft, hright]
  have hdet : (complexify R).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (k, 0)
    rintro ⟨j, b⟩
    have hrow : R k j = 0 := by
      simp [R, e, Matrix.one_apply, vecMulVec_apply, hvk, Pi.single_apply, eq_comm]
    change quaternionMatrix (R k j) 0 b = 0
    rw [hrow, quaternionMatrix_zero]
    rfl
  have h := mooreDet_congruence n H Rᴴ
  rw [hcong, complexify_star, Matrix.det_conjTranspose, hdet] at h
  simpa using h
theorem mooreDet_zero_of_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (hv : H *ᵥ v = 0) (hne : v ≠ 0) :
    mooreDet n H = 0 := by
  have hex : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    funext k
    exact h k
  obtain ⟨k, hk⟩ := hex
  let w : Fin n → Quaternion ℝ := fun j => v j * (v k)⁻¹
  have hwk : w k = 1 := mul_inv_cancel₀ hk
  have hw : H *ᵥ w = 0 := by
    funext j
    change (∑ i, H j i * (v i * (v k)⁻¹)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    change (H *ᵥ v) j * (v k)⁻¹ = 0
    rw [hv]
    simp
  exact mooreDet_zero_of_normalized_kernel n H hH w k hwk hw
end OAI.LinearAlgebra.Moore
end

-- === MOD: OAI.LinearAlgebra.Moore.Adjugate ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix
theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]
theorem realTrace_mul_single {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) (q : Quaternion ℝ) :
    realTrace (C * Matrix.single i j q) = (C j i * q).re := by
  change (∑ k, ∑ l, C k l * Matrix.single i j q l k).re = (C j i * q).re
  simp [Matrix.single, ite_and, mul_ite]
theorem eq_zero_of_realTrace_mul_eq_zero {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (h : ∀ D, realTrace (C * D) = 0) : C = 0 := by
  apply Matrix.ext
  intro i j
  have he := h (Matrix.single j i (star (C i j)))
  rw [realTrace_mul_single, Quaternion.self_mul_star] at he
  exact Quaternion.normSq_eq_zero.mp he
theorem realTrace_symmetric_variation {n : ℕ}
    (A C E : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hC : C.IsHermitian) :
    realTrace (C * (E * A + A * Eᴴ)) = 2 * realTrace (A * C * E) := by
  have hAe : Aᴴ = A := hA
  have hCe : Cᴴ = C := hC
  have hfirst : realTrace (C * E * A) = realTrace (A * C * E) := by
    rw [realTrace_mul_comm (C * E) A, Matrix.mul_assoc]
  have hsecond : realTrace (C * A * Eᴴ) = realTrace (A * C * E) := by
    calc
      realTrace (C * A * Eᴴ) = realTrace (E * A * C)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAe, hCe, Matrix.mul_assoc]
      _ = realTrace (E * A * C) := realTrace_conjTranspose _
      _ = realTrace (A * C * E) := by
        rw [Matrix.mul_assoc, realTrace_mul_comm E (A * C)]
  rw [Matrix.mul_add, realTrace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hfirst, hsecond]
  ring
theorem mul_mooreCofactor {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A * mooreCofactor n A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_realTrace_mul_eq_zero
  intro E
  have hAe : Aᴴ = A := hA
  have hvar : (E * A + A * Eᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAe, add_comm]
  have h := mooreDifferential_congruence n A E
  rw [← mooreCofactor_pairing n A _ hvar,
    realTrace_symmetric_variation A _ E hA (mooreCofactor_isHermitian n A),
    complexify_trace_real] at h
  have ht : (∑ i, (E i i).re) = realTrace E := by
    change (∑ i, (E i i).re) = (∑ i, E i i).re
    rw [quaternion_re_sum]
  rw [ht] at h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, realTrace_sub, realTrace_smul]
  linarith
theorem mooreCofactor_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    mooreCofactor n A * A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have h := congrArg Matrix.conjTranspose (mul_mooreCofactor A hA)
  have hAe : Aᴴ = A := hA
  have hCe : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  simpa only [Matrix.conjTranspose_mul, hAe, hCe, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_one] using h
theorem mooreCofactor_image_in_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hdet : mooreDet n A = 0) (z : Fin n → Quaternion ℝ) :
    A *ᵥ (mooreCofactor n A *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_mooreCofactor A hA, hdet, zero_smul, Matrix.zero_mulVec]
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Corank ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
theorem coordinateProjector_eq_single (n : ℕ) (k : Fin n) :
    coordinateProjector n k = Matrix.single k k (1 : Quaternion ℝ) := by
  apply Matrix.ext
  intro i j
  simp [coordinateProjector, Matrix.single, eq_comm]
theorem coordinateProjector_isHermitian (n : ℕ) (k : Fin n) :
    (coordinateProjector n k).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [Matrix.conjTranspose_apply, coordinateProjector, hi, hj]
theorem quaternionForm_coordinateProjector (n : ℕ) (k : Fin n) (z : Fin n → Quaternion ℝ) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (coordinateProjector n k) z).re = Quaternion.normSq (z k) := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionForm, coordinateProjector, ite_and, Quaternion.star_mul_self]
theorem mooreCofactor_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    (mooreCofactor n A k k).re =
      mooreDet n (A + coordinateProjector n k) - mooreDet n A := by
  have hd := (hasDerivAt_mooreDet_affine A (coordinateProjector n k) 0).unique
    (hasDerivAt_mooreDet_coordinate n A k 0)
  simp only [zero_smul, add_zero] at hd
  calc
    (mooreCofactor n A k k).re = realTrace (mooreCofactor n A * coordinateProjector n k) := by
      rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]
    _ = mooreDifferential n A (coordinateProjector n k) :=
      mooreCofactor_pairing n A _ (coordinateProjector_isHermitian n k)
    _ = _ := hd
theorem complexify_add_coordinate_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n)
    (hA : (complexify A).PosSemidef)
    (hT : ∀ z ≠ 0, z k = 0 → 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    (complexify (A + coordinateProjector n k)).PosDef := by
  have hAH := isHermitian_of_complexify hA.isHermitian
  apply (complexify_posDef_iff (hAH.add (coordinateProjector_isHermitian n k))).mpr
  intro z hz
  rw [OAI.Analysis.PDE.Dirichlet.quaternionForm_add, Quaternion.re_add, quaternionForm_coordinateProjector]
  by_cases hk : z k = 0
  · simpa [hk] using hT z hz hk
  · exact add_pos_of_nonneg_of_pos ((complexify_posSemidef_iff hAH).mp hA z)
      (lt_of_le_of_ne (show 0 ≤ Quaternion.normSq (z k) from Quaternion.normSq_nonneg)
        (Ne.symm (Quaternion.normSq_ne_zero.mpr hk)))
theorem mooreCofactor_diag_pos_of_tangential_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n)
    (hA : (complexify A).PosSemidef) (hdet : mooreDet n A = 0)
    (hT : ∀ z ≠ 0, z k = 0 → 0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm A z).re) :
    0 < (mooreCofactor n A k k).re := by
  rw [mooreCofactor_diag, hdet, sub_zero]
  exact mooreDet_pos_of_complexify_posDef _ (complexify_add_coordinate_posDef A k hA hT)
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Outer ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.Calculus.Quaternion
theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h
public def columnExtension {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  1 + vecMulVec (v - Pi.single k 1) (Pi.single k 1)
theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]
theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi
theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp
theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * OAI.Analysis.Calculus.Quaternion.outer v * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = OAI.Analysis.Calculus.Quaternion.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, OAI.Analysis.Calculus.Quaternion.outer, hi, hj]
theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = OAI.Analysis.Calculus.Quaternion.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A +
      t * (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : OAI.Analysis.Calculus.Quaternion.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [OAI.Analysis.Calculus.Quaternion.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • OAI.Analysis.Calculus.Quaternion.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1
theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    simp
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc
theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Smooth ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)
theorem contDiff_mooreDet (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreDet n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffian n (skewComplexify A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffian
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact contDiff_skewComplexify_entry k (σ (i, 0)) (σ (i, 1))
theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))
theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L (OAI.QCompat.mkQ 0 1 0 0) • OAI.QCompat.mkQ 0 1 0 0 +
      L (OAI.QCompat.mkQ 0 0 1 0) • OAI.QCompat.mkQ 0 0 1 0 +
      L (OAI.QCompat.mkQ 0 0 0 1) • OAI.QCompat.mkQ 0 0 0 1 := by
  ext <;> simp [quaternionDualVector]
theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 1 0 0)) • OAI.QCompat.mkQ 0 1 0 0 +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 0 1 0)) • OAI.QCompat.mkQ 0 0 1 0 +
      mooreDifferential n A (single j i (OAI.QCompat.mkQ 0 0 0 1)) • OAI.QCompat.mkQ 0 0 0 1)
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)
theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.NullLagrangian ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def outerVariation {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  vecMulVec w (star v) + vecMulVec v (star w)
theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]
theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ OAI.Analysis.Calculus.Quaternion.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [OAI.Analysis.Calculus.Quaternion.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod
public def mooreDifferentialCLM (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (mooreDifferentialLinear n A).toContinuousLinearMap
theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
      (mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he
theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)
theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp
theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)
theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v))ᴴ = mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h
public def fixedVecMulLinear {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] (Fin n → Quaternion ℝ) where
  toFun A := v ᵥ* A
  map_add' A B := by
    funext j
    simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.smul_sum]
public def fixedVecMulCLM {n : ℕ} (v : Fin n → Quaternion ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] (Fin n → Quaternion ℝ) :=
  (fixedVecMulLinear v).toContinuousLinearMap
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • OAI.Analysis.Calculus.Quaternion.outer v) (OAI.Analysis.Calculus.Quaternion.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Calculus.Quaternion.outer v)).const_add A using 1
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by simp)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • OAI.Analysis.Calculus.Quaternion.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CofactorDivergence ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise
theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (OAI.LinearAlgebra.Moore.mooreCofactor n)
  · exact (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul _ g
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y)) x
        (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e OAI.Analysis.PDE.Dirichlet.coordinateVector hf b
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.IndexedCofactor ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff
variable {ι : Type*} [Fintype ι]
public def matrixToFin (A : Matrix ι ι Q) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  fun i j => A ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j)
public def matrixFromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) : Matrix ι ι Q :=
  fun i j => A (Fintype.equivFin ι i) (Fintype.equivFin ι j)
public def vectorToFin (v : ι → Q) : Fin (Fintype.card ι) → Q :=
  fun i => v ((Fintype.equivFin ι).symm i)
public def vectorFromFin (v : Fin (Fintype.card ι) → Q) : ι → Q :=
  fun i => v (Fintype.equivFin ι i)
theorem vectorToFin_fromFin (v : Fin (Fintype.card ι) → Q) :
    vectorToFin (vectorFromFin (ι := ι) v) = v := by
  funext i
  simp [vectorToFin, vectorFromFin]
public def matrixToFinCLM : Matrix ι ι Q →L[ℝ]
    Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q :=
  ({ toFun := matrixToFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix ι ι Q →ₗ[ℝ] _).toContinuousLinearMap
public def matrixFromFinCLM : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q →L[ℝ]
    Matrix ι ι Q :=
  ({ toFun := matrixFromFin
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : _ →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap
theorem matrixToFin_fromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    matrixToFin (matrixFromFin (ι := ι) A) = A := by
  apply Matrix.ext
  intro i j
  simp [matrixToFin, matrixFromFin]
theorem vectorToFin_injective : Function.Injective (vectorToFin (ι := ι)) := by
  intro u v h
  funext i
  simpa [vectorToFin] using congrFun h (Fintype.equivFin ι i)
theorem matrixToFin_mulVec (A : Matrix ι ι Q) (v : ι → Q) :
    matrixToFin A *ᵥ vectorToFin v = vectorToFin (A *ᵥ v) := by
  funext i
  simp only [matrixToFin, vectorToFin, Matrix.mulVec, dotProduct]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun j => A ((Fintype.equivFin ι).symm i) j * v j)
theorem star_vecMul_matrixFromFin (v : ι → Q)
    (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    star v ᵥ* matrixFromFin A =
      fun b => (star (vectorToFin v) ᵥ* A) (Fintype.equivFin ι b) := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply, matrixFromFin, vectorToFin]
  simpa only [Equiv.symm_apply_apply] using (Fintype.equivFin ι).sum_comp
    (fun i => star (v ((Fintype.equivFin ι).symm i)) * A i (Fintype.equivFin ι b))
theorem quaternionForm_matrixToFin (A : Matrix ι ι Q) (v : ι → Q) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v) =
      star v ⬝ᵥ (A *ᵥ v) := by
  rw [OAI.LinearAlgebra.Moore.quaternionForm_eq_dotProduct, matrixToFin_mulVec]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => star (v i) * (A *ᵥ v) i)
theorem complexify_matrixToFin_posSemidef (A : Matrix ι ι Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
  hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
    ((Fintype.equivFin ι).symm i.1, i.2))
theorem indexed_complexify_posSemidef_iff (A : Matrix ι ι Q) (hA : A.IsHermitian) :
    (OAI.LinearAlgebra.Moore.complexify A).PosSemidef ↔ ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  constructor
  · intro h v
    have hh := (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff
      (hA.submatrix (Fintype.equivFin ι).symm)).mp
        (complexify_matrixToFin_posSemidef A h) (vectorToFin v)
    change 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v)).re at hh
    simpa only [quaternionForm_matrixToFin] using hh
  · intro h
    have hh : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef := by
      apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (hA.submatrix (Fintype.equivFin ι).symm)).mpr
      intro v
      have hv := h (vectorFromFin v)
      rw [← quaternionForm_matrixToFin, vectorToFin_fromFin] at hv
      exact hv
    have hback := hh.submatrix (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))
    simpa only [Matrix.submatrix, OAI.LinearAlgebra.Moore.complexify, matrixToFin, Equiv.symm_apply_apply] using! hback
public def indexedMooreDet (A : Matrix ι ι Q) : ℝ := OAI.LinearAlgebra.Moore.mooreDet (Fintype.card ι) (matrixToFin A)
public def indexedCofactor (A : Matrix ι ι Q) : Matrix ι ι Q :=
  matrixFromFin (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι) (matrixToFin A))
theorem indexedCofactor_isHermitian (A : Matrix ι ι Q) : (indexedCofactor A).IsHermitian := by
  exact (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian (Fintype.card ι) (matrixToFin A)).submatrix
    (Fintype.equivFin ι)
theorem indexedCofactor_posSemidef (A : Matrix ι ι Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (indexedCofactor A)).PosSemidef := by
  have hFin : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
    hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
      ((Fintype.equivFin ι).symm i.1, i.2))
  exact (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ hFin).submatrix
    (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))
theorem contDiff_indexedCofactor (k : ℕ∞ω) : ContDiff ℝ k (indexedCofactor (ι := ι)) := by
  change ContDiff ℝ k ((matrixFromFinCLM (ι := ι)) ∘
    (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) ∘ (matrixToFinCLM (ι := ι)))
  exact (matrixFromFinCLM (ι := ι)).contDiff.comp
    ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) k).comp (matrixToFinCLM (ι := ι)).contDiff)
theorem hasFDerivAt_indexedCofactor (A : Matrix ι ι Q) :
    HasFDerivAt indexedCofactor
      (matrixFromFinCLM.comp
        ((fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM)) A := by
  have hC := ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) 1).differentiable (by simp))
    (matrixToFin A)
  simpa only using! matrixFromFinCLM.hasFDerivAt.comp A
    (hC.hasFDerivAt.comp A matrixToFinCLM.hasFDerivAt)
theorem fderiv_indexedCofactor (A B : Matrix ι ι Q) :
    fderiv ℝ indexedCofactor A B =
      matrixFromFin (fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A) (matrixToFin B)) := by
  have hF : fderiv ℝ indexedCofactor A = matrixFromFinCLM.comp
      ((fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM) := by
    simpa only using! (hasFDerivAt_indexedCofactor A).fderiv
  rw [hF]
  rfl
theorem indexedCofactor_fderiv_outer_vecMul (A : Matrix ι ι Q) (v : ι → Q) :
    star v ᵥ* fderiv ℝ indexedCofactor A (outer v) = 0 := by
  rw [fderiv_indexedCofactor, star_vecMul_matrixFromFin]
  have hout : matrixToFin (outer v) = outer (vectorToFin v) := rfl
  rw [hout, OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul]
  rfl
theorem indexedCofactor_directionalHessian_divergence
    [DecidableEq ι]
    {E s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype s] [DecidableEq s] (e : s → Q) (d : ι × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (b : ι) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => indexedCofactor (directionalHessian e d f y)) x (d p)) b = 0 := by
  apply directionalHessian_conservation e d hf indexedCofactor
  · exact (contDiff_indexedCofactor 1).differentiable (by simp) _
  · intro v
    exact indexedCofactor_fderiv_outer_vecMul _ v
theorem indexedMooreDet_zero_of_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (v : ι → Q) (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : indexedMooreDet A = 0 := by
  apply OAI.LinearAlgebra.Moore.mooreDet_zero_of_kernel (Fintype.card ι) (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) (vectorToFin v)
  · rw [matrixToFin_mulVec, hAv]
    rfl
  · intro hz
    apply hv
    apply vectorToFin_injective
    change vectorToFin v = 0
    exact hz
theorem indexedCofactor_image_in_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (hdet : indexedMooreDet A = 0) (v : ι → Q) :
    A *ᵥ (indexedCofactor A *ᵥ v) = 0 := by
  apply vectorToFin_injective
  rw [← matrixToFin_mulVec, ← matrixToFin_mulVec]
  rw [indexedCofactor, matrixToFin_fromFin]
  exact OAI.LinearAlgebra.Moore.mooreCofactor_image_in_kernel (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) hdet (vectorToFin v)
theorem indexedCofactor_diag_pos (A : Matrix ι ι Q) (k : ι)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) (hdet : indexedMooreDet A = 0)
    (hT : ∀ v ≠ 0, v k = 0 → 0 < (star v ⬝ᵥ (A *ᵥ v)).re) :
    0 < (indexedCofactor A k k).re := by
  apply OAI.LinearAlgebra.Moore.mooreCofactor_diag_pos_of_tangential_pos (matrixToFin A) (Fintype.equivFin ι k)
    (complexify_matrixToFin_posSemidef A hA) hdet
  intro v hv hvk
  have hne : vectorFromFin (ι := ι) v ≠ 0 := by
    intro hz
    apply hv
    rw [← vectorToFin_fromFin v, hz]
    rfl
  have ht := hT (vectorFromFin v) hne hvk
  rw [← quaternionForm_matrixToFin, vectorToFin_fromFin] at ht
  exact ht
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Cofactor ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff
public def fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := OAI.Analysis.Calculus.Quaternion.indexedCofactor (fiberHessian w a z)
theorem fiberHessian_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (fiberHessian w a z).IsHermitian := by
  rw [fiberHessian_factorization w a z hY]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
    Matrix.mul_apply, star_sum, star_mul, star_star]
theorem fiberHessian_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.LinearAlgebra.Moore.complexify (fiberHessian w a z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberHessian_isHermitian w a z hY)).mpr
    (fiberHessian_nonneg w a z hY)
theorem fiberHessian_mooreDet_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : OAI.Analysis.Calculus.Quaternion.indexedMooreDet (fiberHessian w a z) = 0 := by
  apply OAI.Analysis.Calculus.Quaternion.indexedMooreDet_zero_of_kernel _ (fiberHessian_isHermitian w a z hY)
    (fun b => complexK (fiberKernelVector z b)) _ (fiberHessian_kernel w a z hY)
  intro hz
  have h := congrFun hz none
  simp [fiberKernelVector] at h
theorem fiberCofactor_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    (fiberCofactor w a z).IsHermitian := OAI.Analysis.Calculus.Quaternion.indexedCofactor_isHermitian _
theorem fiberCofactor_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.LinearAlgebra.Moore.complexify (fiberCofactor w a z)).PosSemidef :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_posSemidef _ (fiberHessian_posSemidef w a z hY)
theorem fiberCofactor_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    0 ≤ (star v ⬝ᵥ (fiberCofactor w a z *ᵥ v)).re :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberCofactor_isHermitian w a z)).mp
    (fiberCofactor_posSemidef w a z hY) v
theorem fiberCofactor_image_in_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_image_in_kernel _ (fiberHessian_isHermitian w a z hY)
    (fiberHessian_mooreDet_zero w a z hY) v
theorem fiberCofactor_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) * (fiberCofactor w a z *ᵥ v) b) = 0 :=
  fiberHessian_kernel_tangent_phi w a z _ ha hY (fiberCofactor_image_in_kernel w a z hY v)
theorem fiberCofactor_orthogonal_gradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    star (fiberGradient w a z) ⬝ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  fiberHessian_kernel_orthogonal_gradient w a z hY _ (fiberCofactor_image_in_kernel w a z hY v)
theorem fiberCofactor_background {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    backgroundHessian z *ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  fiberHessian_kernel_background w a z _ ha hY (fiberCofactor_image_in_kernel w a z hY v)
theorem fiberHessian_pos_on_Y_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ)
    (hv : v ≠ 0) (hvY : v none = 0) :
    0 < (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  have hJ : quaternionFiberJacobian w a z *ᵥ v ≠ 0 := by
    intro h
    apply hv
    have he := quaternionFiberJacobian_kernel_unique w a z v hw ha hY h
    funext b
    simp only [congrFun he b, hvY, mul_zero, Pi.zero_apply]
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_pos (by norm_num : (0 : ℝ) < 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_pos (quaternionFiberJacobian w a z) v hJ)
theorem fiberCofactor_YY_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    0 < (fiberCofactor w a z none none).re :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_diag_pos _ none (fiberHessian_posSemidef w a z hY)
    (fiberHessian_mooreDet_zero w a z hY) (fiberHessian_pos_on_Y_zero w a z hw ha hY)
theorem fiberCofactor_divergence_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ (fiberCofactor w a) z
      (OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)) b = 0 := by
  exact OAI.Analysis.Calculus.Quaternion.indexedCofactor_directionalHessian_divergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)
    ((contDiffAt_fiberDefining w a z hY).of_le (by simp)) b
theorem contDiffAt_fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberHessian w a) z := by
  have hH : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (fiberDefining w a))) z :=
    ((contDiffAt_fiberDefining w a z hY).fderiv_right (m := ⊤) (by simp)).fderiv_right
      (m := ⊤) (by simp)
  have he : ContDiffAt ℝ ⊤
      (OAI.Analysis.Calculus.Quaternion.directionalRealHessian (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection (ι := Index d) p.1 p.2)
        (fiberDefining w a)) z := by
    apply contDiffAt_pi.mpr
    intro p
    apply contDiffAt_pi.mpr
    intro q
    exact (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simpa only using! (OAI.Analysis.Calculus.Quaternion.hessianCLM OAI.Analysis.Calculus.Quaternion.threeSlots).contDiff.contDiffAt.comp z he
theorem contDiffAt_fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberCofactor w a) z :=
  (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor ⊤).contDiffAt.comp z (contDiffAt_fiberHessian w a z hY)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Time ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
private theorem complexK_apply_explicit (c : ℂ) :
    complexK c = (⟨c.re, 0, 0, c.im⟩ : Quaternion ℝ) := rfl
theorem fiberCofactor_column {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (i j : Index d) :
    fiberCofactor w a z i j =
      complexK (fiberKernelVector z i) * fiberCofactor w a z none j := by
  have h := fiberHessian_kernel_unique w a z _ hw ha hY
    (fiberCofactor_image_in_kernel w a z hY (Pi.single j 1))
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h i
theorem fiberCofactor_entry {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) (i j : Index d) :
    fiberCofactor w a z i j = complexK (fiberKernelVector z i) *
      fiberCofactor w a z none none * star (complexK (fiberKernelVector z j)) := by
  rw [fiberCofactor_column w a z hw ha hY i j,
    ← (fiberCofactor_isHermitian w a z).apply none j,
    fiberCofactor_column w a z hw ha hY j none, star_mul,
    (fiberCofactor_isHermitian w a z).apply none none, mul_assoc]
theorem fiberCofactor_rankOne {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    fiberCofactor w a z = (fiberCofactor w a z none none).re •
      OAI.Analysis.Calculus.Quaternion.outer (fun i => complexK (fiberKernelVector z i)) := by
  have hreal := Quaternion.star_eq_self.mp ((fiberCofactor_isHermitian w a z).apply none none)
  apply Matrix.ext
  intro i j
  rw [fiberCofactor_entry w a z hw ha hY i j, hreal]
  simp only [Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, Quaternion.mul_coe_eq_smul, Quaternion.re_coe,
    smul_mul_assoc]
public def fiberTimeComponent {d : ℕ} (w a : ℝ) (z : Index d → ℂ) : ℝ :=
  ((fiberCofactor w a z none none - fiberCofactor w a z none (some none) -
    fiberCofactor w a z (some none) none +
    fiberCofactor w a z (some none) (some none)).re) / 2
theorem fiberTimeComponent_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0) :
    fiberTimeComponent w a z = (fiberCofactor w a z none none).re *
      Complex.normSq (fiberDenominator (ratio z)) / 2 := by
  unfold fiberTimeComponent
  rw [fiberCofactor_rankOne w a z hw ha hY]
  simp only [Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, fiberKernelVector, map_one, star_one, one_mul, mul_one]
  simp [complexK, -map_div₀, -map_neg, -map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im,
    fiberDenominator, Complex.normSq_apply]
  ring
theorem fiberTimeComponent_pos {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hw : w ≠ 0) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hD : fiberDenominator (ratio z) ≠ 0) : 0 < fiberTimeComponent w a z := by
  rw [fiberTimeComponent_formula w a z hw ha hY]
  exact div_pos (mul_pos (fiberCofactor_YY_pos w a z hw ha hY)
    (Complex.normSq_pos.mpr hD)) (by norm_num)
theorem fiberTimeComponent_pos_on_fiber {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    0 < fiberTimeComponent (1 / 10) a z :=
  fiberTimeComponent_pos _ a z (by norm_num) ha hY (fiberDenominator_ne_zero_on_fiber a z hr)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.Bochner ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open _root_.MeasureTheory
open scoped Topology
theorem integral_fderiv_linear_zero
    {E F Z α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace α]
    {μ : Measure α} (A : E → α → F) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (A y) μ) (hA : Integrable (A x) μ)
    (hDmeas : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => A y t) x) μ)
    (hD : ∀ᵐ t ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z => A z t) y)
    (hDbound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖fderiv ℝ (fun z => A z t) y‖ ≤ bound t)
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hA hDmeas
    hDbound hbound (hD.mono fun _ ht y hy => (ht y hy).hasFDerivAt)
  have hDint : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ :=
    hbound.mono' hDmeas (hDbound.mono fun _ ht => ht x (mem_of_mem_nhds hs))
  rw [hDiff.fderiv, ← L.integral_comp_comm hDint]
  simpa using integral_congr_ae hzero
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CurrentIntegral ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open _root_.MeasureTheory OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
local instance : NormedAddCommGroup (Matrix ι ι Q) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Q))
local instance : NormedSpace ℝ (Matrix ι ι Q) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Q))
local instance : ContinuousSMul ℝ (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousSMul ℝ (ι → ι → Q))
local instance : ContinuousENorm (Matrix ι ι Q) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Q))
public def currentRowCLM (r v : ι → Q) : Matrix ι ι Q →L[ℝ] Q :=
  ({ toFun := fun A => r ⬝ᵥ (A *ᵥ v)
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] Q).toContinuousLinearMap
public def currentQuadraticCLM (v : ι → Q) : Matrix ι ι Q →L[ℝ] ℝ :=
  ({ toFun := fun A => (star v ⬝ᵥ (A *ᵥ v)).re
     map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] } :
    Matrix ι ι Q →ₗ[ℝ] ℝ).toContinuousLinearMap
public def currentStarCLM : Matrix ι ι Q →L[ℝ] Matrix ι ι Q :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := by
       intro c A
       apply Matrix.ext
       intro i j
       simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
         RingHom.id_apply] } : Matrix ι ι Q →ₗ[ℝ] Matrix ι ι Q).toContinuousLinearMap
theorem integral_current_isHermitian {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (hH : ∀ᵐ x ∂μ, (A x).IsHermitian) :
    (∫ x, A x ∂μ).IsHermitian := by
  change currentStarCLM (∫ x, A x ∂μ) = ∫ x, A x ∂μ
  have hc : currentStarCLM (∫ x, A x ∂μ) = ∫ x, currentStarCLM (A x) ∂μ := by
    simpa only using! (currentStarCLM.integral_comp_comm hA).symm
  rw [hc]
  exact integral_congr_ae hH
theorem integral_current_row_zero {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (r v : ι → Q)
    (hzero : ∀ᵐ x ∂μ, r ⬝ᵥ (A x *ᵥ v) = 0) :
    r ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v) = 0 := by
  change currentRowCLM r v (∫ x, A x ∂μ) = 0
  have hc : currentRowCLM r v (∫ x, A x ∂μ) = ∫ x, currentRowCLM r v (A x) ∂μ := by
    simpa only using! ((currentRowCLM r v).integral_comp_comm hA).symm
  rw [hc]
  simpa using! integral_congr_ae hzero
theorem integral_current_quadratic_nonneg {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (v : ι → Q)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ (star v ⬝ᵥ (A x *ᵥ v)).re) :
    0 ≤ (star v ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v)).re := by
  change 0 ≤ currentQuadraticCLM v (∫ x, A x ∂μ)
  have hc : currentQuadraticCLM v (∫ x, A x ∂μ) = ∫ x, currentQuadraticCLM v (A x) ∂μ := by
    simpa only using! ((currentQuadraticCLM v).integral_comp_comm hA).symm
  rw [hc]
  exact integral_nonneg_of_ae hpos
theorem integral_current_posSemidef {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (hpos : ∀ᵐ x ∂μ, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (∫ x, A x ∂μ)).PosSemidef := by
  have hH : ∀ᵐ x ∂μ, (A x).IsHermitian := by
    apply hpos.mono
    intro x hx
    apply OAI.LinearAlgebra.Moore.complexify_injective
    rw [OAI.LinearAlgebra.Moore.complexify_star]
    exact hx.isHermitian
  apply (indexed_complexify_posSemidef_iff _ (integral_current_isHermitian hA hH)).mpr
  intro v
  apply integral_current_quadratic_nonneg hA v
  filter_upwards [hpos, hH] with x hx hh
  exact (indexed_complexify_posSemidef_iff _ hh).mp hx v
variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype σ]
public def currentDivergenceCLM (e : σ → Q) (d : ι × σ → E) (b : ι) :
    (E →L[ℝ] Matrix ι ι Q) →L[ℝ] Q :=
  ({ toFun := fun L => strongDivergence e (fun p => L (d p)) b
     map_add' := by
       intros
       simp [strongDivergence, mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intros
       simp [strongDivergence, Finset.smul_sum] } :
    (E →L[ℝ] Matrix ι ι Q) →ₗ[ℝ] Q).toContinuousLinearMap
theorem integral_current_divergence_zero
    {μ : Measure α} (A : E → α → Matrix ι ι Q) {x : E} {s : Set E} (hs : s ∈ 𝓝 x)
    (bound : α → ℝ) (hbound : Integrable bound μ)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (A y) μ) (hA : Integrable (A x) μ)
    (hDmeas : AEStronglyMeasurable (fun t => fderiv ℝ (fun y => A y t) x) μ)
    (hD : ∀ᵐ t ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z => A z t) y)
    (hDbound : ∀ᵐ t ∂μ, ∀ y ∈ s,
      ‖(fderiv ℝ (fun z => A z t) y : E →L[ℝ] (ι → ι → Q))‖ ≤ bound t)
    (e : σ → Q) (d : ι × σ → E) (b : ι)
    (hzero : ∀ᵐ t ∂μ, strongDivergence e
      (fun p => fderiv ℝ (fun y => A y t) x (d p)) b = 0) :
    strongDivergence e (fun p => fderiv ℝ (fun y => ∫ t, A y t ∂μ) x (d p)) b = 0 := by
  change currentDivergenceCLM e d b (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0
  simpa only using! integral_fderiv_linear_zero A hs bound hbound hmeas hA hDmeas hD hDbound
    (currentDivergenceCLM e d b) hzero
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Regularized ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
variable {d : ℕ} {ι α : Type*} [Fintype ι] [MeasurableSpace α]
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))
public def averagedWaveCurrent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  ∫ t, waveCurrent κ cR cI v (x + shift t) z ∂μ
theorem averagedWaveCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (averagedWaveCurrent μ shift κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.integral_current_isHermitian hA (Filter.Eventually.of_forall fun _ => waveCurrent_isHermitian ..)
theorem averagedWaveCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ)).re :=
  OAI.Analysis.Calculus.Quaternion.integral_current_quadratic_nonneg hA ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_quadratic_nonneg ..)
theorem averagedWaveCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ) b) = 0 :=
  OAI.Analysis.Calculus.Quaternion.integral_current_row_zero hA _ ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_image_tangent ..)
public def timeComponent (A : Matrix (Index d) (Index d) (Quaternion ℝ)) : ℝ :=
  (A none none - A none (some none) - A (some none) none + A (some none) (some none)).re / 2
public def timeVector (d : ℕ) : Index d → Quaternion ℝ :=
  Pi.single none 1 - Pi.single (some none) 1
theorem timeComponent_eq_quadratic (A : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent A = (star (timeVector d) ⬝ᵥ (A *ᵥ timeVector d)).re / 2 := by
  simp [timeComponent, timeVector, dotProduct, Matrix.mulVec, Fintype.sum_option,
    Pi.single_apply]
  ring
theorem timeComponent_nonneg (A : Matrix (Index d) (Index d) (Quaternion ℝ))
    (hA : ∀ ξ, 0 ≤ (star ξ ⬝ᵥ (A *ᵥ ξ)).re) : 0 ≤ timeComponent A := by
  rw [timeComponent_eq_quadratic]
  exact div_nonneg (hA _) (by norm_num)
theorem timeComponent_add (A B : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent (A + B) = timeComponent A + timeComponent B := by
  simp [timeComponent]
  ring
theorem timeComponent_smul (r : ℝ) (A : Matrix (Index d) (Index d) (Quaternion ℝ)) :
    timeComponent (r • A) = r * timeComponent A := by
  simp [timeComponent]
  ring
public def regularizedCurrent (μ : Measure α) (shift : α → Index d → ℝ) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z
theorem regularizedCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (regularizedCurrent μ shift h a κ cR cI v x z).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact cutoffCurrent_isHermitian _ _ _ _ _
      (averagedWaveCurrent_isHermitian μ shift κ cR cI v x z hA)
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
      (fiberCofactor_isHermitian (1 / 10) a z).apply]
theorem regularizedCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ)).re := by
  simp only [regularizedCurrent, Matrix.add_mulVec, dotProduct_add, Quaternion.re_add,
    Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul, smul_eq_mul]
  exact add_nonneg
    (cutoffCurrent_quadratic_nonneg _ _ _ _ _ (phaseCutoff_nonneg _)
      (averagedWaveCurrent_nonneg μ shift κ cR cI v x z hA) ξ)
    (mul_nonneg (pow_nonneg hh _) (fiberCofactor_nonneg _ a z hY ξ))
theorem regularizedCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) b) = 0 := by
  simp only [regularizedCurrent, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [cutoffCurrent_image_tangent _ _ _ _ _
    (averagedWaveCurrent_tangent μ shift κ cR cI v x z hA),
    fiberCofactor_tangent_phi _ a z ha hY ξ, smul_zero, add_zero]
theorem regularizedCurrent_time_pos (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 < h) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z ≤ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    0 < timeComponent (regularizedCurrent μ shift h a κ cR cI v x z) := by
  rw [regularizedCurrent, timeComponent_add, timeComponent_smul]
  apply add_pos_of_nonneg_of_pos
  · exact timeComponent_nonneg _ (cutoffCurrent_quadratic_nonneg _ _ _ _ _
      (phaseCutoff_nonneg _) (averagedWaveCurrent_nonneg μ shift κ cR cI v x z hA))
  · exact mul_pos (pow_pos hh _) (fiberTimeComponent_pos_on_fiber a z ha hY hr)
theorem regularizedCurrent_posSemidef (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (OAI.LinearAlgebra.Moore.complexify (regularizedCurrent μ shift h a κ cR cI v x z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _
    (regularizedCurrent_isHermitian μ shift h a κ cR cI v x z hA)).mpr
      (regularizedCurrent_nonneg μ shift h a κ cR cI v x z hh hY hA)
theorem regularizedCurrent_background_mulVec (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    backgroundHessian z *ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hzero : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star,
      regularizedCurrent_tangent μ shift h a κ cR cI v x z ha hY hA ξ,
      mul_zero, Pi.zero_apply]
  rw [hzero, smul_zero]
theorem regularizedCurrent_background_mul (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    backgroundHessian z * regularizedCurrent μ shift h a κ cR cI v x z = 0 := by
  apply Matrix.ext
  intro i j
  have hh := regularizedCurrent_background_mulVec μ shift h a κ cR cI v x z ha hY hA
    (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at hh
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
    using congrFun hh i
theorem regularizedCurrent_background_pairing (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (backgroundHessian z * regularizedCurrent μ shift h a κ cR cI v x z).trace.re = 0 := by
  rw [regularizedCurrent_background_mul μ shift h a κ cR cI v x z ha hY hA]
  simp
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CompactAverage ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open _root_.MeasureTheory
open scoped Topology
variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]
omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] [CompleteSpace F] [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuous_section_of_continuousOn {O : Set E} (A : E → α → F)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ)) {x : E} (hx : x ∈ O) :
    Continuous (A x) := by
  rw [← continuousOn_univ]
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, Set.mem_univ _⟩)
omit [CompleteSpace F] in
theorem hasFDerivAt_integral_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y) :
    HasFDerivAt (fun y => ∫ t, A y t ∂μ) (∫ t, fderiv ℝ (fun y => A y t) x ∂μ) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hK : IsCompact (Metric.closedBall x ε ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall x ε).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hDf.mono (fun p hp => ⟨hsub hp.1, hp.2⟩))
  have hAc (y : E) (hy : y ∈ O) : Continuous (A y) :=
    continuous_section_of_continuousOn A hA hy
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hAi : Integrable (A x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (hAc x hx).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => fderiv ℝ (fun z => A z t) y)
    (Metric.closedBall_mem_nhds x hε) ?_ hAi hDc.aestronglyMeasurable
      (bound := fun _ => C) ?_ (integrable_const C) ?_
  · filter_upwards [ho.mem_nhds hx] with y hy
    exact (hAc y hy).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t y hy => hC (y, t) ⟨hy, Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun t y hy => (hD y (hsub hy) t).hasFDerivAt
theorem integral_fderiv_linear_zero_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_compact ho A hx hA hDf hD (μ := μ)
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hDi : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hDc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  rw [hDiff.fderiv, ← L.integral_comp_comm hDi]
  simpa using integral_congr_ae hzero
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.AverageCompact ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology
variable {d : ℕ} {ι α : Type*} [Fintype ι]
public def waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) :
    Matrix (Index d) (Index d) (Quaternion ℝ) := waveCurrent κ cR cI v q.1 q.2
public def currentNonzeroDomain (d : ℕ) : Set (CurrentSpace d) := {q | q.2 none ≠ 0}
theorem isOpen_currentNonzeroDomain : IsOpen (currentNonzeroDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp continuous_snd)
theorem contDiffAt_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ⊤ (waveField κ cR cI v) q := by
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  exact contDiffAt_waveCurrent κ cR cI v q.1 q.2 hq a b
theorem contDiffOn_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ⊤ (waveField κ cR cI v) (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_waveField κ cR cI v q hq).contDiffWithinAt
theorem waveField_divergence_zero (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (waveField κ cR cI v) q (currentDirection p)) b = 0 := by
  have hd := (contDiffAt_waveField κ cR cI v q hq).differentiableAt (by simp)
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => fderiv ℝ (fun y : CurrentSpace d => waveCurrent κ cR cI v y.1 y.2)
      (q.1, q.2) (currentDirection p)) b = 0
  simp_rw [fderiv_currentDirection hd]
  exact waveCurrent_strongDivergence κ cR cI v q.1 q.2 hq b
public def shiftedWave (shift : α → Index d → ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (t : α) : Matrix (Index d) (Index d) (Quaternion ℝ) :=
  waveField κ cR cI v (q + (shift t, 0))
theorem shiftedWave_mem (shift : α → Index d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) : q + (shift t, 0) ∈ currentNonzeroDomain d := by
  simpa [currentNonzeroDomain] using hq
theorem hasFDerivAt_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    HasFDerivAt (fun y => shiftedWave shift κ cR cI v y t)
      (fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0))) q := by
  have hf := (contDiffAt_waveField κ cR cI v _ (shiftedWave_mem shift q t hq)).differentiableAt
    (by simp)
  simpa only [ContinuousLinearMap.comp_id] using!
    hf.hasFDerivAt.comp q ((hasFDerivAt_id q).add_const (shift t, 0))
theorem fderiv_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q =
      fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0)) := by
  simpa only using! (hasFDerivAt_shiftedWave shift κ cR cI v q t hq).fderiv
section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))
omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuousOn_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (Function.uncurry (shiftedWave shift κ cR cI v))
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  exact (contDiffOn_waveField κ cR cI v).continuousOn.comp
    (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
    (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)
omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuousOn_fderiv_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (fun y => shiftedWave shift κ cR cI v y p.2) p.1)
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  have hc : ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (waveField κ cR cI v) (p.1 + (shift p.2, 0)))
      (currentNonzeroDomain d ×ˢ Set.univ) :=
    ((contDiffOn_waveField κ cR cI v).continuousOn_fderiv_of_isOpen
    isOpen_currentNonzeroDomain (by simp)).comp
      (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
        (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)
  apply hc.congr
  intro p hp
  exact fderiv_shiftedWave shift κ cR cI v p.1 p.2 hp.1
theorem integrable_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) : Integrable (shiftedWave shift κ cR cI v q) μ := by
  have hc := OAI.Analysis.Calculus.Quaternion.continuous_section_of_continuousOn _ (continuousOn_shiftedWave shift hshift κ cR cI v) hq
  simpa only [IntegrableOn, Measure.restrict_univ] using!
    hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
theorem integrable_waveCurrent_translate (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ := by
  have hh := integrable_shiftedWave μ shift hshift κ cR cI v (x, z) hY
  have he : shiftedWave shift κ cR cI v (x, z) =
      (fun t => waveCurrent κ cR cI v (x + shift t) z) := by
    funext t
    simp [shiftedWave, waveField]
  rw [he] at hh
  exact hh
theorem differentiableAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q := by
  have hd := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (μ := μ)
  simpa only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add,
    add_zero] using! hd.differentiableAt
theorem averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2)
        q (currentDirection p)) b = 0 := by
  have hz : ∀ᵐ t ∂μ, OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b
      (fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q) = 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [fderiv_shiftedWave shift κ cR cI v q t hq]
    exact waveField_divergence_zero κ cR cI v _ (shiftedWave_mem shift q t hq) b
  have hc := OAI.Analysis.Calculus.Quaternion.integral_fderiv_linear_zero_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b) hz
  have he : (fun y => ∫ t, shiftedWave shift κ cR cI v y t ∂μ) =
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) := by
    funext y
    simp only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero]
  rw [he] at hc
  exact hc
end Compact
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.RegularizedDivergence ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
private theorem fderiv_snd_value {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (q : E × F) (hf : DifferentiableAt ℝ f q.2) :
    fderiv ℝ (fun y : E × F => f y.2) q =
      (fderiv ℝ f q.2).comp (ContinuousLinearMap.snd ℝ E F) := by
  simpa only using! (hf.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv
private theorem differentiableAt_add_smul_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c : ℝ) :
    DifferentiableAt ℝ (fun y => f y + c • g y) q :=
  hf.add (hg.const_smul c)
private theorem fderiv_add_smul_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c : ℝ) (v : E) :
    fderiv ℝ (fun y => f y + c • g y) q v =
      fderiv ℝ f q v + c • fderiv ℝ g q v := by
  simpa only [add_apply, smul_apply] using!
    congrArg (fun L => L v) (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul c)).fderiv
variable {d : ℕ} {ι α : Type*} [Fintype ι]
local instance : NormedAddCommGroup (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedAddCommGroup (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
local instance : NormedSpace ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (NormedSpace ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
local instance : ContinuousSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
local instance : ContinuousConstSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
theorem differentiableAt_cutoffCurrent (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun y : CurrentSpace d => A y.1 y.2) q) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => cutoffCurrent g a A y.1 y.2) q := by
  have hφ := (differentiableAt_phi q.2 hq).restrictScalars ℝ
  have hscale : DifferentiableAt ℝ (fun z : ℂ => z / (a : ℂ)) (phi q.2) := by fun_prop
  have hgs : DifferentiableAt ℝ (fun z : Index d → ℂ => g (phi z / (a : ℂ))) q.2 :=
    hg.comp q.2 (hscale.comp q.2 hφ)
  exact (hgs.comp q differentiableAt_snd).smul hA
theorem differentiableAt_fiberCofactor_field (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q :=
  ((contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by simp)).comp q
    differentiableAt_snd
theorem fiberCofactor_field_divergence_zero (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q
        (currentDirection p)) b = 0 := by
  have hC := (contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun z : Index d → ℂ =>
    (fiberCofactor w a z : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q.2 at hC
  have hF : fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q =
      (fderiv ℝ (fiberCofactor w a) q.2).comp
        (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! fderiv_snd_value q hC
  simp only [hF, ContinuousLinearMap.comp_apply]
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
    fderiv ℝ (fiberCofactor w a) q.2 ((currentDirection p).2)) b = 0
  simp only [currentDirection_snd]
  exact fiberCofactor_divergence_zero w a q.2 hq b
section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
theorem cutoff_averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (g : ℂ → ℝ) (a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ))) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d =>
        cutoffCurrent g a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hcut := differentiableAt_cutoffCurrent g a _ q hq hg hA
  have hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (averagedWaveCurrent μ shift κ cR cI v) q.1 q.2) b = 0 := by
    intro j
    simpa only [fderiv_currentDirection hA] using
      averagedWaveCurrent_divergence_zero μ shift hshift κ cR cI v q hq j
  have htan : ∀ b, ∑ c, complexK (phaseRow (ratio q.2) c) *
      averagedWaveCurrent μ shift κ cR cI v q.1 q.2 c b = 0 := by
    intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      averagedWaveCurrent_tangent μ shift κ cR cI v q.1 q.2
        (integrable_waveCurrent_translate μ shift hshift κ cR cI v q.1 q.2 hq)
        (Pi.single j 1)
  simpa only [fderiv_currentDirection hcut] using
    cutoffCurrent_divergence_zero g a hq hg hA htan hdiv b
theorem differentiableAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hg := phaseCutoff_contDiff.differentiable (by simp) (phi q.2 / (a : ℂ))
  have hC := differentiableAt_fiberCofactor_field (1 / 10) a q hq
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hC
  simpa only using! differentiableAt_add_smul_value
    (differentiableAt_cutoffCurrent phaseCutoff a _ q hq hg hA) hC (h ^ (50 * (d + 1)))
theorem regularizedCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hg := phaseCutoff_contDiff.differentiable (by simp) (phi q.2 / (a : ℂ))
  have hcut := differentiableAt_cutoffCurrent phaseCutoff a _ q hq hg hA
  have hC := differentiableAt_fiberCofactor_field (1 / 10) a q hq
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hC
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2 :
      Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hcut
  have hF (p : Index d × Fin 3) : fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
        (currentDirection p) =
      fderiv ℝ (fun y : CurrentSpace d => cutoffCurrent phaseCutoff a
        (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q (currentDirection p) +
      h ^ (50 * (d + 1)) • fderiv ℝ
        (fun y : CurrentSpace d => fiberCofactor (1 / 10) a y.2) q (currentDirection p) := by
    simpa only using! fderiv_add_smul_value hcut hC (h ^ (50 * (d + 1))) (currentDirection p)
  simp only [hF, OAI.Analysis.Calculus.Quaternion.strongDivergence_add, OAI.Analysis.Calculus.Quaternion.strongDivergence_smul,
    cutoff_averagedWaveCurrent_divergence_zero μ shift hshift phaseCutoff a κ cR cI v q hq hg b,
    fiberCofactor_field_divergence_zero (1 / 10) a q hq b, smul_zero, add_zero]
end Compact
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Quaternion.CompactSmooth ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Quaternion
open _root_.MeasureTheory
open scoped ContDiff Topology
universe u v
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
omit [CompleteSpace F] in
theorem hasFDerivAt_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t, f (y + s t) ∂μ)
      (∫ t, fderiv ℝ f (x + s t) ∂μ) x := by
  have hft (y : E) (hy : y ∈ O) (t : α) :
      HasFDerivAt (fun z => f (z + s t)) (fderiv ℝ f (y + s t)) y := by
    have hd := (hf.differentiableOn (by simp) _ (hO y hy t)).differentiableAt
      (ho.mem_nhds (hO y hy t))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (s t))
  have hcont : ContinuousOn (fun p : E × α => f (p.1 + s p.2)) (O ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun z => f (z + s p.2)) p.1) (O ×ˢ Set.univ) := by
    apply ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)).congr
    intro p hp
    exact (hft p.1 hp.1 p.2).fderiv
  have h := hasFDerivAt_integral_compact ho (fun y t => f (y + s t)) hx hcont hdcont
    (fun y hy t => (hft y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y + s t)) x) =
      (fun t => fderiv ℝ f (x + s t)) := funext fun t => (hft x hx t).fderiv
  rw [he] at h
  exact h
theorem contDiffOn_integral_translate_nat (n : ℕ) {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y + s t) ∂μ) O := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y + s t) ∂μ) O :=
      fun x hx => (hasFDerivAt_integral_translate ho f hf s hs hO hx).differentiableAt.differentiableWithinAt
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf |>.2
    have hid := ih (fderiv ℝ f) hdf
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).fderiv
theorem contDiffOn_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y + s t) ∂μ) O := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_translate_nat n ho f hf s hs hO
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.RegularizedSmooth ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
variable {d : ℕ} {ι α : Type*} [Fintype ι]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
theorem contDiffOn_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun q : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v q.1 q.2)
      (currentNonzeroDomain d) := by
  have hc := OAI.Analysis.Calculus.Quaternion.contDiffOn_integral_translate isOpen_currentNonzeroDomain
    (waveField κ cR cI v) ((contDiffOn_waveField κ cR cI v).of_le le_top)
    (fun t => (shift t, (0 : Index d → ℂ))) (hshift.prodMk continuous_const)
    (fun q hq t => shiftedWave_mem shift q t hq) (μ := μ)
  simpa only [waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero] using! hc
theorem contDiffAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q :=
  (contDiffOn_averagedWaveCurrent μ shift hshift κ cR cI v q hq).contDiffAt
    (isOpen_currentNonzeroDomain.mem_nhds hq)
theorem contDiffAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hφ : ContDiffAt ℝ ∞ (phi : (Index d → ℂ) → ℂ) q.2 :=
    (contDiffAt_phi_real q.2 hq).of_le le_top
  have hg : ContDiffAt ℝ ∞ (fun y : CurrentSpace d => phaseCutoff (phi y.2 / (a : ℂ))) q :=
    (phaseCutoff_contDiff.contDiffAt.comp q.2 (hφ.div_const (a : ℂ))).comp q contDiffAt_snd
  have hA := contDiffAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hC : ContDiffAt ℝ ∞ (fun y : CurrentSpace d =>
      (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q := by
    simpa only using! ((contDiffAt_fiberCofactor (1 / 10) a q.2 hq).of_le le_top).comp q
      contDiffAt_snd
  exact (hg.smul hA).add ((contDiffAt_const (c := h ^ (50 * (d + 1)))).smul hC)
theorem contDiffOn_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2)
      (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_regularizedCurrent μ shift hshift h a κ cR cI v q hq).contDiffWithinAt
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Kernel ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory
open scoped ContDiff
public abbrev SpatialSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))
public def kernelProfile (d : ℕ) (x : SpatialSpace d) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(2 * ((d : ℝ) + 1) + 4) / 2)
theorem kernelProfile_pos (d : ℕ) (x : SpatialSpace d) : 0 < kernelProfile d x := by
  apply Real.rpow_pos_of_pos
  positivity
theorem continuous_kernelProfile (d : ℕ) : Continuous (kernelProfile d) := by
  unfold kernelProfile
  have hc : Continuous (fun x : SpatialSpace d => (1 : ℝ) + ‖x‖ ^ 2) := by fun_prop
  exact hc.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
theorem integrable_kernelProfile (d : ℕ) : Integrable (kernelProfile d) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith
theorem integral_kernelProfile_pos (d : ℕ) : 0 < ∫ x, kernelProfile d x :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_kernelProfile d)
    (integrable_kernelProfile d) (fun x => (kernelProfile_pos d x).le)
    (ne_of_gt (kernelProfile_pos d 0))
public def kernelConstant (d : ℕ) : ℝ := (∫ x, kernelProfile d x)⁻¹
theorem kernelConstant_pos (d : ℕ) : 0 < kernelConstant d :=
  inv_pos.mpr (integral_kernelProfile_pos d)
public def smoothingKernel (d : ℕ) (h : ℝ) (x : SpatialSpace d) : ℝ :=
  kernelConstant d * (h ^ (d + 1))⁻¹ * kernelProfile d (h⁻¹ • x)
theorem smoothingKernel_pos (d : ℕ) (h : ℝ) (hh : 0 < h) (x : SpatialSpace d) :
    0 < smoothingKernel d h x := by
  exact mul_pos (mul_pos (kernelConstant_pos d) (inv_pos.mpr (pow_pos hh _)))
    (kernelProfile_pos d _)
theorem integrable_smoothingKernel (d : ℕ) (h : ℝ) (hh : h ≠ 0) :
    Integrable (smoothingKernel d h) :=
  ((integrable_kernelProfile d).comp_smul (inv_ne_zero hh)).const_mul _
theorem integral_smoothingKernel (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∫ x, smoothingKernel d h x = 1 := by
  simp only [smoothingKernel, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (kernelProfile d) hh.le]
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul, kernelConstant]
  field_simp [ne_of_gt hh, ne_of_gt (integral_kernelProfile_pos d)]
public def sourceKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialSpace d) :=
  volume.withDensity (fun x => ENNReal.ofReal (smoothingKernel d h x))
theorem sourceKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (sourceKernelMeasure d h) := by
  constructor
  rw [sourceKernelMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothingKernel d h hh.ne')
    (Filter.Eventually.of_forall fun x => (smoothingKernel_pos d h hh x).le)]
  rw [integral_smoothingKernel d h hh]
  simp
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Periodization ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
public abbrev SpatialCube (d : ℕ) := Option (Fin d) → Set.Icc (0 : ℝ) 100
public def wrapSpatial (d : ℕ) (x : SpatialSpace d) : SpatialCube d := fun i =>
  ⟨100 * Int.fract (x i / 100), by
    constructor
    · positivity
    · have hi := Int.fract_lt_one (x i / 100)
      linarith⟩
theorem measurable_wrapSpatial (d : ℕ) : Measurable (wrapSpatial d) := by
  apply measurable_pi_lambda
  intro i
  apply Measurable.subtype_mk
  have hi : Measurable (fun x : SpatialSpace d => x i / 100) := by fun_prop
  exact hi.fract.const_mul 100
public def periodizedKernelMeasure (d : ℕ) (h : ℝ) : Measure (SpatialCube d) :=
  (sourceKernelMeasure d h).map (wrapSpatial d)
theorem periodizedKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (periodizedKernelMeasure d h) := by
  let := sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff (measurable_wrapSpatial d).aemeasurable).mpr
    inferInstance
public def cubeSpatialShift {d : ℕ} (x : SpatialCube d) : Index d → ℝ
  | none => -(x none : ℝ) / Real.sqrt 2
  | some none => -(x none : ℝ) / Real.sqrt 2
  | some (some i) => -(x (some i) : ℝ)
theorem continuous_cubeSpatialShift (d : ℕ) : Continuous (cubeSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact ((continuous_subtype_val.comp (continuous_apply none)).neg).div_const _
  | some i =>
    cases i with
    | none => exact ((continuous_subtype_val.comp (continuous_apply none)).neg).div_const _
    | some i => exact (continuous_subtype_val.comp (continuous_apply (some i))).neg
theorem cubeSpatialShift_time_zero {d : ℕ} (x : SpatialCube d) :
    cubeSpatialShift x none - cubeSpatialShift x (some none) = 0 := by
  simp [cubeSpatialShift]
variable {d : ℕ} {ι : Type*} [Fintype ι]
public def sourceRegularizedCurrent (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  regularizedCurrent (periodizedKernelMeasure d h) cubeSpatialShift h a κ cR cI v x z
theorem sourceRegularizedCurrent_contDiffAt (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : CurrentSpace d => sourceRegularizedCurrent h a κ cR cI v y.1 y.2) q := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact contDiffAt_regularizedCurrent _ _ (continuous_cubeSpatialShift d) h a κ cR cI v q hq
theorem sourceRegularizedCurrent_divergence_zero (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d => sourceRegularizedCurrent h a κ cR cI v y.1 y.2) q
      (currentDirection p)) b = 0 := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact regularizedCurrent_divergence_zero _ _ (continuous_cubeSpatialShift d) h a κ cR cI v q hq b
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.SourceProperties ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ComplexOrder
variable {d : ℕ} {ι : Type*} [Fintype ι]
local instance : ContinuousENorm (Matrix (Index d) (Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (Index d → Index d → Quaternion ℝ))
theorem integrable_sourceWave_translates (h : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : Integrable
      (fun t => waveCurrent κ cR cI v (x + cubeSpatialShift t) z) (periodizedKernelMeasure d h) := by
  let := periodizedKernelMeasure_isProbability d h hh
  exact integrable_waveCurrent_translate _ _ (continuous_cubeSpatialShift d) κ cR cI v x z hY
theorem sourceRegularizedCurrent_isHermitian (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (sourceRegularizedCurrent h a κ cR cI v x z).IsHermitian :=
  regularizedCurrent_isHermitian _ _ h a κ cR cI v x z
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)
theorem sourceRegularizedCurrent_posSemidef (h a : ℝ) (hh : 0 < h)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.LinearAlgebra.Moore.complexify (sourceRegularizedCurrent h a κ cR cI v x z)).PosSemidef :=
  regularizedCurrent_posSemidef _ _ h a κ cR cI v x z hh.le hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)
theorem sourceRegularizedCurrent_time_pos (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    0 < timeComponent (sourceRegularizedCurrent h a κ cR cI v x z) :=
  regularizedCurrent_time_pos _ _ h a κ cR cI v x z hh ha hY hr
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)
theorem sourceRegularizedCurrent_tangent (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (ξ : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (sourceRegularizedCurrent h a κ cR cI v x z *ᵥ ξ) b) = 0 :=
  regularizedCurrent_tangent _ _ h a κ cR cI v x z ha hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY) ξ
theorem sourceRegularizedCurrent_background_pairing (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) :
    (backgroundHessian z * sourceRegularizedCurrent h a κ cR cI v x z).trace.re = 0 :=
  regularizedCurrent_background_pairing _ _ h a κ cR cI v x z ha hY
    (integrable_sourceWave_translates h hh κ cR cI v x z hY)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Current ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff ComplexOrder
public def nullSpatialShift {d : ℕ} (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => -x none / Real.sqrt 2
  | some none => -x none / Real.sqrt 2
  | some (some i) => -x (some i)
theorem continuous_nullSpatialShift (d : ℕ) : Continuous (nullSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => dsimp only [nullSpatialShift]; fun_prop
  | some i => cases i <;> dsimp only [nullSpatialShift] <;> fun_prop
public def spatialCubeVector {d : ℕ} (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (t i : ℝ))
theorem continuous_spatialCubeVector (d : ℕ) : Continuous (spatialCubeVector (d := d)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous.comp
  exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))
public def latticeKernelMeasure {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) : Measure (OAI.Analysis.Calculus.Current.SpatialCube d) :=
  (OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).map (fun x => OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x))
theorem latticeKernelMeasure_isProbability {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (latticeKernelMeasure R h) := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff
    ((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable).mpr inferInstance
public def latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.Index d → ℝ :=
  nullSpatialShift (R (spatialCubeVector t))
theorem continuous_latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Continuous (latticeCubeShift R) :=
  (continuous_nullSpatialShift d).comp (R.continuous.comp (continuous_spatialCubeVector d))
theorem latticeCubeShift_time_zero {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (t : OAI.Analysis.Calculus.Current.SpatialCube d) : latticeCubeShift R t none - latticeCubeShift R t (some none) = 0 := by
  simp [latticeCubeShift, nullSpatialShift]
theorem latticeKernelMeasure_refl (d : ℕ) (h : ℝ) :
    latticeKernelMeasure (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) h =
      OAI.Analysis.Calculus.Current.periodizedKernelMeasure d h := rfl
theorem latticeCubeShift_refl (d : ℕ) :
    latticeCubeShift (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) = OAI.Analysis.Calculus.Current.cubeSpatialShift := by
  funext t i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl
variable {d : ℕ} {ι : Type*} [Fintype ι]
local instance : ContinuousENorm (Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
public def latticeRegularizedCurrent (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.regularizedCurrent (latticeKernelMeasure R h) (latticeCubeShift R) h a κ cR cI v x z
theorem latticeRegularizedCurrent_refl (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    latticeRegularizedCurrent (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) h a κ cR cI v x z =
      OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v x z := by
  simp only [latticeRegularizedCurrent, latticeKernelMeasure_refl, latticeCubeShift_refl,
    OAI.Analysis.Calculus.Current.sourceRegularizedCurrent]
theorem integrable_latticeWave_translates (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    Integrable (fun t => OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + latticeCubeShift R t) z)
      (latticeKernelMeasure R h) := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.integrable_waveCurrent_translate _ _ (continuous_latticeCubeShift R) κ cR cI v x z hY
theorem latticeRegularizedCurrent_contDiffAt (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.contDiffAt_regularizedCurrent _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq
theorem latticeRegularizedCurrent_divergence_zero (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : OAI.Analysis.Calculus.Current.Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q
      (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0 := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.regularizedCurrent_divergence_zero _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq b
theorem latticeRegularizedCurrent_isHermitian (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (latticeRegularizedCurrent R h a κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_isHermitian _ _ h a κ cR cI v x z
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)
theorem latticeRegularizedCurrent_posSemidef (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (latticeRegularizedCurrent R h a κ cR cI v x z)).PosSemidef :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_posSemidef _ _ h a κ cR cI v x z hh.le hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)
theorem latticeRegularizedCurrent_time_pos (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    0 < OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v x z) :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_time_pos _ _ h a κ cR cI v x z hh ha hY hr
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)
theorem latticeRegularizedCurrent_background_mul (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    OAI.Analysis.Calculus.Current.backgroundHessian z * latticeRegularizedCurrent R h a κ cR cI v x z = 0 :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_background_mul _ _ h a κ cR cI v x z ha hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Unwrap ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
public def latticeIntegerVector {d : ℕ} (k : Option (Fin d) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (k i : ℝ))
public def latticeWrap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d := R (spatialCubeVector (OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x)))
theorem latticeWrap_add_integer {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    latticeWrap R x + (100 : ℝ) • R (latticeIntegerVector (fun i => ⌊R.symm x i / 100⌋)) = x := by
  apply R.symm.injective
  simp only [map_add, map_smul, latticeWrap, ContinuousLinearEquiv.symm_apply_apply]
  ext i
  change 100 * Int.fract (R.symm x i / 100) + 100 * (⌊R.symm x i / 100⌋ : ℝ) = R.symm x i
  rw [Int.fract]
  ring
theorem latticeWrap_periodic_value {d : ℕ} {F : Type*}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : f (latticeWrap R x) = f x := by
  calc
    _ = f (latticeWrap R x + (100 : ℝ) • R (latticeIntegerVector
        (fun i => ⌊R.symm x i / 100⌋))) := (hp _ _).symm
    _ = f x := congrArg f (latticeWrap_add_integer R x)
theorem integral_latticeKernel_unwrap {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F) (hf : Continuous f)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x) :
    (∫ t, f (R (spatialCubeVector t)) ∂latticeKernelMeasure R h) =
      ∫ x, f x ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
  calc
    _ = ∫ x, f (latticeWrap R x) ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
      simpa only [latticeKernelMeasure, latticeWrap, Function.comp_apply] using!
        integral_map (μ := OAI.Analysis.Calculus.Current.sourceKernelMeasure d h)
          (((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable)
          ((hf.comp (R.continuous.comp (continuous_spatialCubeVector d))).aestronglyMeasurable)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (latticeWrap_periodic_value R f hp))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Kernel ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set FourierTransform Real
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem integral_norm_le_compact_bound {F : Type*} [NormedAddCommGroup F]
    {S : Set E} (hS : IsCompact S) {f : E → F} (hf : Function.support f ⊆ S)
    {C : ℝ} (hC : ∀ x ∈ S, ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖) ≤ C * volume.real S := by
  have heq : (∫ x, ‖f x‖) = ∫ x in S, ‖f x‖ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · have hz : f x = 0 := by
        by_contra hn
        exact hx (hf hn)
      simp [hx, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := S)
    (f := fun x => ‖f x‖) (C := C) hS.measure_lt_top
    (Filter.Eventually.of_forall fun x hx => by simpa using hC x hx)
  exact (le_abs_self _).trans hb
theorem finite_order_fourier_decay {S : Set E} (hS : IsCompact S)
    {b : E → ℂ} {N : ℕ} (hb : ContDiff ℝ N b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) (x : E) :
    ‖𝓕 b x‖ ≤
      (2 ^ N * (1 + 2 ^ N * (N + 1)) * volume.real S) * B *
        (1 + ‖x‖) ^ (-(N : ℝ)) := by
  have hsb : HasCompactSupport b := hS.of_isClosed_subset (isClosed_tsupport _) hs
  have hint (j : ℕ) (hj : j ≤ N) : Integrable (iteratedFDeriv ℝ j b) :=
    (hb.continuous_iteratedFDeriv (by exact_mod_cast hj)).integrable_of_hasCompactSupport
      (hsb.iteratedFDeriv j)
  have hInt (j : ℕ) (hj : j ≤ N) :
      (∫ y, ‖iteratedFDeriv ℝ j b y‖) ≤ B * volume.real S := by
    apply integral_norm_le_compact_bound hS
      ((support_iteratedFDeriv_subset j).trans hs)
    exact fun y _ => hderiv j hj y
  have hsmall : ‖𝓕 b x‖ ≤ B * volume.real S := by
    have h := VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ E) b x
    exact h.trans (by simpa using hInt 0 (Nat.zero_le N))
  have hdecay : ‖x‖ ^ N * ‖𝓕 b x‖ ≤
      2 ^ N * ((N + 1 : ℕ) : ℝ) * (B * volume.real S) := by
    have h := pow_mul_norm_iteratedFDeriv_fourier_le (K := (0 : ℕ∞))
      (N := (N : ℕ∞)) hb
      (fun k j hk hj => by
        have hk0 : k = 0 := by simpa using hk
        subst k
        simpa using (hint j (by exact_mod_cast hj)).norm)
      (k := 0) (n := N) (by simp) (by simp) x
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
      norm_iteratedFDeriv_zero, Finset.range_one, Finset.singleton_product,
      Finset.sum_map, Function.Embedding.coeFn_mk] at h
    change ‖x‖ ^ N * ‖𝓕 b x‖ ≤
      2 ^ N * ∑ j ∈ Finset.range (N + 1), ∫ y, ‖iteratedFDeriv ℝ j b y‖ at h
    have hbnd : (∑ j ∈ Finset.range (N + 1), ∫ y, ‖iteratedFDeriv ℝ j b y‖) ≤
        ((N + 1 : ℕ) : ℝ) * (B * volume.real S) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (N + 1), B * volume.real S :=
          Finset.sum_le_sum (fun j hj => hInt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        _ = _ := by simp
    exact h.trans (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N])
  have hlarge (hx : 0 < ‖x‖) : ‖𝓕 b x‖ ≤
      (‖x‖⁻¹) ^ N * (2 ^ N * (N + 1) * (B * volume.real S)) := by
    rw [inv_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos hx N)).2 (by simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hdecay)
  have h := OAI.Analysis.Fourier.BochnerRiesz.bounded_and_power_decay (norm_nonneg x) (norm_nonneg _)
    (mul_nonneg hB ENNReal.toReal_nonneg)
    (by positivity : 0 ≤ 2 ^ N * (N + 1) * (B * volume.real S)) N hsmall hlarge
  convert h using 1
  dsimp [Measure.real]
  ring
theorem finite_order_inverse_fourier_decay {S : Set E} (hS : IsCompact S)
    {b : E → ℂ} {N : ℕ} (hb : ContDiff ℝ N b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) (x : E) :
    ‖𝓕⁻ b x‖ ≤
      (2 ^ N * (1 + 2 ^ N * (N + 1)) * volume.real S) * B *
        (1 + ‖x‖) ^ (-(N : ℝ)) := by
  simpa only [fourierInv_eq_fourier_neg, norm_neg] using
    finite_order_fourier_decay hS hb hs hB hderiv (-x)
public noncomputable def scaledInverseKernel (b : E → ℂ) (h : ℝ) (x : E) : ℂ :=
  ((h ^ Module.finrank ℝ E)⁻¹ : ℝ) • 𝓕⁻ b (h⁻¹ • x)
theorem finite_order_scaled_kernel_bound {S : Set E} (hS : IsCompact S)
    {b : E → ℂ} {N : ℕ} (hb : ContDiff ℝ N b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (x : E) :
    ‖scaledInverseKernel b h x‖ ≤
      (2 ^ N * (1 + 2 ^ N * (N + 1)) * volume.real S) * B *
        (h ^ Module.finrank ℝ E)⁻¹ * (1 + ‖h⁻¹ • x‖) ^ (-(N : ℝ)) := by
  have hbnd := finite_order_inverse_fourier_decay hS hb hs hB hderiv (h⁻¹ • x)
  simpa [scaledInverseKernel, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ (h ^ Module.finrank ℝ E)⁻¹)
theorem polynomial_decay_le_bracket {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (1 + r) ^ (-((2 * m : ℕ) : ℝ)) ≤ (1 + r ^ 2) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, Real.rpow_natCast]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  calc
    (1 + r ^ 2) ^ m ≤ ((1 + r) ^ 2) ^ m :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) m
    _ = _ := by rw [pow_mul]
theorem finite_order_scaled_kernel_bracket {S : Set E} (hS : IsCompact S)
    {b : E → ℂ} {m : ℕ} (hb : ContDiff ℝ (2 * m : ℕ) b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ 2 * m, ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (x : E) :
    ‖scaledInverseKernel b h x‖ ≤
      (2 ^ (2 * m) * (1 + 2 ^ (2 * m) * (2 * m + 1)) * volume.real S) * B *
        (h ^ Module.finrank ℝ E)⁻¹ * (1 + ‖h⁻¹ • x‖ ^ 2) ^ (-(m : ℝ)) := by
  have ht := finite_order_scaled_kernel_bound hS hb hs hB hderiv hh x
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  apply ht.trans
  have hp := polynomial_decay_le_bracket (norm_nonneg (h⁻¹ • x)) m
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hp
  apply mul_le_mul_of_nonneg_left hp
  positivity
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.FourierMultiplier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem inverseFourier_dilate (b : E → ℂ) {h : ℝ} (hh : 0 < h) (x : E) :
    𝓕⁻ (fun ξ => b (h • ξ)) x =
      (h ^ Module.finrank ℝ E)⁻¹ • 𝓕⁻ b (h⁻¹ • x) := by
  have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun ξ => Real.fourierChar (inner ℝ ξ (h⁻¹ • x)) • b ξ) h (hR := hh.le)
  have hi (ξ : E) : inner ℝ (h • ξ) (h⁻¹ • x) = inner ℝ ξ x := by
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  simpa only [Real.fourierInv_eq, hi] using hc
theorem scaledInverseKernel_schwartz {b : E → ℂ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) {h : ℝ} (hh : 0 < h) :
    ∃ K : SchwartzMap E ℂ, (K : E → ℂ) = scaledInverseKernel b h ∧
      ∀ ξ, 𝓕 (scaledInverseKernel b h) ξ = b (h • ξ) := by
  let f : SchwartzMap E ℂ := (hc.comp_smul hh.ne').toSchwartzMap
    (hb.comp (contDiff_const.smul contDiff_id))
  have hi : ((𝓕⁻ f : SchwartzMap E ℂ) : E → ℂ) = scaledInverseKernel b h := by
    rw [SchwartzMap.fourierInv_coe]
    funext x
    exact inverseFourier_dilate b hh x
  refine ⟨𝓕⁻ f, hi, ?_⟩
  intro ξ
  have he := SchwartzMap.fourier_coe (𝓕⁻ f)
  rw [FourierTransform.fourier_fourierInv_eq, hi] at he
  exact (congrFun he ξ).symm
public def planeWave (ξ x : E) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_planeWave (ξ : E) : Continuous (planeWave ξ) := by
  unfold planeWave
  fun_prop
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem norm_planeWave (ξ x : E) : ‖planeWave ξ x‖ = 1 := by
  simp [planeWave, Complex.norm_exp]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem planeWave_sub (ξ x y : E) :
    planeWave ξ (x - y) = planeWave ξ x *
      Complex.exp ((-2 * Real.pi * inner ℝ y ξ : ℝ) * Complex.I) := by
  unfold planeWave
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring
theorem integral_kernel_planeWave (K : E → ℂ) (ξ x : E) :
    (∫ y, K y * planeWave ξ (x - y)) = planeWave ξ x * 𝓕 K ξ := by
  rw [Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [planeWave_sub]
  simp only [smul_eq_mul]
  ring
public def finiteWave {ι : Type*} [Fintype ι] (ξ : ι → E) (a : ι → ℂ) (x : E) : ℂ :=
  ∑ i, a i * planeWave (ξ i) x
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_finiteWave {ι : Type*} [Fintype ι] (ξ : ι → E) (a : ι → ℂ) :
    Continuous (finiteWave ξ a) := by
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_planeWave (ξ i)))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_finiteWave_le {ι : Type*} [Fintype ι] (ξ : ι → E) (a : ι → ℂ) (x : E) :
    ‖finiteWave ξ a x‖ ≤ ∑ i, ‖a i‖ := by
  calc
    _ ≤ ∑ i, ‖a i * planeWave (ξ i) x‖ := norm_sum_le _ _
    _ = _ := by simp
theorem integral_kernel_finiteWave {ι : Type*} [Fintype ι]
    {K : E → ℂ} (hK : Integrable K) (ξ : ι → E) (a : ι → ℂ) (x : E) :
    (∫ y, K y * finiteWave ξ a (x - y)) = finiteWave ξ (fun i => 𝓕 K (ξ i) * a i) x := by
  have hi (i : ι) : Integrable (fun y => K y * (a i * planeWave (ξ i) (x - y))) := by
    apply hK.mul_bdd (c := ‖a i‖)
    · exact (continuous_const.mul ((continuous_planeWave (ξ i)).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by simp
  simp only [finiteWave, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∫ y, K y * (a i * planeWave (ξ i) (x - y))) =
        a i * (∫ y, K y * planeWave (ξ i) (x - y)) := by
      rw [← integral_const_mul]
      congr 1
      funext y
      ring
    _ = _ := by rw [integral_kernel_planeWave]; ring
theorem scaledKernel_finiteWave {ι : Type*} [Fintype ι]
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    {h : ℝ} (hh : 0 < h) (ξ : ι → E) (a : ι → ℂ) (x : E) :
    (∫ y, scaledInverseKernel b h (x - y) * finiteWave ξ a y) =
      finiteWave ξ (fun i => b (h • ξ i) * a i) x := by
  obtain ⟨K, he, hf⟩ := scaledInverseKernel_schwartz hb hc hh
  have hK : Integrable (scaledInverseKernel b h) := he ▸ K.integrable
  have hid := integral_kernel_finiteWave hK ξ a x
  simp_rw [hf] at hid
  rw [← hid, ← integral_sub_left_eq_self (fun y => scaledInverseKernel b h y * finiteWave ξ a (x - y)) volume x]
  congr 1
  funext y
  simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CurrentPeriodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise
theorem phaseArgument_add {d : ℕ} (L x y : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument L (x + y) = OAI.Analysis.Calculus.Current.phaseArgument L x + OAI.Analysis.Calculus.Current.phaseArgument L y := by
  simp [OAI.Analysis.Calculus.Current.phaseArgument, mul_add, Finset.sum_add_distrib]
theorem phaseComplex_periodic_of_integer_phase {d : ℕ}
    (cR cI : ℝ) (L w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument L w = (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L (x + w) = OAI.Analysis.Calculus.Current.phaseComplex cR cI L x := by
  simp only [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, phaseArgument_add, hw,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
theorem normalizedModeAmplitude_periodic {d : ℕ} (κ cR cI : ℝ)
    (v : Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v x z := by
  unfold OAI.Analysis.Calculus.Current.normalizedModeAmplitude OAI.Analysis.Calculus.Current.modeAmplitude
  rw [phaseComplex_periodic_of_integer_phase _ _ _ _ k hw]
theorem waveCurrent_periodic_of_integer_phases {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v x z := by
  have hm (j : ι) : OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) (x + w) z =
      OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z := by
    obtain ⟨k, hk⟩ := hw j
    exact normalizedModeAmplitude_periodic _ _ _ _ _ k hk _ _
  simp only [OAI.Analysis.Calculus.Current.waveCurrent, hm]
theorem regularizedCurrent_periodic_of_integer_phases {d : ℕ} {ι α : Type*}
    [Fintype ι] [MeasurableSpace α] (μ : Measure α) (shift : α → OAI.Analysis.Calculus.Current.Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v x z := by
  have he : OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v x z := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show x + w + shift t = (x + shift t) + w by abel]
    exact waveCurrent_periodic_of_integer_phases κ cR cI v w hw _ z
  simp only [OAI.Analysis.Calculus.Current.regularizedCurrent, OAI.Analysis.Calculus.Current.cutoffCurrent, he]
theorem latticeRegularizedCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    latticeRegularizedCurrent R h a κ cR cI v (x + w) z =
      latticeRegularizedCurrent R h a κ cR cI v x z :=
  regularizedCurrent_periodic_of_integer_phases _ _ h a κ cR cI v w hw x z
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Calculus.Current.AmplitudeBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise
theorem complexK_norm (z : ℂ) : ‖complexK z‖ = ‖z‖ := by
  have hsq : Quaternion.normSq (complexK z) = Complex.normSq z := by
    simp [Quaternion.normSq_def', complexK, Complex.normSq_apply, pow_two]
  rw [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (complexK z), norm_nonneg z]
theorem movingEmbed_norm (e c : ℂ) (he : Complex.normSq e = 1) :
    ‖movingEmbed e c‖ = ‖c‖ := by
  have hsq : Quaternion.normSq (movingEmbed e c) = Complex.normSq c := by
    simp [Quaternion.normSq_def', movingEmbed, complexK, qi]
    simp only [Complex.normSq_apply] at he ⊢
    nlinarith [sq_nonneg c.im, congrArg (fun t : ℝ => t * c.im ^ 2) he]
  rw [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (movingEmbed e c), norm_nonneg c]
theorem phaseComplex_norm {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) :
    ‖phaseComplex cR cI L x‖ = ‖(⟨cR, cI⟩ : ℂ)‖ := by
  have hsq : Complex.normSq (phaseComplex cR cI L x) = Complex.normSq (⟨cR, cI⟩ : ℂ) := by
    simp only [Complex.normSq_apply, phaseComplex, phaseF, phaseG]
    nlinarith [Real.sin_sq_add_cos_sq (phaseArgument L x),
      congrArg (fun t : ℝ => t * cR ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x)),
      congrArg (fun t : ℝ => t * cI ^ 2) (Real.sin_sq_add_cos_sq (phaseArgument L x))]
  simp only [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (phaseComplex cR cI L x), norm_nonneg (⟨cR, cI⟩ : ℂ)]
theorem normalizedModeAmplitude_norm {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ =
      ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_formula κ cR cI hκ v x z hY,
    movingEmbed_norm _ _ (movingUnit_normSq z hY), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), phaseComplex_norm]
theorem normalizedModeAmplitude_norm_le {d : ℕ} (κ cR cI : ℝ) (hκ : 0 < κ)
    (v : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      (κ / ‖z none‖) ^ ((d : ℝ) / 2) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hdist : 0 ≤ squaredDistance (ratio z) v := by
    unfold squaredDistance
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hp : 0 ≤ κ * ‖z none‖ / 2 * squaredDistance (ratio z) v := by positivity
    nlinarith
  calc
    _ ≤ ((κ / ‖z none‖) ^ ((d : ℝ) / 2) * 1) * ‖(⟨cR, cI⟩ : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
    _ = _ := by ring
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.NormBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
theorem currentColumn_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖currentColumn W v a‖ ≤ ∑ j, ‖tangentVector (v j) W‖ * ‖a j‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  calc
    ‖currentColumn W v a i‖ ≤ ∑ j, ‖complexK (tangentVector (v j) W i) * star (a j)‖ :=
      norm_sum_le _ _
    _ = ∑ j, ‖tangentVector (v j) W i‖ * ‖a j‖ := by
      simp only [norm_mul, complexK_norm, Quaternion.norm_star]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (norm_nonneg _)
theorem outer_norm_le {m : Type*} [Fintype m] (u : m → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖OAI.Analysis.Calculus.Quaternion.outer u‖ ≤ ‖u‖ ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)).mpr
  intro j
  simp only [OAI.Analysis.Calculus.Quaternion.outer, norm_mul, Quaternion.norm_star, pow_two]
  exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j) (norm_nonneg _) (norm_nonneg _)
theorem currentMatrix_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖currentMatrix W v a‖ ≤ (∑ j, ‖tangentVector (v j) W‖ * ‖a j‖) ^ 2 := by
  exact (outer_norm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (currentColumn_norm_le W v a) 2)
public def gaussianModeSize {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)) * ‖(⟨cR, cI⟩ : ℂ)‖
public def gaussianCurrentMajorant {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  ∑ j, ‖tangentVector (fun i => (v j i : ℂ)) (ratio z)‖ *
    gaussianModeSize (κ j) (cR j) (cI j) (v j) z
theorem waveCurrent_norm_le_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖waveCurrent κ cR cI v x z‖ ≤ gaussianCurrentMajorant κ cR cI v z ^ 2 := by
  have hn := currentMatrix_norm_le (ratio z) (fun j i => (v j i : ℂ))
    (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)
  simpa only [waveCurrent, gaussianCurrentMajorant, gaussianModeSize,
    normalizedModeAmplitude_norm _ _ _ (hκ _) _ _ _ hY] using! hn
theorem averagedWaveCurrent_norm_le_gaussian {d : ℕ} {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (shift : α → Index d → ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖averagedWaveCurrent μ shift κ cR cI v x z‖ ≤ gaussianCurrentMajorant κ cR cI v z ^ 2 := by
  have hn := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun t => waveCurrent_norm_le_gaussian κ cR cI v hκ (x + shift t) z hY)
  simpa [averagedWaveCurrent, measureReal_def] using! hn
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.BoundaryGaussian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise
theorem fiberDefining_normalized {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberDefining w a z = (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 +
      100 * ‖phi z / (a : ℂ)‖ ^ 2 - 1 := by
  rw [fiberDefining_formula]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring
theorem phaseCutoff_ne_zero_norm_lt (q : ℂ) (hq : phaseCutoff q ≠ 0) :
    ‖q‖ < 1 / 20 := by
  by_contra hn
  exact hq (phaseCutoff_eq_zero q (le_of_not_gt hn))
theorem fiber_lateral_ratio_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) :
    (1 : ℝ) / 400 ≤ ∑ i, ‖ratio z i‖ ^ 2 := by
  rw [fiberDefining_normalized] at hr
  have hq := phaseCutoff_ne_zero_norm_lt _ hg
  have hqs : ‖phi z / (a : ℂ)‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hq.le 2
  norm_num at hr hqs
  nlinarith
theorem ratio_sq_le_distance_velocity {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) :
    (∑ i, ‖W i‖ ^ 2) ≤ 2 * squaredDistance W v + 2 * ∑ i, |v i| ^ 2 := by
  have hi (i : Fin d) : ‖W i‖ ^ 2 ≤ 2 * ‖W i - (v i : ℂ)‖ ^ 2 + 2 * |v i| ^ 2 := by
    have hn : ‖W i‖ ≤ ‖W i - (v i : ℂ)‖ + |v i| := by
      calc
        ‖W i‖ = ‖(W i - (v i : ℂ)) + (v i : ℂ)‖ := by congr 1; ring
        _ ≤ ‖W i - (v i : ℂ)‖ + ‖(v i : ℂ)‖ := norm_add_le _ _
        _ = _ := by simp
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖W i - (v i : ℂ)‖ - |v i|)]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [squaredDistance, Finset.sum_add_distrib, ← Finset.mul_sum] using hh
theorem lateral_squaredDistance_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) (v : Fin d → ℝ)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) :
    (1 : ℝ) / 1600 ≤ squaredDistance (ratio z) v := by
  have hw := fiber_lateral_ratio_lower a z hr hg
  have hd := ratio_sq_le_distance_velocity (ratio z) v
  linarith
theorem normalizedModeAmplitude_lateral_norm_le {d : ℕ}
    (a κ cR cI : ℝ) (hκ : 0 < κ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 3200)) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hd := lateral_squaredDistance_lower a z hr hg v hv
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ κ * ‖z none‖ / 2 by positivity)
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤
      Real.exp (-κ * ‖z none‖ / 3200) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Quantitative ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
theorem tangentVector_norm_le {d : ℕ} (v W : Fin d → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1) :
    ‖tangentVector v W‖ ≤ (d : ℝ) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  cases a with
  | none => simp [tangentVector]
  | some a =>
    cases a with
    | none =>
      have hs : ‖∑ i, W i * v i‖ ≤ d := by
        calc
          _ ≤ ∑ i, ‖W i * v i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin d, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul]
            exact (mul_le_mul (hW i) (hv i) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
          _ = _ := by simp
      simp only [tangentVector, norm_div, norm_neg]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) d]
    | some i =>
      calc
        _ = ‖v i + W i‖ / 2 := by simp [tangentVector]
        _ ≤ (‖v i‖ + ‖W i‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ (d : ℝ) + 1 := by linarith [hv i, hW i, Nat.cast_nonneg (α := ℝ) d]
theorem normalizedModeAmplitude_norm_le_parameters {d : ℕ}
    (κ cR cI R C L : ℝ) (hκ : 0 < κ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : κ / ‖z none‖ ≤ R) (hC : ‖(⟨cR, cI⟩ : ℂ)‖ ≤ C)
    (hL : L ≤ κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      (R ^ ((d : ℝ) / 2) * Real.exp (-L)) * C := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hr : 0 ≤ κ / ‖z none‖ := by positivity
  have hRp : (κ / ‖z none‖) ^ ((d : ℝ) / 2) ≤ R ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow hr hR (by positivity)
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul (mul_le_mul hRp he (Real.exp_pos _).le
    (Real.rpow_nonneg (hr.trans hR) _)) hC (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (hr.trans hR) _) (Real.exp_pos _).le)
theorem currentMatrix_norm_le_uniform {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q)
    (B M : ℝ) (hB : 0 ≤ B) (_ : 0 ≤ M)
    (hv : ∀ j, ‖tangentVector (v j) W‖ ≤ B) (ha : ∀ j, ‖a j‖ ≤ M) :
    ‖currentMatrix W v a‖ ≤ ((Fintype.card ι : ℝ) * B * M) ^ 2 := by
  apply (currentMatrix_norm_le W v a).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    (∑ j, ‖tangentVector (v j) W‖ * ‖a j‖) ≤ ∑ j : ι, B * M :=
      Finset.sum_le_sum fun j _ => mul_le_mul (hv j) (ha j) (norm_nonneg _) hB
    _ = _ := by simp [mul_assoc]
theorem waveCurrent_norm_le_parameters {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (R C L : ℝ)
    (hκ : ∀ j, 0 < κ j) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j i, |v j i| ≤ 1) (hW : ∀ i, ‖ratio z i‖ ≤ 1)
    (hL : ∀ j, L ≤ κ j * ‖z none‖ / 2 * squaredDistance (ratio z) (v j)) :
    ‖waveCurrent κ cR cI v x z‖ ≤
      ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (R ^ ((d : ℝ) / 2) * Real.exp (-L) * C)) ^ 2 := by
  apply currentMatrix_norm_le_uniform _ _ _ _ _ (by positivity) (by positivity)
  · intro j
    apply tangentVector_norm_le _ _ _ hW
    intro i
    simpa using hv j i
  · intro j
    exact normalizedModeAmplitude_norm_le_parameters _ _ _ R C L (hκ j) _ x z hY
      (hR j) (hC j) (hL j)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.BoundaryDecay ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
theorem fiber_ratio_coordinate_le_one {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) (i : Fin d) : ‖ratio z i‖ ≤ 1 := by
  have hs := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ratio z i)]
theorem velocity_coordinate_le_one {d : ℕ} (v : Fin d → ℝ)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) (i : Fin d) : |v i| ≤ 1 := by
  have hi : |v i| ^ 2 ≤ ∑ j, |v j| ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg |v j|) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i)]
theorem waveCurrent_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (a R C k : ℝ) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) :
    ‖waveCurrent κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  apply waveCurrent_norm_le_parameters κ cR cI v R C (k * ‖z none‖ / 3200)
    hκ hR0 hC0 x z hY hR hC
    (fun j i => velocity_coordinate_le_one (v j) (hv j) i)
    (fiber_ratio_coordinate_le_one a z hr.le)
  intro j
  have hj := hκ j
  have hd := lateral_squaredDistance_lower a z hr hg (v j) (hv j)
  have h₁ := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ κ j * ‖z none‖ / 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (hk j) (show 0 ≤ ‖z none‖ / 3200 by positivity)
  nlinarith
theorem cutoffCurrent_norm_le {d : ℕ} (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) :
    ‖cutoffCurrent phaseCutoff a A x z‖ ≤ ‖A x z‖ := by
  change ‖phaseCutoff (phi z / (a : ℂ)) • A x z‖ ≤ ‖A x z‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (phaseCutoff_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (phaseCutoff_le_one _)
public def sourceWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  cutoffCurrent phaseCutoff a
    (averagedWaveCurrent (periodizedKernelMeasure d h) cubeSpatialShift κ cR cI v) x z
theorem sourceWavePart_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  by_cases hg : phaseCutoff (phi z / (a : ℂ)) = 0
  · simp only [sourceWavePart, cutoffCurrent, hg, zero_smul, norm_zero]
    positivity
  let := periodizedKernelMeasure_isProbability d h hh
  apply (cutoffCurrent_norm_le a _ x z).trans
  have hn := norm_integral_le_of_norm_le_const (μ := periodizedKernelMeasure d h)
    (Filter.Eventually.of_forall fun t => waveCurrent_lateral_norm_le a R C k hR0 hC0
      κ cR cI v hκ hk (x + cubeSpatialShift t) z hY hR hC hv hr hg)
  simpa [averagedWaveCurrent, measureReal_def] using! hn
theorem exp_neg_le_rpow_of_log_bound (h s A : ℝ) (hh : 0 < h)
    (hA : s * Real.log h⁻¹ ≤ A) : Real.exp (-A) ≤ h ^ s := by
  rw [Real.rpow_def_of_pos hh]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at hA
  nlinarith
theorem sourceWavePart_lateral_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ h ^ M := by
  have he := exp_neg_le_rpow_of_log_bound h (b + M / 2) _ hh hlog
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) := by positivity
  have hp := mul_le_mul hpoly he (Real.exp_nonneg _) (Real.rpow_nonneg hh.le _)
  have hpow : h ^ (-b) * h ^ (b + M / 2) = h ^ (M / 2) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  rw [hpow] at hp
  have hsq := pow_le_pow_left₀ (mul_nonneg hnonneg (Real.exp_nonneg _)) hp 2
  have hsqpow : (h ^ (M / 2)) ^ 2 = h ^ M := by
    rw [pow_two, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hsqpow] at hsq
  refine (sourceWavePart_lateral_norm_le h a R C k hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr).trans ?_
  convert hsq using 1 ; ring
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.LinearAlgebra.Moore.CalculusCofactorBounds ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.Calculus.Quaternion
open scoped Matrix.Norms.Elementwise
theorem pfaffianDifferential_homogeneous (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n (c • M) N = c ^ (n - 1) * pfaffianDifferential n M N := by
  classical
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, (c * M (σ (j, 0)) (σ (j, 1)))) =
        c ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp
  unfold pfaffianDifferential
  simp only [Matrix.smul_apply, smul_eq_mul, hp]
  rw [mul_left_comm (c ^ (n - 1))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem mooreDifferential_homogeneous (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    mooreDifferential n (c • A) D = c ^ (n - 1) * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_homogeneous,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
theorem rawCofactor_homogeneous (n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    rawCofactor n (c • A) = c ^ (n - 1) • rawCofactor n A := by
  apply Matrix.ext
  intro i j
  apply Quaternion.ext <;>
    simp [rawCofactor, quaternionDualVector, mooreDifferentialLinear,
      mooreDifferential_homogeneous]
theorem mooreCofactor_homogeneous (n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    mooreCofactor n (c • A) = c ^ (n - 1) • mooreCofactor n A := by
  rw [mooreCofactor, rawCofactor_homogeneous,
    quaternionMatrix_conjTranspose_real_smul, ← smul_add, smul_comm]
  rfl
end OAI.LinearAlgebra.Moore
namespace OAI.Analysis.Calculus.Quaternion
open OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem homogeneous_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (m : ℕ) (hf : Continuous f)
    (hhom : ∀ c : ℝ, ∀ x, f (c • x) = c ^ m • f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ m := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    by_cases hm : m = 0
    · subst m
      simpa using (hB 0 (by simp)).trans (le_max_left B 1)
    · have hz := hhom 0 (0 : E)
      simp only [zero_smul, zero_pow hm] at hz
      simp [hz, zero_pow hm]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hn]
  have hmem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by simp [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hbound : ‖f (‖x‖⁻¹ • x)‖ ≤ max B 1 := (hB _ hmem).trans (le_max_left B 1)
  have hscale := hhom ‖x‖ (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at hscale
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  exact (mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg x) m)).trans_eq (mul_comm _ _)
theorem mooreCofactor_norm_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q,
      ‖mooreCofactor n A‖ ≤ C * ‖A‖ ^ (n - 1) := by
  exact OAI.Analysis.Calculus.Quaternion.homogeneous_norm_bound (mooreCofactor n) (n - 1)
    (contDiff_mooreCofactor n 0).continuous (mooreCofactor_homogeneous n)
theorem indexedCofactor_homogeneous {ι : Type*} [Fintype ι]
    (c : ℝ) (A : Matrix ι ι OAI.Analysis.Calculus.Quaternion.Q) :
    OAI.Analysis.Calculus.Quaternion.indexedCofactor (c • A) = c ^ (Fintype.card ι - 1) • OAI.Analysis.Calculus.Quaternion.indexedCofactor A := by
  unfold OAI.Analysis.Calculus.Quaternion.indexedCofactor
  change OAI.Analysis.Calculus.Quaternion.matrixFromFin (mooreCofactor (Fintype.card ι) (c • OAI.Analysis.Calculus.Quaternion.matrixToFin A)) = _
  rw [mooreCofactor_homogeneous]
  rfl
theorem indexedCofactor_norm_bound (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix ι ι OAI.Analysis.Calculus.Quaternion.Q,
      ‖OAI.Analysis.Calculus.Quaternion.indexedCofactor A‖ ≤ C * ‖A‖ ^ (Fintype.card ι - 1) := by
  exact OAI.Analysis.Calculus.Quaternion.homogeneous_norm_bound OAI.Analysis.Calculus.Quaternion.indexedCofactor (Fintype.card ι - 1)
    (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor 0).continuous OAI.Analysis.Calculus.Quaternion.indexedCofactor_homogeneous
end OAI.Analysis.Calculus.Quaternion
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Bounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
theorem phaseRow_norm_le {d : ℕ} (W : Fin d → ℂ) (hW : ∀ i, ‖W i‖ ≤ 1) :
    ‖phaseRow W‖ ≤ (d : ℝ) + 1 := by
  have ht := tangentVector_norm_le W W hW hW
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none => exact (norm_le_pi_norm (tangentVector W W) (some none)).trans ht
  | some b =>
    cases b with
    | none => exact (norm_le_pi_norm (tangentVector W W) none).trans ht
    | some i =>
      change ‖W i‖ ≤ _
      exact (hW i).trans (by simp)
theorem ratioRow_norm_le {d : ℕ} (z : Index d → ℂ) (hW : ∀ i, ‖ratio z i‖ ≤ 1)
    (i : Fin d) : ‖ratioRow z i‖ ≤ ‖z none‖⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg _))).mpr
  intro b
  cases b with
  | none =>
    change ‖-ratio z i / z none‖ ≤ _
    rw [norm_div, norm_neg, ← one_div]
    exact div_le_div_of_nonneg_right (hW i) (norm_nonneg _)
  | some b =>
    cases b with
    | none => simp [ratioRow]
    | some j => by_cases hji : j = i <;> simp [ratioRow, hji]
theorem fiberJacobian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberJacobian (1 / 10) a z‖ ≤ 10 * ((d : ℝ) + 1) / a := by
  have hW := fiber_ratio_coordinate_le_one a z hr
  have hinv : ‖z none‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha hay
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases i with
  | none =>
    have hp := (norm_le_pi_norm (phaseRow (ratio z)) b).trans (phaseRow_norm_le _ hW)
    change ‖(10 / (a : ℂ)) * phaseRow (ratio z) b‖ ≤ _
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    norm_num
    exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ 10 / a by positivity)).trans_eq (by ring)
  | some i =>
    have hp := ((norm_le_pi_norm (ratioRow z i) b).trans (ratioRow_norm_le z hW i)).trans hinv
    change ‖(1 / ((1 / 10 : ℝ) : ℂ)) * ratioRow z i b‖ ≤ _
    norm_num
    have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by simp
    calc
      _ ≤ 10 * a⁻¹ := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ (10 / a) * ((d : ℝ) + 1) := by
        simpa only [mul_one, div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hd (show 0 ≤ 10 / a by positivity)
      _ = _ := by ring
theorem quaternionFiberJacobian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖quaternionFiberJacobian (1 / 10) a z‖ ≤ 10 * ((d : ℝ) + 1) / a := by
  have hJ := fiberJacobian_norm_le a ha z hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  change ‖complexK (fiberJacobian (1 / 10) a z i b)‖ ≤ _
  rw [complexK_norm]
  exact (norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ i).trans hJ)
theorem quaternionGram_norm_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    (J : Matrix ι ν OAI.Analysis.Calculus.Quaternion.Q) : ‖Jᴴ * J‖ ≤ (Fintype.card ι : ℝ) * ‖J‖ ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  calc
    _ ≤ ∑ i, ‖star (J i a) * J i b‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖J‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_star, pow_two]
      exact mul_le_mul ((norm_le_pi_norm _ a).trans (norm_le_pi_norm _ i))
        ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp
theorem fiberHessian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberHessian (1 / 10) a z‖ ≤ 400 * ((d : ℝ) + 1) ^ 3 / a ^ 2 := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  rw [fiberHessian_factorization _ _ _ hY, norm_smul]
  have hG := quaternionGram_norm_le (quaternionFiberJacobian (1 / 10) a z)
  have hJ := pow_le_pow_left₀ (norm_nonneg _) (quaternionFiberJacobian_norm_le a ha z hay hr) 2
  have hg : ‖(quaternionFiberJacobian (1 / 10) a z)ᴴ * quaternionFiberJacobian (1 / 10) a z‖ ≤
      ((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) ^ 2 := by
    apply hG.trans
    simpa [Fintype.card_option] using mul_le_mul_of_nonneg_left hJ (show 0 ≤ (d : ℝ) + 1 by positivity)
  norm_num
  calc
    _ ≤ 4 * (((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) ^ 2) := by linarith
    _ = _ := by ring
theorem fiberCofactor_norm_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      fiberDefining (1 / 10) a z ≤ 0 →
      ‖fiberCofactor (1 / 10) a z‖ ≤ C / a ^ (2 * (d + 1)) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Quaternion.indexedCofactor_norm_bound (Index d)
  refine ⟨C * (400 * ((d : ℝ) + 1) ^ 3) ^ (d + 1), by positivity, ?_⟩
  intro a z ha hay hr
  have hcf : ‖fiberCofactor (1 / 10) a z‖ ≤
      C * ‖fiberHessian (1 / 10) a z‖ ^ (d + 1) := by
    simpa [fiberCofactor, Index] using hbound (fiberHessian (1 / 10) a z)
  calc
    _ ≤ C * (400 * ((d : ℝ) + 1) ^ 3 / a ^ 2) ^ (d + 1) := hcf.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (fiberHessian_norm_le a ha z hay hr) _) hC.le)
    _ = _ := by rw [div_pow, ← pow_mul]; ring
theorem regularizingCofactor_norm_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h a : ℝ) (z : Index d → ℂ), 0 < h → h ≤ a →
      a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ C * h ^ (48 * (d + 1)) := by
  obtain ⟨C, hC, hbound⟩ := fiberCofactor_norm_bound d
  refine ⟨C, hC, ?_⟩
  intro h a z hh hha hay hr
  have hcf := hbound a z (hh.trans_le hha) hay hr
  have hcf' : ‖fiberCofactor (1 / 10) a z‖ ≤ C / h ^ (2 * (d + 1)) :=
    hcf.trans (div_le_div_of_nonneg_left hC.le (pow_pos hh _)
      (pow_le_pow_left₀ hh.le hha _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  calc
    _ ≤ h ^ (50 * (d + 1)) * (C / h ^ (2 * (d + 1))) :=
      mul_le_mul_of_nonneg_left hcf' (pow_nonneg hh.le _)
    _ = _ := by
      rw [show 50 * (d + 1) = 48 * (d + 1) + 2 * (d + 1) by omega, pow_add]
      field_simp
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Crude ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
theorem sourceWavePart_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C)) ^ 2 := by
  let := periodizedKernelMeasure_isProbability d h hh
  apply (cutoffCurrent_norm_le a _ x z).trans
  have hpoint (t : SpatialCube d) := waveCurrent_norm_le_parameters
    κ cR cI v R C 0 hκ hR0 hC0 (x + cubeSpatialShift t) z hY hR hC
    (fun j i => velocity_coordinate_le_one (v j) (hv j) i)
    (fiber_ratio_coordinate_le_one a z hr)
    (fun j => mul_nonneg (div_nonneg (mul_nonneg (hκ j).le (norm_nonneg _)) (by norm_num))
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hn := norm_integral_le_of_norm_le_const (μ := periodizedKernelMeasure d h)
    (Filter.Eventually.of_forall hpoint)
  simpa [sourceWavePart, averagedWaveCurrent, measureReal_def] using! hn
theorem frequency_over_height_bound (h K κ y : ℝ) (hh : 0 < h)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ K / h) (hy : h ≤ y) : κ / y ≤ K / h ^ 2 := by
  calc
    _ ≤ κ / h := div_le_div_of_nonneg_left hκ0 hh hy
    _ ≤ (K / h) / h := div_le_div_of_nonneg_right hκ hh.le
    _ = _ := by ring
theorem scale_rpow_half (h K : ℝ) (d : ℕ) (hh : 0 < h) (hK : 0 ≤ K) :
    (K / h ^ 2) ^ ((d : ℝ) / 2) = K ^ ((d : ℝ) / 2) / h ^ d := by
  rw [Real.div_rpow hK (sq_nonneg h), ← Real.rpow_natCast_mul hh.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]
theorem sourceWavePart_crude_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a N K C : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (_ : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hy : h ≤ ‖z none‖)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1))
    (hfreq : ∀ j, κ j ≤ K / h) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤
      (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (5 * (d + 1)) := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (hh.trans_le hy)
  have hb := sourceWavePart_norm_le h a (K / h ^ 2) C hh (by positivity) hC0
    κ cR cI v hκ x z hY (fun j => frequency_over_height_bound h K (κ j) _ hh
      (hκ j).le (hfreq j) hy) hC hv hr
  rw [scale_rpow_half h K d hh hK] at hb
  have hcount' := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C) by positivity)
  have hbase : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (K ^ ((d : ℝ) / 2) / h ^ d * C) ≤
      N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) :=
    calc (Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)
        = (Fintype.card ι : ℝ) * (((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)) := by ring
      _ ≤ N / h ^ (d + 1) * (((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C)) := hcount'
      _ = N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) := by
          rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]; ring
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  have hpow : h ^ (5 * (d + 1)) ≤ h ^ (2 * (2 * d + 1)) :=
    pow_le_pow_of_le_one hh.le hh1 (by omega)
  calc
    _ ≤ (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1)) ^ 2 := hb.trans hsq
    _ = (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (2 * (2 * d + 1)) := by
      rw [div_pow, ← pow_mul, Nat.mul_comm (2 * d + 1) 2]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hh _) hpow
theorem sourceRegularizedCurrent_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (x : Index d → ℝ) (z : Index d → ℂ),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖z none‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      fiberDefining (1 / 10) a z ≤ 0 →
      ‖sourceRegularizedCurrent h a κ cR cI v x z‖ ≤ D / h ^ (5 * (d + 1)) := by
  obtain ⟨B, hB, hcof⟩ := regularizingCofactor_norm_bound d
  let W := (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2
  refine ⟨W + B, add_pos_of_nonneg_of_pos (sq_nonneg _) hB, ?_⟩
  intro ι inst h a κ cR cI v x z hh hh1 hha hay hκ hcount hfreq hC hv hr
  have hw := sourceWavePart_crude_bound h a N K C hh hh1 hN hK hC0
    κ cR cI v hκ x z (hha.trans hay) hcount hfreq hC hv hr
  have hc := hcof h a z hh hha hay hr
  have hp₁ : h ^ (48 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hp₂ : h ^ (5 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hc' : ‖h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ B / h ^ (5 * (d + 1)) := by
    apply hc.trans
    calc
      _ ≤ B := mul_le_of_le_one_right hB.le hp₁
      _ ≤ B / h ^ (5 * (d + 1)) := (le_div_iff₀ (pow_pos hh _)).mpr
        (mul_le_of_le_one_right hB.le hp₂)
  change ‖sourceWavePart h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hw hc').trans_eq (by simp [W, add_div]))
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Flux ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
theorem fiberCofactor_normal_row_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : star (fiberGradient w a z) ᵥ* fiberCofactor w a z = 0 := by
  funext b
  have h := fiberCofactor_orthogonal_gradient w a z hY (Pi.single b 1)
  simpa [Matrix.mulVec_single_one, Matrix.vecMul, dotProduct] using h
theorem sourceRegularizedCurrent_normal_row {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z =
      star (fiberGradient (1 / 10) a z) ᵥ* sourceWavePart h a κ cR cI v x z := by
  change _ ᵥ* (sourceWavePart h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z) = _
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, fiberCofactor_normal_row_zero _ _ _ hY,
    smul_zero, add_zero]
theorem quaternion_vecMul_norm_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    (u : ι → OAI.Analysis.Calculus.Quaternion.Q) (A : Matrix ι ν OAI.Analysis.Calculus.Quaternion.Q) :
    ‖u ᵥ* A‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  calc
    _ ≤ ∑ i, ‖u i * A i b‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i)
        ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]
theorem sourceRegularizedCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z‖ ≤
      ((d : ℝ) + 2) * ‖fiberGradient (1 / 10) a z‖ * ‖sourceWavePart h a κ cR cI v x z‖ := by
  rw [sourceRegularizedCurrent_normal_row _ _ _ _ _ _ _ _ hY]
  simpa [Index, norm_star, add_assoc] using
    quaternion_vecMul_norm_le (star (fiberGradient (1 / 10) a z)) (sourceWavePart h a κ cR cI v x z)
theorem fiberMap_coordinate_norm_le_one {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining w a z ≤ 0) (i : Option (Fin d)) : ‖fiberMap w a z i‖ ≤ 1 := by
  have hi : ‖fiberMap w a z i‖ ^ 2 ≤ ∑ j, ‖fiberMap w a z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖fiberMap w a z j‖) (Finset.mem_univ i)
  change (∑ j, ‖fiberMap w a z j‖ ^ 2) - 1 ≤ 0 at hr
  nlinarith [norm_nonneg (fiberMap w a z i)]
theorem fiberGradient_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / a := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hJ := quaternionFiberJacobian_norm_le a ha z hay hr
  have hqi : ‖qi‖ = 1 := by
    have hs : Quaternion.normSq qi = 1 := by norm_num [qi, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at hs
    nlinarith [norm_nonneg qi]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hv : ‖((quaternionFiberJacobian (1 / 10) a z)ᴴ *ᵥ
      (fun i => complexK (fiberMap (1 / 10) a z i))) b‖ ≤
      ((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) := by
    calc
      _ ≤ ∑ i, ‖star (quaternionFiberJacobian (1 / 10) a z i b) *
          complexK (fiberMap (1 / 10) a z i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Option (Fin d), 10 * ((d : ℝ) + 1) / a := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_star, complexK_norm]
        have hij := ((norm_le_pi_norm (quaternionFiberJacobian (1 / 10) a z i) b).trans
          (norm_le_pi_norm (quaternionFiberJacobian (1 / 10) a z) i)).trans hJ
        exact (mul_le_mul hij (fiberMap_coordinate_norm_le_one _ _ _ hr i)
          (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = _ := by simp [Fintype.card_option]
  rw [fiberGradient_formula _ _ _ hY, norm_smul, norm_mul, hqi]
  norm_num
  calc
    _ ≤ 2 * (((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a)) := by linarith
    _ = _ := by ring
theorem sourceRegularizedCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hha : h ≤ a)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z‖ ≤
      (20 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  have ha := hh.trans_le hha
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hw := sourceWavePart_lateral_power_bound h a R C k b M hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr hpoly hlog
  have hg : ‖fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / h :=
    (fiberGradient_norm_le a ha z hay hr.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh hha)
  refine (sourceRegularizedCurrent_normal_flux_bound h a κ cR cI v x z hY).trans ?_
  have hp := mul_le_mul
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ (d : ℝ) + 2 by positivity)) hw
    (norm_nonneg _) (by positivity)
  convert hp using 1
  rw [Real.rpow_sub hh, Real.rpow_one]
  ring
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Linearized ===
section
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem hasDerivAt_log_mooreDet_path {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (D i j) t)
    (hA : (A t).IsHermitian) (hD : D.IsHermitian)
    (hAC : A t * C = 1) (hCA : C * A t = 1) (hdet : OAI.LinearAlgebra.Moore.mooreDet n (A t) ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (OAI.LinearAlgebra.Moore.mooreDet n (A s))) (∑ i, ((C * D) i i).re) t := by
  have hd := (OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n A D t h).log hdet
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n (A t) D C hA hD hAC hCA] at hd
  simpa only [mul_div_cancel_left₀ _ hdet] using hd
public def mooreLinearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)
theorem mooreLinearization_add_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ f y + c • g y) x =
      mooreLinearization A f x + c * mooreLinearization A g x := by
  simp only [mooreLinearization, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg,
    OAI.LinearAlgebra.Moore.mooreDifferential_add, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
theorem mooreLinearization_nonpos_of_localMax {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 ≤ OAI.LinearAlgebra.Moore.mooreDet n (A x)) (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    mooreLinearization A f x ≤ 0 := by
  have hH := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hf hmax)
  have h := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg n (A x) _ C hA hH hAC hCA hdet
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian f x) =
      (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
    rw [← neg_one_smul ℝ (realHessian f x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    rfl
  rw [hn, OAI.LinearAlgebra.Moore.mooreDifferential_smul] at h
  unfold mooreLinearization
  linarith
theorem mooreDifferential_one_pos {n : ℕ} (hn : 1 ≤ n)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hAC : A * C = 1) (hCA : C * A = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) : 0 < OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hC := OAI.LinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have ht := (Complex.pos_iff.mp hC.trace_pos).1
  rw [OAI.LinearAlgebra.Moore.complexify_trace_real] at ht
  rw [OAI.LinearAlgebra.Moore.mooreDifferential_inverse n A 1 C (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  exact mul_pos hdet (by linarith)
theorem mooreLinearization_norm_sq_pos {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (x : CoordinateSpace n 4) (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef) (hAC : A x * C = 1) (hCA : C * A x = 1)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n (A x)) :
    0 < mooreLinearization A (fun y ↦ ‖y‖ ^ 2) x := by
  rw [mooreLinearization, quaternionHessian_four_norm_sq, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
  exact mul_pos (by norm_num) (mooreDifferential_one_pos hn (A x) C hA hAC hCA hdet)
theorem moore_strict_maximum_principle {n : ℕ}
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 ≤ OAI.LinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 < mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
    have hnonpos := mooreLinearization_nonpos_of_localMax (C y)
      (hA y hyi) (hAC y hyi) (hCA y hyi) (hdet y hyi) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem moore_maximum_principle {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.LinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b : CoordinateSpace n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply moore_strict_maximum_principle hK (hf.add (hb.const_smul ε)) hA hAC hCA
      (fun y hy ↦ (hdet y hy).le) ?_ ?_ x hx
    · intro y hy
      rw [mooreLinearization_add_smul A hf hb]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε
        (mooreLinearization_norm_sq_pos hn y (C y) (hA y hy) (hAC y hy) (hCA y hy) (hdet y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith
theorem moore_dirichlet_comparison {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.LinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, mooreLinearization A g x ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hd : ∀ x ∈ K, (fun y ↦ f y + (-1 : ℝ) • g y) x ≤ 0 := by
    apply moore_maximum_principle hn hK (hf.add (hg.const_smul (-1 : ℝ))) hA hAC hCA hdet
    · intro x hx
      rw [mooreLinearization_add_smul A hf hg]
      linarith [hL x hx]
    · intro x hx hxi
      simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
  intro x hx
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hd x hx
theorem moore_dirichlet_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {A C : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hAC : ∀ x ∈ interior K, A x * C x = 1)
    (hCA : ∀ x ∈ interior K, C x * A x = 1)
    (hdet : ∀ x ∈ interior K, 0 < OAI.LinearAlgebra.Moore.mooreDet n (A x))
    (hL : ∀ x ∈ interior K, mooreLinearization A f x = mooreLinearization A g x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) : EqOn f g K := by
  have hfg := moore_dirichlet_comparison hn hK hf hg hA hAC hCA hdet
    (fun x hx ↦ (hL x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := moore_dirichlet_comparison hn hK hg hf hA hAC hCA hdet
    (fun x hx ↦ (hL x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Comparison ===
section
open Filter Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionHessian_gap_posDef {n : ℕ}
    {f g : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • ‖y‖ ^ 2) x) :
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 (fun y : CoordinateSpace n 4 ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hb.const_smul ε)
  have hN := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian F x) = -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x + (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x +
        (8 * ε) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    dsimp only [F]
    rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hb,
      quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg, quaternionHessian_four_norm_sq, smul_smul]
    congr 1
    congr 1
    ring
  have hgap : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x =
      -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x +
        (8 * ε) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
    rw [hHF]
    simp only [neg_one_smul]
    abel
  rw [hgap, OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
  exact Matrix.PosDef.posSemidef_add hN (Matrix.PosDef.one.smul (by positivity : 0 < 8 * ε))
theorem quaternionic_dirichlet_comparison {n : ℕ} (hn : 1 ≤ n)
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfpos : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x ∈ interior K,
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  intro x hx
  let b : CoordinateSpace n 4 → ℝ := fun y ↦ ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hε (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * b x ≤ ε * b z := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • b y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hb.const_smul ε)
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hF.continuous.continuousOn
    by_cases hyi : y ∈ interior K
    · have hlocal := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)
      have hgap := quaternionHessian_gap_posDef hf hg hε hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.LinearAlgebra.Moore.complexify, OAI.LinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.LinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyi) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyi) hlt)
    · have hxy := hmax hx
      have hboundary := hbd y hy hyi
      have hbb := mul_le_mul_of_nonneg_left (hbmax hy) hε.le
      change f x + (-1 : ℝ) * g x + ε * b x ≤ f y + (-1 : ℝ) * g y + ε * b y at hxy
      linarith
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * b x - ε * b z)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * b x - ε * b z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x - g x + ε * b x - ε * b z ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  have := le_of_tendsto ht hle
  linarith
theorem quaternionic_dirichlet_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {f g : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfpos : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x ∈ interior K,
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x ∈ K, x ∉ interior K → f x = g x) : EqOn f g K := by
  have hfg := quaternionic_dirichlet_comparison hn hK hf hg hfpos
    (fun x hx ↦ (hdet x hx).ge) (fun x hx hxi ↦ (hbd x hx hxi).le)
  have hgf := quaternionic_dirichlet_comparison hn hK hg hf hgpos
    (fun x hx ↦ (hdet x hx).le) (fun x hx hxi ↦ (hbd x hx hxi).ge)
  exact fun x hx ↦ le_antisymm (hfg x hx) (hgf x hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Continuity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const
theorem continuous_mooreHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian e f x)) :=
  (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian e hf)
theorem continuous_mooreAffineDifferential {X : Type*} [TopologicalSpace X]
    {n : ℕ} (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : Continuous A) (hR : Continuous R) :
    Continuous (fun p : X × ℝ ↦ ‖OAI.LinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) := by
  have hc : Continuous (fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) := by fun_prop
  exact ((OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp
    (f := fun p : X × ℝ ↦ (A p.1 + p.2 • R p.1, R p.1)) hc).norm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Barriers ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreDet_add_smul_lower {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) (hR : (OAI.LinearAlgebra.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : b ^ n * OAI.LinearAlgebra.Moore.mooreDet n R ≤ OAI.LinearAlgebra.Moore.mooreDet n (A + b • R) := by
  have hbR : (OAI.LinearAlgebra.Moore.complexify (b • R)).PosDef := by
    rw [OAI.LinearAlgebra.Moore.complexify_real_smul]
    exact hR.smul hb
  have h := OAI.LinearAlgebra.Moore.mooreDet_le_of_posSemidef_difference (b • R) (A + b • R) hbR (by simpa using hA)
  simpa only [OAI.LinearAlgebra.Moore.mooreDet_smul] using h
theorem moore_barrier_matrix_posDef {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) (hR : (OAI.LinearAlgebra.Moore.complexify R).PosDef)
    {b : ℝ} (hb : 0 < b) : (OAI.LinearAlgebra.Moore.complexify (A + b • R)).PosDef := by
  rw [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hA (hR.smul hb)
theorem exists_uniform_large_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hA : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (R x)).PosDef)
    (hRcont : ContinuousOn (fun x ↦ OAI.LinearAlgebra.Moore.mooreDet n (R x)) K) (hF : ContinuousOn F K) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ K, F x < OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hRcont
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne hF
  let d : ℝ := OAI.LinearAlgebra.Moore.mooreDet n (R y)
  have hd : 0 < d := OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (R y) (hR y hy)
  let b : ℝ := max 1 ((F z + 1) / d)
  have hb : 1 ≤ b := le_max_left _ _
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hbd : F z < b * d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 ((F z + 1) / d)) hd.le
    change (F z + 1) / d * d ≤ b * d at h
    rw [div_mul_cancel₀ _ hd.ne'] at h
    linarith
  have hbpow : b ≤ b ^ n := le_self_pow₀ hb (by omega)
  refine ⟨b, hb, ?_⟩
  intro x hx
  calc
    F x ≤ F z := hmax hx
    _ < b * d := hbd
    _ ≤ b ^ n * OAI.LinearAlgebra.Moore.mooreDet n (R x) :=
      mul_le_mul hbpow (hmin hx) hd.le (pow_nonneg hbpos.le _)
    _ ≤ OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) := mooreDet_add_smul_lower (A x) (R x) (hA x hx) (hR x hx) hbpos
theorem exists_uniform_small_moore_barrier {X : Type*} [TopologicalSpace X]
    {n : ℕ} {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hzero : ∀ x ∈ K, OAI.LinearAlgebra.Moore.mooreDet n (A x) = 0)
    (hF : ContinuousOn F K) (hFpos : ∀ x ∈ K, 0 < F x)
    (hD : ContinuousOn (fun p : X × ℝ ↦
      ‖OAI.LinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖) (K ×ˢ Icc 0 1)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ K, OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) < F x := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF
  obtain ⟨p, hp, hmax⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_isMaxOn
    (hKne.prod (nonempty_Icc.mpr zero_le_one)) hD
  let d : ℝ := F y
  let C : ℝ := ‖OAI.LinearAlgebra.Moore.mooreDifferential n (A p.1 + p.2 • R p.1) (R p.1)‖ + 1
  have hd : 0 < d := hFpos y hy
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • R x) (R x)‖ ≤ C := by
    intro x hx t ht
    have h := hmax (show (x, t) ∈ K ×ˢ Icc 0 1 from ⟨hx, ht.1, ht.2.le⟩)
    exact h.trans (by dsimp [C]; linarith)
  let b : ℝ := min (1 / 2) (d / (2 * (C + 1)))
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hble : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCb : C * b < d := by
    have hbsecond : b ≤ d / (2 * (C + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hbsecond
    nlinarith
  refine ⟨b, hbpos, hble, ?_⟩
  intro x hx
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ OAI.LinearAlgebra.Moore.mooreDet n (A x + s • R x))
        (OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • R x) (R x)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    exact (OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_affine (A x) (R x) t).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder (hbound x hx) b ⟨hbpos.le, hble⟩
  simp only [zero_smul, add_zero, hzero x hx, sub_zero, Real.norm_eq_abs] at hmv
  calc
    OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) ≤ |OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x)| := le_abs_self _
    _ ≤ C * b := hmv
    _ < d := hCb
    _ ≤ F x := hmin hx
theorem exists_uniform_moore_barriers {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (A R : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (F : X → ℝ)
    (hAc : Continuous A) (hRc : Continuous R) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (R x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.LinearAlgebra.Moore.mooreDet n (A x) = 0) (hFpos : ∀ x ∈ K, 0 < F x) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ x ∈ K,
      OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) < F x ∧ F x < OAI.LinearAlgebra.Moore.mooreDet n (A x + B • R x) := by
  have hr : ContinuousOn (fun x ↦ OAI.LinearAlgebra.Moore.mooreDet n (R x)) K :=
    ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hRc).continuousOn
  obtain ⟨B, hB, hlarge⟩ := exists_uniform_large_moore_barrier hn hK hKne A R F hA hR hr hF.continuousOn
  obtain ⟨b, hb, hb1, hsmall⟩ := exists_uniform_small_moore_barrier hK hKne A R F hzero
    hF.continuousOn hFpos (continuous_mooreAffineDifferential A R hAc hRc).continuousOn
  exact ⟨b, B, hb, hb1.trans hB, fun x hx ↦ ⟨hsmall x hx, hlarge x hx⟩⟩
theorem quaternionic_dirichlet_solution_barriers {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K) (hKne : K.Nonempty)
    {B₀ r u : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ 2 B₀)
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x ∈ K, 0 < F x)
    (husol : ∀ x ∈ interior K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef)
    (heq : ∀ x ∈ interior K,
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hubd : ∀ x ∈ K, x ∉ interior K → u x = 0) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ x ∈ K, B * r x ≤ u x ∧ u x ≤ b * r x := by
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF hA hR hzero hFpos
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x ∈ K, B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add (hr.const_smul B)) (hB₀.add hu)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x (interior_subset hx))
        (hR x (interior_subset hx)) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).2.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  have hupper : ∀ x ∈ K, B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison hn hK (hB₀.add hu) (hB₀.add (hr.const_smul b)) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hbounds x (interior_subset hx)).1.le
    · intro x hx hxi
      simp [hrbd x hx hxi, hubd x hx hxi]
  refine ⟨b, B, hb, hbB, ?_⟩
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Estimates ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem moore_maximum_principle_posDef {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, 0 ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  classical
  have hi : ∀ x, ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ),
      x ∈ interior K → A x * C = 1 ∧ C * A x = 1 := by
    intro x
    by_cases hx : x ∈ interior K
    · obtain ⟨C, hC⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A x) (hA x hx)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose C hC using hi
  exact moore_maximum_principle hn hK hf hA
    (fun x hx ↦ (hC x hx).1) (fun x hx ↦ (hC x hx).2)
    (fun x hx ↦ OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A x) (hA x hx)) hL hbd
theorem quaternionHessian_const {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : CoordinateSpace n s) : quaternionHessian e (fun _ ↦ c) x = 0 := by
  unfold quaternionHessian realHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  funext a b
  simp
theorem quaternionHessian_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ c • f y) x = c • quaternionHessian e f x := by
  simpa only [zero_add, quaternionHessian_const] using
    quaternionHessian_add_smul e (show ContDiff ℝ 2 (fun _ : CoordinateSpace n s ↦ (0 : ℝ)) from contDiff_const) hf c x
theorem mooreLinearization_smul {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n 4) :
    mooreLinearization A (fun y ↦ c • f y) x = c * mooreLinearization A f x := by
  simp only [mooreLinearization, quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
theorem moore_linearized_barrier_estimate {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M c : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ M)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |f x| ≤ M - c * r x := by
  have hp : ∀ x ∈ K, f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hr]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero] using (le_abs_self (f x)).trans (hbd x hx hxi)
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK ((hf.const_smul (-1 : ℝ)).add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A (hf.const_smul (-1 : ℝ)) hr,
        mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero, neg_smul, one_smul]
        using (neg_le_abs (f x)).trans (hbd x hx hxi)
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem moore_linearized_upper_estimate {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M c : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, -c * mooreLinearization A r x ≤ mooreLinearization A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, f x ≤ M - c * r x := by
  have hp : ∀ x ∈ K, f x + c • r x ≤ M := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hr.const_smul c)) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hr]
      have := hL x hx
      linarith
    · intro x hx hxi
      simpa only [hrbd x hx hxi, smul_zero, add_zero] using hbd x hx hxi
  intro x hx
  have := hp x hx
  simp only [smul_eq_mul] at this
  linarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Derivative ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def directionalDerivative (f : E → F) (v : E) (x : E) : F := fderiv ℝ f x v
theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const
theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp
theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]
theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
end Directional
theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm
theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath
theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  exact HasDerivAt.fun_sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β))))
theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hf x v t)
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD
theorem mooreLinearization_directional_eq_on_open {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hF : DifferentiableOn ℝ F Ω)
    (heq : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  apply mooreLinearization_directional_eq hf v ((hF x hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidMotion ===
section
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
public abbrev Q := Quaternion ℝ
public def quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) : Q :=
  ∑ i, star (x i) * y i
public def rigidMotionMatrix {ι : Type*} [Fintype ι] (ν v : ι → Q) : Matrix ι ι Q :=
  fun a b ↦ v a * star (ν b) - ν a * star (v b) -
    ν a * quaternionPairing ν v * star (ν b)
theorem star_quaternionPairing {ι : Type*} [Fintype ι] (x y : ι → Q) :
    star (quaternionPairing x y) = quaternionPairing y x := by
  simp [quaternionPairing, star_sum, star_mul]
theorem star_of_re_eq_zero (q : Q) (h : q.re = 0) : star q = -q := by
  ext <;> simp [h]
theorem rigidMotionMatrix_skew {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (htangent : (quaternionPairing ν v).re = 0) :
    (rigidMotionMatrix ν v)ᴴ = -rigidMotionMatrix ν v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  apply Matrix.ext
  intro a b
  simp only [Matrix.conjTranspose_apply, rigidMotionMatrix, Matrix.neg_apply,
    star_sub, star_mul, star_star, ha]
  noncomm_ring
theorem rigidMotionMatrix_normal {ι : Type*} [Fintype ι] (ν v : ι → Q)
    (hunit : quaternionPairing ν ν = 1)
    (htangent : (quaternionPairing ν v).re = 0) :
    rigidMotionMatrix ν v *ᵥ ν = v := by
  have ha := star_of_re_eq_zero (quaternionPairing ν v) htangent
  have hswap : quaternionPairing v ν = -quaternionPairing ν v := by
    rw [← star_quaternionPairing, ha]
  funext a
  simp only [Matrix.mulVec, dotProduct, rigidMotionMatrix, sub_mul,
    Finset.sum_sub_distrib, mul_assoc]
  simp only [← Finset.mul_sum]
  change v a * quaternionPairing ν ν -
    ν a * quaternionPairing v ν -
    ν a * (quaternionPairing ν v * quaternionPairing ν ν) = v a
  rw [hunit, hswap]
  noncomm_ring
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AffineField ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def affineDerivative (f : E → ℝ) (e : E) (A : E →L[ℝ] E) (x : E) : ℝ :=
  fderiv ℝ f x (e + A x)
theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)
theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h
end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Covariance ===
section
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
public def realMatrixAction {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B
public def realRepresentation {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  fun i j ↦ (star (OAI.Analysis.Calculus.Quaternion.fourSlots i.2) * A i.1 j.1 * OAI.Analysis.Calculus.Quaternion.fourSlots j.2).re
public def slotMatrix (n s : ℕ) (e : Fin s → Q) : Matrix (Fin n) (Fin n × Fin s) Q :=
  fun a j ↦ if a = j.1 then e j.2 else 0
public def realLift {ι κ : Type*} (H : Matrix ι κ ℝ) : Matrix ι κ Q :=
  H.map (algebraMap ℝ Q)
theorem realLift_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    realLift H i j = H i j • (1 : Q) := by
  simp only [realLift, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]
theorem realLift_mul {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : realLift (H * B) = realLift H * realLift B := by
  apply Matrix.ext
  intro i j
  simp only [realLift, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
theorem slotMatrix_mul_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (slotMatrix n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
theorem mul_starSlot_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (slotMatrix n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]
theorem fourSlots_right_reconstruction (q : Q) (α : Fin 4) :
    (∑ β, (star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * q * OAI.Analysis.Calculus.Quaternion.fourSlots β).re • star (OAI.Analysis.Calculus.Quaternion.fourSlots β)) =
      star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * q := by
  fin_cases α <;> ext <;> simp [OAI.Analysis.Calculus.Quaternion.fourSlots, Fin.sum_univ_four]
theorem hessianMap_eq_slotMatrix {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e H = slotMatrix n s e * realLift H * (slotMatrix n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [mul_starSlot_apply]
  simp_rw [slotMatrix_mul_apply, realLift_apply, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold OAI.Analysis.Calculus.Quaternion.hessianMap
  rw [Finset.sum_comm]
theorem realRepresentation_mul_starSlot {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    realLift (realRepresentation A) * (slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ =
      (slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ * A := by
  classical
  apply Matrix.ext
  rintro ⟨a, α⟩ b
  rw [mul_starSlot_apply]
  have hr : ((slotMatrix n 4 OAI.Analysis.Calculus.Quaternion.fourSlots)ᴴ * A) (a, α) b = star (OAI.Analysis.Calculus.Quaternion.fourSlots α) * A a b := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, slotMatrix, apply_ite, ite_mul]
  rw [hr]
  simp_rw [realLift_apply, smul_mul_assoc, one_mul]
  exact fourSlots_right_reconstruction (A a b) α
theorem hessianMap_mul_realRepresentation {n : ℕ}
    (H : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
    (A : Matrix (Fin n) (Fin n) Q) :
    OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (H * realRepresentation A) = OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots H * A := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  rw [realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, realRepresentation_mul_starSlot]
  simp only [Matrix.mul_assoc]
theorem realLift_transpose {ι κ : Type*} (H : Matrix ι κ ℝ) :
    realLift Hᵀ = (realLift H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [realLift, Matrix.conjTranspose_apply]
theorem hessianMap_transpose {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e Hᵀ = (OAI.Analysis.Calculus.Quaternion.hessianMap e H)ᴴ := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  simp only [realLift_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
theorem hessian_toEuclideanCLM_right {n s : ℕ} (f : CoordinateSpace n s → ℝ)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (x : CoordinateSpace n s)
    (i j : Fin n × Fin s) :
    (fderiv ℝ (fderiv ℝ f) x (coordinateVector i))
      (realMatrixAction B (coordinateVector j)) = (realHessian f x * B) i j := by
  classical
  have hB (k : Fin n × Fin s) : (realMatrixAction B (coordinateVector j)) k = B k j := by
    simp [realMatrixAction, coordinateVector, Matrix.mulVec, dotProduct]
  rw [← realHessian_bilinear]
  simp_rw [hB]
  simp [coordinateVector, Matrix.mul_apply]
theorem realHessian_affineDerivative {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n s)
    (B : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    realHessian (affineDerivative f e (realMatrixAction B)) x =
      realHessian (directionalDerivative f (e + realMatrixAction B x)) x +
        realHessian f x * B + (realHessian f x * B)ᵀ := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (affineDerivative f e (realMatrixAction B))) x
      (coordinateVector i)) (coordinateVector j) =
    (fderiv ℝ (fderiv ℝ (directionalDerivative f (e + realMatrixAction B x))) x
      (coordinateVector i)) (coordinateVector j) +
        (realHessian f x * B) i j + (realHessian f x * B) j i
  rw [hessian_affineDerivative hf, hessian_directionalDerivative hf,
    hessian_toEuclideanCLM_right, hessian_toEuclideanCLM_right]
theorem quaternionHessian_affineDerivative {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (e x : CoordinateSpace n 4)
    (A : Matrix (Fin n) (Fin n) Q) :
    quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative f e (realMatrixAction (realRepresentation A))) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
        (directionalDerivative f (e + realMatrixAction (realRepresentation A) x)) x +
          quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x * A + Aᴴ * quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
  unfold quaternionHessian
  rw [realHessian_affineDerivative hf, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_add,
    hessianMap_transpose]
  simp_rw [hessianMap_mul_realRepresentation]
  rw [Matrix.conjTranspose_mul]
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots _ (realHessian_isSymm (hf.of_le (by norm_num)).contDiffAt)]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CurrentCovariance ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix
public noncomputable def slotLift {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun p q => if p.2 = q.2 then R p.1 q.1 else 0
theorem slotLift_mul_starSlot {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.PDE.Dirichlet.realLift (slotLift (s := s) R) * (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ =
      (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ * OAI.Analysis.PDE.Dirichlet.realLift R := by
  classical
  apply Matrix.ext
  intro p b
  rcases p with ⟨a, α⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, slotLift, OAI.Analysis.PDE.Dirichlet.slotMatrix,
    Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, apply_ite, ite_mul]
theorem hessianMap_mul_slotLift {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (H * slotLift R) = OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix, OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix]
  rw [OAI.Analysis.PDE.Dirichlet.realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, slotLift_mul_starSlot]
  simp only [Matrix.mul_assoc]
theorem hessianMap_slotLift_congruence {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e ((slotLift R)ᵀ * H * slotLift R) =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [hessianMap_mul_slotLift]
  have he : (slotLift (s := s) R)ᵀ * H = (Hᵀ * slotLift R)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [he, OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, hessianMap_mul_slotLift, Matrix.conjTranspose_mul,
    OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, Matrix.conjTranspose_conjTranspose]
theorem realMatrixAction_coordinateVector {n s : ℕ}
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (i j : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction Q (OAI.Analysis.PDE.Dirichlet.coordinateVector j) i = Q i j := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, OAI.Analysis.PDE.Dirichlet.coordinateVector, Matrix.mulVec, dotProduct]
theorem realHessian_linear_comp {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x = Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  have hd := congrArg (fun T => T ![OAI.Analysis.PDE.Dirichlet.coordinateVector i, OAI.Analysis.PDE.Dirichlet.coordinateVector j])
    ((OAI.Analysis.PDE.Dirichlet.realMatrixAction Q).iteratedFDeriv_comp_right hf x (i := 2) le_rfl)
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [hd, ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
theorem quaternionHessian_slot_comp {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp hf, hessianMap_slotLift_congruence]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CovarianceLocal ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix
theorem second_fderiv_comp_linear_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : L x ∈ U) (v w : E) :
    (fderiv ℝ (fderiv ℝ (f ∘ L)) x v) w =
      (fderiv ℝ (fderiv ℝ f) (L x) (L v)) (L w) := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hx,
    iteratedFDerivWithin_of_isOpen 2 hU hx] at h
  have he := congrArg (fun T => T ![v, w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he
theorem realHessian_linear_comp_on {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x =
      Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) hU hf hx,
    ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
theorem quaternionHessian_slot_comp_on {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp_on hU hf _ _ hx, hessianMap_slotLift_congruence]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CurrentDivergence ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix
theorem realLift_orthogonal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) : OAI.Analysis.PDE.Dirichlet.realLift R * (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ = 1 := by
  rw [← OAI.Analysis.PDE.Dirichlet.realLift_transpose, ← OAI.Analysis.PDE.Dirichlet.realLift_mul, hR]
  apply Matrix.ext
  intro i j
  simp [OAI.Analysis.PDE.Dirichlet.realLift, Matrix.one_apply, apply_ite]
theorem orthogonal_conjugate_row_sum {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c b : Fin n) :
    (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) a b) = (M * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
  have h : OAI.Analysis.PDE.Dirichlet.realLift R * ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) = M * OAI.Analysis.PDE.Dirichlet.realLift R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realLift_orthogonal hR, Matrix.one_mul]
  have he := congrFun (congrFun h c) b
  simpa only [Matrix.mul_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, smul_mul_assoc, one_mul] using he
public noncomputable def rotatedCurrentDerivative {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (p : Fin n × Fin s) : Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  ∑ c, R c p.1 • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, p.2) * OAI.Analysis.PDE.Dirichlet.realLift R)
theorem strongDivergence_rotatedCurrentDerivative {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b =
      ∑ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA j * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
  classical
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence rotatedCurrentDerivative
  simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  calc
    (∑ a, ∑ α, ∑ c, star (e α) *
      (R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b)) =
      ∑ α, ∑ c, star (e α) *
        (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α hα
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = ∑ α, ∑ c, star (e α) * (dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
      simp_rw [orthogonal_conjugate_row_sum hR]
    _ = ∑ j, (∑ a, ∑ α, star (e α) * dA (a, α) a j) * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2
        ext c
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
theorem strongDivergence_rotatedCurrentDerivative_zero {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA b = 0) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b = 0 := by
  rw [strongDivergence_rotatedCurrentDerivative e hR]
  simp_rw [hdiv]
  simp
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CurrentTransform ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff
local instance {n : ℕ} : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (Fin n → Fin n → Quaternion ℝ))
local instance {n : ℕ} : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (Fin n → Fin n → Quaternion ℝ))
local instance {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))
local instance {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))
public noncomputable def matrixConjugationCLM {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun M := (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by simp []
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.mul_apply]
    fun_prop
theorem matrixConjugationCLM_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    matrixConjugationCLM R M = (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R := rfl
theorem slot_action_coordinateVector {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      ∑ c, R c p.1 • OAI.Analysis.PDE.Dirichlet.coordinateVector (c, p.2) := by
  ext q
  change OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) q = _
  rw [realMatrixAction_coordinateVector]
  by_cases h : q.2 = p.2
  all_goals simp [slotLift, OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, Prod.ext_iff, h]
public noncomputable def rotatedCurrent {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  matrixConjugationCLM R ∘ A ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)
theorem rotatedCurrent_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    rotatedCurrent R A x = (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R :=
  matrixConjugationCLM_apply R _
theorem contDiffAt_rotatedCurrent {n s : ℕ} {N : ℕ∞ω} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : ContDiffAt ℝ N A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    ContDiffAt ℝ N (rotatedCurrent R A) x :=
  (matrixConjugationCLM R).contDiff.contDiffAt.comp x
    (hA.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).contDiff.contDiffAt)
theorem fderiv_rotatedCurrent_coordinate {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) (p : Fin n × Fin s) :
    fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      rotatedCurrentDerivative R
        (fun q => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector q)) p := by
  have hd := (matrixConjugationCLM R).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt)
  have hderiv : fderiv ℝ (rotatedCurrent R A) x =
      (matrixConjugationCLM R).comp
        ((fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)).comp (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R))) :=
    hd.fderiv
  rw [hderiv]
  simp only [ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum,
    map_smul, matrixConjugationCLM_apply, rotatedCurrentDerivative]
theorem rotatedCurrent_strongDivergence_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  simp_rw [fderiv_rotatedCurrent_coordinate R hA]
  exact strongDivergence_rotatedCurrentDerivative_zero e hR _ hdiv b
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullRotation ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix
private theorem fin_cases_one_NullRotation {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl
public noncomputable def nullRotation (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Fin.cases
    (Fin.cases (Real.sqrt 2)⁻¹ (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
    (Fin.cases
      (Fin.cases (-(Real.sqrt 2)⁻¹) (Fin.cases (Real.sqrt 2)⁻¹ (fun _ => 0)))
      (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0))))
theorem nullRotation_orthogonal (d : ℕ) : nullRotation d * (nullRotation d)ᵀ = 1 := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  all_goals
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ, nullRotation, fin_cases_one_NullRotation, pow_two, Fin.ext_iff] at *
  all_goals try simp only [← Fin.ext_iff]
  all_goals try simp
  all_goals nlinarith
theorem slot_action_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x (i, α) = ∑ j, R i j * x (j, α) := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, Matrix.mulVec, dotProduct, slotLift, Fintype.sum_prod_type,
    ite_mul]
theorem nullRotation_action_time {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (0, α) =
      (x (0, α) + x (1, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]
  ring
theorem nullRotation_action_longitudinal {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (1, α) =
      (x (1, α) - x (0, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_NullRotation]
  ring
theorem nullRotation_action_transverse {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s)
    (i : Fin d) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (i.succ.succ, α) = x (i.succ.succ, α) := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current
public def nullIndexEquiv (d : ℕ) : Fin (d + 2) ≃ OAI.Analysis.Calculus.Current.Index d :=
  (finSuccEquiv (d + 1)).trans (Equiv.optionCongr (finSuccEquiv d))
@[simp] theorem nullIndexEquiv_zero (d : ℕ) : nullIndexEquiv d 0 = none := by
  simp [nullIndexEquiv]
@[simp] theorem nullIndexEquiv_one (d : ℕ) : nullIndexEquiv d 1 = some none := by
  change (Equiv.optionCongr (finSuccEquiv d)) (some 0) = some none
  simp
@[simp] theorem nullIndexEquiv_transverse (d : ℕ) (i : Fin d) :
    nullIndexEquiv d i.succ.succ = some (some i) := by
  simp [nullIndexEquiv]
public def nullCoordinateProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] OAI.Analysis.Calculus.Current.CurrentSpace d :=
  (ContinuousLinearMap.pi fun i => EuclideanSpace.proj ((nullIndexEquiv d).symm i, 0)).prod
    (ContinuousLinearMap.pi fun i =>
      Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 1)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj ((nullIndexEquiv d).symm i, 2)))
theorem nullCoordinateProjection_real (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).1 i = x ((nullIndexEquiv d).symm i, 0) := rfl
theorem nullCoordinateProjection_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).2 i =
      (x ((nullIndexEquiv d).symm i, 1) : ℂ) +
        Complex.I * (x ((nullIndexEquiv d).symm i, 2) : ℂ) := rfl
theorem nullCoordinateProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α) := by
  apply Prod.ext
  · funext j
    rw [nullCoordinateProjection_real]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq]
  · funext j
    rw [nullCoordinateProjection_imaginary]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq, apply_ite]
    tauto
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullCurrent ===
section
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
public def nullMatrixReindex (d : ℕ) : (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ]
    (Fin (d + 2) → Fin (d + 2) → Quaternion ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj (nullIndexEquiv d j) : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] Quaternion ℝ).comp
      (ContinuousLinearMap.proj (nullIndexEquiv d i) :
        (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
@[simp] theorem nullMatrixReindex_apply (d : ℕ) (M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ)
    (i j : Fin (d + 2)) : nullMatrixReindex d M i j = M (nullIndexEquiv d i) (nullIndexEquiv d j) := rfl
public def nullIndexedCurrent {d : ℕ} (A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Fin (d + 2) → Fin (d + 2) → Quaternion ℝ :=
  nullMatrixReindex d ∘ A ∘ nullCoordinateProjection d
theorem contDiffAt_nullIndexedCurrent {d : ℕ} {N : ℕ∞ω}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : ContDiffAt ℝ N A (nullCoordinateProjection d x)) :
    ContDiffAt ℝ N (nullIndexedCurrent A) x :=
  (nullMatrixReindex d).contDiff.contDiffAt.comp x
    (hA.comp x (nullCoordinateProjection d).contDiff.contDiffAt)
theorem fderiv_nullIndexedCurrent_coordinate {d : ℕ}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x)) (i : Fin (d + 2)) (α : Fin 3) :
    fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      nullMatrixReindex d (fderiv ℝ A (nullCoordinateProjection d x)
        (OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α))) := by
  have hd := (nullMatrixReindex d).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (nullCoordinateProjection d).hasFDerivAt)
  have he : fderiv ℝ (nullIndexedCurrent A) x =
      (nullMatrixReindex d).comp ((fderiv ℝ A (nullCoordinateProjection d x)).comp
        (nullCoordinateProjection d)) := hd.fderiv
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, nullCoordinateProjection_coordinateVector]
theorem strongDivergence_nullMatrixReindex (d : ℕ) (e : Fin 3 → Quaternion ℝ)
    (D : OAI.Analysis.Calculus.Current.Index d × Fin 3 → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p : Fin (d + 2) × Fin 3 =>
      nullMatrixReindex d (D (nullIndexEquiv d p.1, p.2))) b =
        OAI.Analysis.Calculus.Quaternion.strongDivergence e D (nullIndexEquiv d b) := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence
  simp only [nullMatrixReindex_apply]
  exact (nullIndexEquiv d).sum_comp (fun i =>
    ∑ α, star (e α) * D (i, α) i (nullIndexEquiv d b))
theorem nullIndexedCurrent_strongDivergence_zero {d : ℕ} (e : Fin 3 → Quaternion ℝ)
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p =>
      fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0)
    (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have he (p : Fin (d + 2) × Fin 3) := fderiv_nullIndexedCurrent_coordinate hA p.1 p.2
  simp only [Prod.mk.eta] at he
  simp_rw [he]
  exact (strongDivergence_nullMatrixReindex d e
    (fun p => fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b).trans
    (hdiv _)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Current ===
section
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def physicalToNullCurrentPoint (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : OAI.Analysis.Calculus.Current.CurrentSpace d :=
  nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)
public def physicalPacketCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v q.1 q.2))
theorem contDiffAt_physicalPacketCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalPacketCurrent h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_contDiffAt h a hh κ cR cI v _ hx
theorem physicalPacketCurrent_strongDivergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (physicalPacketCurrent h a κ cR cI v) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have hA : ContDiffAt ℝ ∞ (fun q : OAI.Analysis.Calculus.Current.CurrentSpace d =>
      (OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v q.1 q.2 : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
      (physicalToNullCurrentPoint d x) :=
    OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_contDiffAt h a hh κ cR cI v _ hx
  apply rotatedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (nullRotation_orthogonal d)
    ((contDiffAt_nullIndexedCurrent hA).differentiableAt (by simp))
  intro j
  apply nullIndexedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (hA.differentiableAt (by simp))
  intro k
  exact OAI.Analysis.Calculus.Current.sourceRegularizedCurrent_divergence_zero h a hh κ cR cI v _ hx k
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullHessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix
public def nullImaginaryProjection (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (OAI.Analysis.Calculus.Current.Index d → ℂ) :=
  (ContinuousLinearMap.snd ℝ (OAI.Analysis.Calculus.Current.Index d → ℝ) (OAI.Analysis.Calculus.Current.Index d → ℂ)).comp (nullCoordinateProjection d)
theorem nullImaginaryProjection_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    nullImaginaryProjection d x = (nullCoordinateProjection d x).2 := rfl
theorem nullImaginaryProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection (nullIndexEquiv d i) α := by
  rw [nullImaginaryProjection_apply, nullCoordinateProjection_coordinateVector]
  fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  ext j
  by_cases hj : j = nullIndexEquiv d i <;> simp [hj]
theorem quaternionHessian_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : nullImaginaryProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x)) := by
  apply Matrix.ext
  intro a b
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x a b =
    OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x) (nullIndexEquiv d a) (nullIndexEquiv d b)
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  rw [second_fderiv_comp_linear_on (nullImaginaryProjection d) hU hf hx,
    nullImaginaryProjection_coordinateVector, nullImaginaryProjection_coordinateVector]
theorem quaternionHessian_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      matrixConjugationCLM (nullRotation d)
        (nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (physicalToNullCurrentPoint d x).2)) := by
  have hpre : IsOpen ((nullImaginaryProjection d) ⁻¹' U) :=
    hU.preimage (nullImaginaryProjection d).continuous
  have hfc := hf.comp_continuousLinearMap (nullImaginaryProjection d)
  have hcov := quaternionHessian_slot_comp_on OAI.Analysis.Calculus.Quaternion.threeSlots hpre hfc (nullRotation d) x hx
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  rw [hcov]
  change matrixConjugationCLM (nullRotation d)
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) = _
  congr 1
  exact quaternionHessian_nullImaginary hU hf _ hx
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.GreenReal ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open _root_.MeasureTheory Measure
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_directional {u : E → ℝ} (hu : ContDiff ℝ 1 u) (d : E) :
    Continuous (fun x ↦ fderiv ℝ u x d) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
theorem integral_directional_by_parts {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport u) (d : E) :
    (∫ x, u x * fderiv ℝ v x d ∂μ) =
      -(∫ x, fderiv ℝ u x d * v x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_directional hu d).mul hv.continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ d).mul_right
  · exact (hu.continuous.mul (continuous_directional hv d)).integrable_of_hasCompactSupport
      hs.mul_right
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_right
  · intro x _
    exact hu.differentiable (by norm_num) x
  · intro x _
    exact hv.differentiable (by norm_num) x
theorem integral_divergence_by_parts {I : Type*} [Fintype I]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (d : I → E) (F : I → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i)) :
    (∫ x, u x * (∑ i, fderiv ℝ (F i) x (d i)) ∂μ) =
      -(∫ x, ∑ i, fderiv ℝ u x (d i) * F i x ∂μ) := by
  have hleft (i : I) : Integrable (fun x ↦ u x * fderiv ℝ (F i) x (d i)) μ :=
    (hu.continuous.mul (continuous_directional (hF i) (d i))).integrable_of_hasCompactSupport
      hs.mul_right
  have hright (i : I) : Integrable (fun x ↦ fderiv ℝ u x (d i) * F i x) μ :=
    ((continuous_directional hu (d i)).mul (hF i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (d i)).mul_right
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i), integral_finsetSum _ (fun i _ ↦ hright i)]
  simp_rw [integral_directional_by_parts hu (hF _) hs]
  exact Finset.sum_neg_distrib _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoundaryExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory Measure
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem lipschitz_indicator_of_zero_frontier {S : Set E} {u : E → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) (hz : ∀ x ∈ frontier S, u x = 0) :
    LipschitzWith C (S.indicator u) := by
  have hcross (x y : E) (hx : x ∈ S) (hy : y ∉ S) :
      dist (u x) 0 ≤ (C : ℝ) * dist x y := by
    have hS : S ≠ univ := by intro he; exact hy (he ▸ mem_univ y)
    obtain ⟨z,hzS,hzd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hS
    calc
      dist (u x) 0 = dist (u x) (u z) := by rw [hz z hzS]
      _ ≤ (C : ℝ) * dist x z := hu.dist_le_mul x z
      _ = (C : ℝ) * Metric.infDist x Sᶜ := by rw [hzd]
      _ ≤ (C : ℝ) * dist x y := mul_le_mul_of_nonneg_left
        (Metric.infDist_le_dist_of_mem hy) C.coe_nonneg
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simpa only [indicator_of_mem hx, indicator_of_mem hy] using hu.dist_le_mul x y
  · simpa only [indicator_of_mem hx, indicator_of_notMem hy] using hcross x y hx hy
  · simpa only [indicator_of_notMem hx, indicator_of_mem hy, dist_comm] using hcross y x hy hx
  · simp only [indicator_of_notMem hx, indicator_of_notMem hy, dist_self]
    positivity
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hasCompactSupport_indicator {S : Set E} {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (S.indicator u) := by
  apply hu.mono'
  intro x hx
  by_contra hn
  have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hzero : S.indicator u x = 0 := by by_cases h : x ∈ S <;> simp [h, hz]
  exact hx hzero
omit [FiniteDimensional ℝ E] in
theorem lineDeriv_indicator_off_frontier {S : Set E} (hS : IsOpen S)
    {u : E → ℝ} (hu : Differentiable ℝ u) {x : E} (hx : x ∉ frontier S) (d : E) :
    lineDeriv ℝ (S.indicator u) x d = S.indicator (fun y ↦ fderiv ℝ u y d) x := by
  by_cases hm : x ∈ S
  · have he : S.indicator u =ᶠ[𝓝 x] u := by
      filter_upwards [hS.mem_nhds hm] with y hy
      exact indicator_of_mem hy u
    rw [he.lineDeriv_eq, (hu x).lineDeriv_eq_fderiv, indicator_of_mem hm]
  · have hc : x ∈ (closure S)ᶜ := by
      intro hh
      apply hx
      exact ⟨hh, by simpa only [hS.interior_eq] using hm⟩
    have he : S.indicator u =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_notMem (fun hh ↦ hy (subset_closure hh)) u
    rw [he.lineDeriv_eq, indicator_of_notMem hm]
    exact (hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt d |>.lineDeriv
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem ae_lineDeriv_indicator {S : Set E} (hS : IsOpen S)
    (hnull : μ (frontier S) = 0) {u : E → ℝ} (hu : Differentiable ℝ u) (d : E) :
    (fun x ↦ lineDeriv ℝ (S.indicator u) x d) =ᵐ[μ]
      S.indicator (fun x ↦ fderiv ℝ u x d) := by
  have ha : ∀ᵐ x ∂μ, x ∉ frontier S := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [ha] with x hx
  exact lineDeriv_indicator_off_frontier hS hu hx d
theorem integral_directional_by_parts_zero_boundary {S : Set E} (hS : IsOpen S)
    (hnull : μ (frontier S) = 0) {u v : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) (d : E) :
    (∫ x in S, u x * fderiv ℝ v x d ∂μ) =
      -(∫ x in S, fderiv ℝ u x d * v x ∂μ) := by
  obtain ⟨C,hul⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsu hu (by norm_num)
  obtain ⟨D,hvl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsv hv (by norm_num)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ) hvl
    (lipschitz_indicator_of_zero_frontier hul hz)
    (hasCompactSupport_indicator hsu) d
  have ha := ae_lineDeriv_indicator (μ := μ) hS hnull (hu.differentiable (by norm_num)) (-d)
  have hr : (∫ x, lineDeriv ℝ (S.indicator u) x (-d) * v x ∂μ) =
      -(∫ x in S, fderiv ℝ u x d * v x ∂μ) := by
    calc
      _ = ∫ x, S.indicator (fun y ↦ fderiv ℝ u y (-d)) x * v x ∂μ :=
        integral_congr_ae (ha.fun_mul (EventuallyEq.refl _ _))
      _ = ∫ x, S.indicator (fun y ↦ -(fderiv ℝ u y d * v y)) x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      _ = _ := by rw [integral_indicator hS.measurableSet, integral_neg]
  rw [hr] at h
  convert h using 1
  rw [← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    change S.indicator (fun y ↦ u y * fderiv ℝ v y d) x =
      lineDeriv ℝ v x d * S.indicator u x
    rw [(hv.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    by_cases hx : x ∈ S <;> simp [hx, mul_comm])
theorem integral_divergence_by_parts_zero_boundary {I : Type*} [Fintype I]
    {S : Set E} (hS : IsOpen S) (hnull : μ (frontier S) = 0)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (d : I → E) (F : I → E → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hsF : ∀ i, HasCompactSupport (F i)) :
    (∫ x in S, u x * (∑ i, fderiv ℝ (F i) x (d i)) ∂μ) =
      -(∫ x in S, ∑ i, fderiv ℝ u x (d i) * F i x ∂μ) := by
  have hleft (i : I) : Integrable (fun x ↦ u x * fderiv ℝ (F i) x (d i)) (μ.restrict S) :=
    ((hu.continuous.mul (continuous_directional (hF i) (d i))).integrable_of_hasCompactSupport
      hs.mul_right).restrict
  have hright (i : I) : Integrable (fun x ↦ fderiv ℝ u x (d i) * F i x) (μ.restrict S) :=
    (((continuous_directional hu (d i)).mul (hF i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (d i)).mul_right).restrict
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i), integral_finsetSum _ (fun i _ ↦ hright i)]
  simp_rw [integral_directional_by_parts_zero_boundary hS hnull hu (hF _) hs (hsF _) hz]
  exact Finset.sum_neg_distrib _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.GreenAlgebra ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem quaternion_re_triple_cycle (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, OAI.LinearAlgebra.Moore.quaternion_re_mul_comm]
  rw [mul_assoc]
theorem realTrace_hessianMap_transpose {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H q p := by
  simp only [OAI.LinearAlgebra.Moore.realTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.hessianMap,
    Finset.mul_sum, mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul,
    OAI.Analysis.Calculus.Quaternion.realCoefficients, Fintype.sum_prod_type, quaternion_re_triple_cycle]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]
theorem realTrace_hessianMap {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H p q := by
  rw [realTrace_hessianMap_transpose]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]
theorem realCoefficients_quadratic {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * ξ q)) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re := by
  let H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ := fun p q ↦ ξ p * ξ q
  have hH : H.IsSymm := by
    apply Matrix.ext
    intro p q
    exact mul_comm _ _
  have he := realTrace_hessianMap A e H hH
  rw [show OAI.Analysis.Calculus.Quaternion.hessianMap e H = OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) from OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e ξ,
    OAI.LinearAlgebra.Moore.realTrace_mul_outer] at he
  exact he.symm
public def realCoefficientLinear {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] ℝ where
  toFun := fun A ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q
  map_add' A B := by simp [OAI.Analysis.Calculus.Quaternion.realCoefficients, mul_add, add_mul]
  map_smul' c A := by simp [OAI.Analysis.Calculus.Quaternion.realCoefficients]
public def realCoefficientCLM {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℝ :=
  (realCoefficientLinear e p q).toContinuousLinearMap
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.GreenOperator ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open _root_.MeasureTheory Measure
section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
public def realFlux (d : I → E) (K : I → I → E → ℝ) (v : E → ℝ) (i : I) (x : E) : ℝ :=
  ∑ j, K i j x * fderiv ℝ v x (d j)
theorem contDiff_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (realFlux d K v i) := by
  apply ContDiff.sum
  intro j _
  exact (hK i j).mul ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
theorem directional_twice {v : E → ℝ} (hv : ContDiff ℝ 2 v) (a b x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ v y b) x a = fderiv ℝ (fderiv ℝ v) x a b := by
  have hD := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hD x) (differentiableAt_const b)]
  simp
theorem fderiv_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) (x a : E) :
    fderiv ℝ (realFlux d K v i) x a =
      ∑ j, (fderiv ℝ (K i j) x a * fderiv ℝ v x (d j) +
        K i j x * fderiv ℝ (fderiv ℝ v) x a (d j)) := by
  have hV (j : I) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (d j)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold realFlux
  rw [fderiv_fun_sum (fun j _ ↦ ((hK i j).mul (hV j)).differentiable (by norm_num) x)]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((hK i j).differentiable (by norm_num) x)
    ((hV j).differentiable (by norm_num) x)]
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, directional_twice hv]
  ring
theorem realFlux_divergence (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) (x : E) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]
end Differential
section Integral
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] {μ : Measure E} [IsAddHaarMeasure μ]
theorem real_operator_green (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport u)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∫ x, u x * (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j)) ∂μ) =
      -(∫ x, ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) ∂μ) := by
  have h := integral_divergence_by_parts (μ := μ) hu hs d (realFlux d K v)
    (contDiff_realFlux d K hK hv)
  simp_rw [realFlux_divergence d K hK hv hdiv] at h
  convert h using 3
  simp only [realFlux, Finset.mul_sum]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end Integral
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.GreenCofactor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x v =
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h
theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH
theorem quaternion_current_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      ∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_green (μ := volume) OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hs hd
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [he, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient] using h
theorem moore_cofactor_green {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport u) :
    (∫ x, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green e hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b) hu hv hs
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h
theorem moore_cofactor_energy_identity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    (∫ x, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green e hψ (hu.of_le (by norm_num)) hu hs
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]
theorem moore_cofactor_energy_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hpos : ∀ x, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_identity e hψ hu hs]
  apply integral_nonneg
  intro x
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x)) _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoundaryGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix _root_.MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem hasCompactSupport_realFlux {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] (d : I → E) (K : I → I → E → ℝ)
    {v : E → ℝ} (hv : HasCompactSupport v) (i : I) :
    HasCompactSupport (realFlux d K v i) := by
  apply (hv.fderiv ℝ).mono'
  intro x hx
  by_contra hn
  have hz : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  simp only [realFlux, hz, _root_.zero_apply, mul_zero, Finset.sum_const_zero]
theorem real_operator_green_zero_boundary {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I]
    {μ : Measure E} [IsAddHaarMeasure μ] {S : Set E}
    (hS : IsOpen S) (hnull : μ (frontier S) = 0)
    (d : I → E) (K : I → I → E → ℝ) {u v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∫ x in S, u x * (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j)) ∂μ) =
      -(∫ x in S, ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) ∂μ) := by
  have h := integral_divergence_by_parts_zero_boundary hS hnull hu hsu hz d
    (realFlux d K v) (contDiff_realFlux d K hK hv) (hasCompactSupport_realFlux d K hsv)
  simp_rw [realFlux_divergence d K hK hv hdiv] at h
  convert h using 3
  simp only [realFlux, Finset.mul_sum]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem quaternion_current_green_zero_boundary {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      ∑ p, fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_green_zero_boundary hS hnull OAI.Analysis.PDE.Dirichlet.coordinateVector
    (fun p q x ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hsu hsv hz hd
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [he, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient] using h
theorem moore_cofactor_green_zero_boundary {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green_zero_boundary e hS hnull hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b)
    hu hv hsu hsv hz
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h
theorem moore_cofactor_energy_zero_boundary {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x in S, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green_zero_boundary e hS hnull hψ
    (hu.of_le (by norm_num)) hu hs hs hz
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]
theorem moore_cofactor_energy_zero_boundary_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_zero_boundary e hS hnull hψ hu hs hz]
  apply setIntegral_nonneg hS.measurableSet
  intro x hx
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoundedGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix.Norms.Elementwise MatrixOrder ComplexOrder
theorem exists_compact_extension_on_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : Bornology.IsBounded S) {k : ℕ∞}
    {u : E → ℝ} (hu : ContDiff ℝ k u) :
    ∃ v : E → ℝ, ContDiff ℝ k v ∧ HasCompactSupport v ∧
      ∀ x ∈ closure S, v =ᶠ[𝓝 x] u := by
  obtain ⟨R,hR,hsub⟩ := hS.closure.subset_ball_lt 0 (0 : E)
  let b : ContDiffBump (0 : E) := ⟨R,R+1,hR,lt_add_one R⟩
  refine ⟨fun x ↦ b x * u x, b.contDiff.mul hu, b.hasCompactSupport.mul_right, ?_⟩
  intro x hx
  filter_upwards [b.eventuallyEq_one_of_mem_ball (hsub hx)] with y hy
  change b y = 1 at hy
  rw [hy, one_mul]
theorem realGradient_congr_nhds {n s : ℕ} {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Dirichlet.realGradient u x = OAI.Analysis.PDE.Dirichlet.realGradient v x := by
  funext p
  exact congrArg (fun D ↦ D (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) (h.fderiv_eq (𝕜 := ℝ))
theorem quaternionHessian_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x = OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x := by
  have he := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [he]
theorem quaternion_current_green_bounded {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hS : IsOpen S) (hb : Bornology.IsBounded S) (hnull : volume (frontier S) = 0)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p ↦ fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  obtain ⟨u',hu',hsu,heu⟩ := exists_compact_extension_on_bounded hb hu
  obtain ⟨v',hv',hsv,hev⟩ := exists_compact_extension_on_bounded hb hv
  have hzu : ∀ x ∈ frontier S, u' x = 0 := by
    intro x hx
    rw [(heu x hx.1).self_of_nhds, hz x hx]
  calc
    _ = ∫ x in S, u' x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v' x) := by
      apply setIntegral_congr_fun hS.measurableSet
      intro x hx
      dsimp only
      rw [(heu x (subset_closure hx)).self_of_nhds,
        quaternionHessian_congr_nhds e (hev x (subset_closure hx))]
    _ = -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u' x p * OAI.Analysis.PDE.Dirichlet.realGradient v' x q) :=
      quaternion_current_green_zero_boundary e hS hnull hA hdiv hu' hv' hsu hsv hzu
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun hS.measurableSet
      intro x hx
      dsimp only
      rw [realGradient_congr_nhds (heu x (subset_closure hx)),
        realGradient_congr_nhds (hev x (subset_closure hx))]
theorem moore_cofactor_green_bounded {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
      -(∫ x in S, ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x ↦ OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_green_bounded e hS hb hnull hA
    (fun x b ↦ OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt b) hu hv hz
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h
theorem moore_cofactor_energy_bounded {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hz : ∀ x ∈ frontier S, u x = 0) :
    (∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
      ∫ x in S, (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
        (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_green_bounded e hS hb hnull hψ (hu.of_le (by norm_num)) hu hz
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
        (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x))
          (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]
theorem moore_cofactor_energy_bounded_nonneg {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hnull : volume (frontier S) = 0)
    {ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hz : ∀ x ∈ frontier S, u x = 0)
    (hpos : ∀ x ∈ S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_bounded e hS hb hnull hψ hu hz]
  apply setIntegral_nonneg hS.measurableSet
  intro x hx
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.LinearAlgebra.Moore.OuterPencil ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder
theorem mooreDet_outer_zero (n : ℕ) (v : Fin (n + 2) → Quaternion ℝ) :
    mooreDet (n + 2) (OAI.Analysis.Calculus.Quaternion.outer v) = 0 := by
  rw [← columnExtension_projector v (0 : Fin (n + 2)), mooreDet_congruence,
    mooreDet_coordinateProjector_zero, mul_zero]
theorem mooreDet_outer_pencil (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t s : ℝ) :
    mooreDet (n + 2) (t • A + s • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      s * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  by_cases ht : t = 0
  · simp [ht, mooreDet_smul, mooreDet_outer_zero]
  · have hm : t • A + s • OAI.Analysis.Calculus.Quaternion.outer v = t • (A + (s / t) • OAI.Analysis.Calculus.Quaternion.outer v) := by
      rw [smul_add, smul_smul]
      congr 1
      rw [mul_div_cancel₀ s ht]
    rw [hm, mooreDet_smul, mooreDet_add_outer_differential]
    have hpow : t ^ (n + 2) = t ^ (n + 1) * t := pow_succ t (n + 1)
    rw [hpow]
    field_simp
theorem mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) (t : ℝ) :
    mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) * mooreDet (n + 2) A +
      (1 - t) * t ^ (n + 1) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDet_outer_pencil n A v t (1 - t)
theorem integral_mooreDet_outer_segment (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (v : Fin (n + 2) → Quaternion ℝ) :
    (∫ t in (0 : ℝ)..1, mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      mooreDet (n + 2) A / ((n : ℝ) + 3) +
      mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hf : (fun t : ℝ ↦ mooreDet (n + 2) (t • A + (1 - t) • OAI.Analysis.Calculus.Quaternion.outer v)) =
      fun t ↦ t ^ ((n + 1) + 1) * mooreDet (n + 2) A +
        t ^ (n + 1) * (1 - t) * mooreDifferential (n + 2) A (OAI.Analysis.Calculus.Quaternion.outer v) := by
    funext t
    rw [mooreDet_outer_segment]
    ring
  rw [hf, OAI.Analysis.PDE.Energy.integral_segment]
  norm_num [Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring
theorem mooreDifferential_outer_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ)
    (hA : (complexify A).PosSemidef) : 0 ≤ mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) :=
  mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer v) hA (complexify_outer_posSemidef v)
end OAI.LinearAlgebra.Moore
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m4 : Prop := ContDiff ℝ (⊤ : ℕ∞) OAI.Analysis.Calculus.Current.phaseCutoff
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m4
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 => h a0 a1 a2 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1
end
