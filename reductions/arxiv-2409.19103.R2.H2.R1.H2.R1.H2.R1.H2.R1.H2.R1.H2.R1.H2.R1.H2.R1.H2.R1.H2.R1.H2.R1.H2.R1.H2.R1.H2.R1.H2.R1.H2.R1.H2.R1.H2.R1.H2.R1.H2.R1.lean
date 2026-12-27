import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelSelectedBounds ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem outside_of_projection_outside (M : CompactScalarModel G u)
    {p : Sphere} (hp : M.projection p ∉ G) : p ∉ extendAtInfinity M.function '' G := by
  rintro ⟨q,hq,rfl⟩
  exact hp ((M.projection_inverse q hq).symm ▸ hq)
 theorem finiteCoord_bound_of_projection_outside (M : CompactScalarModel G u)
    (hinf : OnePoint.infty ∈ G) {C : ℝ}
    (hC : ∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ C)
    {p : Sphere} (hp : M.projection p ∉ G) : ‖finiteCoord p‖ ≤ C := by
  have hout := M.outside_of_projection_outside hp
  cases p using OnePoint.rec with
  | infty => exact (hout ⟨OnePoint.infty,hinf,rfl⟩).elim
  | coe z => exact hC z hout
 theorem horizontalSection_trace_bound (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {C : ℝ} (hC : ∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ C)
    {z : ℂ} (hz : (z : Sphere) ∉ G) : ‖M.horizontalSection (z : Sphere)‖ ≤ C := by
  obtain ⟨_,_,hproj⟩ := M.section_target_complement hsard hsch hG hconn hinf hTD hz
  have hh := M.finiteCoord_bound_of_projection_outside hinf hC (by rw [hproj]; exact hz)
  exact (Complex.abs_re_le_norm _).trans hh
 theorem FlattenedSourceSelection.value_bound (M : CompactScalarModel G u)
    {R d : ℝ} {H : ControlledHeight R d}
    {W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {A L δ ε : ℝ} (S : FlattenedSourceSelection M H W A L δ ε)
    (hinf : OnePoint.infty ∈ G) {C : ℝ}
    (hC : ∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ C) (n : ℕ) :
    ‖S.value n‖ ≤ C := by
  rw [S.value_eq]
  apply (Complex.abs_re_le_norm _).trans
  apply M.finiteCoord_bound_of_projection_outside hinf hC
  rw [S.target_projection]
  exact S.center_outside n
 theorem FlattenedSourceSelection.priority_trace_bound (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d : ℝ} {H : ControlledHeight R d}
    {W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {A L δ ε : ℝ} (S : FlattenedSourceSelection M H W A L δ ε)
    {C : ℝ} (hC : ∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ C)
    {z : ℂ} (hz : (z : Sphere) ∉ G) :
    ‖priorityInfiniteValue (fun n => S.cutoff n z) S.value (M.horizontalSection (z : Sphere))‖ ≤ C := by
  exact priorityInfiniteValue_norm_le (fun n => S.cutoff_unit n z)
    (S.value_bound M hinf hC) (M.horizontalSection_trace_bound hsard hsch hG hconn hinf hTD hC hz)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SelectedTraceBound ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem planePair_norm_le (a b : ℝ) : ‖planePair a b‖ ≤ |a|+|b| := by
  have he : ‖planePair a b‖^2 = a^2+b^2 := by simp only [plane_norm_sq, planePair_zero, planePair_one]
  nlinarith [norm_nonneg (planePair a b), abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b,
    mul_nonneg (abs_nonneg a) (abs_nonneg b)]
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem selected_pair_trace_bound (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    {R d A L δ ε C v : ℝ} (H : ControlledHeight R d)
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L δ ε)
    (hC : ∀ z : ℂ, (z : Sphere) ∉ extendAtInfinity M.function '' G → ‖z‖ ≤ C)
    (hH : ∀ z ∈ closedBall 0 C, |H.height z-z.im| ≤ v)
    (η : ℂ → ℝ) (hη : ∀ z : ℂ, (z : Sphere) ∉ G → η z = 1)
    (θ : EuclideanPlane → ℝ)
    (hθ : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), θ x = 1)
    {z : ℂ} (hz : (z : Sphere) ∉ G) :
    ‖planePair
      (sphereFromPlaneFunction (M.compactPrioritySource S.cutoff S.value η) (z : Sphere))
      (sphereFromPlaneFunction (M.compactHeightSource H (flattenValues S.heightValues) θ) (z : Sphere))‖
      ≤ 2*C+δ+v := by
  have hp := S.priority_trace_bound M hsard hsch hG hconn hinf hTD hC hz
  have hp' : |sphereFromPlaneFunction (M.compactPrioritySource S.cutoff S.value η) (z : Sphere)| ≤ C := by
    simpa only [sphereFromPlaneFunction_coe, compactPrioritySource,
      complexPlaneCoordinates.apply_symm_apply, hη z hz, one_mul, Real.norm_eq_abs] using hp
  have hqeq : sphereFromPlaneFunction (M.compactHeightSource H (flattenValues S.heightValues) θ)
      (z : Sphere) = flattenValues S.heightValues (M.heightSection H (z : Sphere)) := by
    simpa only [sphereFromPlaneFunction_coe, compactHeightSource, planeSphere,
      complexPlaneCoordinates.apply_symm_apply] using
        M.compact_height_trace hsard hsch hG hconn hinf hTD H (flattenValues S.heightValues) θ hθ hz
  have hfinite := M.finiteCoord_bound_of_projection_outside hinf hC
    (show M.projection (invFun M.projection (z : Sphere)) ∉ G from by
      rw [(M.section_target_complement hsard hsch hG hconn hinf hTD hz).2.2]
      exact hz)
  have hh := hH (finiteCoord (invFun M.projection (z : Sphere)))
    (mem_closedBall_zero_iff.mpr hfinite)
  have hy := Complex.abs_im_le_norm (finiteCoord (invFun M.projection (z : Sphere)))
  have hheight : |M.heightSection H (z : Sphere)| ≤ v+C := by
    have ht := abs_sub_le (H.height (finiteCoord (invFun M.projection (z : Sphere))))
      (finiteCoord (invFun M.projection (z : Sphere))).im 0
    simp only [sub_zero, heightSection] at *
    linarith
  have hq' : |sphereFromPlaneFunction (M.compactHeightSource H (flattenValues S.heightValues) θ)
      (z : Sphere)| ≤ δ+v+C := by
    rw [hqeq]
    have ht := abs_sub_le (flattenValues S.heightValues (M.heightSection H (z : Sphere)))
      (M.heightSection H (z : Sphere)) 0
    simp only [sub_zero] at ht
    linarith [S.height_close (M.heightSection H (z : Sphere))]
  exact (planePair_norm_le _ _).trans (by linarith)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PhysicalCoordinateLines ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def physicalCoordinateLine (i : Fin 2) (y x : ℝ) : EuclideanPlane :=
  if i = 0 then euclideanPlaneCoordinates.symm (x,y)
  else euclideanPlaneCoordinates.symm (y,x)
 theorem physicalCoordinateLine_contDiff (i : Fin 2) (y : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCoordinateLine i y) := by
  unfold physicalCoordinateLine
  split <;> fun_prop
 theorem physicalCoordinateLine_deriv {f : EuclideanPlane → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin 2) (y x : ℝ) :
    deriv (fun t => f (physicalCoordinateLine i y t)) x =
      fderiv ℝ f (physicalCoordinateLine i y x) (EuclideanSpace.single i 1) := by
  have h0 := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h1 := (hasDerivAt_const x y).prodMk (hasDerivAt_id x)
  have he0 := euclideanPlaneCoordinates.symm.hasFDerivAt.comp_hasDerivAt x h0
  have he1 := euclideanPlaneCoordinates.symm.hasFDerivAt.comp_hasDerivAt x h1
  fin_cases i
  · simpa [physicalCoordinateLine,Function.comp_def,
      show euclideanPlaneCoordinates.symm (1,0) = EuclideanSpace.single (0 : Fin 2) 1 from
        euclideanPlaneCoordinates_symm_axis 0] using
      ((hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt x he0).deriv
  · simpa [physicalCoordinateLine,Function.comp_def,
      show euclideanPlaneCoordinates.symm (0,1) = EuclideanSpace.single (1 : Fin 2) 1 from
        euclideanPlaneCoordinates_symm_axis 1] using
      ((hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt x he1).deriv
 theorem physicalCoordinateLine_energy_integrable {f : EuclideanPlane → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin 2)
    (hi : Integrable (fun z => (fderiv ℝ f z (EuclideanSpace.single i 1))^2) volume) :
    Integrable (fun p : ℝ × ℝ => deriv (fun t => f (physicalCoordinateLine i p.1 t)) p.2^2)
      (volume.prod volume) := by
  simp only [physicalCoordinateLine_deriv hf]
  have hm := euclideanPlaneCoordinates_symm_measurePreserving.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hm
  fin_cases i
  · simpa [physicalCoordinateLine,Function.comp_def,Prod.swap] using hm.swap
  · simpa [physicalCoordinateLine,
      Function.comp_def] using hm
 theorem physicalCoordinateLine_energy_eq {f : EuclideanPlane → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin 2) :
    (∫ p : ℝ × ℝ, deriv (fun t => f (physicalCoordinateLine i p.1 t)) p.2^2
      ∂(volume.prod volume)) =
    ∫ z, (fderiv ℝ f z (EuclideanSpace.single i 1))^2 := by
  simp only [physicalCoordinateLine_deriv hf]
  have hm := euclideanPlaneCoordinates_symm_measurePreserving.integral_comp
    euclideanPlaneCoordinates.symm.toHomeomorph.measurableEmbedding
    (fun z => (fderiv ℝ f z (EuclideanSpace.single i 1))^2)
  rw [Measure.volume_eq_prod] at hm
  fin_cases i
  · change (∫ p : ℝ × ℝ, (fderiv ℝ f (euclideanPlaneCoordinates.symm p.swap)
      (EuclideanSpace.single 0 1))^2 ∂(volume.prod volume)) = _
    exact (integral_prod_swap _).trans hm
  · exact hm
 theorem physicalCoordinateLine_coordinate (i : Fin 2) (y x : ℝ) :
    physicalCoordinateLine i y x i = x := by
  fin_cases i
  · change (euclideanPlaneCoordinates.symm (x,y)) 0 = x
    exact congrArg Prod.fst (euclideanPlaneCoordinates.apply_symm_apply (x,y))
  · change (euclideanPlaneCoordinates.symm (y,x)) 1 = x
    exact congrArg Prod.snd (euclideanPlaneCoordinates.apply_symm_apply (y,x))
 theorem physicalCoordinateLine_norm_le (i : Fin 2) (y x : ℝ) :
    ‖physicalCoordinateLine i y x‖ ≤ |x|+|y| := by
  have he (a b : ℝ) : euclideanPlaneCoordinates.symm (a,b) = planePair a b := by
    apply euclideanPlaneCoordinates.injective
    simp only [euclideanPlaneCoordinates_apply,planePair_zero,planePair_one,
      ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i
  · simpa [physicalCoordinateLine,he] using planePair_norm_le x y
  · simpa [physicalCoordinateLine,he,
      add_comm] using planePair_norm_le y x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCutoffLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_line_increment_payment {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x y : ℝ}
    (hg : IntervalIntegrable g volume x y)
    (hb : ∀ t ∈ uIcc x y, |deriv f t| ≤ g t) :
    |f x-f y| ≤ ∫ t in uIoc x y, g t := by
  have hi : IntervalIntegrable (deriv f) volume x y :=
    hf.continuous_deriv_one.intervalIntegrable x y
  have he := intervalIntegral.integral_deriv_eq_sub
    (fun z (_ : z ∈ uIcc y x) => hf.differentiable_one z) hi.symm
  rw [← he,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [uIoc_comm y x]
  apply integral_mono_ae hi.norm.def' hg.def'
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact hb t (uIoc_subset_uIcc ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormedAffineLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem normed_affine_line_increment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ g z) (z e : E) (he : ‖e‖ ≤ 1) {x y : ℝ}
    (hgi : IntervalIntegrable (fun t => g (z+t • e)) volume x y) :
    |f (z+x • e)-f (z+y • e)| ≤ ∫ t in uIoc x y, g (z+t • e) := by
  apply smooth_line_increment_payment (hf.comp (by fun_prop)) hgi
  intro t _
  have hline : HasDerivAt (fun s : ℝ => z+s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  have hder := ((hf.differentiable_one (z+t • e)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  rw [hder,← Real.norm_eq_abs]
  exact ((fderiv ℝ f (z+t • e)).unit_le_opNorm e he).trans (hg _)
 theorem smooth_horizontal_increment {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (y x₁ x₂ : ℝ) : |f (x₁,y)-f (x₂,y)| ≤
      ∫ t in uIoc x₁ x₂, ‖fderiv ℝ f (t,y)‖ := by
  have hc : Continuous (fun t : ℝ => ‖fderiv ℝ f (t,y)‖) :=
    hf.continuous_fderiv (by norm_num) |>.norm |>.comp (by fun_prop)
  simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero] using
    normed_affine_line_increment hf (fun _ => le_rfl) (0,y) (1,0) (by simp)
      (by simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
        using hc.intervalIntegrable x₁ x₂)
 theorem smooth_vertical_increment {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (x y₁ y₂ : ℝ) : |f (x,y₁)-f (x,y₂)| ≤
      ∫ t in uIoc y₁ y₂, ‖fderiv ℝ f (x,t)‖ := by
  have hc : Continuous (fun t : ℝ => ‖fderiv ℝ f (x,t)‖) :=
    hf.continuous_fderiv (by norm_num) |>.norm |>.comp (by fun_prop)
  simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero] using
    normed_affine_line_increment hf (fun _ => le_rfl) (x,0) (0,1) (by simp)
      (by simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero]
        using hc.intervalIntegrable y₁ y₂)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskLinePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem infiniteTracePrimitive_lipschitz {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (x : X) (a : ℝ) :
    LipschitzWith 1 (infiniteTracePrimitive cutoff I a x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  apply le_of_tendsto (show Tendsto (fun n =>
      dist (finiteTracePrimitive cutoff I a x s n) (finiteTracePrimitive cutoff I a x t n))
      atTop (𝓝 (dist (infiniteTracePrimitive cutoff I a x s)
        (infiniteTracePrimitive cutoff I a x t))) from
    (finiteTracePrimitive_tendsto hc hI x a s).dist (finiteTracePrimitive_tendsto hc hI x a t))
  exact Eventually.of_forall (fun n => (finiteTracePrimitive_lipschitz hc hI x n a).dist_le_mul s t)
 theorem trace_primitive_line_payment
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {L R : ℝ}
    (hg : ∀ j, IntervalIntegrable (g j) volume L R) (hP : IntervalIntegrable P volume L R)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n s, s ∈ uIcc L R →
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (a t : ℝ) {x y : ℝ} (hx : x ∈ uIcc L R) (hy : y ∈ uIcc L R) :
    |infiniteTracePrimitive cutoff I a x t-infiniteTracePrimitive cutoff I a y t| ≤
      ∫ s in uIoc x y, P s := by
  have hsub : uIoc x y ⊆ uIoc L R :=
    uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)
  have hg' (j : ℕ) : IntegrableOn (g j) (uIoc x y) volume := (hg j).def'.mono_set hsub
  have hP' : IntegrableOn P (uIoc x y) volume := hP.def'.mono_set hsub
  have hfinite (n : ℕ) :
      |finiteTracePrimitive cutoff I a x t n-finiteTracePrimitive cutoff I a y t n| ≤
        ∫ s in uIoc x y, P s := by
    apply (finiteTracePrimitive_variation hc hI hIf x y a t n).trans
    calc
      _ ≤ ∑ j ∈ Finset.range n, volume.real (I j)*(∫ s in uIoc x y, g j s) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hcut j x hx y hy) (measureReal_nonneg)
      _ = ∫ s in uIoc x y, ∑ j ∈ Finset.range n, volume.real (I j)*g j s := by
        rw [integral_finsetSum _ (fun j _ => (hg' j).const_mul _)]
        exact Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)
      _ ≤ ∫ s in uIoc x y, P s := by
        apply integral_mono_ae (integrable_finsetSum _ (fun j _ => (hg' j).const_mul _)) hP'
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact hdom n s (uIoc_subset_uIcc (hsub hs))
  exact le_of_tendsto
    (((finiteTracePrimitive_tendsto hc hI x a t).sub
      (finiteTracePrimitive_tendsto hc hI y a t)).abs)
    (Eventually.of_forall hfinite)
 theorem masked_scalar_increment
    {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (a : ℝ) (b : X → ℝ) {x y : X} {c : ℝ}
    (hfix : ∀ t, |infiniteTracePrimitive cutoff I a x t-infiniteTracePrimitive cutoff I a y t| ≤ c) :
    |infiniteTracePrimitive cutoff I a x (b x)-infiniteTracePrimitive cutoff I a y (b y)| ≤
      |b x-b y|+c := by
  calc
    _ ≤ |infiniteTracePrimitive cutoff I a x (b x)-infiniteTracePrimitive cutoff I a x (b y)|+
        |infiniteTracePrimitive cutoff I a x (b y)-infiniteTracePrimitive cutoff I a y (b y)| :=
      abs_sub_le _ _ _
    _ ≤ |b x-b y|+c := add_le_add (by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
        (infiniteTracePrimitive_lipschitz hc hI x a).dist_le_mul (b x) (b y)) (hfix (b y))
 theorem masked_scalar_ACL_of_line_payment
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P Q b : ℝ → ℝ} {L R : ℝ}
    (hg : ∀ j, IntervalIntegrable (g j) volume L R)
    (hP : IntervalIntegrable P volume L R) (hQ : IntervalIntegrable Q volume L R)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n s, s ∈ uIcc L R →
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (hb : ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R, |b x-b y| ≤ ∫ s in uIoc x y, Q s)
    (a : ℝ) : AbsolutelyContinuousOnInterval
      (fun x => infiniteTracePrimitive cutoff I a x (b x)) L R := by
  apply absolutelyContinuousOnInterval_of_integral_bound (hQ.add hP)
  intro x hx y hy
  rw [Real.dist_eq,integral_add (hQ.def'.mono_set
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)))
    (hP.def'.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)))]
  exact (masked_scalar_increment hc hI a b (fun t =>
    trace_primitive_line_payment hc hI hIf hg hP hcut hdom a t hx hy)).trans
    (add_le_add (hb x hx y hy) le_rfl)
 theorem masked_scalar_derivative_of_line_payment
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P Q b : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R)
    (hg : ∀ j, IntervalIntegrable (g j) volume L R)
    (hP : IntervalIntegrable P volume L R) (hQ : IntervalIntegrable Q volume L R)
    (hnonneg : ∀ᵐ x ∂volume.restrict (Icc L R), 0 ≤ Q x+P x)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n s, s ∈ uIcc L R →
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (hb : ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R, |b x-b y| ≤ ∫ s in uIoc x y, Q s)
    (a : ℝ) : ∀ᵐ x ∂volume.restrict (Icc L R),
      |deriv (fun x => infiniteTracePrimitive cutoff I a x (b x)) x| ≤ Q x+P x := by
  apply ae_abs_deriv_le_of_integral_bound hLR (hQ.add hP) hnonneg
  intro x hx y hy
  have hx' : x ∈ uIcc L R := by simpa only [uIcc_of_le hLR] using hx
  have hy' : y ∈ uIcc L R := by simpa only [uIcc_of_le hLR] using hy
  rw [integral_add (hQ.def'.mono_set
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx' hy')))
    (hP.def'.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx' hy')))]
  exact (masked_scalar_increment hc hI a b (fun t =>
    trace_primitive_line_payment hc hI hIf hg hP hcut hdom a t hx' hy')).trans
    (add_le_add (hb x hx' y hy') le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskAEPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem trace_primitive_line_payment_ae
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P : ℝ → ℝ} {L R : ℝ}
    (hg : ∀ j, IntervalIntegrable (g j) volume L R) (hP : IntervalIntegrable P volume L R)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n, ∀ᵐ s ∂volume.restrict (uIoc L R),
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (a t : ℝ) {x y : ℝ} (hx : x ∈ uIcc L R) (hy : y ∈ uIcc L R) :
    |infiniteTracePrimitive cutoff I a x t-infiniteTracePrimitive cutoff I a y t| ≤
      ∫ s in uIoc x y, P s := by
  have hsub : uIoc x y ⊆ uIoc L R :=
    uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)
  have hg' (j : ℕ) : IntegrableOn (g j) (uIoc x y) volume := (hg j).def'.mono_set hsub
  have hP' : IntegrableOn P (uIoc x y) volume := hP.def'.mono_set hsub
  have hfinite (n : ℕ) :
      |finiteTracePrimitive cutoff I a x t n-finiteTracePrimitive cutoff I a y t n| ≤
        ∫ s in uIoc x y, P s := by
    apply (finiteTracePrimitive_variation hc hI hIf x y a t n).trans
    calc
      _ ≤ ∑ j ∈ Finset.range n, volume.real (I j)*(∫ s in uIoc x y, g j s) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hcut j x hx y hy) (measureReal_nonneg)
      _ = ∫ s in uIoc x y, ∑ j ∈ Finset.range n, volume.real (I j)*g j s := by
        rw [integral_finsetSum _ (fun j _ => (hg' j).const_mul _)]
        exact Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)
      _ ≤ ∫ s in uIoc x y, P s := by
        apply integral_mono_ae (integrable_finsetSum _ (fun j _ => (hg' j).const_mul _)) hP'
        exact ae_restrict_of_ae_restrict_of_subset hsub (hdom n)
  exact le_of_tendsto
    (((finiteTracePrimitive_tendsto hc hI x a t).sub
      (finiteTracePrimitive_tendsto hc hI y a t)).abs)
    (Eventually.of_forall hfinite)
 theorem masked_scalar_ACL_of_line_payment_ae
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P Q b : ℝ → ℝ} {L R : ℝ}
    (hg : ∀ j, IntervalIntegrable (g j) volume L R)
    (hP : IntervalIntegrable P volume L R) (hQ : IntervalIntegrable Q volume L R)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n, ∀ᵐ s ∂volume.restrict (uIoc L R),
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (hb : ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R, |b x-b y| ≤ ∫ s in uIoc x y, Q s)
    (a : ℝ) : AbsolutelyContinuousOnInterval
      (fun x => infiniteTracePrimitive cutoff I a x (b x)) L R := by
  apply absolutelyContinuousOnInterval_of_integral_bound (hQ.add hP)
  intro x hx y hy
  rw [Real.dist_eq,integral_add (hQ.def'.mono_set
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)))
    (hP.def'.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)))]
  exact (masked_scalar_increment hc hI a b (fun t =>
    trace_primitive_line_payment_ae hc hI hIf hg hP hcut hdom a t hx hy)).trans
    (add_le_add (hb x hx y hy) le_rfl)
 theorem masked_scalar_derivative_of_line_payment_ae
    {cutoff : ℕ → ℝ → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {g : ℕ → ℝ → ℝ} {P Q b : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R)
    (hg : ∀ j, IntervalIntegrable (g j) volume L R)
    (hP : IntervalIntegrable P volume L R) (hQ : IntervalIntegrable Q volume L R)
    (hnonneg : ∀ᵐ x ∂volume.restrict (Icc L R), 0 ≤ Q x+P x)
    (hcut : ∀ j, ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R,
      |cutoff j x-cutoff j y| ≤ ∫ s in uIoc x y, g j s)
    (hdom : ∀ n, ∀ᵐ s ∂volume.restrict (uIoc L R),
      ∑ j ∈ Finset.range n, volume.real (I j)*g j s ≤ P s)
    (hb : ∀ x ∈ uIcc L R, ∀ y ∈ uIcc L R, |b x-b y| ≤ ∫ s in uIoc x y, Q s)
    (a : ℝ) : ∀ᵐ x ∂volume.restrict (Icc L R),
      |deriv (fun x => infiniteTracePrimitive cutoff I a x (b x)) x| ≤ Q x+P x := by
  apply ae_abs_deriv_le_of_integral_bound hLR (hQ.add hP) hnonneg
  intro x hx y hy
  have hx' : x ∈ uIcc L R := by simpa only [uIcc_of_le hLR] using hx
  have hy' : y ∈ uIcc L R := by simpa only [uIcc_of_le hLR] using hy
  rw [integral_add (hQ.def'.mono_set
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx' hy')))
    (hP.def'.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx' hy')))]
  exact (masked_scalar_increment hc hI a b (fun t =>
    trace_primitive_line_payment_ae hc hI hIf hg hP hcut hdom a t hx' hy')).trans
    (add_le_add (hb x hx' y hy') le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TracePrimitiveMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem finiteTraceMask_comp {X Y : Type*} (cutoff : ℕ → X → ℝ)
    (I : ℕ → Set ℝ) (φ : Y → X) (y : Y) (t : ℝ) (n : ℕ) :
    finiteTraceMask (fun j z => cutoff j (φ z)) I y t n =
      finiteTraceMask cutoff I (φ y) t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finiteTraceMask,ih]
 theorem infiniteTraceMask_comp {X Y : Type*} (cutoff : ℕ → X → ℝ)
    (I : ℕ → Set ℝ) (φ : Y → X) (y : Y) (t : ℝ) :
    infiniteTraceMask (fun j z => cutoff j (φ z)) I y t =
      infiniteTraceMask cutoff I (φ y) t := by
  simp only [infiniteTraceMask,finiteTraceMask_comp]
 theorem infiniteTracePrimitive_comp {X Y : Type*} (cutoff : ℕ → X → ℝ)
    (I : ℕ → Set ℝ) (φ : Y → X) (a : ℝ) (y : Y) (t : ℝ) :
    infiniteTracePrimitive (fun j z => cutoff j (φ z)) I a y t =
      infiniteTracePrimitive cutoff I a (φ y) t := by
  simp only [infiniteTracePrimitive,infiniteTraceMask_comp]
 theorem infinite_masked_scalar_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) (hcc : ∀ j, Continuous (cutoff j))
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j))
    (hIf : ∀ j, volume (I j) ≠ ∞) {b : X → ℝ} (hb : Measurable b) (a : ℝ) :
    Measurable (fun x => infiniteTracePrimitive cutoff I a x (b x)) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n x => finiteTracePrimitive cutoff I a x (b x) n)
  · intro n
    exact (finiteTracePrimitive_continuous hc hcc hI hIf a n).measurable.comp
      (measurable_id.prodMk hb)
  · exact tendsto_pi_nhds.mpr (fun x => finiteTracePrimitive_tendsto hc hI x a (b x))
 theorem infiniteTracePrimitive_norm_le {X : Type*} {cutoff : ℕ → X → ℝ}
    (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (a : ℝ) (x : X) (t : ℝ) :
    ‖infiniteTracePrimitive cutoff I a x t‖ ≤ ‖t-a‖ := by
  simpa only [infiniteTracePrimitive,intervalIntegral.integral_same,dist_zero_right,
    NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs] using
    (infiniteTracePrimitive_lipschitz hc hI x a).dist_le_mul t a
 theorem infinite_masked_scalar_memLp {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {cutoff : ℕ → X → ℝ} (hc : ∀ j x, cutoff j x ∈ Icc (0:ℝ) 1)
    (hcc : ∀ j, Continuous (cutoff j)) {I : ℕ → Set ℝ}
    (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {b : X → ℝ} (hbm : Measurable b) (hb : MemLp b 2 μ) (a : ℝ) :
    MemLp (fun x => infiniteTracePrimitive cutoff I a x (b x)) 2 μ := by
  apply (hb.sub (memLp_const a)).of_le
    (infinite_masked_scalar_measurable hc hcc hI hIf hbm a).aestronglyMeasurable
  exact Eventually.of_forall (fun x => infiniteTracePrimitive_norm_le hc hI a x (b x))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RectangleSliceData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem rectangle_ae_slices {a b c d : ℝ} {P : ℝ × ℝ → Prop}
    (hP : MeasurableSet {p | P p})
    (hae : ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d), P p) :
    (∀ᵐ y ∂volume.restrict (Icc c d), ∀ᵐ x ∂volume.restrict (Icc a b), P (x,y)) ∧
    (∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc c d), P (x,y)) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hae
  have h := (Measure.ae_prod_iff_ae_ae hP).mp hae
  exact ⟨(Measure.ae_ae_comm hP).mp h,h⟩
 theorem rectangle_L2_line_integrable {P : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hP : MemLp P 2 (volume.restrict (Icc a b ×ˢ Icc c d))) :
    (∀ᵐ y ∂volume.restrict (Icc c d),
      IntervalIntegrable (fun x => P (x,y)) volume a b) ∧
    (∀ᵐ x ∂volume.restrict (Icc a b),
      IntervalIntegrable (fun y => P (x,y)) volume c d) := by
  let : IsFiniteMeasure (volume.restrict (Icc a b ×ˢ Icc c d) : Measure (ℝ × ℝ)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hi := hP.integrable (by norm_num)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  constructor
  · filter_upwards [hi.prod_left_ae] with y hy
    exact intervalIntegrable_iff.mpr ((show IntegrableOn (fun x => P (x,y)) (Icc a b) volume from hy).mono_set
      (by simpa only [uIoc_of_le hab] using Ioc_subset_Icc_self))
  · filter_upwards [hi.prod_right_ae] with x hx
    exact intervalIntegrable_iff.mpr ((show IntegrableOn (fun y => P (x,y)) (Icc c d) volume from hx).mono_set
      (by simpa only [uIoc_of_le hcd] using Ioc_subset_Icc_self))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskRectangle ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem continuous_memLp_rectangle {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (a b c d : ℝ) : MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c d)) := by
  let : IsFiniteMeasure (volume.restrict (Icc a b ×ˢ Icc c d) : Measure (ℝ × ℝ)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable.restrict C
    ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun p hp => hC p hp)
 theorem smooth_masked_scalar_rectangle_sobolev
    {cutoff : ℕ → (ℝ × ℝ) → ℝ} (hs : ∀ j, ContDiff ℝ 1 (cutoff j))
    (hc : ∀ j p, cutoff j p ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    {P : ℝ × ℝ → ℝ} (hPm : Measurable P) (hP0 : ∀ p, 0 ≤ P p)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb' : b₁ ≤ b₂)
    (hP2 : MemLp P 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)))
    (hdom : ∀ n, ∀ᵐ p ∂volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂),
      ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) p‖ ≤ P p)
    (a : ℝ) :
    ∃ W : DeGiorgi.MemW1pWitness 2
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
      ∀ i : Fin 2, ∀ᵐ z ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
        |W.weakGrad z i| ≤ ‖fderiv ℝ b (euclideanPlaneCoordinates z)‖+P (euclideanPlaneCoordinates z) := by
  let U : ℝ × ℝ → ℝ := fun p => infiniteTracePrimitive cutoff I a p (b p)
  let Q : ℝ × ℝ → ℝ := fun p => ‖fderiv ℝ b p‖
  let ρ : ℝ × ℝ → ℝ := fun p => Q p+P p
  have hQc : Continuous Q := (hb.continuous_fderiv (by norm_num)).norm
  have hgc (j : ℕ) : Continuous (fun p => ‖fderiv ℝ (cutoff j) p‖) :=
    ((hs j).continuous_fderiv (by norm_num)).norm
  have hρm : Measurable ρ := hQc.measurable.add hPm
  have hρ2 : MemLp ρ 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) :=
    (continuous_memLp_rectangle hQc _ _ _ _).add hP2
  let : IsFiniteMeasure (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂) : Measure (ℝ × ℝ)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hU2 : MemLp U 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)) :=
    infinite_masked_scalar_memLp hc (fun j => (hs j).continuous) hI hIf hb.continuous.measurable
      (continuous_memLp_rectangle hb.continuous _ _ _ _) a
  have hPi := rectangle_L2_line_integrable ha hb' hP2
  have hD (n : ℕ) := rectangle_ae_slices
    (measurableSet_le (Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (hgc j).measurable)) hPm) (hdom n)
  have hDx : ∀ᵐ y ∂volume.restrict (Icc b₁ b₂), ∀ n,
      ∀ᵐ x ∂volume.restrict (Icc a₁ a₂),
        ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) (x,y)‖ ≤ P (x,y) :=
    ae_all_iff.mpr (fun n => (hD n).1)
  have hDy : ∀ᵐ x ∂volume.restrict (Icc a₁ a₂), ∀ n,
      ∀ᵐ y ∂volume.restrict (Icc b₁ b₂),
        ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) (x,y)‖ ≤ P (x,y) :=
    ae_all_iff.mpr (fun n => (hD n).2)
  have hx : ∀ᵐ y ∂volume.restrict (Icc b₁ b₂),
      AbsolutelyContinuousOnInterval (fun x => U (x,y)) a₁ a₂ ∧
      ∀ᵐ x ∂volume.restrict (Icc a₁ a₂), |deriv (fun t => U (t,y)) x| ≤ ρ (x,y) := by
    filter_upwards [hPi.1,hDx] with y hiy hdy
    have hg (j : ℕ) : IntervalIntegrable (fun x => ‖fderiv ℝ (cutoff j) (x,y)‖) volume a₁ a₂ :=
      ((hgc j).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hq : IntervalIntegrable (fun x => Q (x,y)) volume a₁ a₂ :=
      (hQc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hd (n : ℕ) : ∀ᵐ x ∂volume.restrict (uIoc a₁ a₂),
        ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) (x,y)‖ ≤ P (x,y) :=
      ae_restrict_of_ae_restrict_of_subset (by simpa only [uIoc_of_le ha] using Ioc_subset_Icc_self) (hdy n)
    have hcut : ∀ j, ∀ x ∈ uIcc a₁ a₂, ∀ z ∈ uIcc a₁ a₂,
        |cutoff j (x,y)-cutoff j (z,y)| ≤ ∫ t in uIoc x z, ‖fderiv ℝ (cutoff j) (t,y)‖ :=
      fun j x _ z _ => smooth_horizontal_increment (hs j) y x z
    have hraw : ∀ x ∈ uIcc a₁ a₂, ∀ z ∈ uIcc a₁ a₂,
        |b (x,y)-b (z,y)| ≤ ∫ t in uIoc x z, Q (t,y) :=
      fun x _ z _ => smooth_horizontal_increment hb y x z
    constructor
    · simpa only [U,infiniteTracePrimitive_comp] using
        masked_scalar_ACL_of_line_payment_ae (fun j x => hc j (x,y)) hI hIf hg hiy hq
          hcut hd hraw a
    · simpa only [U,ρ,Q,infiniteTracePrimitive_comp] using
        masked_scalar_derivative_of_line_payment_ae (fun j x => hc j (x,y)) hI hIf ha hg hiy hq
          (Eventually.of_forall fun x => add_nonneg (norm_nonneg _) (hP0 _)) hcut hd hraw a
  have hy : ∀ᵐ x ∂volume.restrict (Icc a₁ a₂),
      AbsolutelyContinuousOnInterval (fun y => U (x,y)) b₁ b₂ ∧
      ∀ᵐ y ∂volume.restrict (Icc b₁ b₂), |deriv (fun t => U (x,t)) y| ≤ ρ (x,y) := by
    filter_upwards [hPi.2,hDy] with x hix hdx
    have hg (j : ℕ) : IntervalIntegrable (fun y => ‖fderiv ℝ (cutoff j) (x,y)‖) volume b₁ b₂ :=
      ((hgc j).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hq : IntervalIntegrable (fun y => Q (x,y)) volume b₁ b₂ :=
      (hQc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hd (n : ℕ) : ∀ᵐ y ∂volume.restrict (uIoc b₁ b₂),
        ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) (x,y)‖ ≤ P (x,y) :=
      ae_restrict_of_ae_restrict_of_subset (by simpa only [uIoc_of_le hb'] using Ioc_subset_Icc_self) (hdx n)
    have hcut : ∀ j, ∀ y ∈ uIcc b₁ b₂, ∀ z ∈ uIcc b₁ b₂,
        |cutoff j (x,y)-cutoff j (x,z)| ≤ ∫ t in uIoc y z, ‖fderiv ℝ (cutoff j) (x,t)‖ :=
      fun j y _ z _ => smooth_vertical_increment (hs j) x y z
    have hraw : ∀ y ∈ uIcc b₁ b₂, ∀ z ∈ uIcc b₁ b₂,
        |b (x,y)-b (x,z)| ≤ ∫ t in uIoc y z, Q (x,t) :=
      fun y _ z _ => smooth_vertical_increment hb x y z
    constructor
    · simpa only [U,infiniteTracePrimitive_comp] using
        masked_scalar_ACL_of_line_payment_ae (fun j y => hc j (x,y)) hI hIf hg hix hq
          hcut hd hraw a
    · simpa only [U,ρ,Q,infiniteTracePrimitive_comp] using
        masked_scalar_derivative_of_line_payment_ae (fun j y => hc j (x,y)) hI hIf hb' hg hix hq
          (Eventually.of_forall fun y => add_nonneg (norm_nonneg _) (hP0 _)) hcut hd hraw a
  obtain ⟨Gx,Gy,_,_,hGx,hGy,hbound,hweak⟩ := exists_rectangle_weak_gradient ha hb' hU2 hρm hρ2
    (hx.mono fun _ h => h.1) (hy.mono fun _ h => h.1)
    (hx.mono fun _ h => h.2) (hy.mono fun _ h => h.2)
  exact exists_bounded_rectangle_sobolev_witness hU2 hGx hGy hbound hweak
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceBalloonRealCoordinates ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_trace_balloon_real_system (hmax : PlanarMaximalL2)
    (c : ℕ → ℂ) (r a : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (ha : ∀ j, 0 ≤ a j)
    (hdisj : Pairwise (Disjoint on fun j => Metric.ball (c j) (r j)))
    (hr2 : Summable (fun j => r j^2)) (ha2 : Summable (fun j => a j^2)) (m : ℕ) :
    ∃ (cutoff : ℕ → (ℝ × ℝ) → ℝ) (P : (ℝ × ℝ) → ℝ),
      (∀ j, ContDiff ℝ 1 (cutoff j)) ∧ (∀ j x, cutoff j x ∈ Icc (0:ℝ) 1) ∧
      (∀ j x, ‖Complex.equivRealProdCLM.symm x-c j‖ ≤
        traceBalloonInnerRatio m*traceBalloonRadius r m j → cutoff j x = 0) ∧
      (∀ j x, traceBalloonRadius r m j ≤ ‖Complex.equivRealProdCLM.symm x-c j‖ → cutoff j x = 1) ∧
      Measurable P ∧ (∀ x, 0 ≤ P x) ∧ MemLp P 2 volume ∧
      (∀ᵐ x ∂volume, ∀ n, ∑ j ∈ Finset.range n, a j*‖fderiv ℝ (cutoff j) x‖ ≤ P x) := by
  obtain ⟨C,cut,P,_,hcut,hunit,hzero,hout,_,hPm,hP0,hP2,hdom⟩ :=
    exists_trace_balloon_system hmax c r a hr ha hdisj hr2 ha2 m
  let T := Complex.equivRealProdCLM.symm
  let L : ℝ := ‖T.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  have hmp : MeasurePreserving T volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  refine ⟨(fun j x => cut j (T x)),(fun x => L*P (T x)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact ((hcut j).of_le (by simp)).comp T.contDiff
  · exact fun j x => hunit j (T x)
  · exact fun j x hx => hzero j (T x) hx
  · exact fun j x hx => hout j (T x) hx
  · exact measurable_const.mul (hPm.comp T.continuous.measurable)
  · exact fun x => mul_nonneg hL (hP0 _)
  · exact (hP2.comp_measurePreserving hmp).const_mul L
  · filter_upwards [hmp.quasiMeasurePreserving.ae hdom] with x hx
    intro n
    calc
      _ ≤ ∑ j ∈ Finset.range n, a j*(‖fderiv ℝ (cut j) (T x)‖*L) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (ha j)
        change ‖fderiv ℝ (cut j ∘ T) x‖ ≤ ‖fderiv ℝ (cut j) (T x)‖*L
        rw [fderiv_comp x ((hcut j).differentiable (by simp) _) T.differentiableAt,T.fderiv]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = L*(∑ j ∈ Finset.range n, a j*‖fderiv ℝ (cut j) (T x)‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ L*P (T x) := mul_le_mul_of_nonneg_left (hx n) hL
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedRealMaskData ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 public def realSelectedScalar (D : MatchedConformalEnds G f) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ) (p : ℝ × ℝ) : ℝ :=
  φ (D.selectedTarget hG hf (Complex.equivRealProdCLM.symm p : Sphere))
 public def realMaskValue (D : MatchedConformalEnds G f) [Encodable D.IndexedMatchedPair] (E : D.MatchedRoundDisks)
    (hG : IsOpen G) (hf : IsConformalEquivalence f G (f '' G))
    (φ : Sphere → ℝ) (L : ℝ≥0) (cutoff : ℕ → (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  infiniteTracePrimitive cutoff (E.traceInterval hG hf φ L) 0 p (D.realSelectedScalar hG hf φ p)
 public def maskDomain (G : Set Sphere) (W : D.IndexedMatchedPair → Set ℂ) : Set Sphere :=
  G ∪ ⋃ j, ((↑) : ℂ → Sphere) '' W j
 public structure MatchedRealMask (E : D.MatchedRoundDisks) (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (φ : Sphere → ℝ) (L : ℝ≥0) (m : ℕ) where
  cutoff : ℕ → (ℝ × ℝ) → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (cutoff n)
  unit : ∀ n p, cutoff n p ∈ Icc (0:ℝ) 1
  zero : ∀ n p, ‖Complex.equivRealProdCLM.symm p-E.traceCenter n‖ ≤
    traceBalloonInnerRatio m*traceBalloonRadius E.traceRadius m n → cutoff n p = 0
  outer : ∀ n p, traceBalloonRadius E.traceRadius m n ≤
    ‖Complex.equivRealProdCLM.symm p-E.traceCenter n‖ → cutoff n p = 1
  density : (ℝ × ℝ) → ℝ
  density_measurable : Measurable density
  density_nonneg : ∀ p, 0 ≤ density p
  density_memLp : MemLp density 2 volume
  pays : ∀ᵐ p ∂volume, ∀ n, ∑ j ∈ Finset.range n,
    volume.real (E.traceInterval hG hf φ L j)*‖fderiv ℝ (cutoff j) p‖ ≤ density p
  neighborhood : D.IndexedMatchedPair → Set ℂ
  neighborhood_open : ∀ j, IsOpen (neighborhood j)
  neighborhood_contains : ∀ j, closedBall (E.sourceCenter j) (E.sourceRadius j) ⊆ neighborhood j
  neighborhood_zero : ∀ j z, z ∈ neighborhood j → cutoff (Encodable.encode j) (Complex.equivRealProdCLM z) = 0 ∧
    φ (D.selectedTarget hG hf (z : Sphere)) ∈ E.traceInterval hG hf φ L (Encodable.encode j)
  continuous : Continuous (D.realMaskValue E hG hf φ L cutoff)
  compact : HasCompactSupport (D.realMaskValue E hG hf φ L cutoff)
  domain_open : IsOpen (maskDomain G neighborhood)
  domain_connected : IsConnected (maskDomain G neighborhood)
  domain_dust : IsTotallyDisconnected (maskDomain G neighborhood)ᶜ
  domain_removable : IsConformallyRemovable (maskDomain G neighborhood)ᶜ
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceEnumerationUnion ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem traceEnumeration_iUnion {ι X : Type*} [Encodable ι] (V : ι → Set X) :
    (⋃ n, traceEnumeration V ∅ n) = ⋃ j, V j := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    by_cases h : n ∈ Set.range (Encodable.encode : ι → ℕ)
    · obtain ⟨j,rfl⟩ := h
      rw [traceEnumeration_encode] at hn
      exact mem_iUnion.mpr ⟨j,hn⟩
    · rw [traceEnumeration_missing V ∅ h] at hn
      exact hn.elim
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Encodable.encode j,by simpa only [traceEnumeration_encode] using hj⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothRectangleExtension ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_rectangle_cutoff_one_near {K Ω : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (η : (ℝ × ℝ) → ℝ) (V : Set (ℝ × ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, η x = 1 := by
  choose r hr_pos hr_sub using fun x : K => Metric.isOpen_iff.mp hΩ x.1 (hKΩ x.2)
  let B : K → ContDiffBump (0 : ℝ × ℝ) := fun x =>
    ⟨r x / 2, r x * (3 / 4), by linarith [hr_pos x], by linarith [hr_pos x]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x / 2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by linarith [hr_pos ⟨y, hy⟩])⟩)
  let φ : K → (ℝ × ℝ) → ℝ := fun x z => (B x) (z - x.1)
  let η : (ℝ × ℝ) → ℝ := fun z => 1 - ∏ x ∈ t, (1 - φ x z)
  let V : Set (ℝ × ℝ) := ⋃ x ∈ t, ball x.1 (r x / 2)
  let L : Set (ℝ × ℝ) := ⋃ x ∈ t, closedBall x.1 (r x * (3 / 4))
  have hL_compact : IsCompact L := t.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hL_sub : L ⊆ Ω := iUnion₂_subset fun x _ =>
    (closedBall_subset_ball (by linarith [hr_pos x])).trans (hr_sub x)
  have hη_zero : ∀ z, z ∉ L → η z = 0 := by
    intro z hz
    simp only [η]
    have hprod : ∏ x ∈ t, (1 - φ x z) = 1 := Finset.prod_eq_one fun x hx => by
      have hxz : z ∉ closedBall x.1 (r x * (3 / 4)) := fun h => hz (mem_biUnion hx h)
      have hdist : r x * (3 / 4) ≤ dist (z - x.1) 0 := by
        simp only [dist_zero_right, ← dist_eq_norm]
        exact le_of_not_ge (by simpa [mem_closedBall] using hxz)
      simp only [φ, (B x).zero_of_le_dist hdist, sub_zero]
    rw [hprod, sub_self]
  have hts : tsupport η ⊆ L :=
    closure_minimal (fun z hz => by by_contra h; exact hz (hη_zero z h)) hL_compact.isClosed
  refine ⟨η, V, ?_, hL_compact.of_isClosed_subset isClosed_closure hts, hts.trans hL_sub,
    isOpen_biUnion fun _ _ => isOpen_ball, ht, ?_⟩
  · refine contDiff_const.sub ?_
    refine t.induction (by simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => (1 : ℝ)))) ?_
    intro x s hxs ih
    have hfx : ContDiff ℝ (⊤ : ℕ∞) (fun z => 1 - φ x z) :=
      contDiff_const.sub ((B x).contDiff.comp (contDiff_id.sub contDiff_const))
    have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun z => (1 - φ x z) * ∏ y ∈ s, (1 - φ y z)) := hfx.mul ih
    have heq : (fun z => ∏ y ∈ insert x s, (1 - φ y z)) = fun z => (1 - φ x z) * ∏ y ∈ s, (1 - φ y z) :=
      funext fun z => Finset.prod_insert hxs
    exact heq ▸ hmul
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    have hdist : dist (z - x.1) 0 ≤ r x / 2 := by
      simp only [dist_zero_right, ← dist_eq_norm]
      exact (mem_ball.mp hzx).le
    have h1 : φ x z = 1 := (B x).one_of_mem_closedBall (by simpa [mem_closedBall] using hdist)
    have hprod : ∏ y ∈ t, (1 - φ y z) = 0 :=
      Finset.prod_eq_zero hx (by rw [h1, sub_self])
    simp only [η, hprod, sub_zero]
 theorem exists_smooth_rectangle_extension {Ω K : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {b : (ℝ × ℝ) → ℝ} (hb : ContDiffOn ℝ 1 b Ω) :
    ∃ (g : (ℝ × ℝ) → ℝ) (V : Set (ℝ × ℝ)), ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧ IsOpen V ∧ K ⊆ V ∧ EqOn g b V ∧
      EqOn (fderiv ℝ g) (fderiv ℝ b) V := by
  obtain ⟨η,V,hη,hηs,hηΩ,hV,hKV,hη1⟩ := exists_rectangle_cutoff_one_near hK hΩ hKΩ
  let g : (ℝ × ℝ) → ℝ := fun x => η x*b x
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (hη.of_le (by simp)).contDiffAt.mul (hb.contDiffAt (hΩ.mem_nhds hx))
    · have hx' : x ∉ tsupport η := fun hh => hx (hηΩ hh)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx'] with y hy
      change η y*b y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  have he : EqOn g b V := fun x hx => by change η x*b x = b x; rw [hη1 x hx,one_mul]
  refine ⟨g,V,hg,hηs.mul_right,hV,hKV,he,?_⟩
  intro x hx
  exact (he.eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.LocalTraceMaskSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_masked_scalar_rectangle_sobolev
    {cutoff : ℕ → (ℝ × ℝ) → ℝ} (hs : ∀ j, ContDiff ℝ 1 (cutoff j))
    (hc : ∀ j p, cutoff j p ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {b : ℝ × ℝ → ℝ} (hb : ContDiffOn ℝ 1 b Ω)
    {P : ℝ × ℝ → ℝ} (hPm : Measurable P) (hP0 : ∀ p, 0 ≤ P p)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb' : b₁ ≤ b₂)
    (hbox : Icc a₁ a₂ ×ˢ Icc b₁ b₂ ⊆ Ω)
    (hP2 : MemLp P 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)))
    (hdom : ∀ n, ∀ᵐ p ∂volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂),
      ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) p‖ ≤ P p)
    (a : ℝ) :
    ∃ W : DeGiorgi.MemW1pWitness 2
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
      ∀ i : Fin 2, ∀ᵐ z ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
        |W.weakGrad z i| ≤ ‖fderiv ℝ b (euclideanPlaneCoordinates z)‖+P (euclideanPlaneCoordinates z) := by
  obtain ⟨g,V,hg,_,hV,hKV,he,hde⟩ := exists_smooth_rectangle_extension hΩ
    (isCompact_Icc.prod isCompact_Icc) hbox hb
  obtain ⟨W,hW⟩ := smooth_masked_scalar_rectangle_sobolev hs hc hI hIf hg hPm hP0 ha hb' hP2 hdom a
  have hOV : Ioo a₁ a₂ ×ˢ Ioo b₁ b₂ ⊆ V :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hKV
  have hmeas : MeasurableSet (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous).measurableSet
  have hE : ((fun p => infiniteTracePrimitive cutoff I a p (g p)) ∘ euclideanPlaneCoordinates) =ᵐ[
      volume.restrict (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))]
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates) := by
    filter_upwards [ae_restrict_mem hmeas] with z hz
    simp only [Function.comp_apply,he (hOV hz)]
  refine ⟨W.congr_ae hE,?_⟩
  intro i
  filter_upwards [hW i,ae_restrict_mem hmeas] with z hz hzV
  simpa only [DeGiorgi.MemW1pWitness.congr_ae,hde (hOV hzV)] using hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskPlateauSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem fixed_endpoint_mask_rectangle_sobolev
    {cutoff : ℕ → (ℝ × ℝ) → ℝ} (hs : ∀ j, ContDiff ℝ 1 (cutoff j))
    (hc : ∀ j p, cutoff j p ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {P : ℝ × ℝ → ℝ} (hPm : Measurable P) (hP0 : ∀ p, 0 ≤ P p)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hP2 : MemLp P 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)))
    (hdom : ∀ n, ∀ᵐ p ∂volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂),
      ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) p‖ ≤ P p)
    (a β : ℝ) :
    ∃ W : DeGiorgi.MemW1pWitness 2
      ((fun p => infiniteTracePrimitive cutoff I a p β) ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
      ∀ i : Fin 2, ∀ᵐ z ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
        |W.weakGrad z i| ≤ P (euclideanPlaneCoordinates z) := by
  simpa only [fderiv_const_apply,norm_zero,zero_add] using
    smooth_masked_scalar_rectangle_sobolev hs hc hI hIf
      (b := fun _ => β) contDiff_const hPm hP0 ha hb hP2 hdom a
 theorem plateau_mask_rectangle_sobolev
    {cutoff : ℕ → (ℝ × ℝ) → ℝ} (hs : ∀ j, ContDiff ℝ 1 (cutoff j))
    (hc : ∀ j p, cutoff j p ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    {P b : ℝ × ℝ → ℝ} (hPm : Measurable P) (hP0 : ∀ p, 0 ≤ P p)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hP2 : MemLp P 2 (volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂)))
    (hdom : ∀ n, ∀ᵐ p ∂volume.restrict (Icc a₁ a₂ ×ˢ Icc b₁ b₂),
      ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) p‖ ≤ P p)
    {j : ℕ} (hconv : OrdConnected (I j)) {β : ℝ} (hβ : β ∈ I j)
    (hlocal : ∀ p ∈ Ioo a₁ a₂ ×ˢ Ioo b₁ b₂, cutoff j p = 0 ∧ b p ∈ I j)
    (a : ℝ) :
    ∃ W : DeGiorgi.MemW1pWitness 2
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
      ∀ i : Fin 2, ∀ᵐ z ∂volume.restrict
        (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)),
        |W.weakGrad z i| ≤ P (euclideanPlaneCoordinates z) := by
  obtain ⟨W,hW⟩ := fixed_endpoint_mask_rectangle_sobolev hs hc hI hIf hPm hP0 ha hb hP2 hdom a β
  have he : ((fun p => infiniteTracePrimitive cutoff I a p β) ∘ euclideanPlaneCoordinates) =ᵐ[
      volume.restrict (euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂))]
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates) := by
    filter_upwards [ae_restrict_mem ((isOpen_Ioo.prod isOpen_Ioo).preimage
      euclideanPlaneCoordinates.continuous).measurableSet] with z hz
    exact (infiniteTracePrimitive_plateau hc hI hconv (hlocal _ hz).1 (hlocal _ hz).2 hβ a).symm
  exact ⟨W.congr_ae he,hW⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalWeakGradientEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakGradient_eq_on_subset
    {Ω V : Set EuclideanPlane} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {u v : EuclideanPlane → ℝ}
    (Hu : DeGiorgi.MemW1pWitness 2 u Ω) (Hv : DeGiorgi.MemW1pWitness 2 v V)
    (heq : EqOn u v V) :
    Hu.weakGrad =ᵐ[volume.restrict V] Hv.weakGrad := by
  let H := Hu.restrict hV hVΩ
  have hi (i : Fin 2) : (fun x => Hu.weakGrad x i) =ᵐ[volume.restrict V]
      fun x => Hv.weakGrad x i := by
    apply (weakPartial_congrOn hV (H.isWeakGrad i) heq).ae_eq hV (Hv.isWeakGrad i)
    · exact (H.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
    · exact (Hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  ext i
  exact hx i
 theorem weakGradient_zero_on_subset
    {Ω V : Set EuclideanPlane} (hV : IsOpen V) (hVΩ : V ⊆ Ω)
    {u : EuclideanPlane → ℝ} (H : DeGiorgi.MemW1pWitness 2 u Ω)
    (hz : ∀ x ∈ V, u x = 0) : ∀ᵐ x ∂volume.restrict V, H.weakGrad x = 0 := by
  let H₀ := (H.restrict hV hVΩ).smul 0
  have heq : EqOn u (fun x => (0 : ℝ)*u x) V := by
    intro x hx
    change u x = 0*u x
    rw [hz x hx,zero_mul]
  have hg := weakGradient_eq_on_subset hV hVΩ H H₀ heq
  filter_upwards [hg] with x hx
  simpa only [H₀,DeGiorgi.MemW1pWitness.smul,zero_smul] using hx
 theorem localized_weakGradient_energy
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω) {R : ℝ}
    {u v : EuclideanPlane → ℝ} (Hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (Hv : DeGiorgi.MemW1pWitness 2 v (Ω ∩ ball 0 R))
    (heq : EqOn u v (Ω ∩ ball 0 R))
    (hz : ∀ x ∈ Ω, R < ‖x‖ → u x = 0) :
    (∫ x in Ω, ‖Hu.weakGrad x‖^2) = ∫ x in Ω ∩ ball 0 R, ‖Hv.weakGrad x‖^2 := by
  have hV := hΩ.inter (isOpen_ball (x := (0 : EuclideanPlane)) (ε := R))
  have hZ := hΩ.inter (isClosed_closedBall (x := (0 : EuclideanPlane)) (ε := R)).isOpen_compl
  have hgz := weakGradient_zero_on_subset hZ inter_subset_left Hu (fun x hx => hz x hx.1 (by
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hx.2))
  have hgz' := (ae_restrict_iff' hZ.measurableSet).mp hgz
  have hcircle : ∀ᵐ x : EuclideanPlane ∂volume, x ∉ sphere 0 R :=
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume 0 R)
  have hezero : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball 0 R → ‖Hu.weakGrad x‖^2 = 0 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet,ae_restrict_of_ae hgz',
      ae_restrict_of_ae hcircle] with x hx hg hc hb
    have hnorm : R < ‖x‖ := by
      have hn : R ≤ ‖x‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hb
      have hne : ‖x‖ ≠ R := by simpa only [mem_sphere,dist_zero_right] using hc
      exact lt_of_le_of_ne hn hne.symm
    rw [hg ⟨hx,by simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hnorm⟩]
    simp
  have hrestrict : (volume.restrict Ω).restrict (ball 0 R) = volume.restrict (Ω ∩ ball 0 R) := by
    rw [Measure.restrict_restrict measurableSet_ball,inter_comm]
  calc
    _ = ∫ x in ball 0 R, ‖Hu.weakGrad x‖^2 ∂volume.restrict Ω :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero hezero).symm
    _ = ∫ x in Ω ∩ ball 0 R, ‖Hu.weakGrad x‖^2 := by rw [hrestrict]
    _ = _ := integral_congr_ae ((weakGradient_eq_on_subset hV inter_subset_left Hu Hv heq).mono
      (fun _ hx => congrArg (fun z : EuclideanPlane => ‖z‖^2) hx))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionTestDecomposition ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace OpenPlanePartition
 theorem finite_test_decomposition {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) {φ : EuclideanPlane → ℝ}
    (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∃ F : Finset ι, φ = fun x => ∑ j ∈ F, ρ.weight j x*φ x := by
  classical
  have hK : IsCompact ((Subtype.val : Ω → EuclideanPlane) ⁻¹' tsupport φ) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hs (by simpa only [Subtype.range_coe] using hsub)
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hK
  refine ⟨hfin.toFinset,?_⟩
  funext x
  by_cases hx : φ x = 0
  · simp only [hx,mul_zero,Finset.sum_const_zero]
  · have hxK : x ∈ tsupport φ := subset_tsupport φ hx
    have hxΩ : x ∈ Ω := hsub hxK
    have hin : support (fun j => ρ.weight j x) ⊆ hfin.toFinset := by
      intro j hj
      apply hfin.mem_toFinset.mpr
      exact ⟨⟨x,hxΩ⟩,hj,hxK⟩
    have hw : (∑ᶠ j, ρ.weight j x) = ∑ j ∈ hfin.toFinset, ρ.weight j x :=
      finsum_eq_sum_of_support_subset _ hin
    rw [← Finset.sum_mul,← hw,ρ.sum_one ⟨x,hxΩ⟩,one_mul]
end OpenPlanePartition
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakPartialLocality ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakPartial_test_on_superset {u g : EuclideanPlane → ℝ} {i : Fin 2}
    {V Ω : Set EuclideanPlane} (hVΩ : V ⊆ Ω)
    (hw : DeGiorgi.HasWeakPartialDeriv i g u V)
    {φ : EuclideanPlane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ V) :
    (∫ x in Ω, u x*fderiv ℝ φ x (EuclideanSpace.single i 1)) = -(∫ x in Ω, g x*φ x) := by
  have heq (S : Set EuclideanPlane) (hVS : V ⊆ S) :
      (∫ x in S, u x*fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x, u x*fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
      (fun hh => hx (hVS (hsub (tsupport_fderiv_apply_subset ℝ _ hh)))) ,mul_zero]
  have geq (S : Set EuclideanPlane) (hVS : V ⊆ S) :
      (∫ x in S, g x*φ x) = ∫ x, g x*φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hVS (hsub hh))),mul_zero]
  rw [heq Ω hVΩ,geq Ω hVΩ,← heq V Subset.rfl,← geq V Subset.rfl]
  exact hw φ hφ hs hsub
 theorem weakPartial_test_finite_sum {u g : EuclideanPlane → ℝ} {i : Fin 2}
    {Ω : Set EuclideanPlane} (hu : LocallyIntegrable u (volume.restrict Ω))
    (hg : LocallyIntegrable g (volume.restrict Ω)) {ι : Type*}
    (F : Finset ι) (ψ : ι → EuclideanPlane → ℝ)
    (hψ : ∀ j ∈ F, ContDiff ℝ (⊤ : ℕ∞) (ψ j))
    (hs : ∀ j ∈ F, HasCompactSupport (ψ j))
    (hw : ∀ j ∈ F, (∫ x in Ω, u x*fderiv ℝ (ψ j) x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x*ψ j x)) :
    (∫ x in Ω, u x*fderiv ℝ (fun y => ∑ j ∈ F, ψ j y) x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x*(∑ j ∈ F, ψ j x)) := by
  have hIu (j : ι) (hj : j ∈ F) : Integrable
      (fun x => u x*fderiv ℝ (ψ j) x (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
    simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport
      (((hψ j hj).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hs j hj).fderiv_apply (𝕜 := ℝ) _)
  have hIg (j : ι) (hj : j ∈ F) : Integrable (fun x => g x*ψ j x) (volume.restrict Ω) := by
    simpa only [smul_eq_mul] using hg.integrable_smul_right_of_hasCompactSupport
      (hψ j hj).continuous (hs j hj)
  have hd (x : EuclideanPlane) :
      fderiv ℝ (fun y => ∑ j ∈ F, ψ j y) x (EuclideanSpace.single i 1) =
        ∑ j ∈ F, fderiv ℝ (ψ j) x (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_sum (fun j hj => (hψ j hj).differentiable (by simp) x)]
    simp only [sum_apply]
  simp_rw [hd,Finset.mul_sum]
  rw [integral_finsetSum _ hIu,integral_finsetSum _ hIg]
  calc
    _ = ∑ j ∈ F, -(∫ x in Ω, g x*ψ j x) := Finset.sum_congr rfl hw
    _ = -(∑ j ∈ F, ∫ x in Ω, g x*ψ j x) := Finset.sum_neg_distrib _
 theorem weakPartial_of_local {u g : EuclideanPlane → ℝ} {i : Fin 2}
    {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hg : LocallyIntegrable g (volume.restrict Ω))
    (hloc : ∀ x ∈ Ω, ∃ V : Set EuclideanPlane, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      DeGiorgi.HasWeakPartialDeriv i g u V) :
    DeGiorgi.HasWeakPartialDeriv i g u Ω := by
  classical
  let O : TopologicalSpace.Opens EuclideanPlane := ⟨Ω,hΩ⟩
  choose V hV hxV hVΩ hw using (fun x : O => hloc x x.property)
  obtain ⟨ι,_,ρ,c,hsub⟩ := exists_openPlanePartition O
    (fun x => Subtype.val ⁻¹' V x) (fun x => (hV x).preimage continuous_subtype_val |>.mem_nhds (hxV x))
  intro φ hφ hs hφΩ
  obtain ⟨F,hF⟩ := ρ.finite_test_decomposition hs hφΩ
  let ψ : ι → EuclideanPlane → ℝ := fun j x => ρ.weight j x*φ x
  have hψ (j : ι) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := (ρ.smooth j).mul hφ
  have hsψ (j : ι) : HasCompactSupport (ψ j) := (ρ.compact j).mul_right
  have hψV (j : ι) : tsupport (ψ j) ⊆ V (c j) := by
    apply tsupport_mul_subset_left.trans
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hsub j hx
    exact hp
  have hid (j : ι) : (∫ x in Ω, u x*fderiv ℝ (ψ j) x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x*ψ j x) :=
    weakPartial_test_on_superset (hVΩ (c j)) (hw (c j)) (hψ j) (hsψ j) (hψV j)
  have htest := weakPartial_test_finite_sum hu hg F ψ
    (fun j _ => hψ j) (fun j _ => hsψ j) (fun j _ => hid j)
  change (∫ x in Ω, u x*fderiv ℝ φ x (EuclideanSpace.single i 1)) = -(∫ x in Ω, g x*φ x)
  have hsum : (fun y => ∑ j ∈ F, ψ j y) = φ := hF.symm
  rw [hsum] at htest
  simpa only [congrFun hsum] using htest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PartitionWeakGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem partition_gradient_eq_local
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (V : ι → Set EuclideanPlane)
    (hV : ∀ j, IsOpen (V j)) (hVΩ : ∀ j, V j ⊆ Ω)
    (hsub : ∀ j, tsupport (ρ.weight j) ⊆ V j)
    {u : EuclideanPlane → ℝ} (W : ∀ j, DeGiorgi.MemW1pWitness 2 u (V j))
    (j : ι) (k : Fin 2) :
    (fun x => ∑ᶠ l, ρ.weight l x*(W l).weakGrad x k) =ᵐ[volume.restrict (V j)]
      (fun x => (W j).weakGrad x k) := by
  have hpair (l : ι) : ∀ᵐ x ∂volume, x ∈ V j ∩ V l →
      (W j).weakGrad x = (W l).weakGrad x := by
    apply (ae_restrict_iff' ((hV j).inter (hV l)).measurableSet).mp
    exact weakGradient_eq_on_subset ((hV j).inter (hV l)) inter_subset_left (W j)
      ((W l).restrict ((hV j).inter (hV l)) inter_subset_right) (fun _ _ => rfl)
  have hall := ae_all_iff.mpr hpair
  filter_upwards [ae_restrict_of_ae hall,ae_restrict_mem (hV j).measurableSet] with x hx hxV
  calc
    _ = ∑ᶠ l, ρ.weight l x*(W j).weakGrad x k := by
      apply finsum_congr
      intro l
      by_cases hl : ρ.weight l x = 0
      · simp only [hl,zero_mul]
      · rw [hx l ⟨hxV,hsub l (subset_tsupport (ρ.weight l) hl)⟩]
    _ = (∑ᶠ l, ρ.weight l x)*(W j).weakGrad x k := (finsum_mul _ _).symm
    _ = (W j).weakGrad x k := by rw [ρ.sum_one ⟨x,hVΩ j hxV⟩,one_mul]
 theorem exists_partition_weak_gradient
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*} [Countable ι]
    (ρ : OpenPlanePartition Ω ι) (V : ι → Set EuclideanPlane)
    (hV : ∀ j, IsOpen (V j)) (hVΩ : ∀ j, V j ⊆ Ω)
    (hsub : ∀ j, tsupport (ρ.weight j) ⊆ V j)
    {u : EuclideanPlane → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (W : ∀ j, DeGiorgi.MemW1pWitness 2 u (V j))
    {P : EuclideanPlane → ℝ} (hP : MemLp P 2 (volume.restrict Ω))
    (hbound : ∀ j k, ∀ᵐ x ∂volume.restrict (V j), |(W j).weakGrad x k| ≤ P x) :
    ∃ H : DeGiorgi.MemW1pWitness 2 u Ω,
      ∀ k : Fin 2, ∀ᵐ x ∂volume.restrict Ω, |H.weakGrad x k| ≤ P x := by
  let G : Fin 2 → EuclideanPlane → ℝ := fun k x => ∑ᶠ j, ρ.weight j x*(W j).weakGrad x k
  have hG (k : Fin 2) : MemLp (G k) 2 (volume.restrict Ω) :=
    partition_component_memLp ρ V (fun j => (hV j).measurableSet) hsub
      (fun j x => (W j).weakGrad x k) (fun j => (W j).weakGrad_component_memLp k |>.aestronglyMeasurable)
      hP (fun j => hbound j k)
  have hGbound (k : Fin 2) : ∀ᵐ x ∂volume.restrict Ω, |G k x| ≤ P x :=
    partition_component_bound ρ V (fun j => (hV j).measurableSet) hsub
      (fun j x => (W j).weakGrad x k) P (fun j => hbound j k)
  have hweak (k : Fin 2) : DeGiorgi.HasWeakPartialDeriv k (G k) u Ω := by
    apply weakPartial_of_local Ω.isOpen (hu.locallyIntegrable (by norm_num))
      ((hG k).locallyIntegrable (by norm_num))
    intro x hx
    have hex : ∃ j, ρ.weight j x ≠ 0 := by
      by_contra! hz
      have hone := ρ.sum_one ⟨x,hx⟩
      simp only [hz,finsum_zero] at hone
      exact zero_ne_one hone
    obtain ⟨j,hj⟩ := hex
    refine ⟨V j,hV j,hsub j (subset_tsupport (ρ.weight j) hj),hVΩ j,?_⟩
    exact ((W j).isWeakGrad k).congr_ae Filter.EventuallyEq.rfl
      (partition_gradient_eq_local ρ V hV hVΩ hsub W j k).symm
  let H : DeGiorgi.MemW1pWitness 2 u Ω := {
    memLp := hu
    weakGrad := fun x => WithLp.toLp 2 (fun k => G k x)
    weakGrad_component_memLp := hG
    isWeakGrad := hweak }
  exact ⟨H,hGbound⟩
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalSobolevGluing ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_local_sobolev_gluing {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {u P : EuclideanPlane → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hP : MemLp P 2 (volume.restrict Ω))
    (hloc : ∀ x ∈ Ω, ∃ V : Set EuclideanPlane, IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      ∃ W : DeGiorgi.MemW1pWitness 2 u V, ∀ k : Fin 2,
        ∀ᵐ y ∂volume.restrict V, |W.weakGrad y k| ≤ P y) :
    ∃ H : DeGiorgi.MemW1pWitness 2 u Ω,
      (∀ k : Fin 2, ∀ᵐ x ∂volume.restrict Ω, |H.weakGrad x k| ≤ P x) ∧
      (∫ x in Ω, ‖H.weakGrad x‖^2) ≤ 2*(∫ x in Ω, P x^2) := by
  classical
  let O : TopologicalSpace.Opens EuclideanPlane := ⟨Ω,hΩ⟩
  choose V hV hxV hVΩ W hW using (fun x : O => hloc x x.property)
  obtain ⟨ι,inst,ρ,c,hsub⟩ := exists_openPlanePartition O
    (fun x => Subtype.val ⁻¹' V x) (fun x => (hV x).preimage continuous_subtype_val |>.mem_nhds (hxV x))
  let : Countable ι := inst
  have hsub' (j : ι) : tsupport (ρ.weight j) ⊆ V (c j) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hsub j hx
    exact hp
  obtain ⟨H,hH⟩ := exists_partition_weak_gradient ρ (fun j => V (c j))
    (fun j => hV (c j)) (fun j => hVΩ (c j)) hsub' hu
    (fun j => W (c j)) hP (fun j k => hW (c j) k)
  refine ⟨H,hH,?_⟩
  have hpoint : ∀ᵐ x ∂volume.restrict Ω, ‖H.weakGrad x‖^2 ≤ 2*P x^2 := by
    filter_upwards [hH 0,hH 1] with x hx0 hx1
    rw [plane_norm_sq]
    have hp : 0 ≤ P x := (abs_nonneg _).trans hx0
    have h0 := mul_self_le_mul_self (abs_nonneg _) hx0
    have h1 := mul_self_le_mul_self (abs_nonneg _) hx1
    simp only [← sq, sq_abs] at h0 h1
    nlinarith
  calc
    _ ≤ ∫ x in Ω, 2*P x^2 := integral_mono_ae H.weakGrad_memLp.norm.integrable_sq
      (hP.integrable_sq.const_mul 2) hpoint
    _ = _ := integral_const_mul _ _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceMaskOpenSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem trace_mask_open_sobolev
    {cutoff : ℕ → (ℝ × ℝ) → ℝ} (hs : ∀ j, ContDiff ℝ 1 (cutoff j))
    (hc : ∀ j p, cutoff j p ∈ Icc (0:ℝ) 1)
    {I : ℕ → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (hIf : ∀ j, volume (I j) ≠ ∞)
    (hconv : ∀ j, OrdConnected (I j)) (β : ℕ → ℝ) (hβ : ∀ j, β j ∈ I j)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {b : ℝ × ℝ → ℝ} (hb : ContDiffOn ℝ 1 b Ω)
    (hb2 : MemLp (fderiv ℝ b) 2 (volume.restrict Ω))
    (V : ℕ → Set (ℝ × ℝ)) (hV : ∀ j, IsOpen (V j))
    (hv : ∀ j p, p ∈ V j → cutoff j p = 0 ∧ b p ∈ I j)
    {P : ℝ × ℝ → ℝ} (hPm : Measurable P) (hP0 : ∀ p, 0 ≤ P p) (hP2 : MemLp P 2 volume)
    (hdom : ∀ n, ∀ᵐ p ∂volume,
      ∑ j ∈ Finset.range n, volume.real (I j)*‖fderiv ℝ (cutoff j) p‖ ≤ P p)
    (a : ℝ) (hu : Continuous (fun p => infiniteTracePrimitive cutoff I a p (b p)))
    (hus : HasCompactSupport (fun p => infiniteTracePrimitive cutoff I a p (b p))) :
    ∃ W : DeGiorgi.MemW1pWitness 2
      ((fun p => infiniteTracePrimitive cutoff I a p (b p)) ∘ euclideanPlaneCoordinates)
      (euclideanPlaneCoordinates ⁻¹' (Ω ∪ ⋃ j, V j)),
      ∀ k : Fin 2, ∀ᵐ x ∂volume.restrict (euclideanPlaneCoordinates ⁻¹' (Ω ∪ ⋃ j, V j)),
        |W.weakGrad x k| ≤
          Ω.indicator (fun p => ‖fderiv ℝ b p‖) (euclideanPlaneCoordinates x)+P (euclideanPlaneCoordinates x) := by
  let O := Ω ∪ ⋃ j, V j
  let Q := Ω.indicator (fun p => ‖fderiv ℝ b p‖)
  let U := fun p => infiniteTracePrimitive cutoff I a p (b p)
  have hO : IsOpen O := hΩ.union (isOpen_iUnion hV)
  have hQm : Measurable Q := (measurable_fderiv ℝ b).norm.indicator hΩ.measurableSet
  have hQ0 (p : ℝ × ℝ) : 0 ≤ Q p := indicator_nonneg (fun _ _ => norm_nonneg _) p
  have hQ2 : MemLp Q 2 volume := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hb2.norm
  have hEopen : IsOpen (euclideanPlaneCoordinates ⁻¹' O) := hO.preimage euclideanPlaneCoordinates.continuous
  have hUE : MemLp (U ∘ euclideanPlaneCoordinates) 2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' O)) :=
    ((hu.comp euclideanPlaneCoordinates.continuous).memLp_of_hasCompactSupport
      (hus.comp_homeomorph euclideanPlaneCoordinates.toHomeomorph)).restrict _
  have hPE : MemLp (fun x => Q (euclideanPlaneCoordinates x)+P (euclideanPlaneCoordinates x))
      2 (volume.restrict (euclideanPlaneCoordinates ⁻¹' O)) :=
    ((hQ2.add hP2).comp_measurePreserving euclideanPlaneCoordinates_measurePreserving).restrict _
  have hloc : ∀ x ∈ euclideanPlaneCoordinates ⁻¹' O, ∃ T : Set EuclideanPlane,
      IsOpen T ∧ x ∈ T ∧ T ⊆ euclideanPlaneCoordinates ⁻¹' O ∧
      ∃ W : DeGiorgi.MemW1pWitness 2 (U ∘ euclideanPlaneCoordinates) T,
        ∀ k : Fin 2, ∀ᵐ y ∂volume.restrict T,
          |W.weakGrad y k| ≤ Q (euclideanPlaneCoordinates y)+P (euclideanPlaneCoordinates y) := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨a₁,a₂,b₁,b₂,ha,hb',hxp,hbox⟩ := exists_closed_rectangle_inside_open hΩ hx
      let T := euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)
      have hT : IsOpen T := (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
      have hTΩ : ∀ y ∈ T, euclideanPlaneCoordinates y ∈ Ω :=
        fun y hy => hbox ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
      obtain ⟨W,hW⟩ := local_masked_scalar_rectangle_sobolev hs hc hI hIf hΩ hb hPm hP0
        ha.le hb'.le hbox (hP2.restrict _) (fun n => ae_restrict_of_ae (hdom n)) a
      refine ⟨T,hT,hxp,(fun y hy => Or.inl (hTΩ y hy)),W,?_⟩
      intro k
      filter_upwards [hW k,ae_restrict_mem hT.measurableSet] with y hy hyT
      simpa only [Q,indicator_of_mem (hTΩ y hyT)] using hy
    · obtain ⟨j,hxj⟩ := mem_iUnion.mp hx
      obtain ⟨a₁,a₂,b₁,b₂,ha,hb',hxp,hbox⟩ := exists_closed_rectangle_inside_open (hV j) hxj
      let T := euclideanPlaneCoordinates ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo b₁ b₂)
      have hT : IsOpen T := (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
      have hTV : ∀ y ∈ T, euclideanPlaneCoordinates y ∈ V j :=
        fun y hy => hbox ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
      obtain ⟨W,hW⟩ := plateau_mask_rectangle_sobolev hs hc hI hIf hPm hP0
        ha.le hb'.le (hP2.restrict _) (fun n => ae_restrict_of_ae (hdom n))
        (hconv j) (hβ j) (fun p hp => hv j p (hbox ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hp))) a
      refine ⟨T,hT,hxp,(fun y hy => Or.inr (mem_iUnion.mpr ⟨j,hTV y hy⟩)),W,?_⟩
      intro k
      filter_upwards [hW k] with y hy
      exact hy.trans (le_add_of_nonneg_left (hQ0 _))
  obtain ⟨W,hW,_⟩ := exists_local_sobolev_gluing hEopen hUE hPE hloc
  exact ⟨W,hW⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedRealMaskSobolev ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} {D : MatchedConformalEnds G f}
variable [Encodable D.IndexedMatchedPair]
 public def realPlaneDomain (G : Set Sphere) : Set (ℝ × ℝ) :=
  {p | (Complex.equivRealProdCLM.symm p : Sphere) ∈ G}
 theorem realPlaneDomain_open {G : Set Sphere} (hG : IsOpen G) : IsOpen (realPlaneDomain G) :=
  hG.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
omit [Encodable D.IndexedMatchedPair] in
 theorem physical_maskDomain (W : D.IndexedMatchedPair → Set ℂ) :
    physicalPlaneDomain (maskDomain G W) = euclideanPlaneCoordinates ⁻¹'
      (realPlaneDomain G ∪ ⋃ j, Complex.equivRealProdCLM.symm ⁻¹' W j) := by
  ext x
  change ((complexPlaneCoordinates x : Sphere) ∈ G ∨
    (complexPlaneCoordinates x : Sphere) ∈ ⋃ j, ((↑) : ℂ → Sphere) '' W j) ↔ _
  simp only [mem_preimage,mem_union,mem_iUnion,realPlaneDomain,mem_ofPred_eq]
  constructor
  · rintro (h | ⟨j,z,hz,he⟩)
    · exact Or.inl h
    · have hzx : z = complexPlaneCoordinates x := OnePoint.coe_injective he
      exact Or.inr ⟨j,by simpa only [hzx,complexPlaneCoordinates,ContinuousLinearEquiv.trans_apply] using hz⟩
  · rintro (h | ⟨j,hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j,complexPlaneCoordinates x,hj,rfl⟩
 theorem MatchedRealMask.sobolev
    {E : D.MatchedRoundDisks} {hG : IsOpen G} {hf : IsConformalEquivalence f G (f '' G)}
    {φ : Sphere → ℝ} {L : ℝ≥0} {m : ℕ} (M : MatchedRealMask E hG hf φ L m)
    (hb : ContDiffOn ℝ 1 (D.realSelectedScalar hG hf φ) (realPlaneDomain G))
    (hb2 : MemLp (fderiv ℝ (D.realSelectedScalar hG hf φ)) 2 (volume.restrict (realPlaneDomain G))) :
    Nonempty (DeGiorgi.MemW1pWitness 2
      (D.realMaskValue E hG hf φ L M.cutoff ∘ euclideanPlaneCoordinates)
      (physicalPlaneDomain (maskDomain G M.neighborhood))) := by
  let V : ℕ → Set (ℝ × ℝ) := traceEnumeration (fun j => Complex.equivRealProdCLM.symm ⁻¹' M.neighborhood j) ∅
  have hVo (n : ℕ) : IsOpen (V n) := by
    by_cases hn : n ∈ Set.range (Encodable.encode : D.IndexedMatchedPair → ℕ)
    · obtain ⟨j,rfl⟩ := hn
      dsimp only [V]
      rw [traceEnumeration_encode]
      exact (M.neighborhood_open j).preimage Complex.equivRealProdCLM.symm.continuous
    · dsimp only [V]
      rw [traceEnumeration_missing _ _ hn]
      exact isOpen_empty
  have hVz (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ V n) : M.cutoff n p = 0 ∧
      D.realSelectedScalar hG hf φ p ∈ E.traceInterval hG hf φ L n := by
    by_cases hn : n ∈ Set.range (Encodable.encode : D.IndexedMatchedPair → ℕ)
    · obtain ⟨j,rfl⟩ := hn
      dsimp only [V] at hp
      rw [traceEnumeration_encode] at hp
      simpa only [ContinuousLinearEquiv.apply_symm_apply,realSelectedScalar] using
        M.neighborhood_zero j (Complex.equivRealProdCLM.symm p) hp
    · dsimp only [V] at hp
      rw [traceEnumeration_missing _ _ hn] at hp
      exact hp.elim
  obtain ⟨H,_⟩ := trace_mask_open_sobolev M.smooth M.unit
    (fun _ => measurableSet_Ioo) (fun _ => by simp)
    (fun _ => ordConnected_Ioo) (E.traceScalarCenter hG hf φ)
    (fun j => ⟨sub_lt_self _ (E.traceWidth_pos L j),lt_add_of_pos_right _ (E.traceWidth_pos L j)⟩)
    (realPlaneDomain_open hG) hb hb2 V hVo hVz
    M.density_measurable M.density_nonneg M.density_memLp
    (fun n => M.pays.mono (fun _ h => h n)) 0 M.continuous M.compact
  have he : physicalPlaneDomain (maskDomain G M.neighborhood) =
      euclideanPlaneCoordinates ⁻¹' (realPlaneDomain G ∪ ⋃ j, V j) := by
    dsimp only [V]
    rw [traceEnumeration_iUnion]
    exact physical_maskDomain M.neighborhood
  rw [he]
  exact ⟨H⟩
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrincipalMobiusIdentity ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principal_mobius_identity (M : Mobius)
    (hnorm : IsPrincipalNormalized (fun p : Sphere => M • p)) :
    ∀ p : Sphere, M • p = p := by
  have hc : M 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hnorm.1
  have hd : M 1 1 ≠ 0 := by
    intro hd
    apply M.det_ne_zero
    simp [Matrix.det_fin_two,hc,hd]
  have hfinite (z : ℂ) : M • (z : Sphere) =
      (((M 0 0 * z + M 0 1) / M 1 1 : ℂ) : Sphere) := by
    rw [OnePoint.smul_some_eq_ite]
    simp only [hc,zero_mul,zero_add,if_neg hd]
  let R : ℂ → ℂ := fun z => (M 0 0 * z + M 0 1) / M 1 1 - z
  have hR : Differentiable ℂ R := by
    dsimp only [R]
    fun_prop
  have ht : Tendsto R (Filter.cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hh := principal_remainder_tendsto_zero hnorm.2
    simpa only [hfinite,finiteCoord_coe] using hh
  have hzero := hR.eq_const_of_tendsto_cocompact ht
  intro p
  cases p using OnePoint.rec with
  | infty => exact hnorm.1
  | coe z =>
    rw [hfinite]
    apply congrArg ((↑) : ℂ → Sphere)
    have hz : R z = 0 := congrFun hzero z
    exact sub_eq_zero.mp hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundedSphereHomotopy ===
section
open Set Function Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace CircleDomainRigidity
 public def straightSphereHomotopy (F : ℂ → ℂ) (t : unitInterval × Sphere) : Sphere :=
  extendAtInfinity (fun z => z+(t.1:ℝ) • (F z-z)) t.2
 theorem continuous_straightSphereHomotopy {F : ℂ → ℂ} (hF : Continuous F)
    {C : ℝ} (_hC : 0 ≤ C) (hbound : ∀ z, ‖F z-z‖ ≤ C) :
    Continuous (straightSphereHomotopy F) := by
  have hdiff (s : unitInterval) (z : ℂ) : ‖(z+(s:ℝ) • (F z-z))-z‖ ≤ C := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact (mul_le_mul s.property.2 (hbound z) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
  rw [continuous_iff_continuousAt]
  rintro ⟨s,p⟩
  cases p using OnePoint.rec with
  | coe z =>
    have hc : ContinuousAt finiteCoord (z : Sphere) :=
      (continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds (by simp))
    have hsnd : ContinuousAt (fun t : unitInterval × Sphere => t.2) (s,(z : Sphere)) :=
      continuous_snd.continuousAt
    have hcoord : ContinuousAt (fun t : unitInterval × Sphere => finiteCoord t.2)
        (s,(z : Sphere)) := hc.comp_of_eq hsnd rfl
    have hg : ContinuousAt (fun t : unitInterval × Sphere =>
        (finiteCoord t.2+(t.1:ℝ) • (F (finiteCoord t.2)-finiteCoord t.2) : ℂ)) (s,(z:Sphere)) :=
      hcoord.add
        ((continuous_subtype_val.comp continuous_fst).continuousAt.smul
          ((hF.continuousAt.comp hcoord).sub
            hcoord))
    apply (OnePoint.continuous_coe.continuousAt.comp hg).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show (z:Sphere) ∉ {OnePoint.infty} by simp))] with t ht
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp ht
    simp only [straightSphereHomotopy,Function.comp_apply]
    rw [← hw]
    simp only [extendAtInfinity_coe,finiteCoord_coe]
  | infty =>
    change Tendsto (straightSphereHomotopy F) (𝓝 (s,OnePoint.infty)) (𝓝 OnePoint.infty)
    apply _root_.tendsto_nhds.mpr
    intro O hO hOO
    have hK := ((OnePoint.isOpen_iff_of_mem hOO).mp hO).2
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    let B := ((↑) : ℂ → Sphere) '' closedBall 0 (R+C)
    have hB : IsClosed B :=
      (OnePoint.isClosed_image_coe).mpr ⟨isClosed_closedBall,isCompact_closedBall _ _⟩
    have hBinf : OnePoint.infty ∉ B := OnePoint.infty_notMem_image_coe
    filter_upwards [continuous_snd.continuousAt.eventually
      (hB.isOpen_compl.mem_nhds hBinf)] with t ht
    change straightSphereHomotopy F t ∈ O
    cases hp : t.2 using OnePoint.rec with
    | infty => simpa only [straightSphereHomotopy,hp,extendAtInfinity_infty] using hOO
    | coe z =>
      have hz : R+C < ‖z‖ := by
        have hn : z ∉ closedBall 0 (R+C) := by
          intro hz
          exact ht ⟨z,hz,hp.symm⟩
        simpa only [mem_closedBall_zero_iff,not_le] using hn
      change extendAtInfinity (fun z => z+(t.1:ℝ) • (F z-z)) t.2 ∈ O
      rw [hp,extendAtInfinity_coe]
      by_contra hn
      have hsmall : ‖z+(t.1:ℝ) • (F z-z)‖ ≤ R := hR _ hn
      have htriangle := norm_le_norm_sub_add z (z+(t.1:ℝ) • (F z-z))
      rw [norm_sub_rev] at htriangle
      have hd := hdiff t.1 z
      linarith
 theorem homotopic_id_of_bounded_displacement {F : ℂ → ℂ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, ‖F z-z‖ ≤ C)
    (hExt : Continuous (extendAtInfinity F)) :
    ContinuousMap.Homotopic (⟨extendAtInfinity F,hExt⟩ : C(Sphere,Sphere)) (ContinuousMap.id Sphere) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨{
    toFun := straightSphereHomotopy F
    continuous_toFun := continuous_straightSphereHomotopy hF hC hbound
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    cases x using OnePoint.rec <;> simp [straightSphereHomotopy,extendAtInfinity]
  · intro x
    cases x using OnePoint.rec <;> simp [straightSphereHomotopy,extendAtInfinity]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrincipalHomeomorphOrientation ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principal_homeomorph_orientation (H : Sphere ≃ₜ Sphere)
    (hnorm : IsPrincipalNormalized H) : OrientationPreserving H := by
  let F := fun z : ℂ => finiteCoord (H (z : Sphere))
  have hfinite (z : ℂ) : H (z : Sphere) ≠ OnePoint.infty := by
    intro he
    have hh : (z : Sphere) = OnePoint.infty := H.injective (he.trans hnorm.1.symm)
    exact OnePoint.coe_ne_infty z hh
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    have hc : ContinuousAt finiteCoord (H (z : Sphere)) :=
      (continuousOn_finiteCoord_of_avoids_infty (S := {OnePoint.infty}ᶜ) (by simp)).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds (hfinite z))
    have hh : ContinuousAt (fun z : ℂ => H (z : Sphere)) z :=
      (H.continuous.comp OnePoint.continuous_coe).continuousAt
    exact hc.comp_of_eq hh rfl
  have hzero := principal_remainder_tendsto_zero hnorm.2
  have hsmall : ∀ᶠ z in Filter.cocompact ℂ, ‖F z-z‖ ≤ 1 := by
    rw [← Metric.cobounded_eq_cocompact]
    have hn := hzero.norm
    simp only [norm_zero] at hn
    exact (hn.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).mono (fun _ h => h.le)
  obtain ⟨K,hK,hKout⟩ := Filter.mem_cocompact.mp hsmall
  obtain ⟨R,hR⟩ := (hK.image (hF.sub continuous_id)).isBounded.exists_norm_le
  have hbound (z : ℂ) : ‖F z-z‖ ≤ max R 1 := by
    by_cases hz : z ∈ K
    · exact (hR _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · exact (hKout hz).trans (le_max_right _ _)
  have hExt : extendAtInfinity F = H := by
    funext p
    cases p using OnePoint.rec with
    | infty => exact hnorm.1.symm
    | coe z => exact CannonMobius.coe_coordinate (hfinite z)
  have hh := homotopic_id_of_bounded_displacement hF
    (show (0:ℝ) ≤ max R 1 by exact zero_le_one.trans (le_max_right _ _)) hbound
    (hExt.symm ▸ H.continuous)
  unfold OrientationPreserving
  simpa only [hExt] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalEqOn ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem IsConformalAt.congr_of_eventuallyEq {f g : Sphere → Sphere} {p : Sphere}
    (hf : IsConformalAt f p) (he : g =ᶠ[𝓝 p] f) : IsConformalAt g p := by
  have hp : g p = f p := he.eq_of_nhds
  refine ⟨hf.1.congr_of_eventuallyEq he, hf.2.choose, hf.2.choose_spec.1, ?_⟩
  apply hf.2.choose_spec.2.congr_of_eventuallyEq
  have hc : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
    simpa only [chartSymm_chart_self] using
      (continuous_chartSymm p).tendsto (chart p p)
  filter_upwards [hc.eventually he] with z hz
  rw [hp,hz]
 theorem IsConformalOn.congr_eqOn {G : Set Sphere} {f g : Sphere → Sphere}
    (hf : IsConformalOn f G) (hG : IsOpen G) (he : EqOn g f G) : IsConformalOn g G := by
  intro p hp
  apply (hf p hp).congr_of_eventuallyEq
  filter_upwards [hG.mem_nhds hp] with x hx
  exact he hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RemovableNormalizedExtension ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem principal_normalized_extension {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) {f g : Sphere → Sphere}
    (hf : IsPrincipalNormalized f) (he : EqOn g f G) : IsPrincipalNormalized g := by
  refine ⟨(he hinf).trans hf.1, ?_⟩
  apply hf.2.congr' _ EventuallyEq.rfl
  have hm := OnePoint.tendsto_coe_infty (hG.mem_nhds hinf)
  change {z : ℂ | (z : Sphere) ∈ G} ∈ Filter.coclosedCompact ℂ at hm
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hm
  filter_upwards [hm] with z hz
  rw [he hz]
 theorem removable_normalized_extension_eq_id {G : Set Sphere}
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hrem : IsConformallyRemovable Gᶜ) {f : Sphere → Sphere}
    (hf : IsConformalOn f G) (hnorm : IsPrincipalNormalized f)
    (H : Sphere ≃ₜ Sphere) (he : EqOn H f G) : ∀ p, H p = p := by
  have hH := principal_normalized_extension hG hinf hnorm he
  have hconf : IsConformalOn H Gᶜᶜ := by
    rw [compl_compl]
    exact hf.congr_eqOn hG he
  obtain ⟨M,hM⟩ := hrem.2 H (principal_homeomorph_orientation H hH) hconf
  have hn : IsPrincipalNormalized (fun p : Sphere => M • p) := by
    have heq : (fun p : Sphere => M • p) = H := funext (fun p => (hM p).symm)
    rw [heq]
    exact hH
  exact fun p => (hM p).trans (principal_mobius_identity M hn p)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.RemovableAreaZero ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 private theorem weak_coordinate_one (i : Fin 2) (R : ℝ) :
    DeGiorgi.HasWeakPartialDeriv i (fun _ : EuclideanPlane => (1 : ℝ))
      (fun x => x i) (ball 0 R) := by
  let L : EuclideanPlane →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hL : (fun x : EuclideanPlane => x i) = L := rfl
  have hh := weakPartial_of_smooth_on (U := ball 0 R) isOpen_ball L.contDiff.contDiffOn i
  have hd : (fun x => fderiv ℝ L x (EuclideanSpace.single i 1)) =
      (fun _ : EuclideanPlane => (1 : ℝ)) := by
    funext x
    rw [L.fderiv]
    simp [L]
  rw [hd] at hh
  simpa only [hL] using hh
 theorem removable_physical_compact_volume_zero
    (hprincipal : PrincipalRealBeltrami) {K : Set EuclideanPlane}
    (hK : IsCompact K) (hrem : IsConformallyRemovable (planeSphere '' K)) :
    volume K = 0 := by
  obtain ⟨φ,D,ht,hsys,hh,hbig⟩ := exists_principal_conductivity_holomorphic hprincipal hK 2 (by omega)
  let G := (planeSphere '' K)ᶜ
  have hG : IsOpen G := (hK.image continuous_planeSphere).isClosed.isOpen_compl
  have hinf : OnePoint.infty ∈ G := by
    rintro ⟨x,hx,he⟩
    exact OnePoint.coe_ne_infty (complexPlaneCoordinates x) he
  have hsets : (((↑) : ℂ → Sphere) '' (complexPlaneCoordinates '' K)ᶜ ∪ {OnePoint.infty}) = G := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp [G,planeSphere]
    | coe z => simp [G,planeSphere]
  have hconf : IsConformalOn φ.onePointCongr G := by
    rw [← hsets]
    exact holomorphicHomeomorph_conformal φ
      (hK.image complexPlaneCoordinates.continuous).isClosed.isOpen_compl hh hbig
  have hext : (φ.onePointCongr : Sphere → Sphere) = extendAtInfinity φ := by
    funext p
    cases p using OnePoint.rec <;> rfl
  have hnorm : IsPrincipalNormalized φ.onePointCongr := by
    rw [hext]
    exact isPrincipalNormalized_extendAtInfinity hbig
  have hid := removable_normalized_extension_eq_id hG hinf
    (by simpa only [G,compl_compl] using hrem) hconf hnorm φ.onePointCongr
    (fun _ _ => rfl)
  have hφ (z : ℂ) : φ z = z := OnePoint.coe_injective (hid (z : Sphere))
  obtain ⟨R,hKR⟩ := hK.isBounded.subset_ball (0 : EuclideanPlane)
  let : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanPlane) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  have hwR : DeGiorgi.HasWeakPartialDeriv (0 : Fin 2)
      (fun x => D.realGradient x 0) (fun x : EuclideanPlane => x 0) (ball 0 R) := by
    simpa only [hφ,complexPlaneCoordinates_apply] using
      weakPartial_restrict_from_univ (D.real_weak 0) (ball 0 R)
  have hwI : DeGiorgi.HasWeakPartialDeriv (1 : Fin 2)
      (fun x => D.imagGradient x 1) (fun x : EuclideanPlane => x 1) (ball 0 R) := by
    simpa only [hφ,complexPlaneCoordinates_apply] using
      weakPartial_restrict_from_univ (D.imag_weak 1) (ball 0 R)
  have hr : (fun x => D.realGradient x 0) =ᵐ[volume.restrict (ball 0 R)] fun _ => 1 :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq isOpen_ball hwR (weak_coordinate_one 0 R)
      ((D.real_memLp R 0).locallyIntegrable (by norm_num)) (locallyIntegrable_const 1)
  have hi : (fun x => D.imagGradient x 1) =ᵐ[volume.restrict (ball 0 R)] fun _ => 1 :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq isOpen_ball hwI (weak_coordinate_one 1 R)
      ((D.imag_memLp R 1).locallyIntegrable (by norm_num)) (locallyIntegrable_const 1)
  have hnull : ∀ᵐ x ∂volume, x ∉ K := by
    have hr' := (ae_restrict_iff' measurableSet_ball).mp hr
    have hi' := (ae_restrict_iff' measurableSet_ball).mp hi
    filter_upwards [hsys,hr',hi'] with x hx hxr hxi hxK
    have he := hx.1
    rw [hxr (hKR hxK),hxi (hKR hxK)] at he
    have hv : conductivityValue K 2 x = 2 := by simp [conductivityValue,hxK]
    rw [hv] at he
    norm_num at he
  simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.mp hnull)
 theorem removable_complement_volume_zero
    (hprincipal : PrincipalRealBeltrami) {G : Set Sphere}
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hrem : IsConformallyRemovable Gᶜ) :
    volume (physicalPlaneDomain G)ᶜ = 0 := by
  have hno : OnePoint.infty ∉ Gᶜ := fun h => h hinf
  have hK := hG.isClosed_compl.isCompact.image_of_continuousOn
    (continuousOn_finiteCoord_of_avoids_infty hno)
  have heq : complexPlaneCoordinates.symm '' (finiteCoord '' Gᶜ) =
      (physicalPlaneDomain G)ᶜ := by
    ext x
    constructor
    · rintro ⟨z,⟨p,hp,rfl⟩,rfl⟩
      change (complexPlaneCoordinates (complexPlaneCoordinates.symm (finiteCoord p)) : Sphere) ∉ G
      rw [complexPlaneCoordinates.apply_symm_apply]
      have hc : ((finiteCoord p : ℂ) : Sphere) = p :=
        CannonMobius.coe_coordinate (fun he => hno (he ▸ hp))
      rwa [hc]
    · intro hx
      exact ⟨complexPlaneCoordinates x,⟨planeSphere x,hx,rfl⟩,
        complexPlaneCoordinates.symm_apply_apply x⟩
  have hcompact : IsCompact (physicalPlaneDomain G)ᶜ := by
    rw [← heq]
    exact hK.image complexPlaneCoordinates.symm.continuous
  have himage : planeSphere '' (physicalPlaneDomain G)ᶜ = Gᶜ := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hp
      obtain ⟨x,rfl⟩ := exists_planeSphere_eq (fun he => hno (he ▸ hp))
      exact ⟨x,hp,rfl⟩
  apply removable_physical_compact_volume_zero hprincipal hcompact
  rwa [himage]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BarrierDifferentialError ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem composition_covector_error
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A H : E →L[ℝ] F) (P Q : F →L[ℝ] ℝ) :
    ‖P.comp A-Q.comp H‖ ≤ ‖P‖*‖A-H‖+‖P-Q‖*‖H‖ := by
  have he : P.comp A-Q.comp H = P.comp (A-H)+(P-Q).comp H := by
    ext x
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (P.opNorm_comp_le _) ((P-Q).opNorm_comp_le _))
 theorem barrier_differential_error
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} (S : Set X) (A H : X → F)
    (DA DH : X → E →L[ℝ] F) (Φ : F → ℝ)
    {M₁ M₂ e : ℝ} (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ e)
    (hbound : ∀ y, ‖fderiv ℝ Φ y‖ ≤ M₁)
    (hlip : ∀ y z, ‖fderiv ℝ Φ y-fderiv ℝ Φ z‖ ≤ M₂*‖y-z‖)
    (hclose : ∀ x ∉ S, ‖A x-H x‖ ≤ e) (x : X) :
    ‖(fderiv ℝ Φ (A x)).comp (DA x)-(fderiv ℝ Φ (H x)).comp (DH x)‖ ≤
      M₁*‖DA x-DH x‖+M₂*e*‖DH x‖+2*M₁*S.indicator (fun _ => ‖DH x‖) x := by
  have hbase := composition_covector_error (DA x) (DH x)
    (fderiv ℝ Φ (A x)) (fderiv ℝ Φ (H x))
  have hfirst : ‖fderiv ℝ Φ (A x)‖*‖DA x-DH x‖ ≤ M₁*‖DA x-DH x‖ :=
    mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have hd : ‖fderiv ℝ Φ (A x)-fderiv ℝ Φ (H x)‖ ≤ 2*M₁ := by
      exact (norm_sub_le _ _).trans (by linarith [hbound (A x), hbound (H x)])
    have hb := mul_le_mul_of_nonneg_right hd (norm_nonneg (DH x))
    have hz : 0 ≤ M₂*e*‖DH x‖ := mul_nonneg (mul_nonneg hM₂ he) (norm_nonneg _)
    linarith
  · rw [indicator_of_notMem hx, mul_zero, add_zero]
    have hd : ‖fderiv ℝ Φ (A x)-fderiv ℝ Φ (H x)‖ ≤ M₂*e :=
      (hlip _ _).trans (mul_le_mul_of_nonneg_left (hclose x hx) hM₂)
    have hb := mul_le_mul_of_nonneg_right hd (norm_nonneg (DH x))
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.L2ThreeTermBound ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem real_l2_add_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (fun x => f x+g x) 2 μ).toReal ≤
      (eLpNorm f 2 μ).toReal+(eLpNorm g 2 μ).toReal := by
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (f := f) (g := g) hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [show (fun x => f x+g x) = f+g from rfl]
  rw [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hh
  exact hh
 theorem real_l2_nonneg_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (eLpNorm (fun x => a*f x) 2 μ).toReal = a*(eLpNorm f 2 μ).toReal := by
  have hh : eLpNorm (fun x => a*f x) 2 μ = ENNReal.ofReal a*eLpNorm f 2 μ := by
    change eLpNorm (a • f) 2 μ = _
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg ha] using eLpNorm_const_smul a f 2 μ
  rw [hh, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
 theorem l2_three_term_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {F : X → E} {g h k : X → ℝ}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : AEStronglyMeasurable F μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) (hk : MemLp k 2 μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x) (hk0 : ∀ᵐ x ∂μ, 0 ≤ k x)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ a*g x+b*h x+c*k x) :
    MemLp F 2 μ ∧ (eLpNorm F 2 μ).toReal ≤
      a*(eLpNorm g 2 μ).toReal+b*(eLpNorm h 2 μ).toReal+c*(eLpNorm k 2 μ).toReal := by
  let v := fun x => a*g x+b*h x+c*k x
  have hv : MemLp v 2 μ := ((hg.const_mul a).add (hh.const_mul b)).add (hk.const_mul c)
  have hnorm : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖v x‖ := by
    filter_upwards [hbound, hg0, hh0, hk0] with x hx hxg hxh hxk
    simpa only [v, Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg (add_nonneg (mul_nonneg ha hxg) (mul_nonneg hb hxh)) (mul_nonneg hc hxk))] using hx
  refine ⟨hv.of_le hF hnorm, ?_⟩
  have h₀ := ENNReal.toReal_mono hv.eLpNorm_lt_top.ne (eLpNorm_mono_ae hnorm)
  have h₁ := real_l2_add_bound ((hg.const_mul a).add (hh.const_mul b)) (hk.const_mul c)
  have h₂ := real_l2_add_bound (hg.const_mul a) (hh.const_mul b)
  rw [real_l2_nonneg_scale μ k hc] at h₁
  rw [real_l2_nonneg_scale μ g ha, real_l2_nonneg_scale μ h hb] at h₂
  simp only [Pi.add_apply] at h₁
  exact h₀.trans (h₁.trans (add_le_add h₂ le_rfl))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BarrierL2Error ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem barrier_L2_error
    {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X]
    {μ : Measure X} (S : Set X) (hS : MeasurableSet S)
    (A H : X → F) (DA DH : X → E →L[ℝ] F) (Φ : F → ℝ)
    {M₁ M₂ e : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ e)
    (hbound : ∀ y, ‖fderiv ℝ Φ y‖ ≤ M₁)
    (hlip : ∀ y z, ‖fderiv ℝ Φ y-fderiv ℝ Φ z‖ ≤ M₂*‖y-z‖)
    (hclose : ∀ x ∉ S, ‖A x-H x‖ ≤ e)
    (hD : AEStronglyMeasurable (fun x =>
      (fderiv ℝ Φ (A x)).comp (DA x)-(fderiv ℝ Φ (H x)).comp (DH x)) μ)
    (herror : MemLp (fun x => DA x-DH x) 2 μ) (hH : MemLp DH 2 μ) :
    let D := fun x => (fderiv ℝ Φ (A x)).comp (DA x)-(fderiv ℝ Φ (H x)).comp (DH x)
    MemLp D 2 μ ∧ (eLpNorm D 2 μ).toReal ≤
      M₁*(eLpNorm (fun x => ‖DA x-DH x‖) 2 μ).toReal +
      (M₂*e)*(eLpNorm (fun x => ‖DH x‖) 2 μ).toReal +
      (2*M₁)*(eLpNorm (S.indicator (fun x => ‖DH x‖)) 2 μ).toReal := by
  apply l2_three_term_bound hM₁ (mul_nonneg hM₂ he) (mul_nonneg (by norm_num) hM₁)
    hD herror.norm hH.norm (hH.norm.indicator hS)
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun _ => norm_nonneg _))
  · exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simpa only [indicator_of_mem hx] using norm_nonneg (DH x)
      · simp only [indicator_of_notMem hx, le_refl]
  · exact Eventually.of_forall fun x => by
      have h := barrier_differential_error S A H DA DH Φ hM₁ hM₂ he hbound hlip hclose x
      by_cases hx : x ∈ S
      · simpa only [indicator_of_mem hx, mul_assoc] using h
      · simpa only [indicator_of_notMem hx, mul_assoc] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactPairChainRule ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem compact_pair_weak_chain
    {u v : EuclideanPlane → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hsu : HasCompactSupport u) (hsv : HasCompactSupport v)
    (Wu : DeGiorgi.MemW1pWitness 2 u univ) (Wv : DeGiorgi.MemW1pWitness 2 v univ)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (0 : Fin 2) 1)*Wu.weakGrad x i+
        fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (1 : Fin 2) 1)*Wv.weakGrad x i)
      (fun x => Φ (planePair (u x) (v x))) univ := by
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using Wu.memLp
  have hvL : MemLp v 2 volume := by simpa only [Measure.restrict_univ] using Wv.memLp
  have hGu : MemLp (fun x => Wu.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using Wu.weakGrad_component_memLp i
  have hGv : MemLp (fun x => Wv.weakGrad x i) 2 volume := by
    simpa only [Measure.restrict_univ] using Wv.weakGrad_component_memLp i
  let a := planarMollification u
  let b := planarMollification v
  let P := fun x => planePair (u x) (v x)
  let Pn := fun n x => planePair (a n x) (b n x)
  let k := fun (j : Fin 2) y => fderiv ℝ Φ y (EuclideanSpace.single j 1)
  have hkc (j : Fin 2) : Continuous (k j) :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hkb (j : Fin 2) (y : EuclideanPlane) : ‖k j y‖ ≤ C := by
    have h := (fderiv ℝ Φ y).le_opNorm (EuclideanSpace.single j 1)
    have h' : ‖k j y‖ ≤ ‖fderiv ℝ Φ y‖ := by
      simpa only [PiLp.norm_single, norm_one, mul_one] using h
    exact h'.trans (hΦd y)
  have has (n : ℕ) : ContDiff ℝ 1 (a n) :=
    (planarMollification_smooth (huL.locallyIntegrable (by norm_num)) n).of_le (by simp)
  have hbs (n : ℕ) : ContDiff ℝ 1 (b n) :=
    (planarMollification_smooth (hvL.locallyIntegrable (by norm_num)) n).of_le (by simp)
  have hPs (n : ℕ) : ContDiff ℝ 1 (Pn n) := contDiff_planePair (has n) (hbs n)
  have hPt (x : EuclideanPlane) : Tendsto (fun n => Pn n x) atTop (𝓝 (P x)) :=
    ((planarMollification_tendsto_of_continuous hu x).smul tendsto_const_nhds).add
      ((planarMollification_tendsto_of_continuous hv x).smul tendsto_const_nhds)
  intro φ hφ hs hsub
  let e : EuclideanPlane := EuclideanSpace.single i 1
  have hdc : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : HasCompactSupport (fun x => fderiv ℝ φ x e) := hs.fderiv_apply (𝕜 := ℝ) e
  have hφL : MemLp φ 2 (volume : Measure EuclideanPlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hs
  have hleft := tendsto_integral_of_dominated_convergence (μ := (volume : Measure EuclideanPlane))
    (F := fun n x => Φ (Pn n x)*fderiv ℝ φ x e)
    (f := fun x => Φ (P x)*fderiv ℝ φ x e)
    (fun x => B*‖fderiv ℝ φ x e‖)
    (fun n => ((hΦ.comp (hPs n)).continuous.aestronglyMeasurable).mul hdc.aestronglyMeasurable)
    ((hdc.integrable_of_hasCompactSupport hds).norm.const_mul B)
    (fun n => Eventually.of_forall (fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hΦb _) (norm_nonneg _)))
    (Eventually.of_forall (fun x => ((hΦ.continuous.tendsto _).comp (hPt x)).mul_const _))
  have hrightu := tendsto_integral_bounded_mul_L2
    (g := fun n x => fderiv ℝ (a n) x e) (G := fun x => Wu.weakGrad x i)
    (h := fun n x => k 0 (Pn n x)) (H := fun x => k 0 (P x)) (φ := φ)
    (fun n => planarMollification_partial_memLp Wu hsu n i) hGu hφL
    (planarMollification_tendsto_gradient_L2 Wu i)
    (fun n => ((hkc 0).comp (hPs n).continuous).aestronglyMeasurable)
    hC (fun n => Eventually.of_forall (fun x => hkb 0 _))
    (Eventually.of_forall (fun x => ((hkc 0).tendsto _).comp (hPt x)))
  have hrightv := tendsto_integral_bounded_mul_L2
    (g := fun n x => fderiv ℝ (b n) x e) (G := fun x => Wv.weakGrad x i)
    (h := fun n x => k 1 (Pn n x)) (H := fun x => k 1 (P x)) (φ := φ)
    (fun n => planarMollification_partial_memLp Wv hsv n i) hGv hφL
    (planarMollification_tendsto_gradient_L2 Wv i)
    (fun n => ((hkc 1).comp (hPs n).continuous).aestronglyMeasurable)
    hC (fun n => Eventually.of_forall (fun x => hkb 1 _))
    (Eventually.of_forall (fun x => ((hkc 1).tendsto _).comp (hPt x)))
  have hI {g : EuclideanPlane → ℝ} (hg : MemLp g 2 volume)
      {t : EuclideanPlane → ℝ} (ht : AEStronglyMeasurable t volume) (htb : ∀ x, ‖t x‖ ≤ C) :
      Integrable (fun x => t x*g x*φ x) := by
    apply ((hg.integrable_mul hφL).norm.const_mul C).mono'
      ((ht.mul hg.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖t x*g x*φ x‖ ≤ C*‖g x*φ x‖
      simpa only [norm_mul, mul_assoc] using mul_le_mul_of_nonneg_right (htb x) (norm_nonneg (g x*φ x))
  have heq (n : ℕ) : (∫ x, Φ (Pn n x)*fderiv ℝ φ x e) =
      -((∫ x, k 0 (Pn n x)*fderiv ℝ (a n) x e*φ x)+
        (∫ x, k 1 (Pn n x)*fderiv ℝ (b n) x e*φ x)) := by
    have hw := DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) isOpen_univ
      (hΦ.comp (hPs n)) φ hφ hs hsub
    simp only [Measure.restrict_univ] at hw
    have hd (x : EuclideanPlane) : fderiv ℝ (fun y => Φ (Pn n y)) x e =
        k 0 (Pn n x)*fderiv ℝ (a n) x e+k 1 (Pn n x)*fderiv ℝ (b n) x e :=
      fderiv_planePair_comp ((has n).differentiable one_ne_zero x)
        ((hbs n).differentiable one_ne_zero x) (hΦ.differentiable one_ne_zero _) e
    change (∫ x, Φ (Pn n x)*fderiv ℝ φ x e) =
      -(∫ x, fderiv ℝ (fun y => Φ (Pn n y)) x e*φ x) at hw
    simp only [hd, add_mul] at hw
    rw [integral_add (hI (t := fun x => k 0 (Pn n x)) (planarMollification_partial_memLp Wu hsu n i)
      (((hkc 0).comp (hPs n).continuous).aestronglyMeasurable) (fun x => hkb 0 _))
      (hI (t := fun x => k 1 (Pn n x)) (planarMollification_partial_memLp Wv hsv n i)
      (((hkc 1).comp (hPs n).continuous).aestronglyMeasurable) (fun x => hkb 1 _))] at hw
    exact hw
  have hPr : Continuous P := continuous_planePair hu hv
  have hsum := hrightu.add hrightv
  have hIu := hI (t := fun x => k 0 (P x)) hGu
    (((hkc 0).comp hPr).aestronglyMeasurable) (fun x => hkb 0 _)
  have hIv := hI (t := fun x => k 1 (P x)) hGv
    (((hkc 1).comp hPr).aestronglyMeasurable) (fun x => hkb 1 _)
  have hls : (∫ x, k 0 (P x)*Wu.weakGrad x i*φ x)+
      (∫ x, k 1 (P x)*Wv.weakGrad x i*φ x) =
      ∫ x, (k 0 (P x)*Wu.weakGrad x i+k 1 (P x)*Wv.weakGrad x i)*φ x := by
    rw [← integral_add hIu hIv]
    congr 1
    funext x
    ring
  rw [hls] at hsum
  simp only [Measure.restrict_univ]
  exact tendsto_nhds_unique hleft (by simpa only [heq] using hsum.neg)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalPairChainRule ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_pair_weak_chain {U : Set EuclideanPlane} (hU : IsOpen U)
    {u v : EuclideanPlane → ℝ} (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (0 : Fin 2) 1)*Wu.weakGrad x i+
        fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (1 : Fin 2) 1)*Wv.weakGrad x i)
      (fun x => Φ (planePair (u x) (v x))) U := by
  intro φ hφ hs hsub
  obtain ⟨η, Z, hη, hsη, _, hηU, hZ, hKZ, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hs hU hsub
  have hZU : Z ⊆ U := by
    intro x hx
    exact hηU (subset_tsupport η (by change η x ≠ 0; rw [hone x hx]; exact one_ne_zero))
  let a := fun x => η x*u x
  let b := fun x => η x*v x
  obtain ⟨Wa⟩ := exists_global_compact_cutoff_witness hU Wu.memW1p hη hsη hηU
  obtain ⟨Wb⟩ := exists_global_compact_cutoff_witness hU Wv.memW1p hη hsη hηU
  have ha : EqOn a u Z := fun x hx => by dsimp [a]; rw [hone x hx, one_mul]
  have hb : EqOn b v Z := fun x hx => by dsimp [b]; rw [hone x hx, one_mul]
  have hGa := (ae_restrict_iff' hZ.measurableSet).mp (weakGrad_eq_on_cutoff_plateau hZ hZU Wu Wa hone i)
  have hGb := (ae_restrict_iff' hZ.measurableSet).mp (weakGrad_eq_on_cutoff_plateau hZ hZU Wv Wb hone i)
  have hdz (x : EuclideanPlane) (hx : x ∉ Z) : fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
      (fun ht => hx (hKZ (tsupport_fderiv_apply_subset ℝ _ ht)))
  have hφz (x : EuclideanPlane) (hx : x ∉ Z) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (hKZ ht))
  have hchain := compact_pair_weak_chain (hη.continuous.mul hu) (hη.continuous.mul hv)
    hsη.mul_right hsη.mul_right Wa Wb hΦ hB hC hΦb hΦd i φ hφ hs (subset_univ _)
  simp only [Measure.restrict_univ] at hchain
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hdz x (fun hz => hx (hZU hz)), mul_zero])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hφz x (fun hz => hx (hZU hz)), mul_zero])]
  calc
    _ = ∫ x, Φ (planePair (a x) (b x))*fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Z
        · simp only [a, b, hone x hx, one_mul]
        · simp only [hdz x hx, mul_zero]
    _ = _ := hchain
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hGa, hGb] with x hax hbx
      by_cases hx : x ∈ Z
      · simp only [Pi.mul_apply, hone x hx, one_mul, hax hx, hbx hx]
      · simp only [hφz x hx, mul_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalPairChainWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def localPairChainWitness {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUf : volume U ≠ ∞) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) :
    DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair (u x) (v x))) U where
  memLp := by
    let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf
    exact MemLp.of_bound ((hΦ.continuous.comp (continuous_planePair hu hv)).aestronglyMeasurable.restrict) B
      (Eventually.of_forall (fun x => hΦb _))
  weakGrad := fun x => WithLp.toLp 2 (fun i =>
    fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (0 : Fin 2) 1)*Wu.weakGrad x i+
    fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (1 : Fin 2) 1)*Wv.weakGrad x i)
  weakGrad_component_memLp := by
    intro i
    have hcoef (j : Fin 2) : Continuous (fun x => fderiv ℝ Φ
        (planePair (u x) (v x)) (EuclideanSpace.single j 1)) :=
      ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_planePair hu hv)).clm_apply continuous_const
    have hbound (j : Fin 2) (x : EuclideanPlane) :
        ‖fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single j 1)‖ ≤ C := by
      have h := (fderiv ℝ Φ (planePair (u x) (v x))).le_opNorm (EuclideanSpace.single j 1)
      have hh : ‖fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single j 1)‖ ≤
          ‖fderiv ℝ Φ (planePair (u x) (v x))‖ := by
        simpa only [PiLp.norm_single, norm_one, mul_one] using h
      exact hh.trans (hΦd _)
    have hmul (j : Fin 2) {g : EuclideanPlane → ℝ} (hg : MemLp g 2 (volume.restrict U)) :
        MemLp (fun x => fderiv ℝ Φ (planePair (u x) (v x))
          (EuclideanSpace.single j 1)*g x) 2 (volume.restrict U) := by
      apply hg.of_le_mul (c := C) ((hcoef j).aestronglyMeasurable.restrict.mul hg.aestronglyMeasurable)
      exact Eventually.of_forall fun x => by
        change ‖fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single j 1)*g x‖ ≤ C*‖g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound j x) (norm_nonneg _)
    exact (hmul 0 (Wu.weakGrad_component_memLp i)).add (hmul 1 (Wv.weakGrad_component_memLp i))
  isWeakGrad := local_pair_weak_chain hU hu hv Wu Wv hΦ hB hC hΦb hΦd
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakPairDifferential ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def weakPairDifferential (a b : EuclideanPlane) : EuclideanPlane →L[ℝ] EuclideanPlane :=
  (innerSL ℝ a).smulRight (EuclideanSpace.single (0 : Fin 2) 1)+
    (innerSL ℝ b).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
 theorem plane_inner_basis (a : EuclideanPlane) (i : Fin 2) :
    innerSL ℝ a (EuclideanSpace.single i 1) = a i := by
  fin_cases i <;> simp [innerSL_apply_apply, PiLp.inner_apply ]
 theorem weakPairDifferential_basis (a b : EuclideanPlane) (i : Fin 2) :
    weakPairDifferential a b (EuclideanSpace.single i 1) = planePair (a i) (b i) := by
  simp only [weakPairDifferential, add_apply, ContinuousLinearMap.smulRight_apply,
    plane_inner_basis, planePair]
 theorem plane_covector_of_basis (L : EuclideanPlane →L[ℝ] ℝ) :
    L = innerSL ℝ (planePair (L (EuclideanSpace.single (0 : Fin 2) 1))
      (L (EuclideanSpace.single (1 : Fin 2) 1))) := by
  ext x
  rw [← planePair_coordinates x, planePair_covector, planePair_covector]
  simp only [plane_inner_basis, planePair_zero, planePair_one]
 theorem weakPairDifferential_chain (L : EuclideanPlane →L[ℝ] ℝ) (a b : EuclideanPlane) :
    L.comp (weakPairDifferential a b) =
      innerSL ℝ (L (EuclideanSpace.single (0 : Fin 2) 1) • a+
        L (EuclideanSpace.single (1 : Fin 2) 1) • b) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, weakPairDifferential, add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_apply, smul_eq_mul]
  ring
 theorem weakPairDifferential_chain_norm_sub
    (L K : EuclideanPlane →L[ℝ] ℝ) (a b c d : EuclideanPlane) :
    ‖L.comp (weakPairDifferential a b)-K.comp (weakPairDifferential c d)‖ =
      ‖(L (EuclideanSpace.single (0 : Fin 2) 1) • a+
        L (EuclideanSpace.single (1 : Fin 2) 1) • b)-
        (K (EuclideanSpace.single (0 : Fin 2) 1) • c+
        K (EuclideanSpace.single (1 : Fin 2) 1) • d)‖ := by
  rw [weakPairDifferential_chain, weakPairDifferential_chain, ← map_sub, innerSL_apply_norm]
 theorem localPairChainWitness_gradient {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUf : volume U ≠ ∞) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) (x : EuclideanPlane) :
    (localPairChainWitness hU hUf hu hv Wu Wv hΦ hB hC hΦb hΦd).weakGrad x =
      fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (0 : Fin 2) 1) • Wu.weakGrad x+
      fderiv ℝ Φ (planePair (u x) (v x)) (EuclideanSpace.single (1 : Fin 2) 1) • Wv.weakGrad x := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakCovectorGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def planeCovectorGradient (L : EuclideanPlane →L[ℝ] ℝ) : EuclideanPlane :=
  planePair (L (EuclideanSpace.single (0 : Fin 2) 1)) (L (EuclideanSpace.single (1 : Fin 2) 1))
 theorem planeCovectorGradient_inner (a : EuclideanPlane) :
    planeCovectorGradient (innerSL ℝ a) = a := by
  simp only [planeCovectorGradient, plane_inner_basis, planePair_coordinates]
 theorem planeCovectorGradient_sub (L K : EuclideanPlane →L[ℝ] ℝ) :
    planeCovectorGradient (L-K) = planeCovectorGradient L-planeCovectorGradient K := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i <;> simp [planeCovectorGradient, sub_apply]
 theorem planeCovectorGradient_norm (L : EuclideanPlane →L[ℝ] ℝ) :
    ‖planeCovectorGradient L‖ = ‖L‖ := by
  have he : L = innerSL ℝ (planeCovectorGradient L) := plane_covector_of_basis L
  calc
    _ = ‖innerSL ℝ (planeCovectorGradient L)‖ := (innerSL_apply_norm ℝ (planeCovectorGradient L)).symm
    _ = ‖L‖ := congrArg norm he.symm
 theorem continuous_planeCovectorGradient : Continuous planeCovectorGradient :=
  continuous_planePair (continuous_id.clm_apply continuous_const)
    (continuous_id.clm_apply continuous_const)
 theorem localPairChainWitness_covector {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUf : volume U ≠ ∞) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hΦd : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C) (x : EuclideanPlane) :
    (localPairChainWitness hU hUf hu hv Wu Wv hΦ hB hC hΦb hΦd).weakGrad x =
      planeCovectorGradient ((fderiv ℝ Φ (planePair (u x) (v x))).comp
        (weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x))) := by
  rw [weakPairDifferential_chain, planeCovectorGradient_inner]
  exact localPairChainWitness_gradient hU hUf hu hv Wu Wv hΦ hB hC hΦb hΦd x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothWeakGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def localSobolevChangeDomain {U V : Set EuclideanPlane} {f : EuclideanPlane → ℝ}
    (W : DeGiorgi.MemW1pWitness 2 f U) (h : U = V) :
    DeGiorgi.MemW1pWitness 2 f V where
  memLp := by simpa only [← h] using W.memLp
  weakGrad := W.weakGrad
  weakGrad_component_memLp := fun i => by simpa only [← h] using W.weakGrad_component_memLp i
  isWeakGrad := by simpa only [← h] using W.isWeakGrad
 theorem smooth_weak_gradient_ae {U : Set EuclideanPlane} (hU : IsOpen U)
    {f : EuclideanPlane → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hD : MemLp (fderiv ℝ f) 2 (volume.restrict U))
    (W : DeGiorgi.MemW1pWitness 2 f U) :
    W.weakGrad =ᵐ[volume.restrict U] fun x => planeCovectorGradient (fderiv ℝ f x) := by
  have hp (i : Fin 2) : MemLp
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 (volume.restrict U) := by
    have hm : Continuous (fun L : EuclideanPlane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) :=
      continuous_id.clm_apply continuous_const
    apply hD.norm.of_le (hm.comp_aestronglyMeasurable hD.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by
      simpa only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_norm] using
        (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1))
  let V := smoothPlaneSobolevWitness hU hf W.memLp hp
  have he := W.ae_eq hU V
  filter_upwards [he] with x hx
  rw [hx]
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i <;> simp [V, smoothPlaneSobolevWitness, planeCovectorGradient]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexWeakGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complex_plane_covector_norm (L : ℂ →L[ℝ] ℝ) :
    ‖planeCovectorGradient (L.comp complexPlaneCoordinates.toContinuousLinearMap)‖ = ‖L‖ := by
  have he : ‖planeCovectorGradient (L.comp complexPlaneCoordinates.toContinuousLinearMap)‖^2 = ‖L‖^2 := by
    rw [plane_norm_sq, complexCovector_norm_sq]
    simp only [planeCovectorGradient, planePair_zero, planePair_one,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexPlaneCoordinates_zero, complexPlaneCoordinates_one]
  nlinarith [norm_nonneg (planeCovectorGradient (L.comp complexPlaneCoordinates.toContinuousLinearMap)),
    norm_nonneg L]
 theorem complexLocalScalarWitness_gradient
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hL : MemLp f 2 (volume.restrict D))
    (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D)) (x : EuclideanPlane) :
    (complexLocalScalarWitness hD hf hL hE).weakGrad x =
      planeCovectorGradient (fderiv ℝ (f ∘ complexPlaneCoordinates) x) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i <;> simp [complexLocalScalarWitness, planeCovectorGradient]
 theorem complex_weak_gradient_ae
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D))
    (W : DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates)
      (complexPlaneCoordinates ⁻¹' D)) :
    W.weakGrad =ᵐ[volume.restrict (complexPlaneCoordinates ⁻¹' D)] fun x =>
      planeCovectorGradient ((fderiv ℝ f (complexPlaneCoordinates x)).comp
        complexPlaneCoordinates.toContinuousLinearMap) := by
  have hL : MemLp f 2 (volume.restrict D) := by
    have hmp := complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet
    have hb := W.memLp.comp_measurePreserving
      (hmp.symm complexPlaneCoordinates.toHomeomorph.toMeasurableEquiv)
    change MemLp (fun z => f (complexPlaneCoordinates (complexPlaneCoordinates.symm z))) 2
      (volume.restrict D) at hb
    simpa only [complexPlaneCoordinates.apply_symm_apply] using hb
  let V := complexLocalScalarWitness hD hf hL hE
  have he := W.ae_eq (hD.preimage complexPlaneCoordinates.continuous) V
  filter_upwards [he, ae_restrict_mem (hD.preimage complexPlaneCoordinates.continuous).measurableSet] with x hx hxD
  rw [hx, complexLocalScalarWitness_gradient]
  congr 1
  rw [fderiv_comp x ((hf.contDiffAt (hD.mem_nhds hxD)).differentiableAt (by simp))
    complexPlaneCoordinates.differentiableAt, complexPlaneCoordinates.fderiv]
 theorem complex_weak_gradient_difference_norm
    {D : Set ℂ} (hD : IsOpen D) {f g : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (hEf : MemLp (fderiv ℝ f) 2 (volume.restrict D))
    (hEg : MemLp (fderiv ℝ g) 2 (volume.restrict D))
    (Wf : DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' D))
    (Wg : DeGiorgi.MemW1pWitness 2 (g ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' D)) :
    (fun x => ‖Wf.weakGrad x-Wg.weakGrad x‖) =ᵐ[volume.restrict (complexPlaneCoordinates ⁻¹' D)]
      fun x => ‖fderiv ℝ f (complexPlaneCoordinates x)-fderiv ℝ g (complexPlaneCoordinates x)‖ := by
  filter_upwards [complex_weak_gradient_ae hD hf hEf Wf,
    complex_weak_gradient_ae hD hg hEg Wg] with x hfx hgx
  rw [hfx, hgx, ← planeCovectorGradient_sub, ← ContinuousLinearMap.sub_comp,
    complex_plane_covector_norm]
 theorem complex_weak_gradient_difference_L2
    {D : Set ℂ} (hD : IsOpen D) {f g : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiffOn ℝ ∞ g D)
    (hEf : MemLp (fderiv ℝ f) 2 (volume.restrict D))
    (hEg : MemLp (fderiv ℝ g) 2 (volume.restrict D))
    (Wf : DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' D))
    (Wg : DeGiorgi.MemW1pWitness 2 (g ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' D)) :
    eLpNorm (fun x => Wf.weakGrad x-Wg.weakGrad x) 2
      (volume.restrict (complexPlaneCoordinates ⁻¹' D)) =
    eLpNorm (fun z => fderiv ℝ f z-fderiv ℝ g z) 2 (volume.restrict D) := by
  have hW := Wf.weakGrad_memLp.aestronglyMeasurable.sub Wg.weakGrad_memLp.aestronglyMeasurable
  have hE := hEf.aestronglyMeasurable.sub hEg.aestronglyMeasurable
  calc
    _ = eLpNorm (fun x => ‖Wf.weakGrad x-Wg.weakGrad x‖) 2
        (volume.restrict (complexPlaneCoordinates ⁻¹' D)) := (eLpNorm_norm _).symm
    _ = eLpNorm (fun x => ‖fderiv ℝ f (complexPlaneCoordinates x)-fderiv ℝ g (complexPlaneCoordinates x)‖) 2
        (volume.restrict (complexPlaneCoordinates ⁻¹' D)) :=
      eLpNorm_congr_ae (complex_weak_gradient_difference_norm hD hf hg hEf hEg Wf Wg)
    _ = eLpNorm (fun z => ‖fderiv ℝ f z-fderiv ℝ g z‖) 2 (volume.restrict D) :=
      eLpNorm_comp_measurePreserving hE.norm
        (complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet)
    _ = _ := eLpNorm_norm _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PhysicalSmallBarrier ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_physical_small_barrier {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (Φ : EuclideanPlane → ℝ) (r M₁ M₂ : ℝ),
      0 < r ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ ball 0 R ∧ (∀ x, Φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ball 0 r, Φ x = 1) ∧
      (∫ x, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2) < ε ∧
      (∀ x, ‖fderiv ℝ Φ x‖ ≤ M₁) ∧
      (∀ x y, ‖fderiv ℝ Φ x-fderiv ℝ Φ y‖ ≤ M₂*‖x-y‖) := by
  obtain ⟨f,hf,hs,hsR,hunit,hone,henergy⟩ := exists_small_energy_cutoff 0 hR hε
  let Φ := f ∘ complexPlaneCoordinates
  have hΦ : ContDiff ℝ ∞ Φ := hf.comp complexPlaneCoordinates.contDiff
  have hsΦ : HasCompactSupport Φ := hs.comp_homeomorph complexPlaneCoordinates.toHomeomorph
  have hsup : tsupport Φ ⊆ ball 0 R := by
    rw [show Φ = f ∘ complexPlaneCoordinates.toHomeomorph from rfl, tsupport_comp_eq_preimage]
    intro x hx
    have hh := hsR hx
    change complexPlaneCoordinates x ∈ ball (0 : ℂ) R at hh
    simpa only [mem_ball, dist_zero_right, complexPlaneCoordinates_norm] using hh
  have hΦone : ∀ᶠ x in 𝓝 (0 : EuclideanPlane), Φ x = 1 := by
    have ht : Tendsto complexPlaneCoordinates (𝓝 (0 : EuclideanPlane)) (𝓝 (0 : ℂ)) := by
      simpa only [map_zero] using complexPlaneCoordinates.continuous.tendsto (0 : EuclideanPlane)
    exact ht.eventually hone
  obtain ⟨r,hr,hrΦ⟩ := Metric.mem_nhds_iff.mp hΦone
  obtain ⟨C,hC⟩ := (hsΦ.fderiv ℝ).exists_bound_of_continuous (hΦ.continuous_fderiv (by simp))
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hsΦ.fderiv ℝ)
    (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (by simp)
  have he : (∫ x, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2) = ∫ z, ‖fderiv ℝ f z‖^2 := by
    calc
      _ = ∫ x, ‖fderiv ℝ f (complexPlaneCoordinates x)‖^2 := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          dsimp only [Φ]
          rw [fderiv_comp x (hf.differentiable (by simp) _) complexPlaneCoordinates.differentiableAt,
            complexPlaneCoordinates.fderiv, complex_plane_covector_norm])
      _ = _ := complexPlaneCoordinates_measurePreserving.integral_comp
        complexPlaneCoordinates.toHomeomorph.measurableEmbedding (fun z : ℂ => ‖fderiv ℝ f z‖^2)
  refine ⟨Φ,r,max C 0,K,hr,le_max_right _ _,K.coe_nonneg,hΦ,hsΦ,hsup,
    (fun x => hunit _),hrΦ,he.trans_lt henergy,?_,?_⟩
  · intro x
    exact (hC x).trans (le_max_left _ _)
  · intro x y
    simpa only [dist_eq_norm] using hK.dist_le_mul x y
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TranslatedPhysicalBarrier ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def translatedPhysicalBarrier (Φ : EuclideanPlane → ℝ) (c : EuclideanPlane) : EuclideanPlane → ℝ :=
    fun x => Φ (x-c)
 theorem translatedPhysicalBarrier_fderiv {Φ : EuclideanPlane → ℝ}
    (hΦ : Differentiable ℝ Φ) (c x : EuclideanPlane) :
    fderiv ℝ (translatedPhysicalBarrier Φ c) x = fderiv ℝ Φ (x-c) := by
  have h := (hΦ (x-c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  change fderiv ℝ (fun y => Φ (y-c)) x = _
  simpa only [id_eq, Function.comp_def, ContinuousLinearMap.comp_id] using h.fderiv
 theorem translatedPhysicalBarrier_energy {Φ : EuclideanPlane → ℝ}
    (hΦ : Differentiable ℝ Φ) (c : EuclideanPlane) :
    (∫ x, ‖planeCovectorGradient (fderiv ℝ (translatedPhysicalBarrier Φ c) x)‖^2) =
      ∫ x, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2 := by
  simp_rw [translatedPhysicalBarrier_fderiv hΦ]
  exact integral_sub_right_eq_self (fun x => ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2) c
 theorem translatedPhysicalBarrier_data {Φ : EuclideanPlane → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ)
    {r R M₁ M₂ : ℝ} (hsR : tsupport Φ ⊆ ball 0 R)
    (hunit : ∀ x, Φ x ∈ Icc (0 : ℝ) 1) (hone : ∀ x ∈ ball 0 r, Φ x = 1)
    (hD : ∀ x, ‖fderiv ℝ Φ x‖ ≤ M₁)
    (hDD : ∀ x y, ‖fderiv ℝ Φ x-fderiv ℝ Φ y‖ ≤ M₂*‖x-y‖)
    (c : EuclideanPlane) :
    ContDiff ℝ ∞ (translatedPhysicalBarrier Φ c) ∧
      HasCompactSupport (translatedPhysicalBarrier Φ c) ∧
      tsupport (translatedPhysicalBarrier Φ c) ⊆ ball c R ∧
      (∀ x, translatedPhysicalBarrier Φ c x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ ball c r, translatedPhysicalBarrier Φ c x = 1) ∧
      (∀ x, ‖fderiv ℝ (translatedPhysicalBarrier Φ c) x‖ ≤ M₁) ∧
      (∀ x y, ‖fderiv ℝ (translatedPhysicalBarrier Φ c) x-
        fderiv ℝ (translatedPhysicalBarrier Φ c) y‖ ≤ M₂*‖x-y‖) := by
  have he : translatedPhysicalBarrier Φ c = Φ ∘ Homeomorph.addRight (-c) := by
    funext x
    change Φ (x-c) = Φ (x + -c)
    rw [sub_eq_add_neg]
  refine ⟨hΦ.comp (contDiff_id.sub contDiff_const), ?_, ?_, fun x => hunit _, ?_, ?_, ?_⟩
  · rw [he]
    exact hs.comp_homeomorph _
  · rw [he, tsupport_comp_eq_preimage]
    intro x hx
    have h := hsR hx
    change x + -c ∈ ball (0 : EuclideanPlane) R at h
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero] using h
  · intro x hx
    exact hone _ (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hx)
  · intro x
    rw [translatedPhysicalBarrier_fderiv (hΦ.differentiable (by simp))]
    exact hD _
  · intro x y
    rw [translatedPhysicalBarrier_fderiv (hΦ.differentiable (by simp)),
      translatedPhysicalBarrier_fderiv (hΦ.differentiable (by simp))]
    simpa only [sub_sub_sub_cancel_right] using hDD (x-c) (y-c)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ControlledHeightCloseness ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem controlled_heights_close {R : ℝ}
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d, 0 < d → d < δ → ∀ H : ControlledHeight R d,
      ∀ z ∈ K, |H.height z-z.im| < ε := by
  let I := Σ d : {d : ℝ // 0 < d ∧ d ≤ 1}, ControlledHeight R d.1
  let v : I → C(ℂ, ℝ) := fun i => i.2.height
  have heq : Equicontinuous (fun i z => v i z) := by
    apply heights_equicontinuous_of_log_bound (B := 2*Real.pi) _ (by positivity)
    intro i c r hr hr1 z hz
    have h := i.2.log_bound c r hr hr1 z hz
    have hd : 2*Real.pi*i.1.1 ≤ 2*Real.pi :=
      mul_le_of_le_one_right (by positivity) i.1.2.2
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hb (L : Set ℂ) (hL : IsCompact L) :
      ∃ C : ℝ, ∀ i z, z ∈ L → |v i z| ≤ C := by
    obtain ⟨S, hS⟩ := hL.isBounded.subset_ball 0
    let T := max (2*R) S
    refine ⟨T+R, fun i z hz => i.2.local_bound T (le_max_left _ _) z ?_⟩
    exact ball_subset_closedBall ((ball_subset_ball (le_max_right _ _)) (hS hz))
  obtain ⟨δ, hδ, hc⟩ := uniform_height_closeness v (fun i => i.2.error₀)
    (fun i => i.2.error₁) (fun i => i.2.weak_gradient) heq hb
    (fun i => 2*Real.pi*i.1.1) (fun i => i.2.error_bound)
    (fun i => i.2.exterior_bound) hK hε
  refine ⟨min 1 (δ/(2*Real.pi)), lt_min zero_lt_one (div_pos hδ (by positivity)), ?_⟩
  intro d hd hdδ H z hz
  let i : I := ⟨⟨d, hd, hdδ.le.trans (min_le_left _ _)⟩, H⟩
  apply hc i ?_ z hz
  change 2*Real.pi*d < δ
  have h := (lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp
    (hdδ.trans_le (min_le_right _ _))
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NearExtremalHeightCloseness ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem uniform_near_extremal_height
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hbound : BddAbove (CompactScalarModel.coefficientSet G u))
    {R : ℝ} (hR : 0 < R) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M : CompactScalarModel G u) d, 0 < d → d < δ →
      sSup (CompactScalarModel.coefficientSet G u)-d ≤ M.coefficient.re →
      complexPlaneCoordinates '' (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ ⊆
        ball 0 R →
      ∃ H : ControlledHeight R d,
        (∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
          heightLimitGradient H.error₀ H.error₁ p = 0) ∧
        (∀ z ∈ K, |H.height z-z.im| < ε) := by
  obtain ⟨δ, hδ, hc⟩ := controlled_heights_close (R := R) hK hε
  refine ⟨δ, hδ, ?_⟩
  intro M d hd hdδ hnear hFR
  obtain ⟨H, hz⟩ := M.exists_controlled_height hsolver hprincipal hgreen harea hinf hu hs
    hbound hd hnear hR hFR
  exact ⟨H, hz, hc d hd hdδ H⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.NearMaximalHeightSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_close_model_height
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hne : Nonempty (CompactScalarModel G u))
    {R : ℝ} (hR : 0 < R) (hsource : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G)
    {K : Set ℂ} (hK : IsCompact K) {ε cap : ℝ} (hε : 0 < ε) (hcap : 0 < cap) :
    ∃ d : ℝ, 0 < d ∧ d < cap ∧ ∃ M : CompactScalarModel G u,
      ∃ H : ControlledHeight (3*R+1) d,
        (∀ᵐ p ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
          heightLimitGradient H.error₀ H.error₁ p = 0) ∧
        (∀ z ∈ K, |H.height z-z.im| < ε) := by
  have hsf : ∀ z : ℂ, R < ‖z‖ → (z : Sphere) ∈ G := by
    intro z hz
    apply hsource
    rintro ⟨w,hw,he⟩
    have hwz : w = z := OnePoint.coe_injective he
    subst w
    have := mem_ball_zero_iff.mp hw
    linarith
  have hRt : 0 < 3*R+1 := by linarith
  obtain ⟨δ,hδ,hclose⟩ := uniform_near_extremal_height hsolver hprincipal hgreen harea
    hinf hu hs (CompactScalarModel.coefficientSet_bddAbove harea hR hsf) hRt hK hε
  let d := min δ cap / 2
  have hd : 0 < d := half_pos (lt_min hδ hcap)
  have hdδ : d < δ := (half_lt_self (lt_min hδ hcap)).trans_le (min_le_left _ _)
  have hdc : d < cap := (half_lt_self (lt_min hδ hcap)).trans_le (min_le_right _ _)
  obtain ⟨M,hM⟩ := CompactScalarModel.exists_near_maximal hne hd
  have htarget : complexPlaneCoordinates ''
      (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ ⊆ ball 0 (3*R+1) := by
    rintro z ⟨x,hx,rfl⟩
    have hx' : (complexPlaneCoordinates x : Sphere) ∉ extendAtInfinity M.function '' G := hx
    have hb := (M.uniform_omitted_and_image_bound harea hG hR hsource).1 _ hx'
    exact mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨H,hHz,hH⟩ := hclose M d hd hdδ hM.le htarget
  exact ⟨d,hd,hdc,M,H,hHz,hH⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakBarrierEstimate ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_sobolev_barrier_estimate {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUf : volume U ≠ ∞) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    (S : Set EuclideanPlane) (hS : MeasurableSet S)
    (H : EuclideanPlane → EuclideanPlane) (DH : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B M₁ M₂ e : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ e)
    (hΦb : ∀ y, ‖Φ y‖ ≤ B) (hbound : ∀ y, ‖fderiv ℝ Φ y‖ ≤ M₁)
    (hlip : ∀ y z, ‖fderiv ℝ Φ y-fderiv ℝ Φ z‖ ≤ M₂*‖y-z‖)
    (hclose : ∀ x ∉ S, ‖planePair (u x) (v x)-H x‖ ≤ e)
    (hD : AEStronglyMeasurable (fun x =>
      (fderiv ℝ Φ (planePair (u x) (v x))).comp (weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x))-
      (fderiv ℝ Φ (H x)).comp (DH x)) (volume.restrict U))
    (herror : MemLp (fun x => weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x)-DH x)
      2 (volume.restrict U)) (hH : MemLp DH 2 (volume.restrict U)) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair (u x) (v x))) U,
      MemLp (fun x => W.weakGrad x-planeCovectorGradient ((fderiv ℝ Φ (H x)).comp (DH x)))
        2 (volume.restrict U) ∧
      (eLpNorm (fun x => W.weakGrad x-planeCovectorGradient ((fderiv ℝ Φ (H x)).comp (DH x)))
        2 (volume.restrict U)).toReal ≤
      M₁*(eLpNorm (fun x => ‖weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x)-DH x‖)
        2 (volume.restrict U)).toReal +
      (M₂*e)*(eLpNorm (fun x => ‖DH x‖) 2 (volume.restrict U)).toReal +
      (2*M₁)*(eLpNorm (S.indicator (fun x => ‖DH x‖)) 2 (volume.restrict U)).toReal := by
  let W := localPairChainWitness hU hUf hu hv Wu Wv hΦ hB hM₁ hΦb hbound
  let D := fun x => (fderiv ℝ Φ (planePair (u x) (v x))).comp
    (weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x))-(fderiv ℝ Φ (H x)).comp (DH x)
  obtain ⟨hLp, hn⟩ := barrier_L2_error S hS (fun x => planePair (u x) (v x)) H
    (fun x => weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x)) DH Φ
    hM₁ hM₂ he hbound hlip hclose hD herror hH
  have hid (x : EuclideanPlane) :
      W.weakGrad x-planeCovectorGradient ((fderiv ℝ Φ (H x)).comp (DH x)) =
        planeCovectorGradient (D x) := by
    rw [planeCovectorGradient_sub]
    rw [localPairChainWitness_covector hU hUf hu hv Wu Wv hΦ hB hM₁ hΦb hbound]
  have hnorm (x : EuclideanPlane) :
      ‖W.weakGrad x-planeCovectorGradient ((fderiv ℝ Φ (H x)).comp (DH x))‖ = ‖D x‖ := by
    rw [hid, planeCovectorGradient_norm]
  have hgrad : MemLp (fun x => W.weakGrad x-planeCovectorGradient ((fderiv ℝ Φ (H x)).comp (DH x)))
      2 (volume.restrict U) := by
    apply hLp.of_le
    · exact (continuous_planeCovectorGradient.comp_aestronglyMeasurable hD).congr
        (Eventually.of_forall (fun x => (hid x).symm))
    · exact Eventually.of_forall (fun x => (hnorm x).le)
  refine ⟨W,hgrad,?_⟩
  have hnorms := eLpNorm_congr_norm_ae (μ := volume.restrict U) (Eventually.of_forall hnorm) (p := 2)
  rw [hnorms]
  exact hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakPairL2 ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakPairDifferential_norm_le (a b : EuclideanPlane) :
    ‖weakPairDifferential a b‖ ≤ ‖a‖+‖b‖ := by
  have hn := norm_add_le ((innerSL ℝ a).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    ((innerSL ℝ b).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simpa only [weakPairDifferential, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, PiLp.norm_single, norm_one, mul_one] using hn
 theorem weakPairDifferential_sub (a b c d : EuclideanPlane) :
    weakPairDifferential (a-c) (b-d) = weakPairDifferential a b-weakPairDifferential c d := by
  ext x
  simp only [weakPairDifferential, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    map_sub, sub_smul]
  abel_nf
 theorem continuous_weakPairDifferential : Continuous (fun x : EuclideanPlane × EuclideanPlane =>
    weakPairDifferential x.1 x.2) := by
  have hc (e : EuclideanPlane) : Continuous (fun a : EuclideanPlane => (innerSL ℝ a).smulRight e) :=
    ((ContinuousLinearMap.smulRightL ℝ EuclideanPlane EuclideanPlane).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_const
  exact ((hc _).comp continuous_fst).add ((hc _).comp continuous_snd)
 theorem weakPairDifferential_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → EuclideanPlane} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    MemLp (fun x => weakPairDifferential (a x) (b x)) 2 μ ∧
      (eLpNorm (fun x => weakPairDifferential (a x) (b x)) 2 μ).toReal ≤
        (eLpNorm a 2 μ).toReal+(eLpNorm b 2 μ).toReal := by
  have hm := continuous_weakPairDifferential.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  have hz : MemLp (fun _ : X => (0 : ℝ)) 2 μ := MemLp.zero'
  have h := l2_three_term_bound (a := 1) (b := 1) (c := 0) (by norm_num) (by norm_num)
    le_rfl hm ha.norm hb.norm hz
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun _ => norm_nonneg _)) (Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall (fun x => by simpa only [one_mul, zero_mul, add_zero] using (weakPairDifferential_norm_le (a x) (b x))))
  simpa only [eLpNorm_norm,
    one_mul, zero_mul, add_zero] using h
 theorem weakPairDifferential_error_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c d : X → EuclideanPlane}
    (ha : MemLp (fun x => a x-c x) 2 μ) (hb : MemLp (fun x => b x-d x) 2 μ) :
    MemLp (fun x => weakPairDifferential (a x) (b x)-weakPairDifferential (c x) (d x)) 2 μ ∧
      (eLpNorm (fun x => weakPairDifferential (a x) (b x)-weakPairDifferential (c x) (d x)) 2 μ).toReal ≤
        (eLpNorm (fun x => a x-c x) 2 μ).toReal+(eLpNorm (fun x => b x-d x) 2 μ).toReal := by
  simpa only [weakPairDifferential_sub] using weakPairDifferential_memLp ha hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.WeakBarrierMeasurability ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem continuous_plane_covector_comp : Continuous
    (fun p : (EuclideanPlane →L[ℝ] ℝ) × (EuclideanPlane →L[ℝ] EuclideanPlane) => p.1.comp p.2) :=
  ((ContinuousLinearMap.compL ℝ EuclideanPlane EuclideanPlane ℝ).continuous.comp
    continuous_fst).clm_apply continuous_snd
 theorem joint_barrier_differential_measurable {U : Set EuclideanPlane}
    {u v : EuclideanPlane → ℝ} (hu : Continuous u) (hv : Continuous v)
    (Wu : DeGiorgi.MemW1pWitness 2 u U) (Wv : DeGiorgi.MemW1pWitness 2 v U)
    {H : EuclideanPlane → EuclideanPlane} (hH : AEStronglyMeasurable H (volume.restrict U))
    {DH : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane}
    (hDH : AEStronglyMeasurable DH (volume.restrict U))
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    AEStronglyMeasurable (fun x =>
      (fderiv ℝ Φ (planePair (u x) (v x))).comp
        (weakPairDifferential (Wu.weakGrad x) (Wv.weakGrad x))-
      (fderiv ℝ Φ (H x)).comp (DH x)) (volume.restrict U) := by
  have ha := ((hΦ.continuous_fderiv one_ne_zero).comp
    (continuous_planePair hu hv)).aestronglyMeasurable (μ := volume) |>.restrict (s := U)
  have hb := (hΦ.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hH
  have hd := continuous_weakPairDifferential.comp_aestronglyMeasurable
    (Wu.weakGrad_memLp.aestronglyMeasurable.prodMk Wv.weakGrad_memLp.aestronglyMeasurable)
  exact (continuous_plane_covector_comp.comp_aestronglyMeasurable (ha.prodMk hd)).sub
    (continuous_plane_covector_comp.comp_aestronglyMeasurable (hb.prodMk hDH))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.LocalWeakBarrierBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem local_weak_barrier_bound
    {U S : Set EuclideanPlane} (hU : IsOpen U) (hUf : volume U ≠ ∞)
    (hS : MeasurableSet S) {p q x y : EuclideanPlane → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (Wp : DeGiorgi.MemW1pWitness 2 p U) (Wq : DeGiorgi.MemW1pWitness 2 q U)
    (Wx : DeGiorgi.MemW1pWitness 2 x U) (Wy : DeGiorgi.MemW1pWitness 2 y U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B M₁ M₂ e : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ e)
    (hΦb : ∀ z, ‖Φ z‖ ≤ B) (hbound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M₁)
    (hlip : ∀ z w, ‖fderiv ℝ Φ z-fderiv ℝ Φ w‖ ≤ M₂*‖z-w‖)
    (hclose : ∀ z ∈ U, z ∉ S → ‖planePair (p z) (q z)-planePair (x z) (y z)‖ ≤ e) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun z => Φ (planePair (p z) (q z))) U,
      MemLp (fun z => W.weakGrad z-planeCovectorGradient
        ((fderiv ℝ Φ (planePair (x z) (y z))).comp
          (weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z)))) 2 (volume.restrict U) ∧
      (eLpNorm (fun z => W.weakGrad z-planeCovectorGradient
        ((fderiv ℝ Φ (planePair (x z) (y z))).comp
          (weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z)))) 2 (volume.restrict U)).toReal ≤
      M₁*((eLpNorm (fun z => Wp.weakGrad z-Wx.weakGrad z) 2 (volume.restrict U)).toReal+
        (eLpNorm (fun z => Wq.weakGrad z-Wy.weakGrad z) 2 (volume.restrict U)).toReal)+
      (M₂*e)*(eLpNorm (fun z => weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z))
        2 (volume.restrict U)).toReal+
      (2*M₁)*(eLpNorm (S.indicator (fun z => ‖weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z)‖))
        2 (volume.restrict U)).toReal := by
  let T := S ∪ Uᶜ
  let H := fun z => planePair (x z) (y z)
  let DH := fun z => weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z)
  have hH : AEStronglyMeasurable H (volume.restrict U) :=
    (continuous_planePair continuous_fst continuous_snd).comp_aestronglyMeasurable
      (Wx.memLp.aestronglyMeasurable.prodMk Wy.memLp.aestronglyMeasurable)
  have hDH := (weakPairDifferential_memLp Wx.weakGrad_memLp Wy.weakGrad_memLp).1
  have herror := weakPairDifferential_error_memLp
    (Wp.weakGrad_memLp.sub Wx.weakGrad_memLp) (Wq.weakGrad_memLp.sub Wy.weakGrad_memLp)
  have ht : ∀ z ∉ T, ‖planePair (p z) (q z)-H z‖ ≤ e := by
    intro z hz
    have hzU : z ∈ U := not_not.mp (fun h => hz (Or.inr h))
    exact hclose z hzU (fun h => hz (Or.inl h))
  obtain ⟨W,hW,hn⟩ := local_sobolev_barrier_estimate hU hUf hp hq Wp Wq T
    (hS.union hU.measurableSet.compl) H DH hΦ hB hM₁ hM₂ he hΦb hbound hlip ht
    (joint_barrier_differential_measurable hp hq Wp Wq hH hDH.aestronglyMeasurable hΦ)
    herror.1 hDH
  have hi : eLpNorm (T.indicator (fun z => ‖DH z‖)) 2 (volume.restrict U) =
      eLpNorm (S.indicator (fun z => ‖DH z‖)) 2 (volume.restrict U) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    by_cases hs : z ∈ S
    · simp [T, hs]
    · have ht : z ∉ T := fun h => h.elim hs (fun h => h hz)
      simp only [indicator_of_notMem hs, indicator_of_notMem ht]
  rw [hi, eLpNorm_norm, eLpNorm_norm] at hn
  refine ⟨W,hW,hn.trans ?_⟩
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left herror.2 hM₁) le_rfl) le_rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelPriorityWeakError ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem priority_weak_error (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L δ ε : ℝ} (H : ControlledHeight R d)
    {W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H W A L δ ε)
    (η : ℂ → ℝ)
    (hη : ∀ z ∈ {z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L, η z = 1)
    (Wp : DeGiorgi.MemW1pWitness 2
      (fun x => η (complexPlaneCoordinates x)*priorityInfiniteValue
        (fun n => S.cutoff n (complexPlaneCoordinates x)) S.value
        (M.horizontalSection (planeSphere x))) (physicalPlaneDomain G ∩ ball 0 L))
    (Wx : DeGiorgi.MemW1pWitness 2
      (fun x => (M.function (complexPlaneCoordinates x)).re) (physicalPlaneDomain G ∩ ball 0 L)) :
    (eLpNorm (fun x => Wp.weakGrad x-Wx.weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal < ε := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  let V := D ∩ ball (0 : ℂ) L
  let X := fun z : ℂ => M.horizontalSection (z : Sphere)
  let P := fun z : ℂ => priorityInfiniteValue (fun n => S.cutoff n z) S.value (X z)
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have hV : IsOpen V := hD.inter isOpen_ball
  have he : complexPlaneCoordinates ⁻¹' V = physicalPlaneDomain G ∩ ball 0 L := by
    ext x
    simp only [mem_preimage, mem_inter_iff, V, D, mem_ofPred_eq, mem_ball,
      dist_zero_right, complexPlaneCoordinates_norm]
    rfl
  have hXs : ContDiffOn ℝ ∞ X V := (M.horizontalSection_plane_smooth hG).mono inter_subset_left
  have hPs : ContDiffOn ℝ ∞ P V := by
    have hh := priorityInfiniteValue_smooth_off_dust hD.isClosed_compl S.center
      S.center_outside S.radius S.radius_tendsto S.cutoff S.cutoff_smooth S.cutoff_support
      S.value X (by simpa only [compl_compl] using M.horizontalSection_plane_smooth hG)
    exact (show ContDiffOn ℝ ∞ P D from by simpa only [compl_compl] using hh).mono inter_subset_left
  have hXE : MemLp (fderiv ℝ X) 2 (volume.restrict V) := M.horizontalSection_plane_memLp hG hinf L
  have hPE : MemLp (fderiv ℝ P) 2 (volume.restrict V) := by
    have hmaj := S.priority_error_memLp.norm.add hXE.norm
    apply hmaj.of_le
      ((hPs.continuousOn_fderiv_of_isOpen hV (by simp)).aestronglyMeasurable hV.measurableSet)
    exact Eventually.of_forall (fun z => by
      change ‖fderiv ℝ P z‖ ≤ ‖‖fderiv ℝ P z-fderiv ℝ X z‖+‖fderiv ℝ X z‖‖
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc
        _ = ‖(fderiv ℝ P z-fderiv ℝ X z)+fderiv ℝ X z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _)
  let WP : DeGiorgi.MemW1pWitness 2 (P ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' V) := by
    apply localSobolevChangeDomain (V := complexPlaneCoordinates ⁻¹' V) (Wp.congr_ae ?_) he.symm
    filter_upwards [ae_restrict_mem ((isOpen_physicalPlaneDomain hG).inter isOpen_ball).measurableSet] with x hx
    change η (complexPlaneCoordinates x)*P (complexPlaneCoordinates x) = P (complexPlaneCoordinates x)
    rw [hη _ ⟨hx.1, by simpa only [mem_ball, dist_zero_right, complexPlaneCoordinates_norm] using hx.2⟩, one_mul]
  let WX : DeGiorgi.MemW1pWitness 2 (X ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' V) := by
    apply localSobolevChangeDomain (V := complexPlaneCoordinates ⁻¹' V) (Wx.congr_ae ?_) he.symm
    filter_upwards [ae_restrict_mem ((isOpen_physicalPlaneDomain hG).inter isOpen_ball).measurableSet] with x hx
    exact (show X (complexPlaneCoordinates x) = (M.function (complexPlaneCoordinates x)).re from by
      simpa only [X, planeSphere, extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hx.1).symm
  have hn := complex_weak_gradient_difference_L2 hV hPs hXs hPE hXE WP WX
  have hgradP : WP.weakGrad = Wp.weakGrad := by rfl
  have hgradX : WX.weakGrad = Wx.weakGrad := by rfl
  rw [hgradP, hgradX, he] at hn
  rw [hn]
  exact S.priority_error
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.HolomorphicWeakRows ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complex_weak_gradient_norm
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D))
    (W : DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates) (complexPlaneCoordinates ⁻¹' D)) :
    (fun x => ‖W.weakGrad x‖) =ᵐ[volume.restrict (complexPlaneCoordinates ⁻¹' D)]
      fun x => ‖fderiv ℝ f (complexPlaneCoordinates x)‖ := by
  filter_upwards [complex_weak_gradient_ae hD hf hE W] with x hx
  rw [hx, complex_plane_covector_norm]
 theorem holomorphic_weak_rows_norm_eq
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D)
    (hEr : MemLp (fderiv ℝ (fun z => (f z).re)) 2 (volume.restrict D))
    (hEi : MemLp (fderiv ℝ (fun z => (f z).im)) 2 (volume.restrict D))
    (Wr : DeGiorgi.MemW1pWitness 2 (fun x => (f (complexPlaneCoordinates x)).re)
      (complexPlaneCoordinates ⁻¹' D))
    (Wi : DeGiorgi.MemW1pWitness 2 (fun x => (f (complexPlaneCoordinates x)).im)
      (complexPlaneCoordinates ⁻¹' D)) :
    (fun x => ‖Wr.weakGrad x‖) =ᵐ[volume.restrict (complexPlaneCoordinates ⁻¹' D)]
      fun x => ‖Wi.weakGrad x‖ := by
  have hs : ContDiffOn ℝ ∞ f D := (hf.contDiffOn hD).restrict_scalars ℝ
  have hr := complex_weak_gradient_norm hD (Complex.reCLM.contDiff.comp_contDiffOn hs) hEr Wr
  have hi := complex_weak_gradient_norm hD (Complex.imCLM.contDiff.comp_contDiffOn hs) hEi Wi
  filter_upwards [hr,hi,ae_restrict_mem (hD.preimage complexPlaneCoordinates.continuous).measurableSet] with x hxr hxi hx
  rw [hxr,hxi]
  change ‖fderiv ℝ (fun z => (f z).re) (complexPlaneCoordinates x)‖ =
    ‖fderiv ℝ (fun z => (f z).im) (complexPlaneCoordinates x)‖
  have hd := (hf _ hx).differentiableAt (hD.mem_nhds hx)
  have he := (holomorphic_real_fderiv_norm_sq hd).trans (holomorphic_imag_fderiv_norm_sq hd).symm
  nlinarith [norm_nonneg (fderiv ℝ (fun z => (f z).re) (complexPlaneCoordinates x)),
    norm_nonneg (fderiv ℝ (fun z => (f z).im) (complexPlaneCoordinates x))]
 theorem weak_pair_indicator_bound
    {U S : Set EuclideanPlane} (hS : MeasurableSet S)
    {a b : EuclideanPlane → EuclideanPlane}
    (ha : MemLp a 2 (volume.restrict U)) (hb : MemLp b 2 (volume.restrict U))
    (heq : (fun x => ‖a x‖) =ᵐ[volume.restrict U] fun x => ‖b x‖) :
    (eLpNorm (S.indicator (fun x => ‖weakPairDifferential (a x) (b x)‖)) 2
      (volume.restrict U)).toReal ≤
      2*(eLpNorm (S.indicator (fun x => ‖a x‖)) 2 (volume.restrict U)).toReal := by
  have hA := ha.norm.indicator hS
  have hB := (weakPairDifferential_memLp ha hb).1.norm.indicator hS
  have hz : MemLp (fun _ : EuclideanPlane => (0 : ℝ)) 2 (volume.restrict U) := MemLp.zero'
  have hh := l2_three_term_bound (a := 2) (b := 0) (c := 0) (by norm_num) le_rfl le_rfl
    hB.aestronglyMeasurable hA hz hz
    (Eventually.of_forall (fun x => by exact indicator_nonneg (fun _ _ => norm_nonneg _) x))
    (Eventually.of_forall (fun _ => le_rfl)) (Eventually.of_forall (fun _ => le_rfl)) (by
      filter_upwards [heq] with x hx
      by_cases hs : x ∈ S
      · simp only [indicator_of_mem hs, Real.norm_eq_abs, abs_norm, zero_mul, add_zero]
        exact (weakPairDifferential_norm_le _ _).trans (by rw [← hx]; ring_nf; exact le_rfl)
      · simp only [indicator_of_notMem hs, norm_zero, mul_zero, add_zero, le_refl])
  simpa only [zero_mul, add_zero] using hh.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelWorkingGradients ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem working_rows_norm_eq (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (fun x => ‖Wx.weakGrad x‖) =ᵐ[volume.restrict (physicalPlaneDomain G ∩ ball 0 L)]
      fun x => ‖Wy.weakGrad x‖ := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have he : complexPlaneCoordinates ⁻¹' (D ∩ ball 0 L) = physicalPlaneDomain G ∩ ball 0 L := by
    ext x
    simp only [mem_preimage, mem_inter_iff, D, mem_ofPred_eq, mem_ball,
      dist_zero_right, complexPlaneCoordinates_norm]
    rfl
  obtain ⟨hEr,hEi⟩ := M.source_coordinate_memLp hG hinf L
  have hf : DifferentiableOn ℂ M.function (D ∩ ball 0 L) := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz.1)).differentiableWithinAt
  have h := holomorphic_weak_rows_norm_eq (hD.inter isOpen_ball) hf hEr hEi
  rw [he] at h
  exact h Wx Wy
 theorem working_horizontal_norm (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (fun x => ‖Wx.weakGrad x‖) =ᵐ[volume.restrict (physicalPlaneDomain G ∩ ball 0 L)]
      fun x => ‖fderiv ℝ (fun z : ℂ => M.horizontalSection (z : Sphere)) (complexPlaneCoordinates x)‖ := by
  let D := {z : ℂ | (z : Sphere) ∈ G}
  have hD : IsOpen D := hG.preimage OnePoint.continuous_coe
  have he : complexPlaneCoordinates ⁻¹' (D ∩ ball 0 L) = physicalPlaneDomain G ∩ ball 0 L := by
    ext x
    simp only [mem_preimage, mem_inter_iff, D, mem_ofPred_eq, mem_ball,
      dist_zero_right, complexPlaneCoordinates_norm]
    rfl
  have hf : DifferentiableOn ℂ M.function D := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)).differentiableWithinAt
  have hs : ContDiffOn ℝ ∞ (fun z => (M.function z).re) (D ∩ ball 0 L) := (Complex.reCLM.contDiff.comp_contDiffOn ((hf.contDiffOn hD).restrict_scalars ℝ)).mono
    (inter_subset_left : D ∩ ball 0 L ⊆ D)
  have hn := complex_weak_gradient_norm (hD.inter isOpen_ball) hs
    (M.source_coordinate_memLp hG hinf L).1
  rw [he] at hn
  filter_upwards [hn Wx, ae_restrict_mem ((isOpen_physicalPlaneDomain hG).inter isOpen_ball).measurableSet] with x hx hxU
  rw [hx]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hD.mem_nhds hxU.1] with z hz
  exact (show M.horizontalSection (z : Sphere) = (M.function z).re from by
    simpa only [planeSphere, extendAtInfinity_coe, finiteCoord_coe] using M.horizontalSection_on_domain hz).symm
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelSelectedSupport ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem selected_support_error (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L δ ε : ℝ} (H : ControlledHeight R d)
    {W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H W A L δ ε)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (eLpNorm ((complexPlaneCoordinates ⁻¹' ⋃ n, support (S.cutoff n)).indicator
      (fun x => ‖weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)‖)) 2
        (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal < 2*ε := by
  let C := ⋃ n, support (S.cutoff n)
  have hC : MeasurableSet C := MeasurableSet.iUnion
    (fun n => (S.cutoff_smooth n).continuous.isOpen_support.measurableSet)
  have hCp : MeasurableSet (complexPlaneCoordinates ⁻¹' C) :=
    hC.preimage complexPlaneCoordinates.continuous.measurable
  have hb := weak_pair_indicator_bound hCp Wx.weakGrad_memLp Wy.weakGrad_memLp
    (M.working_rows_norm_eq hG hinf L Wx Wy)
  have he : eLpNorm ((complexPlaneCoordinates ⁻¹' C).indicator (fun x => ‖Wx.weakGrad x‖)) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L)) =
      eLpNorm (C.indicator (fun z => ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖)) 2
        (volume.restrict ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L)) := by
    have hn := M.working_horizontal_norm hG hinf L Wx
    have hind : (complexPlaneCoordinates ⁻¹' C).indicator (fun x => ‖Wx.weakGrad x‖) =ᵐ[
        volume.restrict (physicalPlaneDomain G ∩ ball 0 L)]
        (C.indicator (fun z => ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖)) ∘
          complexPlaneCoordinates := by
      filter_upwards [hn] with x hx
      by_cases hc : complexPlaneCoordinates x ∈ C
      · simpa only [indicator_of_mem hc, indicator_of_mem (show x ∈ complexPlaneCoordinates ⁻¹' C from hc), Function.comp_apply] using hx
      · simp only [Function.comp_apply, indicator_of_notMem hc,
          indicator_of_notMem (show x ∉ complexPlaneCoordinates ⁻¹' C from hc)]
    rw [eLpNorm_congr_ae hind]
    have hD := (hG.preimage OnePoint.continuous_coe).inter (isOpen_ball (x := (0 : ℂ)) (ε := L))
    have hp : complexPlaneCoordinates ⁻¹' ({z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L) =
        physicalPlaneDomain G ∩ ball 0 L := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right,
        complexPlaneCoordinates_norm]
      rfl
    have hm := (M.horizontalSection_plane_memLp hG hinf L).norm.indicator hC
    have hh := eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
      (complexPlaneCoordinates_measurePreserving.restrict_preimage hD.measurableSet) (p := 2)
    simpa only [hp] using hh
  rw [he] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_left S.support_error (by norm_num))
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ModelSelectedBarrier ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem selected_barrier_error (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L δ ε : ℝ} (H : ControlledHeight R d)
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L δ ε)
    (η : ℂ → ℝ) (θ : EuclideanPlane → ℝ)
    (hη : ∀ z ∈ {z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L, η z = 1)
    (hθ : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 L,
      θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1)
    (hp : Continuous (M.compactPrioritySource S.cutoff S.value η))
    (hq : Continuous (M.compactHeightSource H (flattenValues S.heightValues) θ))
    (Wp : DeGiorgi.MemW1pWitness 2 (M.compactPrioritySource S.cutoff S.value η)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wq : DeGiorgi.MemW1pWitness 2 (M.compactHeightSource H (flattenValues S.heightValues) θ)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L))
    (E : DeGiorgi.MemW1pWitness 2 (planeInverseTransport (extendAtInfinity M.function)
      (fun y => θ y*(flattenValues S.heightValues (H.height (complexPlaneCoordinates y))-y 1)))
      (physicalPlaneDomain G))
    {ν δv : ℝ} (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hδv : 0 ≤ δv)
    (hE : (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) ≤ ν^2)
    (hheight : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 L,
      |H.height (M.function (complexPlaneCoordinates x))-(M.function (complexPlaneCoordinates x)).im| ≤ δv)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B M₁ M₂ : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hΦb : ∀ z, ‖Φ z‖ ≤ B) (hbound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M₁)
    (hlip : ∀ z w, ‖fderiv ℝ Φ z-fderiv ℝ Φ w‖ ≤ M₂*‖z-w‖) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair
        (M.compactPrioritySource S.cutoff S.value η x)
        (M.compactHeightSource H (flattenValues S.heightValues) θ x)))
      (physicalPlaneDomain G ∩ ball 0 L),
      (eLpNorm (fun x => W.weakGrad x-planeCovectorGradient
        ((fderiv ℝ Φ (planePair ((M.function (complexPlaneCoordinates x)).re)
          ((M.function (complexPlaneCoordinates x)).im))).comp
          (weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)))) 2
            (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤
      M₁*(ε+ν)+(M₂*(δ+δv))*(eLpNorm
        (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
          (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal+4*M₁*ε := by
  let U := physicalPlaneDomain G ∩ ball (0 : EuclideanPlane) L
  let C := complexPlaneCoordinates ⁻¹' ⋃ n, support (S.cutoff n)
  have hU : IsOpen U := (isOpen_physicalPlaneDomain hG).inter isOpen_ball
  have hUf : volume U ≠ (⊤ : ℝ≥0∞) := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hC : MeasurableSet C := (MeasurableSet.iUnion
    (fun n => (S.cutoff_smooth n).continuous.isOpen_support.measurableSet)).preimage
      complexPlaneCoordinates.continuous.measurable
  have hpE := M.priority_weak_error hG hinf H S η hη Wp Wx
  have hqE := M.compact_height_source_error_L2 H (flattenValues S.heightValues) θ
    hU inter_subset_left hθ Wq Wy E hE
  have hqE' : (eLpNorm (fun x => Wq.weakGrad x-Wy.weakGrad x) 2 (volume.restrict U)).toReal ≤ ν := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x => Wq.weakGrad x-Wy.weakGrad x) 2 (volume.restrict U))]
  have hsE := M.selected_support_error hG hinf H S Wx Wy
  obtain ⟨W,hW,hn⟩ := local_weak_barrier_bound hU hUf hC hp hq Wp Wq Wx Wy
    hΦ hB hM₁ hM₂ (add_nonneg hδ hδv) hΦb hbound hlip (fun x hx hxc =>
      M.compact_pair_error_outside_support H (flattenValues S.heightValues)
        (fun t => (S.height_close t).le) η θ S.cutoff S.value hx.1
        (hη _ ⟨hx.1, by simpa only [mem_ball, dist_zero_right, complexPlaneCoordinates_norm] using hx.2⟩)
        (hθ x hx) (hheight x hx) hxc)
  refine ⟨W,hn.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hpE.le hqE') hM₁
  have h₂ := mul_le_mul_of_nonneg_left hsE.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM₁)
  calc
    _ ≤ M₁*(ε+ν)+(M₂*(δ+δv))*(eLpNorm
        (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
        (volume.restrict U)).toReal+(2*M₁)*(2*ε) :=
      add_le_add (add_le_add h₁ le_rfl) h₂
    _ = _ := by ring
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierErrorBudgets ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_barrier_error_budget {η M₁ M₂ N : ℝ}
    (hη : 0 < η) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hN : 0 ≤ N) :
    ∃ t : ℝ, 0 < t ∧ M₁*(t+t)+(M₂*(t+t))*N+4*M₁*t < η/3 := by
  let C := 6*M₁+2*M₂*N+1
  have hC : 0 < C := by dsimp only [C]; positivity
  let t := (η/3)/C
  have ht : 0 < t := div_pos (by positivity) hC
  have he : t*C = η/3 := div_mul_cancel₀ _ hC.ne'
  refine ⟨t,ht,?_⟩
  have he' : M₁*(t+t)+(M₂*(t+t))*N+4*M₁*t = t*C-t := by dsimp only [C]; ring
  rw [he',he]
  linarith
 theorem exists_height_error_scale (C₀ C₁ V : ℝ) {ν b : ℝ}
    (hν : 0 < ν) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < b ∧
      2*C₀^2*(2*t+4*Real.pi*t)+4*C₁^2*(t+t)^2*V < ν^2 := by
  let E := fun t : ℝ => 2*C₀^2*(2*t+4*Real.pi*t)+4*C₁^2*(t+t)^2*V
  have hc : Continuous E := by dsimp only [E]; fun_prop
  have hzero : E 0 < ν^2 := by dsimp only [E]; nlinarith [sq_pos_of_pos hν]
  have ho : IsOpen ({t : ℝ | E t < ν^2} ∩ Iio b) :=
    (isOpen_lt hc continuous_const).inter isOpen_Iio
  have hn := ho.mem_nhds (show (0 : ℝ) ∈ {t : ℝ | E t < ν^2} ∩ Iio b from ⟨hzero,hb⟩)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have ht : r/2 ∈ ball (0 : ℝ) r := by
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  exact ⟨r/2,half_pos hr,(hsub ht).2,(hsub ht).1⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedHeightError ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem height_error_energy_mono {C₀ C₁ V e d : ℝ}
    (hd : d ≤ e) :
    2*C₀^2*(2*e+4*Real.pi*d)+4*C₁^2*(e+e)^2*V ≤
      2*C₀^2*(2*e+4*Real.pi*e)+4*C₁^2*(e+e)^2*V := by
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))
  · positivity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem FlattenedSourceSelection.exists_small_height_error
    (M : CompactScalarModel G u) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L e : ℝ} (H : ControlledHeight R d)
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L e e) (he : 0 < e) (hde : d ≤ e)
    (θ : EuclideanPlane → ℝ) (hθ : ContDiff ℝ ∞ θ) (hsθ : HasCompactSupport θ)
    (hθA : tsupport θ ⊆ ball 0 A) {C : ℝ} (hC : 0 ≤ C)
    (hθunit : ∀ x, θ x ∈ Icc (0 : ℝ) 1) (hθd : ∀ x, ‖fderiv ℝ θ x‖ ≤ C)
    (hclose : ∀ x ∈ ball (0 : EuclideanPlane) A,
      |H.height (complexPlaneCoordinates x)-x 1| ≤ e)
    {ν : ℝ} (hbudget : 2*(2*e+4*Real.pi*e)+4*C^2*(e+e)^2*
      (volume (ball (0 : EuclideanPlane) A)).toReal < ν^2) :
    ∃ E : DeGiorgi.MemW1pWitness 2 (planeInverseTransport (extendAtInfinity M.function)
        (fun y => θ y*(flattenValues S.heightValues (H.height (complexPlaneCoordinates y))-y 1)))
        (physicalPlaneDomain G),
      (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) < ν^2 := by
  obtain ⟨E,hE⟩ := M.compact_height_error_transport hG hinf H A
    (flattenValues S.heightValues) (flattenValues_lipschitz S.height_open.measurableSet).continuous
    S.heightWitness he he.le he.le S.height_error (fun t => (S.height_close t).le) hclose
    θ hθ hsθ hθA (show (0 : ℝ) ≤ 1 by norm_num) hC
    (fun x => by rw [abs_of_nonneg (hθunit x).1]; exact (hθunit x).2) hθd
  refine ⟨E,hE.trans_lt ?_⟩
  have hm := height_error_energy_mono (C₀ := 1) (C₁ := C)
    (V := (volume (ball (0 : EuclideanPlane) A)).toReal) hde
  norm_num only [one_pow, mul_one] at hm
  simpa only [one_pow, mul_one] using hm.trans_lt hbudget
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelLocalizedSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exists_flattened_source_selection_in_ball (M : CompactScalarModel G u)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hB : IsCompact {z : ℂ | (z : Sphere) ∉ G})
    (hne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    {C : ℝ} (hC : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 C)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    {R d : ℝ} (H : ControlledHeight R d)
    (hHz : ∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
      heightLimitGradient H.error₀ H.error₁ x = 0)
    (A L : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : FlattenedSourceSelection M H W A L δ ε,
      ∀ n, support (S.cutoff n) ⊆ ball 0 C := by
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
      b hb z hz hcover hK (fun n => N n ∩ ball 0 C)
      (fun n => ((hN n).1.inter isOpen_ball).mem_nhds ⟨(hN n).2, hC (hb n)⟩) L hε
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
    old_constant := ?_, height_constant := ?_ }, ?_⟩
  · intro i n
    refine ⟨flattenValues (O i) (sphereFromPlaneFunction (u i) (b n : Sphere)), ?_⟩
    intro x hx
    exact hOld n i (hrN n ((hχ n).2.2.1 (subset_tsupport _ hx.2))).1
  · intro n
    refine ⟨flattenValues V (M.heightSection H (b n : Sphere)), ?_⟩
    intro x hx
    exact hHeight n (hrN n ((hχ n).2.2.1 (subset_tsupport _ hx.2))).1
  · intro n x hx
    exact (hrN n ((hχ n).2.2.1 (subset_tsupport _ hx))).2
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PreparedHeightSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_small_selected_height_data
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ)
    (hB : IsCompact {z : ℂ | (z : Sphere) ∉ G})
    (hBne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hne : Nonempty (CompactScalarModel G u))
    {R C : ℝ} (hR : 0 < R) (hsource : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G)
    (hC : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 C)
    (A L : ℝ) (θ : EuclideanPlane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hsθ : HasCompactSupport θ) (hθA : tsupport θ ⊆ ball 0 A)
    {Cθ : ℝ} (hCθ : 0 ≤ Cθ) (hθunit : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθd : ∀ x, ‖fderiv ℝ θ x‖ ≤ Cθ)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    ∃ e : ℝ, 0 < e ∧ e < b ∧ ∃ d : ℝ, 0 < d ∧ d < e ∧
      ∃ M : CompactScalarModel G u, ∃ H : ControlledHeight (3*R+1) d,
      ∃ S : CompactScalarModel.FlattenedSourceSelection M H Wold A L e e,
        (∀ z ∈ closedBall 0 A, |H.height z-z.im| < e) ∧
        (∀ n, support (S.cutoff n) ⊆ ball 0 C) ∧
        ∃ E : DeGiorgi.MemW1pWitness 2 (planeInverseTransport (extendAtInfinity M.function)
          (fun y => θ y*(flattenValues S.heightValues (H.height (complexPlaneCoordinates y))-y 1)))
          (physicalPlaneDomain G),
          (∀ᵐ x ∂volume.restrict (physicalPlaneDomain (extendAtInfinity M.function '' G))ᶜ,
            heightLimitGradient H.error₀ H.error₁ x = 0) ∧
          (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) < t^2 := by
  obtain ⟨e,he,heb,hbudget⟩ := exists_height_error_scale 1 Cθ
    (volume (ball (0 : EuclideanPlane) A)).toReal ht hb
  obtain ⟨d,hd,hde,M,H,hHz,hclose⟩ := exists_close_model_height hsolver hprincipal hgreen harea
    hG hinf hu hs hne hR hsource (isCompact_closedBall (0 : ℂ) A) he he
  obtain ⟨S,hS⟩ := M.exists_flattened_source_selection_in_ball hsard hsch hcoarea
    hG hconn hinf hTD hB hBne hC hu hs Wold H hHz A L he he
  have hclose' : ∀ x ∈ ball (0 : EuclideanPlane) A,
      |H.height (complexPlaneCoordinates x)-x 1| ≤ e := by
    intro x hx
    have hz : complexPlaneCoordinates x ∈ closedBall (0 : ℂ) A := by
      simpa only [mem_closedBall, dist_zero_right, complexPlaneCoordinates_norm] using
        (show ‖x‖ ≤ A from (mem_ball_zero_iff.mp hx).le)
    exact (hclose _ hz).le
  have hbudget' : 2*(2*e+4*Real.pi*e)+4*Cθ^2*(e+e)^2*
      (volume (ball (0 : EuclideanPlane) A)).toReal < t^2 := by
    simpa only [one_pow, mul_one] using hbudget
  obtain ⟨E,hE⟩ := S.exists_small_height_error M hG hinf H he hde.le θ hθ hsθ hθA
    hCθ hθunit hθd hclose' hbudget'
  exact ⟨e,he,heb,d,hd,hde,M,H,S,hclose,hS,E,hHz,hE⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RestrictedFlattenedSelection ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 public def FlattenedSourceSelection.restrictWorking
    (M : CompactScalarModel G u) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L L' δ ε : ℝ} {H : ControlledHeight R d}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L δ ε) (hL : L' ≤ L) :
    FlattenedSourceSelection M H Wold A L' δ ε := by
  let U := {z : ℂ | (z : Sphere) ∈ G} ∩ ball (0 : ℂ) L
  let V := {z : ℂ | (z : Sphere) ∈ G} ∩ ball (0 : ℂ) L'
  have hVU : V ⊆ U := inter_subset_inter_right _ (ball_subset_ball hL)
  have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  have hsupport := (M.horizontalSection_plane_memLp hG hinf L).norm.indicator
    (MeasurableSet.iUnion (fun n => (S.cutoff_smooth n).continuous.isOpen_support.measurableSet))
  refine {
    oldValues := S.oldValues, old_open := S.old_open, oldWitness := S.oldWitness
    old_close := S.old_close, old_error := S.old_error
    heightValues := S.heightValues, height_open := S.height_open, heightWitness := S.heightWitness
    height_close := S.height_close, height_error := S.height_error
    center := S.center, center_outside := S.center_outside, target := S.target
    target_projection := S.target_projection, radius := S.radius, radius_pos := S.radius_pos
    radius_tendsto := S.radius_tendsto, cutoff := S.cutoff, cutoff_smooth := S.cutoff_smooth
    cutoff_support := S.cutoff_support, cutoff_unit := S.cutoff_unit, value := S.value
    value_eq := S.value_eq, priority_continuous := S.priority_continuous
    priority_error_memLp := S.priority_error_memLp.mono_measure hμ
    priority_error := ?_, support_error := ?_
    old_constant := S.old_constant, height_constant := S.height_constant }
  · exact (ENNReal.toReal_mono S.priority_error_memLp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hμ)).trans_lt S.priority_error
  · exact (ENNReal.toReal_mono hsupport.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hμ)).trans_lt S.support_error
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedOldError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem FlattenedSourceSelection.old_errors (M : CompactScalarModel G u)
    {R d A L e δ : ℝ} {H : ControlledHeight R d}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L e e)
    (hδ : 0 < δ) (heδ : e ≤ δ) (heδsq : e ≤ δ^2) (i : Fin m) :
    (∀ x, |flattenValues (S.oldValues i) (u i x)-u i x| < δ) ∧
    (eLpNorm (fun x => (S.oldWitness i).weakGrad x-(Wold i).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G))).toReal < δ := by
  refine ⟨fun x => (S.old_close i (u i x)).trans_le heδ,?_⟩
  have hm := ((S.oldWitness i).weakGrad_memLp.sub (Wold i).weakGrad_memLp).norm
  have hE : (∫⁻ x in physicalPlaneDomain G,
      ENNReal.ofReal (‖(S.oldWitness i).weakGrad x-(Wold i).weakGrad x‖^2)) <
        ENNReal.ofReal (δ^2) := (S.old_error i).trans_le (ENNReal.ofReal_le_ofReal heδsq)
  have hi := indicator_L2_norm_lt_of_energy_lt hm MeasurableSet.univ hδ
    (by simpa only [Measure.restrict_univ, Pi.sub_apply] using hE)
  have hnorm : AEStronglyMeasurable
      (fun x => (S.oldWitness i).weakGrad x-(Wold i).weakGrad x)
      (volume.restrict (physicalPlaneDomain G)) :=
    ((S.oldWitness i).weakGrad_memLp.sub (Wold i).weakGrad_memLp).aestronglyMeasurable
  have hi' : (eLpNorm (fun x => ‖(S.oldWitness i).weakGrad x-(Wold i).weakGrad x‖) 2
      (volume.restrict (physicalPlaneDomain G))).toReal < δ := by
    simpa only [indicator_univ, Pi.sub_apply] using hi
  rwa [eLpNorm_norm] at hi'
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelExteriorEstimate ===
section
open Set Function Filter MeasureTheory Metric Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem exterior_deviation_le (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) {R : ℝ} (hR : 0 < R)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G) :
    ∀ z : ℂ, 2*R ≤ ‖z‖ → ‖M.function z-z‖ ≤ R := by
  have hsub {z : ℂ} (hz : R < ‖z‖) : (z : Sphere) ∈ G := by
    apply hsource
    rintro ⟨w,hw,he⟩
    have hwz : w = z := OnePoint.coe_injective he
    subst w
    have := mem_ball_zero_iff.mp hw
    linarith
  have hf : DifferentiableOn ℂ M.function {z | R < ‖z‖} := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ (hsub hz))).differentiableWithinAt
  have hi : InjOn M.function {z | R < ‖z‖} := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply M.conformal.bijOn.injOn (hsub hz) (hsub hw)
    simpa only [extendAtInfinity_coe] using congrArg ((↑) : ℂ → Sphere) he
  have hn : (fun z : ℂ => M.function z-z) =O[cobounded ℂ] (fun z => z⁻¹) := by
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using M.normalized.2
  exact harea.scaled_exterior_bound hR hf hi hn
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.OuterBarrierMargin ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem outer_pair_margin {P H z c : EuclideanPlane} {a e C r η : ℝ}
    (hPH : ‖P-H‖ ≤ e) (hHz : ‖H-z‖ ≤ a) (hc : ‖c‖ ≤ C)
    (hz : r+η+e+a+C ≤ ‖z‖) : r+η ≤ ‖P-c‖ := by
  have h₁ : ‖z‖ ≤ ‖z-H‖+‖H‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-H) H
  have h₂ : ‖H‖ ≤ ‖H-P‖+‖P-c‖+‖c‖ := by
    have hh := norm_add_le (H-P) ((P-c)+c)
    simpa only [sub_add_cancel, add_assoc] using hh.trans
      (add_le_add le_rfl (norm_add_le (P-c) c))
  rw [norm_sub_rev z H] at h₁
  rw [norm_sub_rev H P] at h₂
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedOuterMargin ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem planePair_eq_complex_symm (z : ℂ) :
    planePair z.re z.im = complexPlaneCoordinates.symm z := by
  apply complexPlaneCoordinates.injective
  apply Complex.ext <;> simp [complexPlaneCoordinates_apply]
 theorem planePair_sub_norm (z : ℂ) (x : EuclideanPlane) :
    ‖planePair z.re z.im-x‖ = ‖z-complexPlaneCoordinates x‖ := by
  rw [planePair_eq_complex_symm]
  rw [← complexPlaneCoordinates_norm (complexPlaneCoordinates.symm z-x),
    map_sub, complexPlaneCoordinates.apply_symm_apply]
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem selected_pair_outer_margin (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem)
    {R d R₀ A L δ ε v C r σ : ℝ} (H : ControlledHeight R d)
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L δ ε)
    (hR₀ : 0 < R₀) (hsource : (((↑) : ℂ → Sphere) '' ball 0 R₀)ᶜ ⊆ G)
    (η : ℂ → ℝ) (θ : EuclideanPlane → ℝ)
    {x : EuclideanPlane} (hx : x ∈ physicalPlaneDomain G)
    (hη : η (complexPlaneCoordinates x) = 1)
    (hθ : θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1)
    (hH : |H.height (M.function (complexPlaneCoordinates x))-
      (M.function (complexPlaneCoordinates x)).im| ≤ v)
    (hs : complexPlaneCoordinates x ∉ ⋃ n, support (S.cutoff n))
    (hxR : 2*R₀ ≤ ‖x‖) {c : EuclideanPlane} (hc : ‖c‖ ≤ C)
    (hmargin : r+σ+(δ+v)+R₀+C ≤ ‖x‖) :
    r+σ ≤ ‖planePair (M.compactPrioritySource S.cutoff S.value η x)
      (M.compactHeightSource H (flattenValues S.heightValues) θ x)-c‖ := by
  have hp := M.compact_pair_error_outside_support H (flattenValues S.heightValues)
    (fun t => (S.height_close t).le) η θ S.cutoff S.value hx hη hθ hH hs
  have hex := M.exterior_deviation_le harea hR₀ hsource (complexPlaneCoordinates x)
    (by simpa only [complexPlaneCoordinates_norm] using hxR)
  have hmodel : ‖planePair (M.function (complexPlaneCoordinates x)).re
      (M.function (complexPlaneCoordinates x)).im-x‖ ≤ R₀ := by
    rwa [planePair_sub_norm]
  exact outer_pair_margin hp hmodel hc hmargin
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexPhysicalGradient ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem complex_weak_physical_gradient_ae
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) (hE : MemLp (fderiv ℝ f) 2 (volume.restrict D))
    (W : DeGiorgi.MemW1pWitness 2 (f ∘ complexPlaneCoordinates)
      (complexPlaneCoordinates ⁻¹' D)) :
    W.weakGrad =ᵐ[volume.restrict (complexPlaneCoordinates ⁻¹' D)] fun x =>
      planeCovectorGradient (fderiv ℝ (f ∘ complexPlaneCoordinates) x) := by
  filter_upwards [complex_weak_gradient_ae hD hf hE W,
    ae_restrict_mem (hD.preimage complexPlaneCoordinates.continuous).measurableSet] with x hx hxD
  rw [hx]
  congr 1
  rw [fderiv_comp x ((hf.contDiffAt (hD.mem_nhds hxD)).differentiableAt (by simp))
    complexPlaneCoordinates.differentiableAt, complexPlaneCoordinates.fderiv]
 theorem weakPairDifferential_covectors (a b : EuclideanPlane →L[ℝ] ℝ) :
    weakPairDifferential (planeCovectorGradient a) (planeCovectorGradient b) =
      a.smulRight (EuclideanSpace.single (0 : Fin 2) 1)+
      b.smulRight (EuclideanSpace.single (1 : Fin 2) 1) := by
  unfold weakPairDifferential planeCovectorGradient
  rw [← plane_covector_of_basis a, ← plane_covector_of_basis b]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelSmoothBarrier ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem smooth_barrier_pullback (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ) :
    ∃ V : DeGiorgi.MemW1pWitness 2
        (planeInverseTransport (extendAtInfinity M.function) Φ) (physicalPlaneDomain G),
      (∀ x, V.weakGrad x = planeCovectorGradient
        (fderiv ℝ (planeInverseTransport (extendAtInfinity M.function) Φ) x)) ∧
      (∫ x in physicalPlaneDomain G, ‖V.weakGrad x‖^2) ≤
        ∫ x : EuclideanPlane, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2 := by
  obtain ⟨hfc,hmap,fi,hfic,hfimap,hl,hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence fi (extendAtInfinity M.function)
      (extendAtInfinity M.function '' G) G :=
    ⟨fun p hp => hfic.isSmoothSphereAt M.image_open hp, hfimap,
      fun p hp => hfc.isSmoothSphereAt hG hp, hmap, hr, hl⟩
  have hfi : fi OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using hl _ hinf
  have hparts (i : Fin 2) : MemLp (fun x => fderiv ℝ Φ x (EuclideanSpace.single i 1)) 2 volume :=
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨hF,hD,hE⟩ := smooth_plane_energy_transport heq M.image_open hG
    ⟨_,hinf,rfl⟩ hfi hfic hΦ.contDiffOn (fun i => (hparts i).restrict _)
  let V := smoothPlaneSobolevWitness (isOpen_physicalPlaneDomain hG) hF
    (M.compact_target_pullback_memLp hG hinf hΦ.continuous hs) hD
  have hv (x : EuclideanPlane) : V.weakGrad x = planeCovectorGradient
      (fderiv ℝ (planeInverseTransport (extendAtInfinity M.function) Φ) x) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext i
    fin_cases i <;> simp [V, smoothPlaneSobolevWitness, planeCovectorGradient]
  have hi : Integrable (fun x : EuclideanPlane => (fderiv ℝ Φ x (EuclideanSpace.single 0 1))^2+
      (fderiv ℝ Φ x (EuclideanSpace.single 1 1))^2) volume :=
    (hparts 0).integrable_sq.add (hparts 1).integrable_sq
  refine ⟨V,hv,?_⟩
  calc
    _ = ∫ x in physicalPlaneDomain G,
        (fderiv ℝ (planeInverseTransport (extendAtInfinity M.function) Φ) x (EuclideanSpace.single 0 1))^2+
        (fderiv ℝ (planeInverseTransport (extendAtInfinity M.function) Φ) x (EuclideanSpace.single 1 1))^2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp only; rw [hv x, plane_norm_sq]; simp only [planeCovectorGradient,planePair_zero,planePair_one])
    _ = _ := hE
    _ ≤ ∫ x : EuclideanPlane, (fderiv ℝ Φ x (EuclideanSpace.single 0 1))^2+
        (fderiv ℝ Φ x (EuclideanSpace.single 1 1))^2 :=
      setIntegral_le_integral hi (Eventually.of_forall (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp only; rw [plane_norm_sq]; simp only [planeCovectorGradient,planePair_zero,planePair_one])
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelBarrierGradient ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem reference_barrier_value (M : CompactScalarModel G u)
    (Φ : EuclideanPlane → ℝ) (x : EuclideanPlane) :
    planeInverseTransport (extendAtInfinity M.function) Φ x =
      Φ (planePair ((M.function (complexPlaneCoordinates x)).re)
        ((M.function (complexPlaneCoordinates x)).im)) := by
  rw [planeInverseTransport_extendAtInfinity]
  simp only [planeSphere, extendAtInfinity_coe, sphereFromPlaneFunction_coe]
  congr 1
  apply complexPlaneCoordinates.injective
  rw [complexPlaneCoordinates.apply_symm_apply]
  simp only [complexPlaneCoordinates_apply, planePair_zero, planePair_one]
 theorem reference_barrier_gradient (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L))
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (V : DeGiorgi.MemW1pWitness 2 (planeInverseTransport (extendAtInfinity M.function) Φ)
      (physicalPlaneDomain G))
    (hV : ∀ x, V.weakGrad x = planeCovectorGradient
      (fderiv ℝ (planeInverseTransport (extendAtInfinity M.function) Φ) x)) :
    V.weakGrad =ᵐ[volume.restrict (physicalPlaneDomain G ∩ ball 0 L)] fun x =>
      planeCovectorGradient ((fderiv ℝ Φ (planePair ((M.function (complexPlaneCoordinates x)).re)
        ((M.function (complexPlaneCoordinates x)).im))).comp
          (weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x))) := by
  let D := {z : ℂ | (z : Sphere) ∈ G} ∩ ball (0 : ℂ) L
  have hD : IsOpen D := (hG.preimage OnePoint.continuous_coe).inter isOpen_ball
  have he : complexPlaneCoordinates ⁻¹' D = physicalPlaneDomain G ∩ ball 0 L := by
    ext x
    simp only [D, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right,
      complexPlaneCoordinates_norm]
    rfl
  have hf : DifferentiableOn ℂ M.function D := fun z hz =>
    (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz.1)).differentiableWithinAt
  have hs : ContDiffOn ℝ ∞ M.function D := (hf.contDiffOn hD).restrict_scalars ℝ
  have hx := complex_weak_physical_gradient_ae hD
    (Complex.reCLM.contDiff.comp_contDiffOn hs) (M.source_coordinate_memLp hG hinf L).1
  have hy := complex_weak_physical_gradient_ae hD
    (Complex.imCLM.contDiff.comp_contDiffOn hs) (M.source_coordinate_memLp hG hinf L).2
  rw [he] at hx hy
  filter_upwards [hx Wx,hy Wy,
    ae_restrict_mem ((isOpen_physicalPlaneDomain hG).inter isOpen_ball).measurableSet] with x hxr hxi hxD
  rw [hV x, hxr, hxi, weakPairDifferential_covectors]
  congr 1
  have hf' : DifferentiableAt ℝ (fun x => M.function (complexPlaneCoordinates x)) x :=
    ((hs.contDiffAt (hD.mem_nhds (show complexPlaneCoordinates x ∈ D from by
      change x ∈ complexPlaneCoordinates ⁻¹' D
      rw [he]
      exact hxD))).differentiableAt (by simp)).comp x
        complexPlaneCoordinates.differentiableAt
  have hr := Complex.reCLM.differentiableAt.comp x hf'
  have hi := Complex.imCLM.differentiableAt.comp x hf'
  have hc := (hΦ.differentiable (by simp) _).hasFDerivAt.comp x
    (hasFDerivAt_planePair hr.hasFDerivAt hi.hasFDerivAt)
  rw [funext (M.reference_barrier_value Φ)]
  exact hc.fderiv
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BarrierEnergyAssembly ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem l2_norm_le_error_add {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm (fun x => f x-g x) 2 μ).toReal+(eLpNorm g 2 μ).toReal := by
  have hd := hf.sub hg
  have hz : MemLp (fun _ : X => (0 : ℝ)) 2 μ := MemLp.zero'
  have h := l2_three_term_bound (a := 1) (b := 1) (c := 0) (by norm_num) (by norm_num) le_rfl
    hf.aestronglyMeasurable hd.norm hg.norm hz
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun _ => le_rfl))
    (Eventually.of_forall (fun x => by
      simpa only [one_mul, zero_mul, add_zero, Pi.sub_apply] using (calc
        ‖f x‖ = ‖(f x-g x)+g x‖ := by rw [sub_add_cancel]
        _ ≤ ‖f x-g x‖+‖g x‖ := norm_add_le _ _)))
  have hdn : AEStronglyMeasurable (fun x => f x-g x) μ := hd.aestronglyMeasurable
  have h' : (eLpNorm f 2 μ).toReal ≤
      (eLpNorm (fun x => ‖f x-g x‖) 2 μ).toReal+(eLpNorm (fun x => ‖g x‖) 2 μ).toReal := by
    simpa only [one_mul, zero_mul, add_zero, Pi.sub_apply] using h.2
  rw [eLpNorm_norm, eLpNorm_norm] at h'
  exact h'
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem barrier_energy_from_reference (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L))
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ)
    {f : EuclideanPlane → ℝ} (W : DeGiorgi.MemW1pWitness 2 f (physicalPlaneDomain G ∩ ball 0 L))
    {r s : ℝ} (hs0 : 0 ≤ s)
    (henergy : (∫ x : EuclideanPlane, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2) ≤ s^2)
    (herror : (eLpNorm (fun x => W.weakGrad x-planeCovectorGradient
      ((fderiv ℝ Φ (planePair ((M.function (complexPlaneCoordinates x)).re)
        ((M.function (complexPlaneCoordinates x)).im))).comp
          (weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)))) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ r) :
    (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ r+s := by
  let U := physicalPlaneDomain G ∩ ball (0 : EuclideanPlane) L
  obtain ⟨V,hV,hVE⟩ := M.smooth_barrier_pullback hG hinf hΦ hs
  have hVr := V.weakGrad_memLp.restrict (ball (0 : EuclideanPlane) L)
  rw [Measure.restrict_restrict measurableSet_ball, inter_comm] at hVr
  have hpart : (∫ x in U, ‖V.weakGrad x‖^2) ≤ s^2 := by
    apply le_trans (setIntegral_mono_set V.weakGrad_norm_memLp.integrable_sq
      (Eventually.of_forall (fun x => sq_nonneg _)) (Eventually.of_forall inter_subset_left))
    exact hVE.trans henergy
  have hn := integral_sq_eq_eLpNorm_toReal_sq hVr.norm
  rw [eLpNorm_norm] at hn
  have hnorm : (eLpNorm V.weakGrad 2 (volume.restrict U)).toReal ≤ s := by
    rw [hn] at hpart
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm V.weakGrad 2 (volume.restrict U))]
  have hfield := M.reference_barrier_gradient hG hinf L Wx Wy hΦ V hV
  have heq : (fun x => W.weakGrad x-V.weakGrad x) =ᵐ[volume.restrict U]
      (fun x => W.weakGrad x-planeCovectorGradient
        ((fderiv ℝ Φ (planePair ((M.function (complexPlaneCoordinates x)).re)
          ((M.function (complexPlaneCoordinates x)).im))).comp
            (weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)))) := by
    filter_upwards [hfield] with x hx
    rw [hx]
  have hdiff : (eLpNorm (fun x => W.weakGrad x-V.weakGrad x) 2 (volume.restrict U)).toReal ≤ r := by
    rw [eLpNorm_congr_ae heq]
    exact herror
  exact (l2_norm_le_error_add W.weakGrad_memLp hVr).trans (add_le_add hdiff hnorm)
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmallSelectedBarrierEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem small_selected_barrier_energy (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R d A L e t η N : ℝ} (H : ControlledHeight R d)
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    (S : FlattenedSourceSelection M H Wold A L e e)
    (he : 0 ≤ e) (het : e ≤ t) (ht : 0 ≤ t) (hηpos : 0 < η)
    (ζ : ℂ → ℝ) (θ : EuclideanPlane → ℝ)
    (hζ : ∀ z ∈ {z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 L, ζ z = 1)
    (hθ : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 L,
      θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1)
    (hp : Continuous (M.compactPrioritySource S.cutoff S.value ζ))
    (hq : Continuous (M.compactHeightSource H (flattenValues S.heightValues) θ))
    (Wp : DeGiorgi.MemW1pWitness 2 (M.compactPrioritySource S.cutoff S.value ζ)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wq : DeGiorgi.MemW1pWitness 2 (M.compactHeightSource H (flattenValues S.heightValues) θ)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L))
    (E : DeGiorgi.MemW1pWitness 2 (planeInverseTransport (extendAtInfinity M.function)
      (fun y => θ y*(flattenValues S.heightValues (H.height (complexPlaneCoordinates y))-y 1)))
      (physicalPlaneDomain G))
    (hE : (∫ x in physicalPlaneDomain G, E.weakGrad x 0^2+E.weakGrad x 1^2) ≤ t^2)
    (hheight : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 L,
      |H.height (M.function (complexPlaneCoordinates x))-(M.function (complexPlaneCoordinates x)).im| ≤ e)
    (hN : (eLpNorm (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ N)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hsΦ : HasCompactSupport Φ)
    {B M₁ M₂ : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hΦb : ∀ z, ‖Φ z‖ ≤ B) (hbound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M₁)
    (hlip : ∀ z w, ‖fderiv ℝ Φ z-fderiv ℝ Φ w‖ ≤ M₂*‖z-w‖)
    (henergy : (∫ x, ‖planeCovectorGradient (fderiv ℝ Φ x)‖^2) ≤ (η/3)^2)
    (hbudget : M₁*(t+t)+(M₂*(t+t))*N+4*M₁*t < η/3) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair
        (M.compactPrioritySource S.cutoff S.value ζ x)
        (M.compactHeightSource H (flattenValues S.heightValues) θ x)))
      (physicalPlaneDomain G ∩ ball 0 L),
      (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal < η := by
  obtain ⟨W,hW⟩ := M.selected_barrier_error hG hinf H S ζ θ hζ hθ hp hq Wp Wq Wx Wy E
    ht he he hE hheight (hΦ.of_le (by simp)) hB hM₁ hM₂ hΦb hbound hlip
  have hfirst : M₁*(e+t) ≤ M₁*(t+t) :=
    mul_le_mul_of_nonneg_left (add_le_add het le_rfl) hM₁
  have hsecond : (M₂*(e+e))*(eLpNorm
      (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ (M₂*(t+t))*N :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add het het) hM₂) hN
      ENNReal.toReal_nonneg (mul_nonneg hM₂ (add_nonneg ht ht))
  have hthird : 4*M₁*e ≤ 4*M₁*t := mul_le_mul_of_nonneg_left het (by positivity)
  have herror := hW.trans ((add_le_add (add_le_add hfirst hsecond) hthird))
  have htotal := M.barrier_energy_from_reference hG hinf L Wx Wy hΦ hsΦ W
    (show 0 ≤ η/3 by positivity) henergy herror
  refine ⟨W,?_⟩
  linarith
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FixedDiskCutoffs ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
 theorem exists_complex_disk_cutoff {r R : ℝ} (hrR : r < R) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ball 0 R ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ closedBall 0 r, f z = 1) := by
  obtain ⟨f,hf,hs,hsub,hu,hf1⟩ := exists_smooth_planar_cutoff
    (isCompact_closedBall (0 : ℂ) r) isOpen_ball (closedBall_subset_ball hrR)
  exact ⟨f,hf,hs,hsub,hu,fun z hz => hf1.self_of_nhdsSet z hz⟩
 theorem exists_physical_disk_cutoff {r R : ℝ} (hrR : r < R) :
    ∃ (f : EuclideanPlane → ℝ) (C : ℝ), 0 ≤ C ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball 0 R ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ closedBall 0 r, f x = 1) ∧
      (∀ x, ‖fderiv ℝ f x‖ ≤ C) := by
  obtain ⟨g,hg,hgs,hgsub,hgu,hg1⟩ := exists_complex_disk_cutoff hrR
  let f := g ∘ complexPlaneCoordinates
  have hf : ContDiff ℝ ∞ f := hg.comp complexPlaneCoordinates.contDiff
  have hs : HasCompactSupport f := hgs.comp_homeomorph complexPlaneCoordinates.toHomeomorph
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨f,max C 0,le_max_right _ _,hf,hs,?_,fun x => hgu _,?_,
    fun x => (hC x).trans (le_max_left _ _)⟩
  · rw [show f = g ∘ complexPlaneCoordinates.toHomeomorph from rfl, tsupport_comp_eq_preimage]
    intro x hx
    have hz := hgsub hx
    change complexPlaneCoordinates x ∈ ball (0 : ℂ) R at hz
    simpa only [mem_ball, dist_zero_right, complexPlaneCoordinates_norm] using hz
  · intro x hx
    apply hg1
    simpa only [mem_closedBall, dist_zero_right, complexPlaneCoordinates_norm] using hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelUniformRowEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem horizontalSection_fderiv_norm_sq (M : CompactScalarModel G u)
    (hG : IsOpen G) {z : ℂ} (hz : (z : Sphere) ∈ G) :
    ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖^2 = ‖deriv M.function z‖^2 := by
  have hh : (fun w : ℂ => M.horizontalSection (w : Sphere)) =ᶠ[𝓝 z]
      (fun w => (M.function w).re) := by
    filter_upwards [(hG.preimage OnePoint.continuous_coe).mem_nhds hz] with w hw
    simpa only [extendAtInfinity_coe,finiteCoord_coe] using M.horizontalSection_on_domain hw
  rw [hh.fderiv_eq]
  exact holomorphic_real_fderiv_norm_sq (finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz))
 theorem working_row_energy_le (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z : ℂ, (z : Sphere) ∈ G → z ∈ ball 0 L → ‖M.function z‖ ≤ K)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (∫ x in physicalPlaneDomain G ∩ ball 0 L, ‖Wx.weakGrad x‖^2) ≤ Real.pi*K^2 := by
  let D := {z : ℂ | (z : Sphere) ∈ G} ∩ ball (0 : ℂ) L
  have hD : IsOpen D := (hG.preimage OnePoint.continuous_coe).inter isOpen_ball
  have he : complexPlaneCoordinates ⁻¹' D = physicalPlaneDomain G ∩ ball 0 L := by
    ext x
    simp only [D, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right,
      complexPlaneCoordinates_norm]
    rfl
  have hder := integral_norm_deriv_sq_eq_image_area hD.measurableSet
    (fun z hz => finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz.1))
    (fun z hz w hw he => by
      apply OnePoint.coe_injective
      apply M.conformal.bijOn.injOn hz.1 hw.1
      simpa only [extendAtInfinity_coe] using congrArg ((↑) : ℂ → Sphere) he)
  have hsub : M.function '' D ⊆ closedBall 0 K := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using hbound z hz.1 hz.2
  have hvol : (volume (M.function '' D)).toReal ≤ Real.pi*K^2 := by
    have hv : (volume (M.function '' D)).toReal ≤ (volume (closedBall (0 : ℂ) K)).toReal :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hsub)
    simpa only [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_ofReal hK, mul_comm] using hv
  calc
    _ = ∫ x in physicalPlaneDomain G ∩ ball 0 L,
        ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) (complexPlaneCoordinates x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [M.working_horizontal_norm hG hinf L Wx] with x hx
      rw [hx]
    _ = ∫ z in D, ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖^2 := by
      rw [← he]
      exact complexPlaneCoordinates_measurePreserving.setIntegral_preimage_emb
        complexPlaneCoordinates.toHomeomorph.measurableEmbedding
          (fun z : ℂ => ‖fderiv ℝ (fun w : ℂ => M.horizontalSection (w : Sphere)) z‖^2) D
    _ = ∫ z in D, ‖deriv M.function z‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
      exact M.horizontalSection_fderiv_norm_sq hG hz.1
    _ = (volume (M.function '' D)).toReal := hder
    _ ≤ _ := hvol
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ModelUniformJointEnergy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem working_joint_norm_le (M : CompactScalarModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (L : ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z : ℂ, (z : Sphere) ∈ G → z ∈ ball 0 L → ‖M.function z‖ ≤ K)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (eLpNorm (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ 2*(Real.pi*K^2+1) := by
  have hE := M.working_row_energy_le hG hinf L hK hbound Wx
  have hn := integral_sq_eq_eLpNorm_toReal_sq Wx.weakGrad_norm_memLp
  rw [eLpNorm_norm] at hn
  rw [hn] at hE
  have hrow : (eLpNorm Wx.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤
      Real.pi*K^2+1 := by
    have ha : 0 ≤ Real.pi*K^2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
    nlinarith [sq_nonneg ((eLpNorm Wx.weakGrad 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal-1)]
  have heq := eLpNorm_congr_norm_ae (M.working_rows_norm_eq hG hinf L Wx Wy) (p := 2)
  have hb := (weakPairDifferential_memLp Wx.weakGrad_memLp Wy.weakGrad_memLp).2
  rw [← heq] at hb
  linarith
 theorem uniform_working_joint_norm (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {R L : ℝ} (hR : 0 < R)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G) (hL : L ≤ 4*R)
    (Wx : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).re)
      (physicalPlaneDomain G ∩ ball 0 L))
    (Wy : DeGiorgi.MemW1pWitness 2 (fun x => (M.function (complexPlaneCoordinates x)).im)
      (physicalPlaneDomain G ∩ ball 0 L)) :
    (eLpNorm (fun x => weakPairDifferential (Wx.weakGrad x) (Wy.weakGrad x)) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 L))).toReal ≤ 2*(Real.pi*(5*R)^2+1) := by
  have hb := (M.uniform_omitted_and_image_bound harea hG hR hsource).2
  apply M.working_joint_norm_le hG hinf L (by positivity) _ Wx Wy
  intro z hz hzL
  apply hb z hz
  exact (by simpa only [mem_ball, dist_zero_right] using hzL : ‖z‖ < L).le.trans hL
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.ModelFixedWorkingBounds ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
 theorem exterior_source_mono {G : Set Sphere} {a R : ℝ} (haR : a ≤ R)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G) :
    (((↑) : ℂ → Sphere) '' ball 0 R)ᶜ ⊆ G :=
  (compl_subset_compl.mpr (image_mono (ball_subset_ball haR))).trans hsource
namespace CompactScalarModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem fixed_working_image_bound (M : CompactScalarModel G u)
    (harea : ExteriorCoefficientAreaTheorem) (hG : IsOpen G)
    {a : ℝ} (ha : 0 < a) (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G)
    {z : ℂ} (hz : (z : Sphere) ∈ G) (hzn : ‖z‖ ≤ 67*a) : ‖M.function z‖ ≤ 85*a := by
  have hR : 0 < 17*a := by positivity
  have hsource' := exterior_source_mono (show a ≤ 17*a by linarith) hsource
  have hb := (M.uniform_omitted_and_image_bound harea hG hR hsource').2 z hz
    (show ‖z‖ ≤ 4*(17*a) by linarith)
  linarith
end CompactScalarModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.AppendingPairData ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure AppendingPairData (G : Set Sphere) {m : ℕ}
    (u : Fin m → EuclideanPlane → ℝ)
    (Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)) (a δ η : ℝ) where
  old : Fin m → EuclideanPlane → ℝ
  p : EuclideanPlane → ℝ
  q : EuclideanPlane → ℝ
  old_continuous : ∀ i, Continuous (old i)
  old_compact : ∀ i, HasCompactSupport (old i)
  old_witness : ∀ i, DeGiorgi.MemW1pWitness 2 (old i) (physicalPlaneDomain G)
  old_close : ∀ i x, |old i x-u i x| < δ
  old_error : ∀ i, (eLpNorm (fun x => (old_witness i).weakGrad x-(Wold i).weakGrad x) 2
    (volume.restrict (physicalPlaneDomain G))).toReal < δ
  p_continuous : Continuous p
  q_continuous : Continuous q
  p_compact : HasCompactSupport p
  q_compact : HasCompactSupport q
  p_witness : DeGiorgi.MemW1pWitness 2 p (physicalPlaneDomain G)
  q_witness : DeGiorgi.MemW1pWitness 2 q (physicalPlaneDomain G)
  pair_null : ∀ i j : Fin (m+2), i ≠ j → volume ((fun x =>
    (sphereFromPlaneFunction (appendScalarPair old p q i) x,
      sphereFromPlaneFunction (appendScalarPair old p q j) x)) '' Gᶜ) = 0
  barrier : EuclideanPlane → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  barrier_smooth : ContDiff ℝ ∞ barrier
  barrier_compact : HasCompactSupport barrier
  barrier_support : tsupport barrier ⊆ ball 0 (4*a)
  barrier_unit : ∀ x, barrier x ∈ Icc (0 : ℝ) 1
  barrier_one : ∀ x ∈ ball 0 radius, barrier x = 1
  small_energy : ∀ c : EuclideanPlane,
    ∃ V : DeGiorgi.MemW1pWitness 2 (fun x => barrier (planePair (p x) (q x)-c))
      (physicalPlaneDomain G ∩ ball 0 (65*a)),
      (eLpNorm V.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η
  trace_bound : ∀ z ∈ Gᶜ, ‖planePair (sphereFromPlaneFunction p z) (sphereFromPlaneFunction q z)‖ ≤ 8*a
  outer_margin : ∀ x ∈ physicalPlaneDomain G, 63*a ≤ ‖x‖ → ‖x‖ ≤ 65*a →
    ∀ c : EuclideanPlane, ‖c‖ ≤ 8*a → 5*a ≤ ‖planePair (p x) (q x)-c‖
 theorem exists_appending_pair_data
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (hsolver : PrincipalConductivityScalarSolver) (hprincipal : PrincipalRealBeltrami)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hcoarea : PlanarSobolevCoarea)
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ)
    (hB : IsCompact {z : ℂ | (z : Sphere) ∉ G})
    (hBne : {z : ℂ | (z : Sphere) ∉ G}.Nonempty)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G))
    (hpairs : ∀ i j, i ≠ j → volume ((fun x =>
      (sphereFromPlaneFunction (u i) x,sphereFromPlaneFunction (u j) x)) '' Gᶜ) = 0)
    (hne : Nonempty (CompactScalarModel G u))
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hη : 0 < η)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a)
    (hsource : (((↑) : ℂ → Sphere) '' ball 0 a)ᶜ ⊆ G) :
    Nonempty (AppendingPairData G u Wold a δ η) := by
  obtain ⟨ζ,hζ,hsζ,hsζ66,hζunit,hζ65⟩ := exists_complex_disk_cutoff
    (show 65*a < 66*a by linarith)
  obtain ⟨θ,Cθ,hCθ,hθ,hsθ,hsθ100,hθunit,hθ85,hθd⟩ := exists_physical_disk_cutoff
    (show 85*a < 100*a by linarith)
  obtain ⟨Φ,r,M₁,M₂,hr,hM₁,hM₂,hΦ,hsΦ,hsΦ4,hΦunit,hΦone,hΦE,hΦD,hΦDD⟩ :=
    exists_physical_small_barrier (show 0 < 4*a by positivity)
      (show 0 < (η/3)^2 by positivity)
  let N := 2*(Real.pi*(85*a)^2+1)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨t,ht,htbudget⟩ := exists_barrier_error_budget hη hM₁ hM₂ hN
  let b := min t (min δ (min (δ^2) a))
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨e,he,heb,d,hd,hde,M,H,S,hH,hS,E,hHz,hE⟩ := exists_small_selected_height_data
    hsolver hprincipal hgreen harea hsard hsch hcoarea hG hconn hinf hTD hB hBne
    hu hs Wold hne ha hsource (hBa.trans (ball_subset_ball (show a ≤ 2*a by linarith)))
    (100*a) (67*a) θ hθ hsθ hsθ100 hCθ hθunit hθd hb ht
  have het : e ≤ t := (heb.trans_le (min_le_left _ _)).le
  have heδ : e ≤ δ := (heb.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have heδsq : e ≤ δ^2 := (heb.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hea : e ≤ a := (heb.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hζB : ∀ z : ℂ, (z : Sphere) ∉ G → ζ z = 1 := fun z hz =>
    hζ65 z (ball_subset_closedBall ((ball_subset_ball (show a ≤ 65*a by linarith)) (hBa hz)))
  have hθF : ∀ x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G), θ x = 1 := by
    intro x hx
    apply hθ85
    have hbnd := (M.uniform_omitted_and_image_bound harea hG ha hsource).1
      (complexPlaneCoordinates x) hx
    rw [mem_closedBall_zero_iff]
    have hn : ‖x‖ ≤ 3*a := by simpa only [complexPlaneCoordinates_norm] using hbnd
    linarith
  have hsζ67 : tsupport ζ ⊆ ball 0 (67*a) :=
    hsζ66.trans (ball_subset_ball (by linarith))
  obtain ⟨hc,hcomp,⟨Wt⟩,hpair⟩ := S.compact_tests M hsard hsch hcoarea
    hG hconn hinf hTD hu hs hpairs H hHz Wold ζ hζ hsζ hζB hsζ67 θ hθ hsθ hsθ100 hθF
  let p := M.compactPrioritySource S.cutoff S.value ζ
  let q := M.compactHeightSource H (flattenValues S.heightValues) θ
  have hpc : Continuous p := hc (Fin.succ (0 : Fin (m+1)))
  have hqc' : Continuous q := hc 0
  have hps : HasCompactSupport p := hcomp (Fin.succ (0 : Fin (m+1)))
  have hqs : HasCompactSupport q := hcomp 0
  let Wp : DeGiorgi.MemW1pWitness 2 p (physicalPlaneDomain G) := Wt (Fin.succ (0 : Fin (m+1)))
  let Wq : DeGiorgi.MemW1pWitness 2 q (physicalPlaneDomain G) := Wt 0
  have hopen := (isOpen_physicalPlaneDomain hG).inter (isOpen_ball (x := (0 : EuclideanPlane)) (ε := 65*a))
  let Wp65 := Wp.restrict hopen inter_subset_left
  let Wq65 := Wq.restrict hopen inter_subset_left
  obtain ⟨⟨Wx⟩,⟨Wy⟩⟩ := M.working_coordinate_witnesses hG hinf (65*a)
  let S65 := S.restrictWorking M hG hinf (show 65*a ≤ 67*a by linarith)
  have hζwork : ∀ z ∈ {z : ℂ | (z : Sphere) ∈ G} ∩ ball 0 (65*a), ζ z = 1 :=
    fun z hz => hζ65 z (ball_subset_closedBall hz.2)
  have hθwork : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 (65*a),
      θ (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) = 1 := by
    intro x hx
    apply hθ85
    rw [mem_closedBall_zero_iff]
    have hbnd := M.fixed_working_image_bound harea hG ha hsource hx.1
      (show ‖complexPlaneCoordinates x‖ ≤ 67*a by
        rw [complexPlaneCoordinates_norm]; have := mem_ball_zero_iff.mp hx.2; linarith)
    simpa only [← complexPlaneCoordinates_norm (complexPlaneCoordinates.symm _),
      complexPlaneCoordinates.apply_symm_apply] using hbnd
  have hheight : ∀ x ∈ physicalPlaneDomain G ∩ ball 0 (65*a),
      |H.height (M.function (complexPlaneCoordinates x))-(M.function (complexPlaneCoordinates x)).im| ≤ e := by
    intro x hx
    apply (hH _ _).le
    rw [mem_closedBall_zero_iff]
    have hbnd := M.fixed_working_image_bound harea hG ha hsource hx.1
      (show ‖complexPlaneCoordinates x‖ ≤ 67*a by
        rw [complexPlaneCoordinates_norm]; have := mem_ball_zero_iff.mp hx.2; linarith)
    linarith
  have hNwork := M.working_joint_norm_le hG hinf (65*a)
    (show 0 ≤ 85*a by positivity) (fun z hz hzn => M.fixed_working_image_bound harea hG ha hsource hz
      (by have := mem_ball_zero_iff.mp hzn; linarith)) Wx Wy
  have hsmall : ∀ c : EuclideanPlane,
      ∃ V : DeGiorgi.MemW1pWitness 2 (fun x => Φ (planePair (p x) (q x)-c))
        (physicalPlaneDomain G ∩ ball 0 (65*a)),
        (eLpNorm V.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η := by
    intro c
    obtain ⟨hcs,hcc,_,hcu,_,hcD,hcDD⟩ := translatedPhysicalBarrier_data hΦ hsΦ hsΦ4 hΦunit hΦone hΦD hΦDD c
    have hcE : (∫ x, ‖planeCovectorGradient (fderiv ℝ (translatedPhysicalBarrier Φ c) x)‖^2) ≤ (η/3)^2 := by
      rw [translatedPhysicalBarrier_energy (hΦ.differentiable (by simp))]
      exact hΦE.le
    exact M.small_selected_barrier_energy hG hinf H S65 he.le het ht.le hη ζ θ hζwork hθwork
      hpc hqc' Wp65 Wq65 Wx Wy E hE.le hheight hNwork hcs hcc
      (show (0 : ℝ) ≤ 1 by norm_num) hM₁ hM₂
      (fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hcu z).1]; exact (hcu z).2)
      hcD hcDD hcE htbudget
  refine ⟨{
    old := fun i => flattenValues (S.oldValues i) ∘ u i
    p := p, q := q, old_continuous := ?_, old_compact := ?_
    old_witness := S.oldWitness
    old_close := fun i => (S.old_errors M hδ heδ heδsq i).1
    old_error := fun i => (S.old_errors M hδ heδ heδsq i).2
    p_continuous := hpc, q_continuous := hqc', p_compact := hps, q_compact := hqs
    p_witness := Wp, q_witness := Wq, pair_null := hpair
    barrier := Φ, radius := r, radius_pos := hr, barrier_smooth := hΦ, barrier_compact := hsΦ
    barrier_support := hsΦ4, barrier_unit := hΦunit, barrier_one := hΦone
    small_energy := hsmall, trace_bound := ?_, outer_margin := ?_ }⟩
  · intro i
    exact (flattenValues_lipschitz (S.old_open i).measurableSet).continuous.comp (hu i)
  · intro i
    exact (hs i).comp_left (flattenValues_zero _)
  · intro z hz
    cases z using OnePoint.rec with
    | infty => exact (hz hinf).elim
    | coe z =>
      have hh := M.selected_pair_trace_bound hsard hsch hG hconn hinf hTD H S
        (M.uniform_omitted_and_image_bound harea hG ha hsource).1
        (fun z hz => (hH z (closedBall_subset_closedBall (show 3*a ≤ 100*a by linarith) hz)).le)
        ζ hζB θ hθF hz
      exact hh.trans (by linarith)
  · intro x hx hx63 hx65 c hc
    have hζx := hζ65 (complexPlaneCoordinates x)
      (mem_closedBall_zero_iff.mpr (by simpa only [complexPlaneCoordinates_norm] using hx65))
    have himage := M.fixed_working_image_bound harea hG ha hsource hx
      (show ‖complexPlaneCoordinates x‖ ≤ 67*a by rw [complexPlaneCoordinates_norm]; linarith)
    have hθx := hθ85 (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x)))
      (mem_closedBall_zero_iff.mpr (by
        simpa only [← complexPlaneCoordinates_norm (complexPlaneCoordinates.symm _),
          complexPlaneCoordinates.apply_symm_apply] using himage))
    have hHx := (hH (M.function (complexPlaneCoordinates x))
      (mem_closedBall_zero_iff.mpr (by linarith))).le
    have hxs : complexPlaneCoordinates x ∉ ⋃ n, support (S.cutoff n) := by
      intro hh
      obtain ⟨n,hn⟩ := mem_iUnion.mp hh
      have hn' := mem_ball_zero_iff.mp (hS n hn)
      rw [complexPlaneCoordinates_norm] at hn'
      linarith
    have hm := M.selected_pair_outer_margin (r := 4*a) (σ := a) (C := 8*a) (v := e)
      harea H S ha hsource ζ θ hx hζx hθx hHx hxs
      (show 2*a ≤ ‖x‖ by linarith) hc (by linarith)
    calc
      5*a = 4*a+a := by ring
      _ ≤ ‖planePair (p x) (q x)-c‖ := hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteCompactTests ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure FiniteCompactTests (G : Set Sphere) where
  count : ℕ
  test : Fin count → EuclideanPlane → ℝ
  continuous : ∀ i, Continuous (test i)
  compact : ∀ i, HasCompactSupport (test i)
  witness : ∀ i, DeGiorgi.MemW1pWitness 2 (test i) (physicalPlaneDomain G)
  pair_null : ∀ i j, i ≠ j → volume ((fun x =>
    (sphereFromPlaneFunction (test i) x,sphereFromPlaneFunction (test j) x)) '' Gᶜ) = 0
 public def AppendingPairData.toTestFamily
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {a δ η : ℝ} (D : AppendingPairData G u Wold a δ η) : FiniteCompactTests G where
  count := m+2
  test := appendScalarPair D.old D.p D.q
  continuous := Fin.cases D.q_continuous (Fin.cases D.p_continuous D.old_continuous)
  compact := Fin.cases D.q_compact (Fin.cases D.p_compact D.old_compact)
  witness := Fin.cases D.q_witness (Fin.cases D.p_witness D.old_witness)
  pair_null := D.pair_null
 theorem AppendingPairData.retains_old
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {a δ η : ℝ} (D : AppendingPairData G u Wold a δ η) (i : Fin m) :
    (∀ x, |D.toTestFamily.test i.succ.succ x-u i x| < δ) ∧
      (eLpNorm (fun x => (D.toTestFamily.witness i.succ.succ).weakGrad x-(Wold i).weakGrad x) 2
        (volume.restrict (physicalPlaneDomain G))).toReal < δ :=
  ⟨D.old_close i,D.old_error i⟩
 public def FiniteCompactTests.singleton {G : Set Sphere} (u : EuclideanPlane → ℝ)
    (hu : Continuous u) (hs : HasCompactSupport u)
    (W : DeGiorgi.MemW1pWitness 2 u (physicalPlaneDomain G)) : FiniteCompactTests G where
  count := 1
  test := fun _ => u
  continuous := fun _ => hu
  compact := fun _ => hs
  witness := fun _ => W
  pair_null := fun i j hij => (hij (Subsingleton.elim i j)).elim
 public def FiniteAppendingSupply (G : Set Sphere) (a : ℝ) : Prop :=
  ∀ T : FiniteCompactTests G, ∀ δ η : ℝ, 0 < δ → 0 < η →
    Nonempty (AppendingPairData G T.test T.witness a δ η)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RecursiveTestBudget ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def savedToleranceMinimum (ε : ℝ) : List ℝ → ℝ
  | [] => min 1 ε
  | t :: ts => min t (savedToleranceMinimum ε ts)
 theorem savedToleranceMinimum_pos {ε : ℝ} (hε : 0 < ε) {ts : List ℝ}
    (hts : ∀ t ∈ ts, 0 < t) : 0 < savedToleranceMinimum ε ts := by
  induction ts with
  | nil => exact lt_min zero_lt_one hε
  | cons t ts ih =>
    exact lt_min (hts t (List.mem_cons_self)) (ih (fun x hx => hts x (List.mem_cons_of_mem t hx)))
 theorem savedToleranceMinimum_le {ε t : ℝ} {ts : List ℝ} (ht : t ∈ ts) :
    savedToleranceMinimum ε ts ≤ t := by
  induction ts with
  | nil => simp at ht
  | cons s ts ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ht)
 theorem savedToleranceMinimum_le_initial (ε : ℝ) (ts : List ℝ) :
    savedToleranceMinimum ε ts ≤ min 1 ε := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => exact (min_le_right _ _).trans ih
 public def recursiveTestBudget (ε : ℝ) (n : ℕ) (ts : List ℝ) : ℝ :=
  (1/2 : ℝ)^(n+3)*savedToleranceMinimum ε ts
 theorem recursiveTestBudget_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) {ts : List ℝ}
    (hts : ∀ t ∈ ts, 0 < t) : 0 < recursiveTestBudget ε n ts := by
  exact mul_pos (pow_pos (by norm_num) _) (savedToleranceMinimum_pos hε hts)
 theorem recursiveTestBudget_le_saved {ε t : ℝ} (n : ℕ) {ts : List ℝ} (ht : t ∈ ts) :
    recursiveTestBudget ε n ts ≤ (1/2 : ℝ)^(n+3)*t :=
  mul_le_mul_of_nonneg_left (savedToleranceMinimum_le ht) (by positivity)
 theorem recursiveTestBudget_le_initial (ε : ℝ) (n : ℕ) (ts : List ℝ) :
    recursiveTestBudget ε n ts ≤ (1/2 : ℝ)^(n+3)*ε := by
  exact mul_le_mul_of_nonneg_left
    ((savedToleranceMinimum_le_initial ε ts).trans (min_le_right _ _)) (by positivity)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SummableRecursiveBudget ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem summable_geometric_test_budget (ε : ℝ) :
    Summable (fun n : ℕ => (1/2 : ℝ)^(n+3)*ε) := by
  simpa only [pow_add,mul_assoc] using
    summable_geometric_two.mul_right ((1/2 : ℝ)^3*ε)
 theorem tsum_geometric_test_budget (ε : ℝ) :
    (∑' n : ℕ, (1/2 : ℝ)^(n+3)*ε) = ε/4 := by
  simp_rw [pow_add,mul_assoc]
  rw [tsum_mul_right,tsum_geometric_two]
  ring
 theorem summable_recursive_test_budget {ε : ℝ} (hε : 0 < ε)
    (ts : ℕ → List ℝ) (hts : ∀ n t, t ∈ ts n → 0 < t) :
    Summable (fun n => recursiveTestBudget ε n (ts n)) :=
  Summable.of_nonneg_of_le (fun n => (recursiveTestBudget_pos hε n (hts n)).le)
    (fun n => recursiveTestBudget_le_initial ε n (ts n)) (summable_geometric_test_budget ε)
 theorem tsum_recursive_test_budget_le {ε : ℝ} (hε : 0 < ε)
    (ts : ℕ → List ℝ) (hts : ∀ n t, t ∈ ts n → 0 < t) :
    (∑' n, recursiveTestBudget ε n (ts n)) ≤ ε/4 := by
  rw [← tsum_geometric_test_budget]
  exact (summable_recursive_test_budget hε ts hts).tsum_le_tsum
    (fun n => recursiveTestBudget_le_initial ε n (ts n)) (summable_geometric_test_budget ε)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SummableTestLimits ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem continuous_limit_of_summable_steps
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → C(X,ℝ)) (d : ℕ → ℝ) (hd : Summable d) (hd0 : ∀ n, 0 ≤ d n)
    (hstep : ∀ n x, |f n x-f (n+1) x| ≤ d n) :
    ∃ g : C(X,ℝ), Tendsto f atTop (𝓝 g) ∧
      ∀ n x, |f n x-g x| ≤ ∑' j, d (n+j) := by
  have hdist : ∀ n, dist (f n) (f (n+1)) ≤ d n := fun n =>
    (ContinuousMap.dist_le (hd0 n)).mpr (fun x => by
      simpa only [Real.dist_eq] using hstep n x)
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hdist hd)
  refine ⟨g,hg,fun n x => ?_⟩
  have ht := dist_le_tsum_of_dist_le_of_tendsto d hdist hd hg n
  have hp := (ContinuousMap.dist_apply_le_dist x : dist (f n x) (g x) ≤ dist (f n) g)
  simpa only [Real.dist_eq] using hp.trans ht
 theorem lp_limit_of_summable_steps
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (f : ℕ → X → E) (hf : ∀ n, MemLp (f n) 2 μ)
    (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n, (eLpNorm (fun x => f n x-f (n+1) x) 2 μ).toReal ≤ d n) :
    ∃ g : Lp E 2 μ, Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 g) ∧
      ∀ n, dist ((hf n).toLp (f n)) g ≤ ∑' j, d (n+j) := by
  have hdist : ∀ n, dist ((hf n).toLp (f n)) ((hf (n+1)).toLp (f (n+1))) ≤ d n := by
    intro n
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    change (eLpNorm (fun x => f n x-f (n+1) x) 2 μ).toReal ≤ d n
    exact hstep n
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hdist hd)
  exact ⟨g,hg,dist_le_tsum_of_dist_le_of_tendsto d hdist hd hg⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SavedBarrierMargins ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem saved_barrier_values_stable {X : Type*}
    (A A' : X → EuclideanPlane) (c : EuclideanPlane) (Φ : EuclideanPlane → ℝ)
    (I O : Set X) {r R η : ℝ} (_hη : 0 < η)
    (hplateau : ∀ y, ‖y‖ ≤ r → Φ y = 1)
    (hzero : ∀ y, R ≤ ‖y‖ → Φ y = 0)
    (hI : ∀ x ∈ I, ‖A x-c‖ ≤ r-η)
    (hO : ∀ x ∈ O, R+η ≤ ‖A x-c‖)
    (hchange : ∀ x ∈ I ∪ O, ‖A' x-A x‖ < η) :
    (∀ x ∈ I, Φ (A' x-c) = 1) ∧ (∀ x ∈ O, Φ (A' x-c) = 0) := by
  constructor
  · intro x hx
    apply hplateau
    have ht : ‖A' x-c‖ ≤ ‖A' x-A x‖+‖A x-c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (A' x-A x) (A x-c)
    linarith [hI x hx,hchange x (Or.inl hx)]
  · intro x hx
    apply hzero
    have ht : ‖A x-c‖ ≤ ‖A' x-A x‖+‖A' x-c‖ := by
      have hh := norm_add_le (A x-A' x) (A' x-c)
      simpa only [sub_add_sub_cancel, norm_sub_rev (A x) (A' x)] using hh
    linarith [hO x hx,hchange x (Or.inr hx)]
 theorem saved_barrier_one_on_neighborhood
    (A : ℂ → EuclideanPlane) (hA : Continuous A) (c : EuclideanPlane)
    (Φ : EuclideanPlane → ℝ) (K : Set ℂ) {r : ℝ} (hr : 0 < r)
    (hplateau : ∀ y, ‖y‖ ≤ r → Φ y = 1)
    (hK : ∀ x ∈ K, ‖A x-c‖ ≤ r/2) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧
      ∀ A' : ℂ → EuclideanPlane, (∀ x ∈ V, ‖A' x-A x‖ < r/4) →
        ∀ x ∈ V, Φ (A' x-c) = 1 := by
  let V := {x : ℂ | ‖A x-c‖ < 3*r/4}
  refine ⟨V,isOpen_lt ((hA.sub continuous_const).norm) continuous_const,?_,?_⟩
  · intro x hx
    have := hK x hx
    change ‖A x-c‖ < 3*r/4
    linarith
  · intro A' hchange x hx
    apply hplateau
    have ht : ‖A' x-c‖ ≤ ‖A' x-A x‖+‖A x-c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (A' x-A x) (A x-c)
    change ‖A x-c‖ < 3*r/4 at hx
    linarith [hchange x hx]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedMapSecondCountable ===
section
open Set Topology TopologicalSpace
noncomputable section
namespace CircleDomainRigidity
lemma secondCountable_of_closed_surjection_compact_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] (f : X → Y) (hc : Continuous f)
    (hclosed : IsClosedMap f) (hsurj : Function.Surjective f)
    (hfib : ∀ y, IsCompact (f ⁻¹' {y})) : SecondCountableTopology Y := by
  classical
  let B := countableBasis X
  let J := {b : Set X // b ∈ B}
  have : Countable J := (countable_countableBasis X).to_subtype
  let V (t : Finset J) : Set X := ⋃ b ∈ t, (b : Set X)
  have hV (t : Finset J) : IsOpen (V t) :=
    isOpen_biUnion fun b _ => (isBasis_countableBasis X).isOpen b.property
  let W (t : Finset J) : Set Y := (f '' (V t)ᶜ)ᶜ
  have hW (t : Finset J) : IsOpen (W t) := (hclosed _ (hV t).isClosed_compl).isOpen_compl
  have hbase : IsTopologicalBasis (range W) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro U ⟨t,rfl⟩
      exact hW t
    · intro y U hy hU
      let C (b : J) : Set X := if (b : Set X) ⊆ f ⁻¹' U then b else ∅
      have hC (b : J) : IsOpen (C b) := by
        dsimp only [C]
        split_ifs
        · exact (isBasis_countableBasis X).isOpen b.property
        · exact isOpen_empty
      have hcover : f ⁻¹' {y} ⊆ ⋃ b, C b := by
        intro x hx
        have hxU : x ∈ f ⁻¹' U := by
          change f x = y at hx
          change f x ∈ U
          rw [hx]
          exact hy
        obtain ⟨b,hb,hxb,hbU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
          hxU (hU.preimage hc)
        exact mem_iUnion.mpr ⟨⟨b,hb⟩, by simpa only [C, if_pos hbU] using hxb⟩
      obtain ⟨t,ht⟩ := (hfib y).elim_finite_subcover C hC hcover
      let t' := t.filter (fun b : J => (b : Set X) ⊆ f ⁻¹' U)
      have hCV : f ⁻¹' {y} ⊆ V t' := by
        intro x hx
        obtain ⟨b,hbt,hxb⟩ := mem_iUnion₂.mp (ht hx)
        have hbU : (b : Set X) ⊆ f ⁻¹' U := by
          by_contra hn
          simp only [C, if_neg hn, mem_empty_iff_false] at hxb
        apply mem_iUnion₂.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbt,hbU⟩, by simpa only [C, if_pos hbU] using hxb⟩
      have hVU : V t' ⊆ f ⁻¹' U := by
        intro x hx
        obtain ⟨b,hbt,hxb⟩ := mem_iUnion₂.mp hx
        exact (Finset.mem_filter.mp hbt).2 hxb
      refine ⟨W t', mem_range_self _, ?_, ?_⟩
      · rintro ⟨x,hx,hxy⟩
        exact hx (hCV hxy)
      · intro z hz
        obtain ⟨x,rfl⟩ := hsurj z
        apply hVU
        by_contra hx
        exact hz ⟨x,hx,rfl⟩
  exact hbase.secondCountableTopology (countable_range W)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedRelationQuotient ===
section
open Set Topology
noncomputable section
namespace CircleDomainRigidity
lemma quotientMk_isClosedMap_of_closed_relation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) :
    IsClosedMap (Quotient.mk' : X → Quotient r) := by
  intro C hC
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  have hs : IsClosed {p : X × X | r p.1 p.2 ∧ p.2 ∈ C} :=
    hr.inter (hC.preimage continuous_snd)
  have hi := continuous_fst.isClosedMap _ hs
  convert hi using 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨(x,y), ⟨r.symm (Quotient.exact he), hy⟩, rfl⟩
  · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
    exact ⟨b, hb, Quotient.sound (r.symm hab)⟩
lemma quotientMk_fiber_isClosed_of_closed_relation
    {X : Type*} [TopologicalSpace X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2})
    (a : Quotient r) : IsClosed ((Quotient.mk' : X → Quotient r) ⁻¹' {a}) := by
  induction a using Quotient.inductionOn with
  | h x =>
    convert hr.preimage (continuous_id.prodMk (continuous_const (y := x))) using 1
    ext y
    change (Quotient.mk' y = Quotient.mk' x) ↔ r y x
    exact Quotient.eq'
lemma quotient_t2Space_of_closed_relation
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) :
    T2Space (Quotient r) := by
  let q : X → Quotient r := Quotient.mk'
  have hq : IsClosedMap q := quotientMk_isClosedMap_of_closed_relation r hr
  refine ⟨fun a b hab => ?_⟩
  have hd : Disjoint (q ⁻¹' {a}) (q ⁻¹' {b}) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hab (ha.symm.trans hb)
  obtain ⟨U,V,hU,hV,haU,hbV,hUV⟩ := normal_separation
    (quotientMk_fiber_isClosed_of_closed_relation r hr a)
    (quotientMk_fiber_isClosed_of_closed_relation r hr b) hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (haU he)
  · rintro ⟨x,hx,he⟩
    exact hx (hbV he)
  · apply Set.disjoint_left.mpr
    intro z hzU hzV
    obtain ⟨x,rfl⟩ := Quotient.mk'_surjective z
    have hxU : x ∈ U := by
      by_contra hx
      exact hzU ⟨x,hx,rfl⟩
    have hxV : x ∈ V := by
      by_contra hx
      exact hzV ⟨x,hx,rfl⟩
    exact Set.disjoint_left.mp hUV hxU hxV
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentQuotientModel ===
section
open Set Topology TopologicalSpace
noncomputable section
namespace CircleDomainRigidity
public abbrev ComponentQuotient (G : Set Sphere) := Quotient (componentSetoid G)
public def componentProjection (G : Set Sphere) : Sphere → ComponentQuotient G := @Quotient.mk' Sphere (componentSetoid G)
lemma componentProjection_continuous (G : Set Sphere) : Continuous (componentProjection G) :=
  continuous_quotient_mk' (s := componentSetoid G)
lemma componentProjection_surjective (G : Set Sphere) : Function.Surjective (componentProjection G) :=
  @Quotient.mk'_surjective Sphere (componentSetoid G)
lemma componentProjection_eq (G : Set Sphere) (x y : Sphere) :
    componentProjection G x = componentProjection G y ↔
      x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := Quotient.eq'
lemma componentProjection_closed {G : Set Sphere} (hG : IsOpen G) :
    IsClosedMap (componentProjection G) :=
  quotientMk_isClosedMap_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl)
lemma componentQuotient_t2 {G : Set Sphere} (hG : IsOpen G) : T2Space (ComponentQuotient G) :=
  quotient_t2Space_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl)
lemma componentQuotient_secondCountable {G : Set Sphere} (hG : IsOpen G) :
    SecondCountableTopology (ComponentQuotient G) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  let : SecondCountableTopology Sphere := e.isEmbedding.secondCountableTopology
  apply secondCountable_of_closed_surjection_compact_fibers (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG) (componentProjection_surjective G)
  intro y
  exact (quotientMk_fiber_isClosed_of_closed_relation (componentSetoid G)
    (isClosed_componentCollapseRelation hG.isClosed_compl) y).isCompact
lemma componentQuotient_metrizable {G : Set Sphere} (hG : IsOpen G) :
    MetrizableSpace (ComponentQuotient G) := by
  let := componentQuotient_t2 hG
  let := componentQuotient_secondCountable hG
  infer_instance
lemma componentQuotient_locallyConnected (G : Set Sphere) :
    LocallyConnectedSpace (ComponentQuotient G) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  let e : Sphere ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  let : LocallyConnectedSpace Sphere := e.locallyConnectedSpace
  exact isQuotientMap_quotient_mk'.isCoinducing.locallyConnectedSpace
lemma componentQuotient_domain_model {G : Set Sphere} (hG : IsOpen G) :
    IsOpen (componentProjection G '' G) ∧
    (∃ e : G ≃ₜ (componentProjection G '' G),
      ∀ x, (e x).val=componentProjection G x.val) ∧
    IsTotallyDisconnected (componentProjection G '' G)ᶜ := by
  obtain ⟨ho,he⟩ := homeomorph_of_component_collapse G hG (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG)
    (componentProjection_surjective G) (componentProjection_eq G)
  exact ⟨ho, he, totallyDisconnected_of_component_collapse G hG (componentProjection G)
    (componentProjection_continuous G) (componentProjection_closed hG)
    (componentProjection_surjective G) (componentProjection_eq G)⟩
lemma componentQuotient_connected_fibers (G : Set Sphere) :
    ∀ y, IsConnected (componentProjection G ⁻¹' {y}) :=
  connected_fibers_of_component_collapse G (componentProjection G)
    (componentProjection_surjective G) (componentProjection_eq G)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HomeomorphComponentTransport ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma embedding_image_componentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) {F : Set X} {x : X} (hx : x ∈ F) :
    f '' connectedComponentIn F x = connectedComponentIn (f '' F) (f x) := by
  apply Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset hx)
  have hr : connectedComponentIn (f '' F) (f x) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
  have hp : IsPreconnected (f ⁻¹' connectedComponentIn (f '' F) (f x)) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset hr]
    exact isPreconnected_connectedComponentIn
  have hsub : f ⁻¹' connectedComponentIn (f '' F) (f x) ⊆ F := by
    intro y hy
    obtain ⟨z,hz,he⟩ := connectedComponentIn_subset _ _ hy
    exact hf.injective he ▸ hz
  have hc := hp.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem f hx)) hsub
  intro y hy
  obtain ⟨z,rfl⟩ := hr hy
  exact ⟨z,hc hy,rfl⟩
lemma homeomorph_image_componentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {F : Set X} {x : X} (hx : x ∈ F) :
    H '' connectedComponentIn F x = connectedComponentIn (H '' F) (H x) := by
  apply Subset.antisymm (H.continuous.continuousOn.image_connectedComponentIn_subset hx)
  intro y hy
  have hs := H.symm.continuous.continuousOn.mapsTo_connectedComponentIn
    (mem_image_of_mem H hx) hy
  have he : H.symm '' (H '' F)=F := H.toEquiv.symm_image_image F
  rw [he,H.symm_apply_apply] at hs
  exact ⟨H.symm y,hs,H.apply_symm_apply y⟩
lemma component_constant_transport
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {F : Set X} (q : X → Z)
    (hq : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∀ x ∈ H '' F, ∀ y ∈ connectedComponentIn (H '' F) x,
      q (H.symm y)=q (H.symm x) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  rw [← homeomorph_image_componentIn H ha] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  simpa only [H.symm_apply_apply] using hq a ha b hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteComponentProjection ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
lemma finite_complement_image {G : Set Sphere} (hi : ∞ ∈ G) :
    ((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) = Gᶜ := by
  apply image_preimage_eq_of_subset
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hx hi).elim
  | coe z => exact ⟨z,rfl⟩
lemma finite_complement_connected {G : Set Sphere}
    (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G) :
    IsConnected ((((↑) : ℂ → Sphere) ⁻¹' Gᶜ)ᶜ) := by
  obtain ⟨hp,hu⟩ := finite_part_connected_unbounded hc.isPreconnected
    (hG.interior_eq.symm ▸ hi)
  have hn : (((↑) : ℂ → Sphere) ⁻¹' G).Nonempty := by
    by_contra h
    exact hu (Set.not_nonempty_iff_eq_empty.mp h ▸ Bornology.isBounded_empty)
  simpa only [preimage_compl,compl_compl] using (show IsConnected (((↑) : ℂ → Sphere) ⁻¹' G) from ⟨hn,hp⟩)
lemma finite_componentProjection_constant {G : Set Sphere}
    (x : ℂ) (hx : (x : Sphere) ∈ Gᶜ) {y : ℂ}
    (hy : y ∈ connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) x) :
    componentProjection G (y : Sphere)=componentProjection G (x : Sphere) := by
  apply Eq.symm
  apply (componentProjection_eq G _ _).mpr
  refine Or.inr ⟨hx,?_⟩
  exact connectedComponentIn_mono _ (image_preimage_subset _ _)
    ((OnePoint.continuous_coe (X := ℂ)).continuousOn.image_connectedComponentIn_subset
      (s := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ) hx
      (mem_image_of_mem _ hy))
lemma finite_component_membership {G : Set Sphere} (hi : ∞ ∈ G)
    {x y : ℂ} (hx : (x : Sphere) ∈ Gᶜ)
    (hy : (y : Sphere) ∈ connectedComponentIn Gᶜ (x : Sphere)) :
    y ∈ connectedComponentIn (((↑) : ℂ → Sphere) ⁻¹' Gᶜ) x := by
  have he := embedding_image_componentIn (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
    (F := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ) hx
  rw [finite_complement_image hi] at he
  rw [← he] at hy
  obtain ⟨z,hz,hzy⟩ := hy
  exact OnePoint.coe_injective hzy ▸ hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteSupportedHomeomorphs ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma _root_.OAI.Homeomorph.mapsTo_of_fixes_compl
    {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {D : Set X}
    (hf : ∀ x ∉ D, f x=x) : MapsTo f D D := by
  intro x hx
  by_contra hfx
  have he : f (f x)=f x := hf (f x) hfx
  have hx' : f x=x := f.injective he
  exact hfx (hx'.symm ▸ hx)
lemma finite_supported_homeomorphs
    {X I : Type*} [TopologicalSpace X] (s : Finset I)
    (D : I → Set X) (F : I → X ≃ₜ X)
    (hd : (s : Set I).Pairwise (fun i j => Disjoint (D i) (D j)))
    (hsupport : ∀ i ∈ s, ∀ x ∉ D i, F i x=x) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ ⋃ i ∈ s, D i, H x=x) ∧
      ∀ i ∈ s, ∀ x ∈ D i, H x=F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl X,fun _ _ => rfl,by simp⟩
  | @insert i s his ih =>
    have hd' : (s : Set I).Pairwise (fun i j => Disjoint (D i) (D j)) :=
      hd.mono (by intro j hj; exact Finset.mem_insert_of_mem hj)
    obtain ⟨H,hHout,hH⟩ := ih hd' (fun j hj => hsupport j (Finset.mem_insert_of_mem hj))
    refine ⟨H.trans (F i),?_,?_⟩
    · intro x hx
      have hxi : x ∉ D i := fun h => hx (mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,h⟩)
      have hxs : x ∉ ⋃ j ∈ s, D j := by
        intro h
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
        exact hx (mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hxj⟩)
      change F i (H x)=x
      rw [hHout x hxs,hsupport i (Finset.mem_insert_self _ _) x hxi]
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with he | hjs
      · subst j
        have hxs : x ∉ ⋃ j ∈ s, D j := by
          intro h
          obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
          exact Set.disjoint_left.mp (hd (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hj) (fun he => his (he.symm ▸ hj))) hx hxj
        change F i (H x)=F i x
        rw [hHout x hxs]
      · have hHx : H x ∈ D j := by
          rw [hH j hjs x hx]
          exact _root_.OAI.Homeomorph.mapsTo_of_fixes_compl (F j)
            (hsupport j (Finset.mem_insert_of_mem hjs)) hx
        have hHxi : H x ∉ D i := by
          intro hi
          exact Set.disjoint_left.mp (hd (Finset.mem_insert_of_mem hjs)
            (Finset.mem_insert_self _ _) (fun he => his (he ▸ hjs))) hHx hi
        change F i (H x)=F j x
        rw [hsupport i (Finset.mem_insert_self _ _) (H x) hHxi,hH j hjs x hx]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedExteriorNeighborhood ===
section
open Set Metric Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_closed_connected_enlargement
    {W A E : Set ℂ} (hW : IsOpen W) (hWc : IsConnected W)
    (hA : IsCompact A) (hAW : A ⊆ W)
    (hE : IsClosed E) (hEc : IsConnected E) (hEW : E ⊆ W) :
    ∃ F : Set ℂ, IsClosed F ∧ IsConnected F ∧ A ∪ E ⊆ F ∧ F ⊆ W := by
  classical
  obtain ⟨p,hp⟩ := hEc.nonempty
  have hpath : IsPathConnected W := hW.isConnected_iff_isPathConnected.mp hWc
  have hlocal (x : A) : ∃ (r : ℝ) (C : Set ℂ), 0 < r ∧
      IsCompact C ∧ IsConnected C ∧ p ∈ C ∧ C ⊆ W ∧ ball x.val r ⊆ C := by
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW x.val (hAW x.property)
    let γ := (hpath.joinedIn p (hEW hp) x.val (hAW x.property)).somePath
    have hγ : range γ ⊆ W := by
      rintro _ ⟨t,rfl⟩
      exact (hpath.joinedIn p (hEW hp) x.val (hAW x.property)).somePath_mem t
    have hcb : closedBall x.val (r/2) ⊆ W :=
      (closedBall_subset_ball (by linarith)).trans hball
    refine ⟨r/2, range γ ∪ closedBall x.val (r/2), by positivity,
      (isCompact_range γ.continuous).union (isCompact_closedBall _ _), ?_, ?_,
      union_subset hγ hcb, subset_union_of_subset_right ball_subset_closedBall _⟩
    · exact (isConnected_range γ.continuous).union
        ⟨x.val, γ.target_mem_range, mem_closedBall_self (by positivity)⟩
        (isConnected_closedBall (by positivity))
    · exact Or.inl γ.source_mem_range
  choose r C hr hCc hCconn hpC hCW hballC using hlocal
  have hcover : A ⊆ ⋃ x : A, ball x.val (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover (fun x : A => ball x.val (r x))
    (fun _ => isOpen_ball) hcover
  have hconn (s : Finset A) : IsConnected (E ∪ ⋃ x ∈ s, C x) := by
    induction s using Finset.induction_on with
    | empty => simpa using hEc
    | @insert x s hxs ih =>
      have h := ih.union ⟨p, Or.inl hp, hpC x⟩ (hCconn x)
      simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, union_assoc,
        union_left_comm, union_comm] using h
  refine ⟨E ∪ ⋃ x ∈ t, C x,
    hE.union (isClosed_biUnion_finset fun x _ => (hCc x).isClosed), hconn t, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
      exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,hballC y hxy⟩)
    · exact Or.inl hx
  · exact union_subset hEW (iUnion₂_subset fun x _ => hCW x)
lemma exists_open_connected_exterior_neighborhood
    {K U : Set ℂ} (hK : IsCompact K) (hKc : IsConnected Kᶜ)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsConnected Vᶜ ∧ ¬ Bornology.IsBounded Vᶜ := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let E : Set ℂ := closure ((closedBall (0 : ℂ) R)ᶜ)
  have hEc : IsConnected E := (isConnected_complex_exterior_closedBall hR.le).closure
  have hEW' : E ⊆ (ball (0 : ℂ) R)ᶜ := by
    apply closure_minimal
    · exact compl_subset_compl.mpr ball_subset_closedBall
    · exact isOpen_ball.isClosed_compl
  have hEK : E ⊆ Kᶜ := by
    intro z hz hzK
    exact hEW' hz (mem_ball_zero_iff.mpr (hbound z hzK))
  let A := closedBall (0 : ℂ) R ∩ Uᶜ
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right hU.isClosed_compl
  have hAW : A ⊆ Kᶜ := fun _ hz hzK => hz.2 (hKU hzK)
  obtain ⟨F,hF,hFc,hAF,hFW⟩ := exists_closed_connected_enlargement
    hK.isClosed.isOpen_compl hKc hA hAW isClosed_closure hEc hEK
  refine ⟨Fᶜ,hF.isOpen_compl,?_,?_,by simpa using hFc,?_⟩
  · intro z hz hzF
    exact hFW hzF hz
  · intro z hz
    by_contra hzU
    by_cases hb : z ∈ closedBall (0 : ℂ) R
    · exact hz (hAF (Or.inl ⟨hb,hzU⟩))
    · exact hz (hAF (Or.inr (subset_closure hb)))
  · simp only [compl_compl]
    intro hb
    have hbE : Bornology.IsBounded ((closedBall (0 : ℂ) R)ᶜ) :=
      hb.subset (subset_closure.trans (fun _ hz => hAF (Or.inr hz)))
    have htotal := (isBounded_closedBall (x := (0 : ℂ)) (r := R)).union hbE
    rw [union_compl_self] at htotal
    exact NormedSpace.unbounded_univ ℝ ℂ htotal
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CellularJordanNeighborhood ===
section
open Set Topology
noncomputable section
namespace CircleDomainRigidity
lemma connected_subset_one_of_disjoint_open_cover
    {X ι : Type*} [TopologicalSpace X] {K : Set X} (hK : IsConnected K)
    (s : Set ι) (D : ι → Set X) (hD : ∀ i ∈ s, IsOpen (D i))
    (hd : s.Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcover : K ⊆ ⋃ i ∈ s, D i) : ∃ i ∈ s, K ⊆ D i := by
  classical
  obtain ⟨x,hx⟩ := hK.nonempty
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcover hx)
  let V := ⋃ j ∈ s \ {i}, D j
  have hV : IsOpen V := isOpen_biUnion fun j hj => hD j hj.1
  have hdisj : Disjoint (D i) V := by
    apply Set.disjoint_left.mpr
    intro y hyI hyV
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hyV
    exact Set.disjoint_left.mp (hd hi hj.1 (fun he => hj.2 (mem_singleton_iff.mpr he.symm))) hyI hyj
  have hc : K ⊆ D i ∪ V := by
    intro y hy
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp (hcover hy)
    by_cases he : j=i
    · exact Or.inl (he ▸ hyj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,⟨hj,by simpa using he⟩,hyj⟩)
  exact ⟨i,hi,hK.isPreconnected.subset_left_of_subset_union
    (hD i hi) hV hdisj hc ⟨x,hx,hxi⟩⟩
lemma exists_jordan_neighborhood_of_nonseparating_continuum
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {K U : Set ℂ} (hK : IsCompact K) (hc : IsConnected K)
    (hcomp : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ H : ℂ ≃ₜ ℂ, K ⊆ jordanInterior H ∧ closure (jordanInterior H) ⊆ U := by
  obtain ⟨V,hV,hKV,hVU,hVc,hVunbounded⟩ :=
    exists_open_connected_exterior_neighborhood hK hcomp hU hKU
  obtain ⟨f,t,γ,H,s,_,hcover,hd,hinside,_⟩ :=
    exists_finite_smooth_jordan_cover hsard hsch hK (Subset.rfl)
      (by simp) hV hKV hVc.isPreconnected hVunbounded
  obtain ⟨i,hi,hKi⟩ := connected_subset_one_of_disjoint_open_cover hc s
    (fun i => jordanInterior (H i)) (fun i _ => jordanInterior_isOpen (H i))
    (fun i hi j hj hij => (hd hi hj hij).mono subset_closure subset_closure) hcover
  exact ⟨H i,hKi,(hinside i hi).trans hVU⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RadialDiskCompression ===
section
open Set Metric Topology
noncomputable section
namespace CircleDomainRigidity
public def diskCompressionDenom (a t : ℝ) : ℝ := 1 + (a-1) * max (1-t) 0
public def diskCompression (a : ℝ) (z : ℂ) : ℂ :=
  (diskCompressionDenom a ‖z‖)⁻¹ • z
lemma diskCompressionDenom_pos {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    0 < diskCompressionDenom a t := by
  unfold diskCompressionDenom
  by_cases h : t≤1
  · rw [max_eq_left (by linarith)]
    by_cases hzero : t=0
    · simpa [hzero] using ha
    · have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm hzero)
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith)]
    simp
lemma diskCompression_norm {a : ℝ} (ha : 0<a) (z : ℂ) :
    ‖diskCompression a z‖ = ‖z‖ / diskCompressionDenom a ‖z‖ := by
  rw [diskCompression,norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr (diskCompressionDenom_pos ha (norm_nonneg z)))]
  rw [div_eq_mul_inv,mul_comm]
lemma diskCompression_eq_self {a : ℝ} {z : ℂ} (hz : 1≤‖z‖) :
    diskCompression a z=z := by
  simp [diskCompression,diskCompressionDenom,max_eq_right (show 1-‖z‖≤0 by linarith)]
lemma diskCompressionDenom_inverse {a t : ℝ} (ha : 0<a) (ht : 0≤t) :
    diskCompressionDenom a⁻¹ (t / diskCompressionDenom a t) =
      (diskCompressionDenom a t)⁻¹ := by
  have hd := diskCompressionDenom_pos ha ht
  by_cases h : t≤1
  · have he : diskCompressionDenom a t=1+(a-1)*(1-t) := by
      simp [diskCompressionDenom,max_eq_left (show 0≤1-t by linarith)]
    have htd : t≤diskCompressionDenom a t := by
      rw [he]
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]
    have hh : 0≤1-t/diskCompressionDenom a t := by
      have := (div_le_one hd).mpr htd
      linarith
    have hd0 : 1+(a-1)*(1-t)≠0 := he ▸ hd.ne'
    rw [diskCompressionDenom,max_eq_left hh,he]
    field_simp [ha.ne',hd0]
    ring
  · have he : diskCompressionDenom a t=1 := by
      simp [diskCompressionDenom,max_eq_right (show 1-t≤0 by linarith)]
    rw [he,div_one]
    simp [diskCompressionDenom,max_eq_right (show 1-t≤0 by linarith)]
lemma diskCompression_inverse {a : ℝ} (ha : 0<a) (z : ℂ) :
    diskCompression a⁻¹ (diskCompression a z)=z := by
  rw [diskCompression,diskCompression_norm ha,
    diskCompressionDenom_inverse ha (norm_nonneg z),inv_inv]
  unfold diskCompression
  rw [smul_smul,mul_inv_cancel₀ (diskCompressionDenom_pos ha (norm_nonneg z)).ne',one_smul]
lemma diskCompression_continuous {a : ℝ} (ha : 0<a) : Continuous (diskCompression a) := by
  have hd : Continuous (fun z : ℂ => diskCompressionDenom a ‖z‖) := by
    unfold diskCompressionDenom
    fun_prop
  have hi : Continuous (fun z : ℂ => (diskCompressionDenom a ‖z‖)⁻¹) :=
    hd.inv₀ (fun z => (diskCompressionDenom_pos ha (norm_nonneg z)).ne')
  exact hi.smul (continuous_id : Continuous (fun z : ℂ => z))
public def diskCompressionHomeomorph (a : ℝ) (ha : 0<a) : ℂ ≃ₜ ℂ where
  toFun := diskCompression a
  invFun := diskCompression a⁻¹
  left_inv := diskCompression_inverse ha
  right_inv := by
    intro z
    simpa only [inv_inv] using diskCompression_inverse (inv_pos.mpr ha) z
  continuous_toFun := diskCompression_continuous ha
  continuous_invFun := diskCompression_continuous (inv_pos.mpr ha)
lemma diskCompression_norm_bound {a R : ℝ} (ha : 0<a) (hR : R<1)
    {z : ℂ} (hz : ‖z‖≤R) :
    ‖diskCompression a z‖ ≤ R / (a*(1-R)) := by
  have hR0 : 0≤R := (norm_nonneg z).trans hz
  have hb : 0<a*(1-R) := mul_pos ha (sub_pos.mpr hR)
  have hdge : a*(1-R) ≤ diskCompressionDenom a ‖z‖ := by
    unfold diskCompressionDenom
    rw [max_eq_left (by linarith [norm_nonneg z])]
    nlinarith [norm_nonneg z, mul_nonneg ha.le (sub_nonneg.mpr hz)]
  rw [diskCompression_norm ha]
  exact div_le_div₀ hR0 hz hb hdge
lemma exists_disk_compression {R ε : ℝ} (hR0 : 0≤R) (hR : R<1) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ ∀ z : ℂ, ‖z‖≤R → ‖diskCompression a z‖<ε := by
  let a := (R+1)/(ε*(1-R))+1
  have hb : 0<ε*(1-R) := mul_pos hε (sub_pos.mpr hR)
  have ha : 0<a := by dsimp [a]; positivity
  have hab : R<a*(ε*(1-R)) := by
    dsimp [a]
    rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
    linarith
  refine ⟨a,ha,?_⟩
  intro z hz
  apply (diskCompression_norm_bound ha hR hz).trans_lt
  apply (div_lt_iff₀ (mul_pos ha (sub_pos.mpr hR))).mpr
  nlinarith [hab]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanDiskCompression ===
section
open Set Metric Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_compression_in_jordan_disk (H : ℂ ≃ₜ ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ jordanInterior H)
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∉ jordanInterior H, F z=z) ∧
      ∀ z ∈ K, dist (F z) (H 0)<ε := by
  classical
  by_cases hne : K.Nonempty
  · let A := H.symm '' K
    have hA : IsCompact A := hK.image H.symm.continuous
    have hAball : A ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,hw,he⟩ := hKD hz
      simpa only [← he,H.symm_apply_apply] using hw
    obtain ⟨x,hx,hmax⟩ := hA.exists_isMaxOn (hne.image H.symm) continuous_norm.continuousOn
    have hR : ‖x‖<1 := mem_ball_zero_iff.mp (hAball hx)
    obtain ⟨δ,hδ,hδH⟩ := Metric.continuousAt_iff.mp H.continuous.continuousAt ε hε
    obtain ⟨a,ha,hshrink⟩ := exists_disk_compression (norm_nonneg x) hR hδ
    let F := H.symm.trans ((diskCompressionHomeomorph a ha).trans H)
    refine ⟨F,?_,?_⟩
    · intro z hz
      have hz1 : 1≤‖H.symm z‖ := by
        by_contra hn
        have hb : H.symm z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
        exact hz ⟨H.symm z,hb,H.apply_symm_apply z⟩
      change H (diskCompression a (H.symm z))=z
      rw [diskCompression_eq_self hz1,H.apply_symm_apply]
    · intro z hz
      have hzmax : ‖H.symm z‖≤‖x‖ := hmax ⟨z,hz,rfl⟩
      have hs := hshrink (H.symm z) hzmax
      change dist (H (diskCompression a (H.symm z))) (H 0)<ε
      exact hδH (by simpa only [dist_zero_right] using hs)
  · refine ⟨Homeomorph.refl ℂ,fun _ _ => rfl,?_⟩
    intro z hz
    exact (hne ⟨z,hz⟩).elim
lemma exists_small_supported_continuum_compression
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {K U : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hcomp : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∉ U, F z=z) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (F x) (F y)<ε := by
  obtain ⟨H,hKH,hHU⟩ :=
    exists_jordan_neighborhood_of_nonseparating_continuum hsard hsch hK hKc hcomp hU hKU
  obtain ⟨F,hF,hsmall⟩ := exists_compression_in_jordan_disk H hK hKH
    (half_pos hε)
  refine ⟨F,fun z hz => hF z (fun hd => hz (hHU (subset_closure hd))),?_⟩
  intro x hx y hy
  have hxy := dist_triangle (F x) (H 0) (F y)
  have h1 := hsmall x hx
  have h2 := hsmall y hy
  rw [dist_comm (F y) (H 0)] at h2
  linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteJordanShrink ===
section
open Set Metric Function
noncomputable section
namespace CircleDomainRigidity
lemma exists_finite_jordan_shrink
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : IsCompact K)
    (hd : Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))))
    (hcover : K ⊆ ⋃ i, jordanInterior (H i))
    (havoid : ∀ i, Disjoint K (frontier (jordanInterior (H i))))
    {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ,
      (∀ z ∉ ⋃ i, jordanInterior (H i), F z=z) ∧
      (∀ i, MapsTo F (jordanInterior (H i)) (jordanInterior (H i))) ∧
      ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x,
        ∀ z ∈ connectedComponentIn K x, dist (F y) (F z)<ε := by
  classical
  let := Fintype.ofFinite I
  let A (i : I) := K ∩ closure (jordanInterior (H i))
  have hA (i : I) : IsCompact (A i) := hK.inter_right isClosed_closure
  have hAD (i : I) : A i ⊆ jordanInterior (H i) := by
    intro z hz
    by_contra hn
    have hf : z ∈ frontier (jordanInterior (H i)) := by
      rw [(jordanInterior_isOpen (H i)).frontier_eq]
      exact ⟨hz.2,hn⟩
    exact Set.disjoint_left.mp (havoid i) hz.1 hf
  choose f hfix hsmall using fun i => exists_compression_in_jordan_disk
    (H i) (hA i) (hAD i) (half_pos hε)
  have hdisj : Pairwise (fun i j => Disjoint (jordanInterior (H i))
      (jordanInterior (H j))) := fun i j hij =>
    (hd hij).mono subset_closure subset_closure
  obtain ⟨F,hFfix,hFon⟩ := finite_supported_homeomorphs Finset.univ
    (fun i => jordanInterior (H i)) f
    (fun i _ j _ hij => hdisj hij) (fun i _ => hfix i)
  have hF (i : I) (z : ℂ) (hz : z ∈ jordanInterior (H i)) : F z=f i z :=
    hFon i (Finset.mem_univ _) z hz
  refine ⟨F,?_,?_,?_⟩
  · intro z hz
    apply hFfix z
    simpa only [Finset.mem_univ, iUnion_true] using hz
  · intro i z hz
    rw [hF i z hz]
    exact _root_.OAI.Homeomorph.mapsTo_of_fixes_compl (f i) (hfix i) hz
  · intro x hx y hy z hz
    have hc : IsConnected (connectedComponentIn K x) :=
      isConnected_connectedComponentIn_iff.mpr hx
    obtain ⟨i,_,hi⟩ := connected_subset_one_of_disjoint_open_cover hc univ
      (fun i => jordanInterior (H i)) (fun i _ => jordanInterior_isOpen (H i))
      (fun i _ j _ hij => hdisj hij) (by
        simpa only [mem_univ, iUnion_true] using
          (connectedComponentIn_subset K x).trans hcover)
    have hyD := hi hy
    have hzD := hi hz
    rw [hF i y hyD,hF i z hzD]
    have hyA : y ∈ A i := ⟨connectedComponentIn_subset _ _ hy,subset_closure hyD⟩
    have hzA : z ∈ A i := ⟨connectedComponentIn_subset _ _ hz,subset_closure hzD⟩
    have h1 := hsmall i y hyA
    have h2 := hsmall i z hzA
    have ht := dist_triangle (f i y) (H i 0) (f i z)
    rw [dist_comm (f i z) (H i 0)] at h2
    linarith
lemma supported_displacement_bound
    {X Y I : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : X ≃ₜ X) (p : X → Y) (D : I → Set X) {δ : ℝ} (hδ : 0<δ)
    (hfix : ∀ x ∉ ⋃ i, D i, F x=x)
    (hmaps : ∀ i, MapsTo F (D i) (D i))
    (hosc : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, dist (p x) (p y)<δ) :
    ∀ x, dist (p (F x)) (p x)<δ := by
  intro x
  by_cases hx : x ∈ ⋃ i, D i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hosc i (F x) (hmaps i hi) x hi
  · rw [hfix x hx,dist_self]
    exact hδ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteMappedShrink ===
section
open Set Metric Function
noncomputable section
namespace CircleDomainRigidity
lemma exists_finite_jordan_mapped_shrink
    {I Y : Type*} [Finite I] [PseudoMetricSpace Y]
    (H : I → ℂ ≃ₜ ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hd : Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
      (closure (jordanInterior (H j)))))
    (hcover : K ⊆ ⋃ i, jordanInterior (H i))
    (havoid : ∀ i, Disjoint K (frontier (jordanInterior (H i))))
    (p : ℂ → Y) (hp : Continuous p) {ε : ℝ} (hε : 0<ε) :
    ∃ F : ℂ ≃ₜ ℂ,
      (∀ z ∉ ⋃ i, jordanInterior (H i), F z=z) ∧
      (∀ i, MapsTo F (jordanInterior (H i)) (jordanInterior (H i))) ∧
      ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x,
        ∀ z ∈ connectedComponentIn K x, dist (p (F y)) (p (F z))<ε := by
  let B := ⋃ i, closure (jordanInterior (H i))
  have hB : IsCompact B := isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i))
  obtain ⟨δ,hδ,hpδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hp.continuousOn) ε hε
  obtain ⟨F,hfix,hmaps,hsmall⟩ := exists_finite_jordan_shrink H hK hd hcover havoid hδ
  have hFB : ∀ z ∈ K, F z ∈ B := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨i,subset_closure (hmaps i hi)⟩
  refine ⟨F,hfix,hmaps,?_⟩
  intro x hx y hy z hz
  exact hpδ (F y) (hFB y (connectedComponentIn_subset _ _ hy))
    (F z) (hFB z (connectedComponentIn_subset _ _ hz)) (hsmall x hx y hy z hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SaturatedNonseparation ===
section
open Set Topology
namespace CircleDomainRigidity
lemma nonseparating_closed_saturated_complement
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G A : Set X} (hG : IsOpen G) (hc : IsConnected G) (hA : IsClosed A)
    (hAF : A ⊆ Gᶜ)
    (hsat : ∀ x ∈ A, connectedComponentIn Gᶜ x ⊆ A) : IsConnected Aᶜ := by
  obtain ⟨a,ha⟩ := hc.nonempty
  have haA : a ∈ Aᶜ := fun h => hAF h ha
  have hcommon : ∀ x ∈ Aᶜ, a ∈ connectedComponentIn Aᶜ x := by
    intro x hx
    let V := connectedComponentIn Aᶜ x
    have hxV : x ∈ V := mem_connectedComponentIn hx
    have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
    have hVo : IsOpen V := hA.isOpen_compl.connectedComponentIn
    by_contra haV
    have hVF : V ⊆ Gᶜ := by
      intro y hy hyG
      have hGsub : G ⊆ connectedComponentIn Aᶜ y :=
        hc.isPreconnected.subset_connectedComponentIn hyG (fun z hz hzA => hAF hzA hz)
      have he : V = connectedComponentIn Aᶜ y := connectedComponentIn_eq hy
      apply haV
      change a ∈ V
      rw [he]
      exact hGsub ha
    have hVne : V ≠ univ := by
      intro he
      apply haV
      change a ∈ V
      rw [he]
      exact mem_univ a
    obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨⟨x,hxV⟩,hVne⟩
    have hznot : z ∉ V := by
      simpa only [hVo.interior_eq] using hz.2
    have hzA : z ∈ A := by
      by_contra hn
      let W := connectedComponentIn Aᶜ z
      have hzW : z ∈ W := mem_connectedComponentIn hn
      have hWo : IsOpen W := hA.isOpen_compl.connectedComponentIn
      obtain ⟨t,htW,htV⟩ := mem_closure_iff.mp hz.1 W hWo hzW
      have he : V=W := (connectedComponentIn_eq htV).trans (connectedComponentIn_eq htW).symm
      exact hznot (he.symm ▸ hzW)
    have hclVF : closure V ⊆ Gᶜ := hG.isClosed_compl.closure_subset_iff.mpr hVF
    have hclVsub : closure V ⊆ connectedComponentIn Gᶜ z :=
      hVc.closure.isPreconnected.subset_connectedComponentIn hz.1 hclVF
    exact hx (hsat z hzA (hclVsub (subset_closure hxV)))
  have he : connectedComponentIn Aᶜ a=Aᶜ := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro x hx
    rw [← connectedComponentIn_eq (hcommon x hx)]
    exact mem_connectedComponentIn hx
  rw [← he]
  exact isConnected_connectedComponentIn_iff.mpr haA
lemma saturated_of_closed_relative_piece
    {X : Type*} [TopologicalSpace X] {F A : Set X}
    (hA : IsClosed A) (hFA : IsClosed (F \ A)) (hAF : A ⊆ F) :
    ∀ x ∈ A, connectedComponentIn F x ⊆ A := by
  intro x hx
  have hcomp := isPreconnected_connectedComponentIn (F := F) (x := x)
  have hcover : connectedComponentIn F x ⊆ A ∪ (F \ A) := by
    intro y hy
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hy,hyA⟩
  have hd : Disjoint A (F \ A) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hcomp A (F \ A) hA hFA
    hcover (by rw [hd.inter_eq,inter_empty]) with h | h
  · exact h
  · exact (h (mem_connectedComponentIn (hAF hx))).2 hx |>.elim
lemma nonseparating_closed_relative_complement_piece
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {G A : Set X} (hG : IsOpen G) (hc : IsConnected G) (hA : IsClosed A)
    (hGA : IsClosed (Gᶜ \ A)) (hAF : A ⊆ Gᶜ) : IsConnected Aᶜ :=
  nonseparating_closed_saturated_complement hG hc hA hAF
    (saturated_of_closed_relative_piece hA hGA hAF)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteClopenRefinement ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma finite_disjoint_clopen_refinement
    {X : Type*} [TopologicalSpace X] (I : Type*) [Finite I] :
    ∀ (D : I → Set X), (∀ i, IsClopen (D i)) →
      ∃ C : I → Set X, (∀ i, IsClopen (C i)) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (∀ i, C i ⊆ D i) ∧ (⋃ i, C i) = ⋃ i, D i := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro D hD
    obtain ⟨C,hC,hd,hsub,hcov⟩ := ih (D ∘ e) (fun i => hD (e i))
    refine ⟨C ∘ e.symm,fun i => hC (e.symm i),?_,?_,?_⟩
    · intro i j hij
      exact hd (fun h => hij (e.symm.injective h))
    · intro i
      simpa only [Function.comp_apply,e.apply_symm_apply] using hsub (e.symm i)
    · simp only [Function.comp_apply] at hcov ⊢
      rw [e.symm.surjective.iUnion_comp C,hcov,e.surjective.iUnion_comp D]
  | h_empty =>
    intro D hD
    exact ⟨D,hD,fun i => PEmpty.elim i,fun _ => Subset.rfl,rfl⟩
  | @h_option I inst ih =>
    intro D hD
    let D' : I → Set X := fun i => D (some i) \ D none
    obtain ⟨C,hC,hd,hsub,hcov⟩ := ih D' (fun i => (hD (some i)).diff (hD none))
    let C' : Option I → Set X := fun i => Option.casesOn i (D none) C
    refine ⟨C',?_,?_,?_,?_⟩
    · rintro (_ | i)
      · exact hD none
      · exact hC i
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr (fun x hx hxC => (hsub j hxC).2 hx)
      · exact Set.disjoint_left.mpr (fun x hxC hx => (hsub i hxC).2 hx)
      · exact hd (fun h => hij (congrArg some h))
    · rintro (_ | i)
      · exact Subset.rfl
      · exact (hsub i).trans sdiff_subset
    · apply Subset.antisymm
      · intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        cases i with
        | none => exact mem_iUnion.mpr ⟨none,hi⟩
        | some i => exact mem_iUnion.mpr ⟨some i,(hsub i hi).1⟩
      · intro x hx
        by_cases hx0 : x ∈ D none
        · exact mem_iUnion.mpr ⟨none,hx0⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          cases i with
          | none => exact (hx0 hi).elim
          | some i =>
            have hx' : x ∈ ⋃ j, D' j := mem_iUnion.mpr ⟨i,hi,hx0⟩
            rw [← hcov] at hx'
            obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
            exact mem_iUnion.mpr ⟨some j,hj⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactClopenPartition ===
section
open Set Topology
noncomputable section
namespace CircleDomainRigidity
lemma compact_clopen_partition_of_component_cover
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : X → Set X) (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x, connectedComponent x ⊆ O x) :
    ∃ (s : Finset X) (C : s → Set X),
      (∀ i, IsClopen (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = univ ∧ ∀ i, C i ⊆ O i.val := by
  classical
  choose V hV hxV hVO using fun x =>
    exists_clopen_between_component_and_open x (hO x) (hcomp x)
  have hcover : (univ : Set X) ⊆ ⋃ x, V x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hxV x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hV x).isOpen) hcover
  obtain ⟨C,hC,hd,hCV,hcov⟩ := finite_disjoint_clopen_refinement s
    (fun i => V i.val) (fun i => hV i.val)
  refine ⟨s,C,hC,hd,?_,fun i => (hCV i).trans (hVO i.val)⟩
  rw [hcov]
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactObstaclePartition ===
section
open Set Topology
noncomputable section
namespace CircleDomainRigidity
lemma compact_obstacle_partition
    {F : Set ℂ} (hF : IsCompact F) (O : F → Set ℂ)
    (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x : F, connectedComponentIn F x.val ⊆ O x) :
    ∃ (s : Finset F) (A : s → Set ℂ),
      (∀ i, IsCompact (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (⋃ i, A i) = F ∧ (∀ i, A i ⊆ O i.val) ∧
      (∀ i, A i ⊆ F) ∧ ∀ i, IsClosed (F \ A i) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have hcomponent (x : F) : connectedComponent x ⊆ Subtype.val ⁻¹' O x := by
    intro y hy
    apply hcomp x
    rw [connectedComponentIn_eq_image x.property]
    exact ⟨y,hy,rfl⟩
  obtain ⟨s,C,hC,hd,hcover,hCO⟩ := compact_clopen_partition_of_component_cover
    (fun x : F => Subtype.val ⁻¹' O x)
    (fun x => (hO x).preimage continuous_subtype_val) hcomponent
  let A (i : s) : Set ℂ := Subtype.val '' C i
  have hAF (i : s) : A i ⊆ F := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨s,A,fun i => (hC i).isClosed.isCompact.image continuous_subtype_val,?_,?_,?_,hAF,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,he⟩ ⟨b,hb,hbval⟩
    have hab : a=b := Subtype.ext (he.trans hbval.symm)
    exact Set.disjoint_left.mp (hd hij) ha (hab.symm ▸ hb)
  · apply Subset.antisymm
    · exact iUnion_subset hAF
    · intro x hx
      have hh : (⟨x,hx⟩ : F) ∈ ⋃ i, C i := by rw [hcover]; trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨i,⟨⟨x,hx⟩,hi,rfl⟩⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hCO i hy
  · intro i
    have he : F \ A i = Subtype.val '' (C i)ᶜ := by
      ext x
      constructor
      · rintro ⟨hxF,hxA⟩
        exact ⟨⟨x,hxF⟩,fun h => hxA ⟨⟨x,hxF⟩,h,rfl⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        refine ⟨x.property,?_⟩
        rintro ⟨y,hy,hyx⟩
        exact hx (Subtype.ext hyx ▸ hy)
    rw [he]
    exact hF.isClosed.isClosedMap_subtype_val _ (hC i).isOpen.isClosed_compl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentwiseJordanCover ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
lemma exists_componentwise_jordan_cover
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (O : F → Set ℂ) (hO : ∀ x, IsOpen (O x))
    (hcomp : ∀ x : F, connectedComponentIn F x.val ⊆ O x) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
      (F ⊆ ⋃ i, jordanInterior (H i)) ∧
      Pairwise (fun i j => Disjoint (closure (jordanInterior (H i)))
        (closure (jordanInterior (H j)))) ∧
      ∀ i, Disjoint (frontier (jordanInterior (H i))) F ∧
        ∃ x : F, closure (jordanInterior (H i)) ⊆ O x := by
  classical
  obtain ⟨s,A,hA,hd,hcover,hAO,hAF,hFA⟩ := compact_obstacle_partition hF O hO hcomp
  have hAc (i : s) : IsConnected (A i)ᶜ := by
    apply nonseparating_closed_relative_complement_piece
      hF.isClosed.isOpen_compl hFc (hA i).isClosed
    · simpa only [compl_compl] using hFA i
    · simpa only [compl_compl] using hAF i
  choose V hVo hAV hVO hVc hVu using fun i : s =>
    exists_open_connected_exterior_neighborhood (hA i) (hAc i) (hO i.val) (hAO i)
  obtain ⟨f,t,γ,H,S,hS,hcov,hpair,hcurves⟩ := exists_disjoint_dust_contours hsard hsch
    A V F hA hd hAF hFA hVo hAV (fun i => (hVc i).isPreconnected) hVu
  let : Fintype S := hS.fintype
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S,fun i => H (e.symm i),?_,?_,?_⟩
  · intro z hz
    have hzA : z ∈ ⋃ i, A i := hcover.symm ▸ hz
    obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (hcov hzA)
    refine mem_iUnion.mpr ⟨e ⟨p,hp⟩,?_⟩
    simpa only [e.symm_apply_apply] using hzp
  · intro i j hij
    exact hpair (e.symm i).property (e.symm j).property
      (fun he => hij (e.symm.injective (Subtype.ext he)))
  · intro i
    let p := e.symm i
    obtain ⟨hinside,_,_,_,havoid⟩ := hcurves p p.property
    exact ⟨havoid,p.val.1.val,hinside.trans (hVO p.val.1)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ControlledComponentShrink ===
section
open Set Metric Function
noncomputable section
namespace CircleDomainRigidity
lemma exists_controlled_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    {δ η ε : ℝ} (hδ : 0<δ) (hη : 0<η) (hε : 0<ε)
    (hsmall : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      dist (p y) (p x)<δ/2)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∃ (T : ℂ ≃ₜ ℂ) (B : Set ℂ), IsCompact B ∧
      (∀ x ∉ B, T x=x) ∧
      (∀ x, dist (p (T x)) (p x)<δ) ∧
      (∀ x, dist (q (T.symm x)) (q x)<η) ∧
      ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
        ∀ z ∈ connectedComponentIn F x, dist (p (T y)) (p (T z))<ε := by
  let O (x : F) : Set ℂ := {z | dist (p z) (p x.val)<δ/2 ∧ dist (q z) (q x.val)<η/2}
  have hO (x : F) : IsOpen (O x) :=
    (isOpen_lt (hp.dist continuous_const) continuous_const).inter
      (isOpen_lt (hq.dist continuous_const) continuous_const)
  have hcomp (x : F) : connectedComponentIn F x.val ⊆ O x := by
    intro y hy
    refine ⟨hsmall x.val x.property y hy,?_⟩
    rw [hconstant x.val x.property y hy,dist_self]
    exact half_pos hη
  obtain ⟨n,H,hcover,hd,hcurves⟩ :=
    exists_componentwise_jordan_cover hsard hsch hF hFc O hO hcomp
  have hdiam (i : Fin n) : ∀ x ∈ jordanInterior (H i), ∀ y ∈ jordanInterior (H i),
      dist (p x) (p y)<δ ∧ dist (q x) (q y)<η := by
    obtain ⟨c,hc⟩ := (hcurves i).2
    intro x hx y hy
    have hxc := hc (subset_closure hx)
    have hyc := hc (subset_closure hy)
    change dist (p x) (p c.val)<δ/2 ∧ dist (q x) (q c.val)<η/2 at hxc
    change dist (p y) (p c.val)<δ/2 ∧ dist (q y) (q c.val)<η/2 at hyc
    constructor
    · have ht := dist_triangle (p x) (p c.val) (p y)
      rw [dist_comm (p c.val) (p y)] at ht
      linarith [hxc.1,hyc.1]
    · have ht := dist_triangle (q x) (q c.val) (q y)
      rw [dist_comm (q c.val) (q y)] at ht
      linarith [hxc.2,hyc.2]
  obtain ⟨T,hfix,hmaps,hnew⟩ := exists_finite_jordan_mapped_shrink H hF hd hcover
    (fun i => (hcurves i).1.symm) p hp hε
  have hpbound : ∀ x, dist (p (T x)) (p x)<δ :=
    supported_displacement_bound T p (fun i => jordanInterior (H i)) hδ hfix hmaps
      (fun i x hx y hy => (hdiam i x hx y hy).1)
  have hqbound : ∀ x, dist (q (T x)) (q x)<η :=
    supported_displacement_bound T q (fun i => jordanInterior (H i)) hη hfix hmaps
      (fun i x hx y hy => (hdiam i x hx y hy).2)
  let B := ⋃ i, closure (jordanInterior (H i))
  refine ⟨T,B,isCompact_iUnion (fun i => isCompact_closure_jordanInterior (H i)),?_,
    hpbound,?_,hnew⟩
  · intro x hx
    apply hfix x
    intro hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact hx (mem_iUnion.mpr ⟨i,subset_closure hi⟩)
  · intro x
    have h := hqbound (T.symm x)
    rw [T.apply_symm_apply,dist_comm] at h
    exact h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.NextComponentShrink ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
public def ComponentImageSmall {Y : Type*} [PseudoMetricSpace Y]
    (F : Set ℂ) (p : ℂ → Y) (H : ℂ ≃ₜ ℂ) (r : ℝ) : Prop :=
  ∀ x ∈ H '' F, ∀ y ∈ connectedComponentIn (H '' F) x, dist (p y) (p x)<r
lemma componentImageSmall_of_shrink {Y : Type*} [PseudoMetricSpace Y]
    {F : Set ℂ} (p : ℂ → Y) (H : ℂ ≃ₜ ℂ) {r : ℝ}
    (h : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      ∀ z ∈ connectedComponentIn F x, dist (p (H y)) (p (H z))<r) :
    ComponentImageSmall F p H r := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  rw [← homeomorph_image_componentIn H ha] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  exact h a ha b hb a (mem_connectedComponentIn ha)
lemma exists_initial_component_shrinker
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y : Type*} [PseudoMetricSpace Y]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (hp : Continuous p) {r : ℝ} (hr : 0<r) :
    ∃ H : ℂ ≃ₜ ℂ, ComponentImageSmall F p H r := by
  obtain ⟨n,H,hcover,hd,hcurves⟩ := exists_componentwise_jordan_cover hsard hsch hF hFc
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  obtain ⟨T,_,_,hsmall⟩ := exists_finite_jordan_mapped_shrink H hF hd hcover
    (fun i => (hcurves i).1.symm) p hp hr
  exact ⟨T,componentImageSmall_of_shrink p T hsmall⟩
lemma exists_next_component_shrinker
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x)
    (H : ℂ ≃ₜ ℂ) {δ η ε : ℝ} (hδ : 0<δ) (hη : 0<η) (hε : 0<ε)
    (hsmall : ComponentImageSmall F p H (δ/2)) :
    ∃ K : ℂ ≃ₜ ℂ, ComponentImageSmall F p K ε ∧
      (∀ x, dist (p (K x)) (p (H x))<δ) ∧
      ∀ x, dist (q (K.symm x)) (q (H.symm x))<η := by
  have hHF : IsCompact (H '' F) := hF.image H.continuous
  have hHFc : IsConnected (H '' F)ᶜ := by
    rw [← H.image_compl]
    exact hFc.image H H.continuous.continuousOn
  obtain ⟨T,_B,_hB,_hfix,hpbound,hqbound,hnew⟩ := exists_controlled_component_shrink
    hsard hsch hHF hHFc p (q ∘ H.symm) hp (hq.comp H.symm.continuous)
    hδ hη hε hsmall (component_constant_transport H q hconstant)
  refine ⟨H.trans T,?_,?_,?_⟩
  · have he : (H.trans T) '' F = T '' (H '' F) := by
      rw [image_image]
      rfl
    change ∀ x ∈ (H.trans T) '' F,
      ∀ y ∈ connectedComponentIn ((H.trans T) '' F) x, dist (p y) (p x)<ε
    rw [he]
    exact componentImageSmall_of_shrink p T hnew
  · intro x
    exact hpbound (H x)
  · intro x
    exact hqbound x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RecursiveComponentShrink ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
public def componentShrinkRadius (n : ℕ) : ℝ := (1/2)^n
lemma componentShrinkRadius_pos (n : ℕ) : 0<componentShrinkRadius n := by
  unfold componentShrinkRadius
  positivity
lemma exists_recursive_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : Set ℂ} (hF : IsCompact F) (hFc : IsConnected Fᶜ)
    (p : ℂ → Y) (q : ℂ → Z) (hp : Continuous p) (hq : Continuous q)
    (hconstant : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x, q y=q x) :
    ∃ H : ℕ → (ℂ ≃ₜ ℂ),
      (∀ n, ComponentImageSmall F p (H n) (componentShrinkRadius n)) ∧
      (∀ n x, dist (p (H (n+1) x)) (p (H n x))<2*componentShrinkRadius n) ∧
      ∀ n x, dist (q ((H (n+1)).symm x)) (q ((H n).symm x))<componentShrinkRadius n := by
  let Stage (n : ℕ) := {H : ℂ ≃ₜ ℂ // ComponentImageSmall F p H (componentShrinkRadius n)}
  have hstep (n : ℕ) (H : Stage n) : ∃ K : Stage (n+1),
      (∀ x, dist (p (K.val x)) (p (H.val x))<2*componentShrinkRadius n) ∧
      ∀ x, dist (q (K.val.symm x)) (q (H.val.symm x))<componentShrinkRadius n := by
    have hsmall : ComponentImageSmall F p H.val ((2*componentShrinkRadius n)/2) := by
      have he : (2*componentShrinkRadius n)/2=componentShrinkRadius n := by ring
      rw [he]
      exact H.property
    obtain ⟨K,hK,hpK,hqK⟩ := exists_next_component_shrinker hsard hsch hF hFc p q hp hq
      hconstant H.val (mul_pos (by norm_num) (componentShrinkRadius_pos n))
      (componentShrinkRadius_pos n) (componentShrinkRadius_pos (n+1)) hsmall
    exact ⟨⟨K,hK⟩,hpK,hqK⟩
  choose next hnext using hstep
  obtain ⟨H0,h0⟩ := exists_initial_component_shrinker hsard hsch hF hFc p hp
    (componentShrinkRadius_pos 0)
  let stage : (n : ℕ) → Stage n := Nat.rec ⟨H0,h0⟩ (fun n H => next n H)
  refine ⟨fun n => (stage n).val,fun n => (stage n).property,?_,?_⟩
  · intro n x
    exact (hnext n (stage n)).1 x
  · intro n x
    exact (hnext n (stage n)).2 x
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentShrinkingSequence ===
section
open Set Function
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
lemma exists_sphere_component_shrink
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G)
    {Z : Type*} [PseudoMetricSpace Z] (q : Sphere → Z) (hq : Continuous q)
    (hconstant : ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x, q y=q x) :
    ∃ H : ℕ → (Sphere ≃ₜ Sphere),
      (∀ n, ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x,
        dist (H n x) (H n y)<componentShrinkRadius n) ∧
      (∀ n x, dist (H (n+1) x) (H n x)<2*componentShrinkRadius n) ∧
      ∀ n x, dist (q ((H (n+1)).symm x)) (q ((H n).symm x))<componentShrinkRadius n := by
  let F := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ
  have hF : IsCompact F := isCompact_finite_preimage hG.isClosed_compl (not_not.mpr hi)
  have hFc : IsConnected Fᶜ := finite_complement_connected hG hc hi
  have hconst : ∀ x ∈ F, ∀ y ∈ connectedComponentIn F x,
      q (y : Sphere)=q (x : Sphere) := by
    intro x hx y hy
    apply hconstant (x : Sphere) hx (y : Sphere)
    exact connectedComponentIn_mono _ (image_preimage_subset _ _)
      ((OnePoint.continuous_coe (X := ℂ)).continuousOn.image_connectedComponentIn_subset
        (s := F) hx (mem_image_of_mem _ hy))
  obtain ⟨H,hsmall,hforward,hinverse⟩ := exists_recursive_component_shrink
    hsard hsch hF hFc ((↑) : ℂ → Sphere) (fun z : ℂ => q (z : Sphere))
    OnePoint.continuous_coe (hq.comp OnePoint.continuous_coe) hconst
  refine ⟨fun n => (H n).onePointCongr,?_,?_,?_⟩
  · intro n x hx y hy
    have hyG := connectedComponentIn_subset _ _ hy
    cases x using OnePoint.rec with
    | infty => exact (hx hi).elim
    | coe a =>
      cases y using OnePoint.rec with
      | infty => exact (hyG hi).elim
      | coe b =>
        have hab := finite_component_membership hi hx hy
        have hm : H n b ∈ connectedComponentIn ((H n) '' F) (H n a) := by
          rw [← homeomorph_image_componentIn (H n) hx]
          exact mem_image_of_mem _ hab
        have hb := hsmall n (H n a) (mem_image_of_mem _ hx) (H n b) hm
        change dist ((H n a : ℂ) : Sphere) ((H n b : ℂ) : Sphere)<_
        rwa [dist_comm] at hb
  · intro n x
    cases x using OnePoint.rec with
    | infty => simpa using mul_pos (by norm_num : (0:ℝ)<2) (componentShrinkRadius_pos n)
    | coe a => exact hforward n a
  · intro n x
    cases x using OnePoint.rec with
    | infty => simpa using componentShrinkRadius_pos n
    | coe a => exact hinverse n a
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.GeometricUniformLimit ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma exists_uniformLimit_of_geometric_steps
    {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (f : ℕ → X → Y) (C : ℝ)
    (hstep : ∀ n x, dist (f n x) (f (n+1) x) ≤ C*componentShrinkRadius n) :
    ∃ g : X → Y, TendstoUniformly f g atTop ∧
      ∀ n x, dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
  have hp (x : X) : ∃ y : Y, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_geometric (1/2 : ℝ) C (by norm_num) (fun n => hstep n x)
  choose g hg using hp
  have hbound (n : ℕ) (x : X) : dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
    have h := dist_le_of_le_geometric_of_tendsto (1/2 : ℝ) C (by norm_num)
      (fun n => hstep n x) (hg x) n
    convert h using 1
    dsimp only [componentShrinkRadius]
    ring
  have ht : Tendsto (fun n => 2*C*componentShrinkRadius n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)<1)).const_mul (2*C)
    simpa only [mul_zero,componentShrinkRadius] using h
  refine ⟨g,?_,hbound⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [dist_comm]
  exact (hbound n x).trans_lt hn
lemma exists_continuous_uniformLimit_of_geometric_steps
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompleteSpace Y]
    (f : ℕ → X → Y) (hf : ∀ n, Continuous (f n)) (C : ℝ)
    (hstep : ∀ n x, dist (f n x) (f (n+1) x) ≤ C*componentShrinkRadius n) :
    ∃ g : C(X,Y), TendstoUniformly f g atTop ∧
      ∀ n x, dist (f n x) (g x) ≤ 2*C*componentShrinkRadius n := by
  obtain ⟨g,hg,hbound⟩ := exists_uniformLimit_of_geometric_steps f C hstep
  exact ⟨⟨g,hg.continuous (Eventually.of_forall hf).frequently⟩,hg,hbound⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.UniformLimitFibers ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
lemma surjective_uniform_limit {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) (F : ℕ → X → Y)
    (hF : ∀ n, Surjective (F n)) (hlim : TendstoUniformly F f atTop) :
    Surjective f := by
  intro y
  have hy : y ∈ closure (range f) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp hlim ε hε).exists
    obtain ⟨x,hx⟩ := hF n y
    exact ⟨f x,mem_range_self x,by simpa only [hx,dist_comm] using hn x⟩
  rw [(isCompact_range hf).isClosed.closure_eq] at hy
  exact hy
lemma uniform_limit_inverse_observation {X Y Z : Type*}
    [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    (H : ℕ → (X ≃ₜ Y)) (q : X → Z)
    {f : X → Y} {g : Y → Z}
    (hg : Continuous g)
    (hf : TendstoUniformly (fun n => H n) f atTop)
    (hginv : TendstoUniformly (fun n y => q ((H n).symm y)) g atTop) :
    ∀ x, g (f x)=q x := by
  intro x
  have h := hginv.tendsto_comp hg.continuousAt (hf.tendsto_at x)
  simp only [Homeomorph.symm_apply_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
lemma uniform_limit_eq_of_shrinking_distance {X Y : Type*} [MetricSpace Y]
    {F : ℕ → X → Y} {f : X → Y} (hf : TendstoUniformly F f atTop)
    {x y : X} (hsmall : ∀ n, dist (F n x) (F n y)≤componentShrinkRadius n) :
    f x=f y := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_tendsto_of_tendsto ((hf.tendsto_at x).dist (hf.tendsto_at y))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1))
  exact Eventually.of_forall hsmall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ComponentSphereRealization ===
section
open Set Function Filter TopologicalSpace
open scoped Topology OnePoint
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
lemma componentSphereQuotient_of_shrinking
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hc : IsConnected G) (hi : ∞ ∈ G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
      (∀ x y, π x=π y ↔ x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  let : MetrizableSpace (ComponentQuotient G) := componentQuotient_metrizable hG
  let : MetricSpace (ComponentQuotient G) := metrizableSpaceMetric (ComponentQuotient G)
  let q := componentProjection G
  have hq : Continuous q := componentProjection_continuous G
  have hconstant : ∀ x ∈ Gᶜ, ∀ y ∈ connectedComponentIn Gᶜ x, q y=q x := by
    intro x hx y hy
    exact ((componentProjection_eq G x y).mpr (Or.inr ⟨hx,hy⟩)).symm
  obtain ⟨H,hsmall,hforward,hinverse⟩ :=
    exists_sphere_component_shrink hsard hsch hG hc hi q hq hconstant
  obtain ⟨f,hf,_⟩ := exists_continuous_uniformLimit_of_geometric_steps
    (fun n => (H n : Sphere → Sphere)) (fun n => (H n).continuous) 2 (by
      intro n x
      rw [dist_comm]
      exact (hforward n x).le)
  obtain ⟨g,hg,_⟩ := exists_continuous_uniformLimit_of_geometric_steps
    (fun n x => q ((H n).symm x)) (fun n => hq.comp (H n).symm.continuous) 1 (by
      intro n x
      rw [dist_comm,one_mul]
      exact (hinverse n x).le)
  have hgf : ∀ x, g (f x)=q x :=
    uniform_limit_inverse_observation H q g.continuous hf hg
  have hsurj : Surjective f := surjective_uniform_limit f.continuous
    (fun n => (H n : Sphere → Sphere)) (fun n => (H n).surjective) hf
  have hr : ∀ x y, f x=f y ↔ x=y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    constructor
    · intro h
      apply (componentProjection_eq G x y).mp
      change q x=q y
      rw [← hgf x,← hgf y,h]
    · rintro (rfl | ⟨hx,hy⟩)
      · rfl
      · exact uniform_limit_eq_of_shrinking_distance hf (fun n => (hsmall n x hx y hy).le)
  exact ⟨f,f.continuous,f.continuous.isClosedMap,hsurj,hr,
    totallyDisconnected_of_component_collapse G hG f f.continuous
      f.continuous.isClosedMap hsurj hr⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedComponentShrinking ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem normalized_component_quotient_of_shrinking
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G : Set Sphere}
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      π OnePoint.infty = OnePoint.infty ∧
      OnePoint.infty ∈ π '' G ∧ IsOpen (π '' G) ∧
      (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  obtain ⟨q, hq, hqclosed, hqsurj, hqr, _⟩ := componentSphereQuotient_of_shrinking hsard hsch hG hconn hinf
  let N := pointToInfinity (q OnePoint.infty)
  let π := N ∘ q
  have hπ : Continuous π := N.continuous.comp hq
  have hclosed : IsClosedMap π := N.isClosedMap.comp hqclosed
  have hsurj : Surjective π := N.surjective.comp hqsurj
  have hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    change N (q x) = N (q y) ↔ _
    rw [N.injective.eq_iff, hqr]
  have hfix : π OnePoint.infty = OnePoint.infty := pointToInfinity_apply_self _
  obtain ⟨hopen, he⟩ := homeomorph_of_component_collapse G hG π hπ hclosed hsurj hr
  exact ⟨π, hπ, hclosed, hsurj, hr, hfix, ⟨_, hinf, hfix⟩, hopen, he,
    totallyDisconnected_of_component_collapse G hG π hπ hclosed hsurj hr⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedComponentQuotient ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem normalized_component_quotient_of_moore
    (hmoore : MooreSphereDecomposition) {G : Set Sphere}
    (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G) :
    ∃ π : Sphere → Sphere, Continuous π ∧ IsClosedMap π ∧ Surjective π ∧
      (∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x)) ∧
      π OnePoint.infty = OnePoint.infty ∧
      OnePoint.infty ∈ π '' G ∧ IsOpen (π '' G) ∧
      (∃ e : G ≃ₜ (π '' G), ∀ x, (e x).val = π x.val) ∧
      IsTotallyDisconnected (π '' G)ᶜ := by
  obtain ⟨q, hq, hqclosed, hqsurj, hqr, _⟩ := componentSphereQuotient_of_moore hmoore hG hconn
  let N := pointToInfinity (q OnePoint.infty)
  let π := N ∘ q
  have hπ : Continuous π := N.continuous.comp hq
  have hclosed : IsClosedMap π := N.isClosedMap.comp hqclosed
  have hsurj : Surjective π := N.surjective.comp hqsurj
  have hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x) := by
    intro x y
    change N (q x) = N (q y) ↔ _
    rw [N.injective.eq_iff, hqr]
  have hfix : π OnePoint.infty = OnePoint.infty := pointToInfinity_apply_self _
  obtain ⟨hopen, he⟩ := homeomorph_of_component_collapse G hG π hπ hclosed hsurj hr
  exact ⟨π, hπ, hclosed, hsurj, hr, hfix, ⟨_, hinf, hfix⟩, hopen, he,
    totallyDisconnected_of_component_collapse G hG π hπ hclosed hsurj hr⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.DenseComplementaryDust ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem dense_compl_of_totallyDisconnected_sphere {D : Set Sphere}
    (hD : IsTotallyDisconnected D) : Dense Dᶜ := by
  apply dense_iff_inter_open.mpr
  intro W hW hne
  by_contra h
  have hWD : W ⊆ D := by
    intro x hx
    by_contra hxD
    exact h ⟨x, hx, hxD⟩
  have hd : Dense (range ((↑) : ℂ → Sphere)) := OnePoint.denseRange_coe
  obtain ⟨p, ⟨z, rfl⟩, hp⟩ := hd.exists_mem_open hW hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW.preimage OnePoint.continuous_coe) z hp
  have hsub := hD (((↑) : ℂ → Sphere) '' Metric.ball z r)
    (by rintro _ ⟨w, hw, rfl⟩; exact hWD (hball hw))
    (((convex_ball z r).isPreconnected).image _ OnePoint.continuous_coe.continuousOn)
  have hs : (Metric.ball z r).Subsingleton := by
    intro x hx y hy
    exact OnePoint.coe_injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  have heq : Metric.ball z r = {z} :=
    Set.Subset.antisymm (fun w hw => hs hw (Metric.mem_ball_self hr))
      (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
  exact not_isOpen_singleton z (heq ▸ Metric.isOpen_ball)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AnchoredCollarFamily ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem exists_anchored_collar_family
    (hcoarea : WeightedPlanarScalarCoarea) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (B : Set Sphere) (hB : IsClosed B) (hTD : IsTotallyDisconnected B)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B) (hinfty : π OnePoint.infty ∉ B)
    (E : Set Sphere) (hE : IsClosed E) (hEB : Disjoint E B) :
    ∃ D : ∀ p : B, ℕ → WeightedCollar G π B p.val (fun _ => 0),
      (∀ p n, closure (D p (n + 1)).region ⊆ (D p n).region) ∧
      (∀ p : B, ∀ V ∈ 𝓝 p.val, ∃ k : ℕ, ∀ n ≥ k, closure (D p n).region ⊆ V) ∧
      ∀ p, Disjoint E (closure (D p 0).region) := by
  have hex (p : B) := exists_shrinking_weighted_collars hcoarea hsard hsch
    G π hπ hclosed hsurj hr hB hTD hbad p.property
    (fun h => hinfty (h ▸ p.property)) hE.isOpen_compl
    (fun h => disjoint_left.mp hEB h p.property) (fun _ => 0) measurable_const
    (by simp)
  choose D hD0 hnest _ hshrink using hex
  refine ⟨D, hnest, ?_, ?_⟩
  · intro p V hV
    obtain ⟨k, hk⟩ := hshrink p V hV
    exact ⟨k, fun n hn => (hk n hn).1⟩
  · intro p
    apply disjoint_left.mpr
    intro x hxE hxD
    exact hD0 p hxD hxE
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SelectedUniformization ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_selected_circle_uniformization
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
    : ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f d.physicalDomain V := by
  classical
  obtain ⟨tests, c, N, hNc, hNB, hc0, _, hselected, hcompat, htests⟩ :=
    exists_countable_small_real_tests hcross hcoarea hLusin hsard hsch d hU hG hdisj
      π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad hinf EStar hE hEU hEStar
      hEStarE hinfE hBimage D hnest hshrink hED hfiber harcs C hC hderiv hstandard hpath
      ω hω hωsum hdual hlift
  obtain ⟨p, hp⟩ := hne
  obtain ⟨seed, _, hseed0, hseed, P, hP⟩ := exists_presented_real_seed hcoarea d hU hG hdense
    π hπ he hBimage ⟨p, hp⟩ EStar hinfStar c
    (by rw [hc0]; rfl) N hNc hNB hcompat
  let B₀ : Set d.dust := Subtype.val ⁻¹' N
  have hB₀ : B₀.Countable := hNc.preimage Subtype.val_injective
  let : Countable B₀ := hB₀.to_subtype
  let : TopologicalSpace B₀ := ⊥
  let : DiscreteTopology B₀ := ⟨rfl⟩
  let : SecondCountableTopology (MapDiskData d.physicalDomain) := mapDiskData_secondCountable hG
  obtain ⟨S, q, _, _, _, _, _, hpref, hcover, hordered, ⟨F⟩⟩ :=
    exists_selected_mixed_selection hsard hsch hcompact hfinite d hU hG hconn hinf
      hdense π hπ hclosed hsurj hr he hBimage hTD hdisj seed P hseed0 hseed
      (T := CoordinateExclusionTest hsch d π B₀ (B / 4))
      CoordinateExclusionTest.coordinate CoordinateExclusionTest.presentation
      CoordinateExclusionTest.neighborhood (fun t => t.isOpen_neighborhood) B₀ hB₀
  let R := max F.model.real.radius (max (B / 4 + 1) (B / 2))
  let F' := F.withRadius R (le_max_left _ _)
  have hBR : B / 4 < F'.model.real.radius := by
    change B / 4 < R
    exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have hB2 : B ≤ 2 * F'.model.real.radius := by
    change B ≤ 2 * R
    have h : B / 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  let : Countable F'.marks := F'.marks_countable.to_subtype
  obtain ⟨A⟩ := F'.model.exists_assigned_limit harea hmontel hhurwitz hzero
    hsard hsch hG hconn
  refine ⟨extendAtInfinity A.function '' d.physicalDomain, extendAtInfinity A.function, ?_,
    A.conformal⟩
  refine selected_limit_isCircleDomain hplane hcoarea hLusin hsard hsch hsep hcollar
    hselect hgreen harea d hG hconn hU hdense hdust hinftyU π hπ hclosed hsurj hr he (hdust ▸ hTD) (fun p hp => hdust ▸ hbad p hp)
    hinf hBimage hfiber harcs EStar hEStar (hEStarE.trans (interior_subset.trans hEU))
    B hfar B₀ seed P S q hpref hcover hordered F' A hBR hB2 tests ?_ ?_
    C hC hderiv hstandard hpath ω hω hωsum hdual hlift
  · intro b hb
    obtain ⟨i, hi⟩ := hselected b hb
    exact ⟨i, (hP i).trans (congrArg UngatedRealTest.coordinate hi)⟩
  · intro p hp k
    apply htests p ⟨hp.1, ?_⟩ k
    intro hpN
    apply hp.2
    exact ⟨⟨p, hp.1⟩, hpN, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedUniformization ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem circle_uniformization_of_infty_mem_of_shrinking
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
    (hinf : OnePoint.infty ∈ G) (hproper : G ≠ univ) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere), IsCircleDomain V ∧ IsConformalEquivalence f G V := by
  classical
  obtain ⟨π, hπ, hclosed, hsurj, hr, hfix, hinftyU, hU, ⟨e, he⟩, hTD⟩ :=
    normalized_component_quotient_of_shrinking hsard hsch hG hconn hinf
  let U := π '' G
  have hdense : Dense U := by
    simpa only [compl_compl] using dense_compl_of_totallyDisconnected_sphere hTD
  have hbad : ∀ x ∈ Gᶜ, π x ∈ Uᶜ := by
    intro x hx
    rintro ⟨y, hy, hxy⟩
    rcases (hr y x).mp hxy with h | ⟨hy', _⟩
    · exact hx (h ▸ hy)
    · exact hy' hy
  have hBimage : Uᶜ = π '' Gᶜ := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, (fun hx => hp ⟨x, hx, rfl⟩), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hbad x hx
  have hBne : (Uᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem G).mp hproper
    exact ⟨π x, hbad x hx⟩
  obtain ⟨EStar, hEStar, _, hinStar, hStarU⟩ :=
    exists_compact_closed_between (isCompact_singleton (x := π OnePoint.infty)) hU
      (singleton_subset_iff.mpr (hfix.symm ▸ hinftyU))
  obtain ⟨Anchor, _, hAnchor, hStarAnchor, hAnchorU⟩ :=
    exists_compact_closed_between hEStar hU hStarU
  let d : PathCodeData Sphere Sphere := {
    physicalDomain := G
    quotientDomain := U
    domainEquiv := e
    basePoint := OnePoint.infty
    dust := Uᶜ
    levels := fun _ => ∅
    priorLaws := fun _ => 0
    priorDeletions := fun _ _ => ∅
    flagDeletions := fun _ => ∅
    levelWeights := fun _ _ => 0
    anchor := Anchor
    target := OnePoint.infty
    gateContours := fun _ => ∅
    gateSets := fun _ => ∅ }
  have hpiinf : π OnePoint.infty ∉ d.dust := by
    change ¬ π OnePoint.infty ∈ Uᶜ
    exact fun h => h (hfix.symm ▸ hinftyU)
  obtain ⟨D, hnest, hshrink, hED⟩ := exists_anchored_collar_family hcoarea hsard hsch
    G π hπ hclosed hsurj hr Uᶜ hU.isClosed_compl hTD hbad hpiinf Anchor hAnchor
    (disjoint_compl_right.mono_left hAnchorU)
  have hinStar' : π OnePoint.infty ∈ interior EStar := hinStar (mem_singleton _)
  obtain ⟨B, _, hfar⟩ := exists_exterior_in_quotient_neighborhood hπ hinStar'
  obtain ⟨C, hC, hderiv⟩ := finite_sphere_chart_derivative_decay
  obtain ⟨ω, hω, hωsum⟩ := exists_positive_summable_weights TupleType
  have hωsum' : (∑' i, ω i) < ∞ := lt_of_le_of_lt hωsum (by simp)
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hωsum'
  exact exists_selected_circle_uniformization hcross hplane hcoarea hLusin hsard hsch
    hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero d hU hconn hG
    disjoint_compl_right π hπ hclosed hsurj hr he rfl hBne hinftyU hU.isClosed_compl hTD
    (by simp [d]) hdense hpiinf hbad hinf EStar hAnchor hAnchorU hEStar hStarAnchor
    (hStarAnchor (interior_subset hinStar')) hinStar' B hfar hBimage D hnest hshrink hED
    (connected_fibers_of_component_collapse G π hsurj hr) harcs C hC hderiv hstandard hpath
    ω (fun i => (hω i).ne') hωsum' hdual hlift
theorem circle_uniformization_of_infty_mem
    (_hmoore : MooreSphereDecomposition)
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
    (hinf : OnePoint.infty ∈ G) (hproper : G ≠ univ) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere), IsCircleDomain V ∧ IsConformalEquivalence f G V := by
  exact circle_uniformization_of_infty_mem_of_shrinking hcross hplane hcoarea hLusin hsard hsch hsep hcollar hselect hgreen harea hcompact hfinite hmontel hhurwitz hzero harcs hstandard hpath hdual hlift hG hconn hinf hproper
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SamplingTraceContinuity ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def boundaryPaste (U : Set EuclideanPlane) (u v : EuclideanPlane → ℝ)
    (x : EuclideanPlane) : ℝ := by
  classical
  exact if x ∈ U then v x else u x
 theorem boundaryPaste_continuous
    {Ω : TopologicalSpace.Opens EuclideanPlane} {ι : Type*}
    (ρ : OpenPlanePartition Ω ι) (W : ι → Set EuclideanPlane)
    {u v : EuclideanPlane → ℝ} (hu : Continuous u) (hv : ContinuousOn v Ω)
    (hsmall : ∀ x ∈ Ω, ∀ j, ρ.weight j x ≠ 0 → ∀ y ∈ W j,
      dist y x ≤ infDist x (Ω : Set EuclideanPlane)ᶜ)
    (hband : ∀ x ∈ Ω, ∀ a b : ℝ,
      (∀ j, ρ.weight j x ≠ 0 → ∀ y ∈ W j, u y ∈ Icc a b) → v x ∈ Icc a b) :
    Continuous (boundaryPaste Ω u v) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (Ω : Set EuclideanPlane)
  · apply (hv.continuousAt (Ω.isOpen.mem_nhds hp)).congr
    filter_upwards [Ω.isOpen.mem_nhds hp] with x hx
    simp only [boundaryPaste, if_pos hx]
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := p))
      (ε / 2) (by linarith)
    refine ⟨δ / 2, by linarith, ?_⟩
    intro x hx
    simp only [boundaryPaste, if_neg hp]
    by_cases hxΩ : x ∈ (Ω : Set EuclideanPlane)
    · rw [if_pos hxΩ]
      have hrange : v x ∈ Icc (u p - ε / 2) (u p + ε / 2) := by
        apply hband x hxΩ
        intro j hj y hy
        have hxy := hsmall x hxΩ j hj y hy
        have hdist : dist y p < δ := by
          have hi : infDist x (Ω : Set EuclideanPlane)ᶜ ≤ dist x p := infDist_le_dist_of_mem hp
          calc
            dist y p ≤ dist y x + dist x p := dist_triangle _ _ _
            _ ≤ 2 * dist x p := by linarith
            _ < δ := by linarith
        have he : |u y - u p| < ε / 2 := by
          simpa only [Real.dist_eq] using huc hdist
        have hh := abs_lt.mp he
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [Real.dist_eq]
      have ha : |v x - u p| ≤ ε / 2 := abs_le.mpr
        ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
      linarith
    · rw [if_neg hxΩ]
      exact (huc (by linarith : dist x p < δ)).trans (by linarith)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ExactTraceSmoothing ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_exact_trace_smoothing
    (Ω : TopologicalSpace.Opens EuclideanPlane) (hne : (Ω : Set EuclideanPlane)ᶜ.Nonempty)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hunit : ∀ x, u x ∈ Icc 0 1) (hw : DeGiorgi.MemW1pWitness 2 u Ω)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : EuclideanPlane → ℝ, Continuous v ∧ HasCompactSupport v ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ (∀ x, v x ∈ Icc 0 1) ∧
      EqOn v u (Ω : Set EuclideanPlane)ᶜ ∧
      ∀ i : Fin 2, MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) 2
        (volume.restrict Ω) ∧
        eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i)
          2 (volume.restrict Ω) < ε := by
  classical
  let N : Ω → Set EuclideanPlane := fun x => ball x.val (1 / 2)
  obtain ⟨ι, hι, ρ, center, a, b, c, d, _, hrect, hsub, hsmall, _⟩ :=
    exists_small_shrinking_partition_refining_neighborhoods Ω id continuousOn_id
      (Ω : Set EuclideanPlane)ᶜ Ω.isOpen.isClosed_compl hne
      (fun x hx hn => hn hx) N (fun _ => isOpen_ball) (fun x => mem_ball_self (by norm_num))
  let : Countable ι := hι
  let W : ι → Set EuclideanPlane := fun j =>
    euclideanPlaneCoordinates ⁻¹' (Ioo (a j) (b j) ×ˢ Ioo (c j) (d j))
  have hW (j : ι) : IsOpen (W j) :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage euclideanPlaneCoordinates.continuous
  have hclosed (j : ι) : W j ⊆
      euclideanPlaneCoordinates ⁻¹' (Icc (a j) (b j) ×ˢ Icc (c j) (d j)) := by
    intro x hx
    exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hWU (j : ι) : W j ⊆ Ω := fun _ hx => (hrect j (hclosed j hx)).1
  let H (j : ι) := hw.restrict (hW j) (hWU j)
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  obtain ⟨w, hws, hwu, hband, herr⟩ := exists_positive_partition_smoothing
    ρ W hW hsub u H (fun _ x _ => hunit x) δ hδ
  let v := boundaryPaste Ω u w
  have hvc : Continuous v := boundaryPaste_continuous ρ W hu hws.continuousOn
    (by
      intro x hx j hj y hy
      exact hsmall j x (hclosed j (hsub j (subset_tsupport _ hj))) y (hclosed j hy)) hband
  have hvon : EqOn v w Ω := by
    intro x hx
    simp only [v, boundaryPaste, if_pos hx]
  have hvoff : EqOn v u (Ω : Set EuclideanPlane)ᶜ := by
    intro x hx
    simp only [v, boundaryPaste, if_neg hx]
  have hvd : ContDiffOn ℝ (⊤ : ℕ∞) v Ω := hws.congr hvon
  have hvgrad (x : EuclideanPlane) (hx : x ∈ Ω) : fderiv ℝ v x = fderiv ℝ w x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact hvon hy
  have hvs : HasCompactSupport v := by
    apply HasCompactSupport.intro' (K := cthickening 1 (tsupport u)) (hs.isCompact.cthickening)
      isClosed_cthickening
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hvon hxΩ]
      have hrange : w x ∈ Icc 0 0 := by
        apply hband x hxΩ
        intro j hj y hy
        have hxj := hclosed j (hsub j (subset_tsupport _ hj))
        have hyj := hclosed j hy
        have hxy : dist x y ≤ 1 := by
          have hxC : dist x (center j).val < 1 / 2 := (hrect j hxj).2
          have hyC : dist y (center j).val < 1 / 2 := (hrect j hyj).2
          calc
            dist x y ≤ dist x (center j).val + dist (center j).val y := dist_triangle _ _ _
            _ ≤ 1 := by rw [dist_comm (center j).val y]; linarith
        have huy : u y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hyu
          exact hx (mem_cthickening_of_dist_le x y 1 (tsupport u) hyu hxy)
        simp only [huy, mem_Icc, le_refl, and_self]
      exact le_antisymm hrange.2 hrange.1
    · rw [hvoff hxΩ]
      apply image_eq_zero_of_notMem_tsupport
      intro hxu
      exact hx (self_subset_cthickening (δ := 1) (tsupport u) hxu)
  refine ⟨v, hvc, hvs, hvd, ?_, hvoff, ?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · rw [hvon hx]
      exact hwu x hx
    · rw [hvoff hx]
      exact hunit x
  · intro i
    have hsumG (x : EuclideanPlane) (hx : x ∈ Ω) :
        (∑ᶠ j, ρ.weight j x * (H j).weakGrad x i) = hw.weakGrad x i := by
      change (∑ᶠ j, ρ.weight j x * hw.weakGrad x i) = _
      rw [← finsum_mul, ρ.sum_one ⟨x, hx⟩, one_mul]
    have he : eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i)
        2 (volume.restrict Ω) < ε := by
      apply lt_of_le_of_lt _ hsum
      have heq_f : (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i) =ᵐ[volume.restrict Ω]
          (fun x => fderiv ℝ w x (EuclideanSpace.single i 1) - ∑ᶠ j, ρ.weight j x * (H j).weakGrad x i) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [hvgrad x hx, hsumG x hx]
      rw [eLpNorm_congr_ae heq_f]
      exact herr i
    have hE : MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i)
        2 (volume.restrict Ω) :=
      ⟨(measurable_fderiv_apply_const ℝ v (EuclideanSpace.single i 1)).aestronglyMeasurable.sub
        (hw.weakGrad_component_memLp i).aestronglyMeasurable, he.trans_le le_top⟩
    have hL := hE.add (hw.weakGrad_component_memLp i)
    refine ⟨?_, he⟩
    convert hL using 1
    funext x
    exact (sub_add_cancel _ _).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SmoothTraceTruncation ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def smoothTraceTruncation (δ : ℝ) (t : ℝ) : ℝ :=
  t * Real.smoothTransition (t / δ - 1)
 theorem smoothTraceTruncation_contDiff (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothTraceTruncation δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const δ).sub contDiff_const))
 theorem smoothTraceTruncation_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    smoothTraceTruncation δ t = 0 := by
  unfold smoothTraceTruncation
  rw [Real.smoothTransition.zero_of_nonpos (by
    have h := (div_le_one hδ).mpr ht
    linarith), mul_zero]
 theorem smoothTraceTruncation_eq_self {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) :
    smoothTraceTruncation δ t = t := by
  unfold smoothTraceTruncation
  rw [Real.smoothTransition.one_of_one_le (by
    have h : 2 ≤ t / δ := (le_div_iff₀ hδ).mpr ht
    linarith), mul_one]
 theorem smoothTransition_deriv_zero_left {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Eventually.of_forall
  intro x
  rw [Real.smoothTransition.zero_of_nonpos ht]
  exact Real.smoothTransition.nonneg x
 theorem smoothTransition_deriv_zero_right {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  apply Eventually.of_forall
  intro x
  rw [Real.smoothTransition.one_of_one_le ht]
  exact Real.smoothTransition.le_one x
 theorem smoothTraceTruncation_deriv (δ t : ℝ) :
    deriv (smoothTraceTruncation δ) t = Real.smoothTransition (t / δ - 1) +
      (t / δ) * deriv Real.smoothTransition (t / δ - 1) := by
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have ht := (hasDerivAt_id t).div_const δ
  have he := (hasDerivAt_id t).mul ((hs _).hasDerivAt.comp t (ht.sub_const 1))
  change HasDerivAt (smoothTraceTruncation δ)
    (1 * Real.smoothTransition (t / δ - 1) + t * (deriv Real.smoothTransition (t / δ - 1) * (1 / δ))) t at he
  rw [he.deriv]
  ring
 theorem smoothTraceTruncation_deriv_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    deriv (smoothTraceTruncation δ) t = 0 := by
  have h : t / δ - 1 ≤ 0 := by have := (div_le_one hδ).mpr ht; linarith
  rw [smoothTraceTruncation_deriv, Real.smoothTransition.zero_of_nonpos h,
    smoothTransition_deriv_zero_left h]
  ring
 theorem smoothTraceTruncation_deriv_one {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) :
    deriv (smoothTraceTruncation δ) t = 1 := by
  have h : 1 ≤ t / δ - 1 := by
    have : 2 ≤ t / δ := (le_div_iff₀ hδ).mpr ht
    linarith
  rw [smoothTraceTruncation_deriv, Real.smoothTransition.one_of_one_le h,
    smoothTransition_deriv_zero_right h]
  ring
 theorem smoothTraceTruncation_mem {δ t : ℝ} (ht : 0 ≤ t) :
    smoothTraceTruncation δ t ∈ Icc 0 t := by
  exact ⟨mul_nonneg ht (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) ht).trans_eq (mul_one t)⟩
 theorem smoothTraceTruncation_uniform_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ t : ℝ,
      ‖deriv (smoothTraceTruncation δ) t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨1 + 2 * M, by positivity, ?_⟩
  intro δ hδ t
  by_cases hlo : t ≤ δ
  · rw [smoothTraceTruncation_deriv_zero hδ hlo, norm_zero]
    positivity
  by_cases hhi : 2 * δ ≤ t
  · rw [smoothTraceTruncation_deriv_one hδ hhi, norm_one]
    linarith
  have hr : t / δ - 1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have : 1 < t / δ := (one_lt_div hδ).mpr (lt_of_not_ge hlo)
      linarith
    · have : t / δ < 2 := (div_lt_iff₀ hδ).mpr (lt_of_not_ge hhi)
      linarith
  have ht0 : 0 ≤ t / δ := by linarith [hr.1]
  have ht2 : t / δ ≤ 2 := by linarith [hr.2]
  rw [smoothTraceTruncation_deriv]
  calc
    _ ≤ ‖Real.smoothTransition (t / δ - 1)‖ +
      ‖(t / δ) * deriv Real.smoothTransition (t / δ - 1)‖ := norm_add_le _ _
    _ ≤ 1 + 2 * M := by
      rw [norm_mul, Real.norm_eq_abs (t / δ), abs_of_nonneg ht0]
      gcongr
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      · exact hM _ hr
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.TraceTruncationLimits ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem smoothTraceTruncation_tendsto {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => smoothTraceTruncation (δ n) t) atTop (𝓝 t) := by
  by_cases hz : t = 0
  · subst t
    have he : (fun n => smoothTraceTruncation (δ n) 0) = fun _ => (0 : ℝ) := by
      funext n
      exact smoothTraceTruncation_zero (hδ n) (hδ n).le
    rw [he]
    exact tendsto_const_nhds
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hl2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hl.const_mul 2
    have hev : ∀ᶠ n in atTop, 2 * δ n < t := hl2.eventually (gt_mem_nhds hp)
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact (smoothTraceTruncation_eq_self (hδ n) hn.le).symm
 theorem smoothTraceTruncation_deriv_tendsto {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => deriv (smoothTraceTruncation (δ n)) t) atTop
      (𝓝 (if t = 0 then 0 else 1)) := by
  split_ifs with hz
  · subst t
    have he : (fun n => deriv (smoothTraceTruncation (δ n)) 0) = fun _ => (0 : ℝ) := by
      funext n
      exact smoothTraceTruncation_deriv_zero (hδ n) (hδ n).le
    rw [he]
    exact tendsto_const_nhds
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hl2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hl.const_mul 2
    have hev : ∀ᶠ n in atTop, 2 * δ n < t := hl2.eventually (gt_mem_nhds hp)
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact (smoothTraceTruncation_deriv_one (hδ n) hn.le).symm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SignedTraceTruncation ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 public def signedTraceTruncation (δ t : ℝ) : ℝ :=
  smoothTraceTruncation δ t - smoothTraceTruncation δ (-t)
 theorem signedTraceTruncation_contDiff (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (signedTraceTruncation δ) :=
  (smoothTraceTruncation_contDiff δ).sub
    ((smoothTraceTruncation_contDiff δ).comp contDiff_id.neg)
 theorem signedTraceTruncation_deriv (δ t : ℝ) :
    deriv (signedTraceTruncation δ) t = deriv (smoothTraceTruncation δ) t +
      deriv (smoothTraceTruncation δ) (-t) := by
  have hd := (smoothTraceTruncation_contDiff δ).differentiable (by simp)
  have he := (hd t).hasDerivAt.sub ((hd (-t)).hasDerivAt.comp t (hasDerivAt_neg t))
  calc
    _ = deriv (smoothTraceTruncation δ) t - deriv (smoothTraceTruncation δ) (-t) * (-1) := he.deriv
    _ = _ := by ring
 theorem signedTraceTruncation_zero {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ) :
    signedTraceTruncation δ t = 0 := by
  rw [signedTraceTruncation, smoothTraceTruncation_zero hδ (abs_le.mp ht).2,
    smoothTraceTruncation_zero hδ (by linarith [(abs_le.mp ht).1])]
  exact sub_self _
 theorem signedTraceTruncation_deriv_zero {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ) :
    deriv (signedTraceTruncation δ) t = 0 := by
  rw [signedTraceTruncation_deriv, smoothTraceTruncation_deriv_zero hδ (abs_le.mp ht).2,
    smoothTraceTruncation_deriv_zero hδ (by linarith [(abs_le.mp ht).1])]
  exact add_zero _
 theorem signedTraceTruncation_norm_le {δ t : ℝ} (hδ : 0 < δ) :
    ‖signedTraceTruncation δ t‖ ≤ ‖t‖ := by
  by_cases ht : 0 ≤ t
  · rw [signedTraceTruncation, smoothTraceTruncation_zero (t := -t) hδ (by linarith), sub_zero,
      Real.norm_eq_abs, abs_of_nonneg (smoothTraceTruncation_mem ht).1,
      Real.norm_eq_abs, abs_of_nonneg ht]
    exact (smoothTraceTruncation_mem ht).2
  · have ht' : 0 ≤ -t := by linarith
    rw [signedTraceTruncation, smoothTraceTruncation_zero (t := t) hδ (by linarith), zero_sub,
      norm_neg, Real.norm_eq_abs, abs_of_nonneg (smoothTraceTruncation_mem ht').1,
      Real.norm_eq_abs, abs_of_nonpos (le_of_not_ge ht)]
    exact (smoothTraceTruncation_mem ht').2
 theorem signedTraceTruncation_uniform_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ t : ℝ,
      ‖deriv (signedTraceTruncation δ) t‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := smoothTraceTruncation_uniform_deriv_bound
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro δ hδ t
  rw [signedTraceTruncation_deriv]
  exact (norm_add_le _ _).trans (by linarith [hbound δ hδ t, hbound δ hδ (-t)])
 theorem signedTraceTruncation_tendsto {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => signedTraceTruncation (δ n) t) atTop (𝓝 t) := by
  by_cases ht : 0 ≤ t
  · have hz : ∀ n, smoothTraceTruncation (δ n) (-t) = 0 :=
      fun n => smoothTraceTruncation_zero (hδ n) (by linarith [hδ n])
    simpa only [signedTraceTruncation, hz, sub_zero] using smoothTraceTruncation_tendsto hδ hl ht
  · have hz : ∀ n, smoothTraceTruncation (δ n) t = 0 :=
      fun n => smoothTraceTruncation_zero (hδ n) (by linarith [hδ n])
    simpa only [signedTraceTruncation, hz, zero_sub, neg_neg] using
      (smoothTraceTruncation_tendsto hδ hl (show 0 ≤ -t by linarith)).neg
 theorem signedTraceTruncation_deriv_tendsto {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (signedTraceTruncation (δ n)) t) atTop
      (𝓝 (if t = 0 then 0 else 1)) := by
  by_cases ht : 0 ≤ t
  · have hz : ∀ n, deriv (smoothTraceTruncation (δ n)) (-t) = 0 :=
      fun n => smoothTraceTruncation_deriv_zero (hδ n) (by linarith [hδ n])
    simpa only [signedTraceTruncation_deriv, hz, add_zero] using
      smoothTraceTruncation_deriv_tendsto hδ hl ht
  · have hz : ∀ n, deriv (smoothTraceTruncation (δ n)) t = 0 :=
      fun n => smoothTraceTruncation_deriv_zero (hδ n) (by linarith [hδ n])
    simpa only [signedTraceTruncation_deriv, hz, zero_add, neg_eq_zero] using
      smoothTraceTruncation_deriv_tendsto hδ hl (show 0 ≤ -t by linarith)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CompactWeakExtension ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem weakPartial_global_of_compact_support
    {U K : Set EuclideanPlane} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f g : EuclideanPlane → ℝ} {i : Fin 2}
    (hw : DeGiorgi.HasWeakPartialDeriv i g f U)
    (hf : ∀ x ∉ K, f x = 0) (hg : ∀ x ∉ K, g x = 0) :
    DeGiorgi.HasWeakPartialDeriv i g f univ := by
  obtain ⟨η, V, hη, hsη, _, hsU, hV, hKV, hone⟩ :=
    exists_smooth_compact_cutoff_one_near hK hU hKU
  intro φ hφ hsφ _
  let ψ : EuclideanPlane → ℝ := fun x => η x * φ x
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hη.mul hφ
  have hsψ : HasCompactSupport ψ := hsη.mul_right
  have hψU : tsupport ψ ⊆ U := tsupport_mul_subset_left.trans hsU
  have he := hw ψ hψ hsψ hψU
  have hdη (x : EuclideanPlane) (hx : x ∈ K) : fderiv ℝ η x = 0 := by
    have heq : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hV.mem_nhds (hKV hx)] with y hy
      exact hone y hy
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 1
  have hleft (x : EuclideanPlane) :
      f x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    by_cases hx : x ∈ K
    · rw [show fderiv ℝ ψ x = η x • fderiv ℝ φ x + φ x • fderiv ℝ η x from
        fderiv_fun_mul (hη.differentiable (by simp)).differentiableAt
          (hφ.differentiable (by simp)).differentiableAt]
      rw [hdη x hx, hone x (hKV hx)]
      simp
    · rw [hf x hx, zero_mul, zero_mul]
  have hright (x : EuclideanPlane) : g x * ψ x = g x * φ x := by
    by_cases hx : x ∈ K
    · simp only [ψ, hone x (hKV hx), one_mul]
    · rw [hg x hx, zero_mul, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hf x (fun h => hx (hKU h)), zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hg x (fun h => hx (hKU h)), zero_mul])] at he
  simp only [hleft, hright] at he
  simpa only [Measure.restrict_univ] using he
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.SignedTraceTruncationWeak ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem signed_trace_truncation_weak
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => deriv (signedTraceTruncation δ) (u x) * U.indicator (fun x => hw.weakGrad x i) x)
      (signedTraceTruncation δ ∘ u) univ := by
  obtain ⟨B, hbound⟩ := hu.bounded_above_of_compact_support hs
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hbound 0)
  have hb : ∀ x ∈ U, u x ∈ Icc (-B) B := by
    intro x _
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hbound x)
  let K : Set EuclideanPlane := {x | δ ≤ |u x|}
  have hK : IsCompact K := hs.isCompact.of_isClosed_subset
    (isClosed_le continuous_const hu.abs) (by
      intro x hx
      apply subset_tsupport u
      change u x ≠ 0
      intro he
      have ht : δ ≤ |u x| := hx
      rw [he, abs_zero] at ht
      exact (not_le_of_gt hδ) ht)
  have hKU : K ⊆ U := by
    intro x hx
    by_contra hxU
    have ht : δ ≤ |u x| := hx
    rw [hz x hxU, abs_zero] at ht
    exact (not_le_of_gt hδ) ht
  apply weakPartial_global_of_compact_support hU hK hKU
  · apply (bounded_sobolev_chain_rule_on_symmetric hU hw hB hb
      ((signedTraceTruncation_contDiff δ).of_le (by simp)) i).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [indicator_of_mem hx]
  · intro x hx
    exact signedTraceTruncation_zero hδ (le_of_not_ge hx)
  · intro x hx
    rw [signedTraceTruncation_deriv_zero hδ (le_of_not_ge hx), zero_mul]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ZeroTraceExtension ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem signed_zero_trace_global_weak
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i
      ({x | u x ≠ 0}.indicator (U.indicator (fun x => hw.weakGrad x i))) u univ := by
  classical
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδ : ∀ n, 0 < δ n := fun n => inv_pos.mpr (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let G : EuclideanPlane → ℝ := U.indicator (fun x => hw.weakGrad x i)
  have hG : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet).mpr (hw.weakGrad_component_memLp i)
  obtain ⟨C, hC, hbound⟩ := signedTraceTruncation_uniform_deriv_bound
  obtain ⟨B, hB⟩ := hu.bounded_above_of_compact_support hs
  intro φ hφ hsφ hsub
  let v : EuclideanPlane := EuclideanSpace.single i 1
  have hD : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsD : HasCompactSupport (fun x => fderiv ℝ φ x v) := hsφ.fderiv_apply (𝕜 := ℝ) v
  have hleft := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n x => signedTraceTruncation (δ n) (u x) * fderiv ℝ φ x v)
    (f := fun x => u x * fderiv ℝ φ x v)
    (fun x => B * ‖fderiv ℝ φ x v‖)
    (fun n => (((signedTraceTruncation_contDiff (δ n)).continuous.comp hu).aestronglyMeasurable).mul
      hD.aestronglyMeasurable)
    ((hD.integrable_of_hasCompactSupport hsD).norm.const_mul B)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((signedTraceTruncation_norm_le (hδ n)).trans (hB x)) (norm_nonneg _))
    (Eventually.of_forall fun x =>
      (signedTraceTruncation_tendsto hδ hδlim (u x)).mul_const _)
  have hright := tendsto_integral_bounded_mul_L2
    (g := fun _ : ℕ => G) (G := G)
    (h := fun n x => deriv (signedTraceTruncation (δ n)) (u x))
    (H := fun x => if u x = 0 then 0 else 1) (φ := φ)
    (fun _ => hG) hG (hφ.continuous.memLp_of_hasCompactSupport hsφ)
    (by
      simp only [sub_self]
      change Tendsto (fun _ : ℕ => eLpNorm (0 : EuclideanPlane → ℝ) 2 volume) atTop (𝓝 0)
      simp only [eLpNorm_zero]
      exact tendsto_const_nhds)
    (fun n => (((signedTraceTruncation_contDiff (δ n)).of_le (by simp) :
      ContDiff ℝ 1 (signedTraceTruncation (δ n))).continuous_deriv le_rfl).comp hu
      |>.aestronglyMeasurable)
    hC (fun n => Eventually.of_forall fun x => hbound (δ n) (hδ n) (u x))
    (Eventually.of_forall fun x => signedTraceTruncation_deriv_tendsto hδ hδlim (u x))
  have heq (n : ℕ) :
      (∫ x, signedTraceTruncation (δ n) (u x) * fderiv ℝ φ x v) =
        -(∫ x, deriv (signedTraceTruncation (δ n)) (u x) * G x * φ x) := by
    simpa only [Measure.restrict_univ, comp_apply] using
      signed_trace_truncation_weak hU hu hs hz hw (hδ n) i φ hφ hsφ hsub
  have he := tendsto_nhds_unique hleft (by simpa only [heq] using hright.neg)
  simp only [Measure.restrict_univ]
  convert he using 1
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : u x = 0 <;> simp [hx, G]
 public def zeroTraceWitness
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) :
    DeGiorgi.MemW1pWitness 2 u univ where
  memLp := by simpa only [Measure.restrict_univ] using hu.memLp_of_hasCompactSupport hs
  weakGrad := fun x => WithLp.toLp 2 (fun i =>
    {x | u x ≠ 0}.indicator (U.indicator (fun x => hw.weakGrad x i)) x)
  weakGrad_component_memLp i := by
    simp only [Measure.restrict_univ]
    exact ((memLp_indicator_iff_restrict hU.measurableSet).mpr
      (hw.weakGrad_component_memLp i)).indicator (isOpen_ne_fun hu continuous_const).measurableSet
  isWeakGrad := signed_zero_trace_global_weak hU hu hs hz hw
 theorem zeroTraceWitness_zero
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U)
    (i : Fin 2) {x : EuclideanPlane} (hx : x ∉ U) :
    (zeroTraceWitness hU hu hs hz hw).weakGrad x i = 0 := by
  change {y | u y ≠ 0}.indicator (U.indicator (fun y => hw.weakGrad y i)) x = 0
  apply indicator_of_notMem
  change ¬ u x ≠ 0
  simp only [hz x hx, ne_eq, not_true_eq_false, not_false_eq_true]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ZeroTraceEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem zeroTraceWitness_gradient_on
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) (i : Fin 2) :
    (fun x => (zeroTraceWitness hU hu hs hz hw).weakGrad x i) =ᵐ[volume.restrict U]
      (fun x => hw.weakGrad x i) := by
  let H := zeroTraceWitness hU hu hs hz hw
  let H' := H.restrict hU (subset_univ U)
  exact (H'.isWeakGrad i).ae_eq hU (hw.isWeakGrad i)
    ((H'.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
 theorem zeroTraceWitness_component_energy
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) (i : Fin 2) :
    (∫ x, (zeroTraceWitness hU hu hs hz hw).weakGrad x i ^ 2) =
      ∫ x in U, hw.weakGrad x i ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
    rw [zeroTraceWitness_zero hU hu hs hz hw i hx, zero_pow (by norm_num : 2 ≠ 0)])]
  apply integral_congr_ae
  filter_upwards [zeroTraceWitness_gradient_on hU hu hs hz hw i] with x hx
  rw [hx]
 theorem zeroTraceWitness_energy
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) :
    (∫ x, (zeroTraceWitness hU hu hs hz hw).weakGrad x 0 ^ 2 +
      (zeroTraceWitness hU hu hs hz hw).weakGrad x 1 ^ 2) =
      ∫ x in U, hw.weakGrad x 0 ^ 2 + hw.weakGrad x 1 ^ 2 := by
  let H := zeroTraceWitness hU hu hs hz hw
  have hH (i : Fin 2) : Integrable (fun x => H.weakGrad x i ^ 2) := by
    have ht := (H.weakGrad_component_memLp i).integrable_sq
    simpa only [Measure.restrict_univ] using ht
  rw [integral_add (hH 0) (hH 1),
    integral_add (hw.weakGrad_component_memLp 0).integrable_sq
      (hw.weakGrad_component_memLp 1).integrable_sq]
  rw [zeroTraceWitness_component_energy hU hu hs hz hw 0,
    zeroTraceWitness_component_energy hU hu hs hz hw 1]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ExactTraceSobolevError ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem zeroTraceWitness_component_eLpNorm
    {U : Set EuclideanPlane} (hU : IsOpen U) {u : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ U, u x = 0) (hw : DeGiorgi.MemW1pWitness 2 u U) (i : Fin 2) :
    eLpNorm (fun x => (zeroTraceWitness hU hu hs hz hw).weakGrad x i) 2 volume =
      eLpNorm (fun x => hw.weakGrad x i) 2 (volume.restrict U) := by
  have he : (fun x => (zeroTraceWitness hU hu hs hz hw).weakGrad x i) =ᵐ[volume]
      U.indicator (fun x => hw.weakGrad x i) := by
    have hl := zeroTraceWitness_gradient_on hU hu hs hz hw i
    change ∀ᵐ x ∂volume.restrict U, (zeroTraceWitness hU hu hs hz hw).weakGrad x i = hw.weakGrad x i at hl
    have hl' := (ae_restrict_iff' hU.measurableSet).mp hl
    filter_upwards [hl'] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      exact hx hxU
    · rw [indicator_of_notMem hxU]
      exact zeroTraceWitness_zero hU hu hs hz hw i hxU
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
 theorem exists_exact_trace_smoothing_global_error
    (Ω : TopologicalSpace.Opens EuclideanPlane) (hne : (Ω : Set EuclideanPlane)ᶜ.Nonempty)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hunit : ∀ x, u x ∈ Icc 0 1) (hw : DeGiorgi.MemW1pWitness 2 u Ω)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : EuclideanPlane → ℝ, Continuous v ∧ HasCompactSupport v ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧ (∀ x, v x ∈ Icc 0 1) ∧
      EqOn v u (Ω : Set EuclideanPlane)ᶜ ∧
      ∃ H : DeGiorgi.MemW1pWitness 2 (fun x => u x - v x) univ,
        ∀ i : Fin 2, eLpNorm (fun x => H.weakGrad x i) 2 volume < ε := by
  obtain ⟨v, hvc, hvs, hvsmooth, hvunit, hvtrace, hvgrad⟩ :=
    exists_exact_trace_smoothing Ω hne hu hs hunit hw hε
  let V := smoothPlaneSobolevWitness Ω.isOpen (hvsmooth.of_le (by simp))
    ((hvc.memLp_of_hasCompactSupport hvs).restrict Ω) (fun i => (hvgrad i).1)
  let D := hw.sub V
  have hz : ∀ x ∉ (Ω : Set EuclideanPlane), u x - v x = 0 := by
    intro x hx
    rw [hvtrace hx, sub_self]
  let H := zeroTraceWitness Ω.isOpen (hu.sub hvc) (hs.sub hvs) hz D
  refine ⟨v, hvc, hvs, hvsmooth, hvunit, hvtrace, H, ?_⟩
  intro i
  change eLpNorm (fun x => (zeroTraceWitness Ω.isOpen (hu.sub hvc) (hs.sub hvs) hz D).weakGrad x i) 2 volume < ε
  rw [zeroTraceWitness_component_eLpNorm]
  have hd : (fun x => D.weakGrad x i) =
      fun x => -(fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i) := by
    funext x
    change hw.weakGrad x i + (-1) * fderiv ℝ v x (EuclideanSpace.single i 1) = _
    ring
  rw [hd]
  change eLpNorm (-(fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - hw.weakGrad x i)) 2 (volume.restrict (Ω : Set EuclideanPlane)) < ε
  rw [eLpNorm_neg]
  exact (hvgrad i).2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrescribedPlaneCoordinate ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem exists_prescribed_plane_coordinate
    (d : PathCodeData Sphere Sphere) (hG : IsOpen d.physicalDomain)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = x.val)
    (v : EuclideanPlane → ℝ) (hv : Continuous v) (hs : HasCompactSupport v)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) v (physicalPlaneDomain d.physicalDomain))
    (hunit : ∀ x, v x ∈ Icc 0 1)
    (hgrad : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain d.physicalDomain))) :
    ∃ Q : PhysicalRealCoordinate d id,
      Q.quotient = sphereFromPlaneFunction v ∧ Continuous Q.quotient ∧
      ∀ i : Fin 2, eLpNorm (fun p => fderiv ℝ Q.physical p
        (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain)) =
        eLpNorm (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) 2
          (volume.restrict (physicalPlaneDomain d.physicalDomain)) := by
  obtain ⟨w, hm, hws, hwe, hn, hp⟩ :=
    exists_real_physical_representative d hG id he v hsm hgrad
  have hvc : Continuous (sphereFromPlaneFunction v) := by
    apply continuousOn_univ.mp
    exact sphereFromPlaneFunction_continuousOn isOpen_univ hv.continuousOn hs.isCompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  let Q : PhysicalRealCoordinate d id := {
    quotient := sphereFromPlaneFunction v
    quotient_continuous := hvc.continuousOn
    quotient_unit := fun p => sphereFromPlaneFunction_mem_Icc (G := univ)
      (fun x _ => hunit x) p (mem_univ p)
    physical := w
    physical_measurable := hm
    physical_smooth := hws
    physical_energy := hwe
    pullback := by
      intro z hz
      refine (hp z hz).trans ?_
      change quotientPlaneRepresentative d v (z : Sphere) = sphereFromPlaneFunction v z
      exact (congrArg (quotientPlaneRepresentative d v) (he ⟨(z : Sphere), hz⟩).symm).trans
        (quotientPlaneRepresentative_on_domain d v (z : Sphere) hz) }
  exact ⟨Q, rfl, hvc, hn⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ExactTraceTests ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure ExactTraceTest (d : PathCodeData Sphere Sphere) (u : EuclideanPlane → ℝ) where
  smooth : EuclideanPlane → ℝ
  continuous : Continuous smooth
  compact : HasCompactSupport smooth
  contDiff : ContDiffOn ℝ (⊤ : ℕ∞) smooth (physicalPlaneDomain d.physicalDomain)
  unit : ∀ x, smooth x ∈ Icc 0 1
  partial_memLp : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ smooth x (EuclideanSpace.single i 1)) 2
    (volume.restrict (physicalPlaneDomain d.physicalDomain))
  trace : EqOn smooth u (physicalPlaneDomain d.physicalDomain)ᶜ
  coordinate : PhysicalRealCoordinate d id
  coordinate_eq : coordinate.quotient = sphereFromPlaneFunction smooth
  coordinate_continuous : Continuous coordinate.quotient
  error : DeGiorgi.MemW1pWitness 2 (fun x => u x - smooth x) univ
 theorem exists_exact_trace_test
    (d : PathCodeData Sphere Sphere) (hG : IsOpen d.physicalDomain)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = x.val)
    (hne : (physicalPlaneDomain d.physicalDomain)ᶜ.Nonempty)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hunit : ∀ x, u x ∈ Icc 0 1)
    (H : DeGiorgi.MemW1pWitness 2 u (physicalPlaneDomain d.physicalDomain))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ExactTraceTest d u, ∀ i : Fin 2,
      eLpNorm (fun x => T.error.weakGrad x i) 2 volume < ε := by
  let Ω : TopologicalSpace.Opens EuclideanPlane :=
    ⟨physicalPlaneDomain d.physicalDomain, isOpen_physicalPlaneDomain hG⟩
  obtain ⟨v, hvc, hvs, hvsm, hvunit, hvtrace, hvgrad⟩ :=
    exists_exact_trace_smoothing Ω hne hu hs hunit H hε
  let V := smoothPlaneSobolevWitness Ω.isOpen (hvsm.of_le (by simp))
    ((hvc.memLp_of_hasCompactSupport hvs).restrict Ω) (fun i => (hvgrad i).1)
  let D := H.sub V
  have hz : ∀ x ∉ (Ω : Set EuclideanPlane), u x - v x = 0 := by
    intro x hx
    rw [hvtrace hx, sub_self]
  let K := zeroTraceWitness Ω.isOpen (hu.sub hvc) (hs.sub hvs) hz D
  obtain ⟨Q, hQ, hQc, _⟩ := exists_prescribed_plane_coordinate d hG he v hvc hvs hvsm hvunit
    (fun i => (hvgrad i).1)
  refine ⟨⟨v, hvc, hvs, hvsm, hvunit, (fun i => (hvgrad i).1), hvtrace, Q, hQ, hQc, K⟩, ?_⟩
  intro i
  change eLpNorm (fun x => K.weakGrad x i) 2 volume < ε
  rw [zeroTraceWitness_component_eLpNorm]
  have hd : (fun x => D.weakGrad x i) =
      -(fun x => fderiv ℝ v x (EuclideanSpace.single i 1) - H.weakGrad x i) := by
    funext x
    change H.weakGrad x i + (-1) * fderiv ℝ v x (EuclideanSpace.single i 1) = _
    simp only [Pi.neg_apply]
    ring
  rw [hd, eLpNorm_neg]
  exact (hvgrad i).2
namespace ExactTraceTest
variable {d : PathCodeData Sphere Sphere} {u : EuclideanPlane → ℝ}
  (T : ExactTraceTest d u)
 theorem trace_on_sphere {p : Sphere} (hp : p ∈ d.physicalDomainᶜ) :
    T.coordinate.quotient p = sphereFromPlaneFunction u p := by
  change p ∉ d.physicalDomain at hp
  rw [T.coordinate_eq]
  cases p using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction]
  | coe z =>
    simp only [sphereFromPlaneFunction_coe]
    apply T.trace
    change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∉ d.physicalDomain
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp
end ExactTraceTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ZeroTraceConformalTransport ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem zero_trace_conformal_transport
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hf : IsConformalOn f U) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (H : DeGiorgi.MemW1pWitness 2 u univ)
    (hv : EqOn v (planeInverseTransport fi u) (physicalPlaneDomain V))
    (hvc : Continuous v) (hvs : HasCompactSupport v)
    (hz : ∀ x ∉ physicalPlaneDomain V, v x = 0) :
    ∃ K : DeGiorgi.MemW1pWitness 2 v univ,
      (∀ i : Fin 2, ∀ x ∉ physicalPlaneDomain V, K.weakGrad x i = 0) ∧
      (∫ x, K.weakGrad x 0 ^ 2 + K.weakGrad x 1 ^ 2) ≤
        ∫ x in physicalPlaneDomain U, H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2 := by
  obtain ⟨W, hW⟩ := sobolev_conformal_transport heq hU hV hinf hfix hf hu hs H hv
    ((hvc.memLp_of_hasCompactSupport hvs).restrict _)
  let K := zeroTraceWitness (isOpen_physicalPlaneDomain hV) hvc hvs hz W
  exact ⟨K, zeroTraceWitness_zero (isOpen_physicalPlaneDomain hV) hvc hvs hz W,
    (zeroTraceWitness_energy (isOpen_physicalPlaneDomain hV) hvc hvs hz W).trans_le hW⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedSourceProjection ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {L : AssignedRealModelLimit M}
 theorem RealTargetEnd.sourceProjection_eq {q : Sphere} (E : RealTargetEnd L q)
    (hG : IsOpen G) (π : Sphere → Sphere)
    (hc : ∀ q p, p ∈ connectedComponentIn Gᶜ q → π p = π q)
    {p : Sphere} (hp : p ∈ connectedComponentIn (extendAtInfinity L.function '' G)ᶜ E.point) :
    L.sourceProjection hG π p = π q := by
  have hout : p ∉ extendAtInfinity L.function '' G := connectedComponentIn_subset _ _ hp
  let A := L.chosenSourceEnd hG p hout
  have hsource : A.source ∈ connectedComponentIn Gᶜ q := by
    rw [E.source]
    apply mem_iInter.mpr
    intro n
    apply E.source_in_cap_of_target_interior A.matching A.outside n
    have ht := E.nested n (mem_iInter.mp (E.target ▸ hp) (n + 1))
    exact (congrArg (fun t : Sphere => t ∈ ((↑) : ℂ → Sphere) ''
      jordanInterior (L.contours n (E.address n))) A.point_eq).mpr ht
  exact (L.sourceProjection_off_image hG π hout).trans (hc q A.source hsource)
 theorem AssignedRealModelLimit.sourceProjection_surjective (L : AssignedRealModelLimit M)
    (hG : IsOpen G) (π : Sphere → Sphere) (hs : Surjective π)
    (hc : ∀ q p, p ∈ connectedComponentIn Gᶜ q → π p = π q) :
    Surjective (L.sourceProjection hG π) := by
  intro y
  obtain ⟨q, rfl⟩ := hs y
  by_cases hq : q ∈ G
  · exact ⟨extendAtInfinity L.function q, L.sourceProjection_on_image hG π hq⟩
  · obtain ⟨E⟩ := L.exists_target_end hG hq
    exact ⟨E.point, E.sourceProjection_eq hG π hc (mem_connectedComponentIn E.outside)⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ScalarEndIdentification ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem ae_rational_terminal_bounds (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain) :
    ∀ᵐ z ∂volume,
      (∀ n (j : Fin (R.limit.cores n).count) (b : ℚ), 0 ≤ (b : ℝ) →
        (∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
          (x : Sphere) ∈ d.physicalDomain → (Q i).physical (Complex.equivRealProdCLM x) < b) →
        z ∈ closure (jordanInterior (R.limit.contours n j)) → W.scalar z ≤ b) ∧
      (∀ n (j : Fin (R.limit.cores n).count) (a : ℚ), (a : ℝ) ≤ 1 →
        (∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
          (x : Sphere) ∈ d.physicalDomain → (a : ℝ) < (Q i).physical (Complex.equivRealProdCLM x)) →
        z ∈ closure (jordanInterior (R.limit.contours n j)) → (a : ℝ) ≤ W.scalar z) := by
  apply Filter.Eventually.and
  · apply ae_all_iff.2
    intro n
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro b
    by_cases hb : 0 ≤ (b : ℝ)
    · by_cases hs : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
          (x : Sphere) ∈ d.physicalDomain → (Q i).physical (Complex.equivRealProdCLM x) < b
      · filter_upwards [W.le_on_terminal R hsch hG n j hb hs] with z hz
        exact fun _ _ => hz
      · exact Eventually.of_forall fun _ _ h => (hs h).elim
    · exact Eventually.of_forall fun _ h => (hb h).elim
  · apply ae_all_iff.2
    intro n
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro a
    by_cases ha : (a : ℝ) ≤ 1
    · by_cases hs : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk j)),
          (x : Sphere) ∈ d.physicalDomain → (a : ℝ) < (Q i).physical (Complex.equivRealProdCLM x)
      · filter_upwards [W.ge_on_terminal R hsch hG n j ha hs] with z hz
        exact fun _ _ => hz
      · exact Eventually.of_forall fun _ _ h => (hs h).elim
    · exact Eventually.of_forall fun _ h => (ha h).elim
 theorem eq_on_all_matched_ends (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q) :
    ∀ᵐ z ∂volume, ∀ q : Sphere, ∀ E : RealTargetEnd R.limit q,
      z ∈ E.plane → W.scalar z = (Q i).quotient (π q) := by
  filter_upwards [W.ae_rational_terminal_bounds hsch hG] with z hz q E hzin
  let u : Sphere → ℝ := (Q i).quotient ∘ π
  have huc : Continuous u := hQ.comp hπ
  have huq : u q ∈ Icc 0 1 := (Q i).quotient_unit _
  have hucmp : ∀ p ∈ connectedComponentIn d.physicalDomainᶜ q, u p = u q := by
    intro p hp
    exact congrArg (Q i).quotient (hc q p hp)
  apply le_antisymm
  · by_contra hle
    have hlt : u q < W.scalar z := lt_of_not_ge hle
    obtain ⟨b, hbq, hbz⟩ := exists_rat_btwn hlt
    have hb0 : 0 ≤ (b : ℝ) := huq.1.trans hbq.le
    obtain ⟨n, hn⟩ := (E.eventually_source_values huc hucmp
      (a := -1) (by linarith [huq.1]) hbq).exists
    have hsrc : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk (E.address n))),
        (x : Sphere) ∈ d.physicalDomain → (Q i).physical (Complex.equivRealProdCLM x) < b := by
      intro x hx hxG
      rw [(Q i).pullback x hxG]
      exact (hn (x : Sphere) ⟨x, hx, rfl⟩).2
    have hle := hz.1 n (E.address n) b hb0 hsrc (subset_closure (E.plane_inside n hzin))
    exact (not_lt_of_ge hle) hbz
  · by_contra hle
    have hlt : W.scalar z < u q := lt_of_not_ge hle
    obtain ⟨a, hza, haq⟩ := exists_rat_btwn hlt
    have ha1 : (a : ℝ) ≤ 1 := haq.le.trans huq.2
    obtain ⟨n, hn⟩ := (E.eventually_source_values huc hucmp haq
      (b := 2) (by linarith [huq.2])).exists
    have hsrc : ∀ x ∈ closure (jordanInterior ((R.limit.cores n).disk (E.address n))),
        (x : Sphere) ∈ d.physicalDomain → (a : ℝ) < (Q i).physical (Complex.equivRealProdCLM x) := by
      intro x hx hxG
      rw [(Q i).pullback x hxG]
      exact (hn (x : Sphere) ⟨x, hx, rfl⟩).1
    have hle := hz.2 n (E.address n) a ha1 hsrc (subset_closure (E.plane_inside n hzin))
    exact (not_lt_of_ge hle) hza
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ContinuousScalarRepresentative ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 public def continuedScalar (hG : IsOpen d.physicalDomain) (i : Fin m) : Sphere → ℝ :=
  (Q i).quotient ∘ R.limit.sourceProjection hG π
 theorem continuedScalar_continuous (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (i : Fin m) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q) :
    Continuous (R.continuedScalar hG i) :=
  hQ.comp (R.limit.sourceProjection_continuous hG π hπ hc)
 theorem continuedScalar_unit (hG : IsOpen d.physicalDomain) (i : Fin m) (p : Sphere) :
    R.continuedScalar hG i p ∈ Icc 0 1 := (Q i).quotient_unit _
 theorem continuedScalar_on_image (hG : IsOpen d.physicalDomain) (i : Fin m)
    {x : Sphere} (hx : x ∈ d.physicalDomain) :
    R.continuedScalar hG i (extendAtInfinity R.limit.function x) = (Q i).quotient (π x) := by
  unfold continuedScalar
  simp only [comp_apply, R.limit.sourceProjection_on_image hG π hx]
 theorem continuedScalar_eq_imageScalar (hG : IsOpen d.physicalDomain) (i : Fin m)
    {z : ℂ} (hz : z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)) :
    R.continuedScalar hG i z = R.imageScalar i z := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [R.imageScalar_apply hG i hx, (Q i).pullback x hx]
  exact R.continuedScalar_on_image hG i hx
 theorem ScalarWeakLimit.eq_continuedScalar_ae {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q) :
    ∀ᵐ z ∂(volume : Measure ℂ), W.scalar z = R.continuedScalar hG i z := by
  filter_upwards [W.eq_source_ae R hsch hG,
    W.eq_on_all_matched_ends hsch hG hπ hQ hc] with z hz hends
  by_cases him : z ∈ R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain)
  · exact (hz him).trans (R.continuedScalar_eq_imageScalar hG i him).symm
  · have hout : (z : Sphere) ∉ extendAtInfinity R.limit.function '' d.physicalDomain := by
      rintro ⟨p, hp, he⟩
      cases p using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty z (by simpa using he.symm)
      | coe x =>
        exact him ⟨x, hp, OnePoint.coe_injective (by simpa only [extendAtInfinity_coe] using he)⟩
    let A := R.limit.chosenSourceEnd hG (z : Sphere) hout
    have hzin : z ∈ A.matching.plane := by
      change (z : Sphere) ∈ connectedComponentIn
        (extendAtInfinity R.limit.function '' d.physicalDomain)ᶜ A.matching.point
      exact (congrArg (fun p : Sphere => p ∈ connectedComponentIn
        (extendAtInfinity R.limit.function '' d.physicalDomain)ᶜ A.matching.point)
        A.point_eq).mp (mem_connectedComponentIn A.matching.outside)
    rw [hends A.source A.matching hzin]
    unfold continuedScalar
    simp only [comp_apply, R.limit.sourceProjection_off_image hG π hout]
    rfl
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ContinuousScalarSobolev ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem eq_continuedScalar_planar_ae (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q) :
    (W.scalar ∘ complexPlaneCoordinates) =ᵐ[volume]
      (fun x => R.continuedScalar hG i (complexPlaneCoordinates x)) :=
  complexPlaneCoordinates_measurePreserving.quasiMeasurePreserving.ae
    (W.eq_continuedScalar_ae R hsch hG hπ hQ hc)
include W in
 theorem continuedScalar_memW1p_on (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    {U : Set ℂ} (hU : MeasurableSet U) (hfinite : volume U ≠ ∞) :
    DeGiorgi.MemW1p 2 (fun x => R.continuedScalar hG i (complexPlaneCoordinates x))
      (complexPlaneCoordinates ⁻¹' U) :=
  DeGiorgi.MemW1p.congr_ae (memW1p_on W hU hfinite)
    (ae_restrict_of_ae (W.eq_continuedScalar_planar_ae hsch hG hπ hQ hc))
 theorem continuedScalar_weak (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q) :
    DeGiorgi.HasWeakGrad W.planarWeakGradient
      (fun x => R.continuedScalar hG i (complexPlaneCoordinates x)) univ := by
  intro j
  apply (W.boundedRepresentative_weak j).congr_ae
  · apply ae_restrict_of_ae
    exact W.boundedRepresentative_ae.trans (W.eq_continuedScalar_planar_ae hsch hG hπ hQ hc)
  · exact Filter.EventuallyEq.rfl
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactScalarContinuation ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem continuedScalar_on_end (hG : IsOpen d.physicalDomain) (i : Fin m)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    {q p : Sphere} (E : RealTargetEnd R.limit q)
    (hp : p ∈ connectedComponentIn
      (extendAtInfinity R.limit.function '' d.physicalDomain)ᶜ E.point) :
    R.continuedScalar hG i p = (Q i).quotient (π q) :=
  congrArg (Q i).quotient (E.sourceProjection_eq hG π hc hp)
 theorem continuedScalar_zero_near_infty (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (i : Fin m)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), R.continuedScalar hG i p = 0 := by
  have hinf : OnePoint.infty ∈ d.physicalDomain :=
    R.model.core_source 0 (R.model.plane_core 0 (Or.inr rfl))
  have hp : R.limit.sourceProjection hG π OnePoint.infty = π OnePoint.infty :=
    R.limit.sourceProjection_on_image hG π hinf
  have ht := (R.limit.sourceProjection_continuous hG π hπ hc).tendsto OnePoint.infty
  rw [hp] at ht
  exact ht.eventually hz
 theorem continuedScalar_hasCompactSupport (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (i : Fin m)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    HasCompactSupport (fun z : ℂ => R.continuedScalar hG i z) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  have ht : Tendsto ((↑) : ℂ → Sphere) (coclosedCompact ℂ) (𝓝 OnePoint.infty) :=
    OnePoint.tendsto_coe_infty
  exact ht.eventually (R.continuedScalar_zero_near_infty hG hπ i hc hz)
 public def ScalarWeakLimit.continuedScalar_witness {i : Fin m} (W : R.ScalarWeakLimit i)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    DeGiorgi.MemW1pWitness 2
      (fun x => R.continuedScalar hG i (complexPlaneCoordinates x)) univ where
  memLp := by
    rw [Measure.restrict_univ]
    exact ((R.continuedScalar_continuous hG hπ i hQ hc).comp
      (OnePoint.continuous_coe.comp complexPlaneCoordinates.continuous)).memLp_of_hasCompactSupport
        ((R.continuedScalar_hasCompactSupport hG hπ i hc hz).comp_homeomorph
          complexPlaneCoordinates.toHomeomorph)
  weakGrad := W.planarWeakGradient
  weakGrad_component_memLp j := by
    simpa only [Measure.restrict_univ] using W.planarWeakGradient_memLp j
  isWeakGrad := W.continuedScalar_weak hsch hG hπ hQ hc
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ProjectedPlaneFunction ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem sphereFromPlaneFunction_zero_near_infty
    {u : EuclideanPlane → ℝ} (hs : HasCompactSupport u) :
    ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), sphereFromPlaneFunction u p = 0 := by
  let K := complexPlaneCoordinates '' tsupport u
  have hK : IsCompact K := hs.isCompact.image complexPlaneCoordinates.continuous
  have hN : (((↑) : ℂ → Sphere) '' K)ᶜ ∈ 𝓝 (OnePoint.infty : Sphere) :=
    (OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩).mem_nhds
      OnePoint.infty_notMem_image_coe
  filter_upwards [hN] with p hp
  cases p using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction]
  | coe z =>
    rw [sphereFromPlaneFunction_coe]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hp ⟨z, ⟨complexPlaneCoordinates.symm z, hz,
      complexPlaneCoordinates.apply_symm_apply z⟩, rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d id} (R : RetainedRealCircleModel d id Q)
 public def projectedPlaneFunction (hG : IsOpen d.physicalDomain) (u : EuclideanPlane → ℝ) :
    Sphere → ℝ := sphereFromPlaneFunction u ∘ R.limit.sourceProjection hG id
 theorem projectedPlaneFunction_continuous (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    Continuous (R.projectedPlaneFunction hG u) := by
  have huc : Continuous (sphereFromPlaneFunction u) := continuousOn_univ.mp
    (sphereFromPlaneFunction_continuousOn isOpen_univ hu.continuousOn hs.isCompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx))
  exact huc.comp (R.limit.sourceProjection_continuous hG id continuous_id hc)
 theorem projectedPlaneFunction_hasCompactSupport (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    {u : EuclideanPlane → ℝ} (hs : HasCompactSupport u) :
    HasCompactSupport (fun x => R.projectedPlaneFunction hG u (planeSphere x)) := by
  have hinf : OnePoint.infty ∈ d.physicalDomain :=
    R.model.core_source 0 (R.model.plane_core 0 (Or.inr rfl))
  have hS := (R.limit.sourceProjection_continuous hG id continuous_id hc).tendsto OnePoint.infty
  have hSinf : R.limit.sourceProjection hG id OnePoint.infty = OnePoint.infty :=
    R.limit.sourceProjection_on_image hG id hinf
  rw [hSinf] at hS
  have hzero := hS.eventually (sphereFromPlaneFunction_zero_near_infty hs)
  have ht : Tendsto ((↑) : ℂ → Sphere) (coclosedCompact ℂ) (𝓝 OnePoint.infty) :=
    OnePoint.tendsto_coe_infty
  have hh : HasCompactSupport (fun z : ℂ => R.projectedPlaneFunction hG u z) := by
    rw [hasCompactSupport_iff_eventuallyEq]
    exact ht.eventually hzero
  exact hh.comp_homeomorph complexPlaneCoordinates.toHomeomorph
 theorem projectedPlaneFunction_zero_off_image (hG : IsOpen d.physicalDomain)
    {u : EuclideanPlane → ℝ} (hz : ∀ x ∉ physicalPlaneDomain d.physicalDomain, u x = 0)
    {p : Sphere} (hp : p ∉ extendAtInfinity R.limit.function '' d.physicalDomain) :
    R.projectedPlaneFunction hG u p = 0 := by
  rw [projectedPlaneFunction, comp_apply, R.limit.sourceProjection_off_image hG id hp]
  let A := R.limit.chosenSourceEnd hG p hp
  change sphereFromPlaneFunction u A.source = 0
  have hA : A.source ∉ d.physicalDomain := A.outside
  cases hq : A.source using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction]
  | coe z =>
    rw [sphereFromPlaneFunction_coe]
    apply hz
    change (complexPlaneCoordinates (complexPlaneCoordinates.symm z) : Sphere) ∉ d.physicalDomain
    simpa only [ContinuousLinearEquiv.apply_symm_apply, hq] using hA
 theorem projectedPlaneFunction_on_image (hG : IsOpen d.physicalDomain)
    (u : EuclideanPlane → ℝ) {p : Sphere} (hp : p ∈ d.physicalDomain) :
    R.projectedPlaneFunction hG u (extendAtInfinity R.limit.function p) =
      sphereFromPlaneFunction u p := by
  rw [projectedPlaneFunction, comp_apply, R.limit.sourceProjection_on_image hG id hp]
  rfl
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ProjectedZeroTrace ===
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
variable {d : PathCodeData Sphere Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d id} (R : RetainedRealCircleModel d id Q)
 theorem projectedPlaneFunction_zero_trace_witness
    (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    {u : EuclideanPlane → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    (hz : ∀ x ∉ physicalPlaneDomain d.physicalDomain, u x = 0)
    (H : DeGiorgi.MemW1pWitness 2 u univ) :
    ∃ K : DeGiorgi.MemW1pWitness 2
      (fun x => R.projectedPlaneFunction hG u (planeSphere x)) univ,
      (∀ i : Fin 2, ∀ x ∉ physicalPlaneDomain
        (extendAtInfinity R.limit.function '' d.physicalDomain), K.weakGrad x i = 0) ∧
      (∫ x, K.weakGrad x 0 ^ 2 + K.weakGrad x 1 ^ 2) ≤
        ∫ x in physicalPlaneDomain d.physicalDomain, H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2 := by
  let f := extendAtInfinity R.limit.function
  let V := f '' d.physicalDomain
  have hV : IsOpen V := R.limit.conformal.1.isOpen_image hG hG (Subset.refl _)
  have hinf : OnePoint.infty ∈ d.physicalDomain :=
    R.model.core_source 0 (R.model.plane_core 0 (Or.inr rfl))
  obtain ⟨fi, heq⟩ := R.limit.conformal.exists_smooth_inverse hG hV
  change IsSmoothSphereEquivalence f fi d.physicalDomain V at heq
  have hv : EqOn (fun x => R.projectedPlaneFunction hG u (planeSphere x))
      (planeInverseTransport fi u) (physicalPlaneDomain V) := by
    intro x hx
    have hr := R.projectedPlaneFunction_on_image hG u (heq.mapsTo_inv hx)
    change R.projectedPlaneFunction hG u (f (fi (planeSphere x))) = _ at hr
    rw [heq.right_inv _ hx] at hr
    refine hr.trans ?_
    change sphereFromPlaneFunction u (fi (planeSphere x)) =
      u (complexPlaneCoordinates.symm (finiteCoord (fi (planeSphere x))))
    have hfinite : fi (planeSphere x) ≠ OnePoint.infty := heq.finite_inv hinf rfl hx
    rw [sphereFromPlaneFunction, if_neg hfinite]
  exact zero_trace_conformal_transport heq hG hV hinf rfl R.limit.conformal.1 hu hs H hv
    ((R.projectedPlaneFunction_continuous hG hc hu hs).comp continuous_planeSphere)
    (R.projectedPlaneFunction_hasCompactSupport hG hc hs)
    (fun x hx => R.projectedPlaneFunction_zero_off_image hG hz hx)
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarContinuationEnergy ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} {R : RetainedRealCircleModel d π Q}
namespace ScalarWeakLimit
variable {i : Fin m} (W : R.ScalarWeakLimit i)
 theorem planarWeakGradient_energy :
    (∫ x, W.planarWeakGradient x 0 ^ 2 + W.planarWeakGradient x 1 ^ 2) ≤
      ∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x := by
  change (∫ x, W.horizontal (complexPlaneCoordinates x) ^ 2 +
    W.vertical (complexPlaneCoordinates x) ^ 2) ≤ _
  rw [complexPlaneCoordinates_measurePreserving.integral_comp
    complexPlaneCoordinates.toHomeomorph.measurableEmbedding
    (fun z => W.horizontal z ^ 2 + W.vertical z ^ 2)]
  exact W.energy
 theorem planarWeakGradient_energy_integrable :
    Integrable (fun x => W.planarWeakGradient x 0 ^ 2 + W.planarWeakGradient x 1 ^ 2) :=
  (W.planarWeakGradient_memLp 0).integrable_sq.add
    (W.planarWeakGradient_memLp 1).integrable_sq
 theorem continuedScalar_gradient_zero (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) (j : Fin 2) :
    ∀ᵐ x ∂volume, complexPlaneCoordinates x ∉
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) →
      (W.continuedScalar_witness R hsch hG hπ hQ hc hz).weakGrad x j = 0 :=
  W.planarWeakGradient_zero_off_image hsch hG j
 theorem continuedScalar_energy (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    (∫ x, (W.continuedScalar_witness R hsch hG hπ hQ hc hz).weakGrad x 0 ^ 2 +
      (W.continuedScalar_witness R hsch hG hπ hQ hc hz).weakGrad x 1 ^ 2) ≤
      ∫ x in realChartDomain d.physicalDomain,
        gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x :=
  W.planarWeakGradient_energy
end ScalarWeakLimit
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.RetainedSobolevContinuations ===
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
variable {d : PathCodeData Sphere Sphere} {π : Sphere → Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d π} (R : RetainedRealCircleModel d π Q)
 theorem exists_continuation_witness (harea : ExteriorCoefficientAreaTheorem)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (i : Fin m) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    ∃ H : DeGiorgi.MemW1pWitness 2
      (fun x => R.continuedScalar hG i (complexPlaneCoordinates x)) univ,
      (∀ j : Fin 2, ∀ᵐ x ∂volume, complexPlaneCoordinates x ∉
        R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) → H.weakGrad x j = 0) ∧
      Integrable (fun x => H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2) ∧
      (∫ x, H.weakGrad x 0 ^ 2 + H.weakGrad x 1 ^ 2) ≤
        ∫ x in realChartDomain d.physicalDomain,
          gradientEnergy (Q i).physical (fun z => sphericalMetricFactor z • 1) x := by
  obtain ⟨W⟩ := R.exists_scalar_weak_limit harea i hQ
  exact ⟨W.continuedScalar_witness R hsch hG hπ hQ hc hz,
    W.continuedScalar_gradient_zero hsch hG hπ hQ hc hz,
    W.planarWeakGradient_energy_integrable, W.continuedScalar_energy hsch hG hπ hQ hc hz⟩
 theorem continuedScalar_memW1p (harea : ExteriorCoefficientAreaTheorem)
    (hsch : PlanarSchoenflies) (hG : IsOpen d.physicalDomain)
    (hπ : Continuous π) (i : Fin m) (hQ : Continuous (Q i).quotient)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → π p = π q)
    (hz : ∀ᶠ p in 𝓝 (π OnePoint.infty), (Q i).quotient p = 0) :
    DeGiorgi.MemW1p 2 (fun x => R.continuedScalar hG i (complexPlaneCoordinates x)) univ := by
  obtain ⟨H, _⟩ := R.exists_continuation_witness harea hsch hG hπ i hQ hc hz
  exact H.memW1p
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedOriginalTest ===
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
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem sphereFromPlaneFunction_sub (u v : EuclideanPlane → ℝ) (p : Sphere) :
    sphereFromPlaneFunction (fun x => u x - v x) p =
      sphereFromPlaneFunction u p - sphereFromPlaneFunction v p := by
  classical
  by_cases hp : p = OnePoint.infty <;> simp [sphereFromPlaneFunction, hp]
namespace RetainedRealCircleModel
variable {d : PathCodeData Sphere Sphere} {m : ℕ}
  {Q : Fin m → PhysicalRealCoordinate d id} (R : RetainedRealCircleModel d id Q)
 theorem original_test_witness
    (harea : ExteriorCoefficientAreaTheorem) (hsch : PlanarSchoenflies)
    (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    (i : Fin m) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hus : HasCompactSupport u)
    (hv : Continuous v) (hvs : HasCompactSupport v)
    (hQ : (Q i).quotient = sphereFromPlaneFunction v)
    (htrace : EqOn v u (physicalPlaneDomain d.physicalDomain)ᶜ)
    (D : DeGiorgi.MemW1pWitness 2 (fun x => u x - v x) univ) :
    ∃ H : DeGiorgi.MemW1pWitness 2
      (fun x => R.projectedPlaneFunction hG u (planeSphere x)) univ,
      ∀ j : Fin 2, ∀ᵐ x ∂volume, x ∉ physicalPlaneDomain
        (extendAtInfinity R.limit.function '' d.physicalDomain) → H.weakGrad x j = 0 := by
  have hQc : Continuous (Q i).quotient := by
    rw [hQ]
    exact continuousOn_univ.mp (sphereFromPlaneFunction_continuousOn isOpen_univ
      hv.continuousOn hvs.isCompact (fun x hx => image_eq_zero_of_notMem_tsupport hx))
  have hQzero : ∀ᶠ p in 𝓝 (id (OnePoint.infty : Sphere)), (Q i).quotient p = 0 := by
    rw [hQ]
    exact sphereFromPlaneFunction_zero_near_infty hvs
  obtain ⟨S, hS, _⟩ := R.exists_continuation_witness harea hsch hG continuous_id i hQc hc hQzero
  have hz : ∀ x ∉ physicalPlaneDomain d.physicalDomain, u x - v x = 0 := by
    intro x hx
    rw [htrace hx, sub_self]
  obtain ⟨K, hK, _⟩ := R.projectedPlaneFunction_zero_trace_witness hG hc
    (hu.sub hv) (hus.sub hvs) hz D
  have hsum : (fun x => R.projectedPlaneFunction hG (fun y => u y - v y) (planeSphere x) +
      R.continuedScalar hG i (planeSphere x)) =
      (fun x => R.projectedPlaneFunction hG u (planeSphere x)) := by
    funext x
    simp only [projectedPlaneFunction, continuedScalar, comp_apply, hQ,
      sphereFromPlaneFunction_sub, sub_add_cancel]
  let H := (K.add S).congr_ae (Eventually.of_forall fun x => congrFun hsum x)
  refine ⟨H, ?_⟩
  intro j
  filter_upwards [hS j] with x hx hxV
  have hnot : complexPlaneCoordinates x ∉
      R.limit.function '' (((↑) : ℂ → Sphere) ⁻¹' d.physicalDomain) := by
    rintro ⟨z, hz, he⟩
    apply hxV
    exact ⟨(z : Sphere), hz, congrArg ((↑) : ℂ → Sphere) he⟩
  change K.weakGrad x j + S.weakGrad x j = 0
  rw [hK j x hxV, hx hnot, add_zero]
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.ExactTraceFamily ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem exists_exact_trace_family
    (d : PathCodeData Sphere Sphere) (hG : IsOpen d.physicalDomain)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = x.val)
    (hne : (physicalPlaneDomain d.physicalDomain)ᶜ.Nonempty)
    {m : ℕ} (u : Fin m → EuclideanPlane → ℝ)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (hunit : ∀ i x, u i x ∈ Icc 0 1)
    (H : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain d.physicalDomain))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ∀ i, ExactTraceTest d (u i), ∀ i j,
      eLpNorm (fun x => (T i).error.weakGrad x j) 2 volume < ε := by
  classical
  choose T hT using fun i => exists_exact_trace_test d hG he hne (hu i) (hs i) (hunit i) (H i) hε
  exact ⟨T, hT⟩
 theorem exactTraceFamily_pair_null
    {d : PathCodeData Sphere Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (T : ∀ i, ExactTraceTest d (u i)) (hB : d.dust ⊆ d.physicalDomainᶜ)
    (hpair : ∀ i j, i ≠ j → volume
      ((fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' d.dust) = 0) :
    ∀ i j, i ≠ j → volume
      ((fun p => ((T i).coordinate.quotient p, (T j).coordinate.quotient p)) '' d.dust) = 0 := by
  intro i j hij
  have he : (fun p => ((T i).coordinate.quotient p, (T j).coordinate.quotient p)) '' d.dust =
      (fun p => (sphereFromPlaneFunction (u i) p, sphereFromPlaneFunction (u j) p)) '' d.dust := by
    apply image_congr
    intro p hp
    exact Prod.ext ((T i).trace_on_sphere (hB hp)) ((T j).trace_on_sphere (hB hp))
  rw [he]
  exact hpair i j hij
namespace RetainedRealCircleModel
 theorem exactTraceTest_original_witness
    (harea : ExteriorCoefficientAreaTheorem) (hsch : PlanarSchoenflies)
    {d : PathCodeData Sphere Sphere} (hG : IsOpen d.physicalDomain)
    (hc : ∀ q p, p ∈ connectedComponentIn d.physicalDomainᶜ q → p = q)
    {m : ℕ} {u : Fin m → EuclideanPlane → ℝ} (T : ∀ i, ExactTraceTest d (u i))
    (R : RetainedRealCircleModel d id (fun i => (T i).coordinate))
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i)) (i : Fin m) :
    ∃ H : DeGiorgi.MemW1pWitness 2
      (fun x => R.projectedPlaneFunction hG (u i) (planeSphere x)) univ,
      ∀ j : Fin 2, ∀ᵐ x ∂volume, x ∉ physicalPlaneDomain
        (extendAtInfinity R.limit.function '' d.physicalDomain) →
          H.weakGrad x j = 0 :=
  R.original_test_witness harea hsch hG hc i (hu i) (hs i) (T i).continuous (T i).compact
    (T i).coordinate_eq (T i).trace (T i).error
end RetainedRealCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.PointDustModels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def pointDustPathData (G A : Set Sphere) : PathCodeData Sphere Sphere where
  physicalDomain := G
  quotientDomain := G
  domainEquiv := Homeomorph.refl G
  basePoint := OnePoint.infty
  dust := Gᶜ
  levels := fun _ => ∅
  priorLaws := fun _ => 0
  priorDeletions := fun _ _ => ∅
  flagDeletions := fun _ => ∅
  levelWeights := fun _ _ => 0
  anchor := A
  target := OnePoint.infty
  gateContours := fun _ => ∅
  gateSets := fun _ => ∅
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem point_component_eq_of_totallyDisconnected
    {G : Set Sphere} (hTD : IsTotallyDisconnected Gᶜ)
    (q p : Sphere) (hp : p ∈ connectedComponentIn Gᶜ q) : p = q := by
  have hq : q ∈ Gᶜ := connectedComponentIn_nonempty_iff.mp ⟨p, hp⟩
  exact hTD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
    hp (mem_connectedComponentIn hq)
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem plane_complement_nonempty {G : Set Sphere}
    (hinf : OnePoint.infty ∈ G) (hne : Gᶜ.Nonempty) :
    (physicalPlaneDomain G)ᶜ.Nonempty := by
  obtain ⟨p, hp⟩ := hne
  have hpn : p ≠ OnePoint.infty := fun h => hp (h ▸ hinf)
  obtain ⟨x, rfl⟩ := exists_planeSphere_eq hpn
  exact ⟨x, hp⟩
omit [MeasurableSpace C(PathTime, Sphere)] in
 theorem exists_common_test_anchor
    {G : Set Sphere} (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {m : ℕ} (v : Fin m → EuclideanPlane → ℝ) (hs : ∀ i, HasCompactSupport (v i)) :
    ∃ E A : Set Sphere, IsCompact E ∧ IsClosed A ∧ E ⊆ interior A ∧ A ⊆ G ∧
      OnePoint.infty ∈ interior E ∧ ∀ i p, p ∈ E → sphereFromPlaneFunction (v i) p = 0 := by
  let K : Set Sphere := ⋃ i, planeSphere '' tsupport (v i)
  have hK : IsCompact K := isCompact_iUnion (fun i => (hs i).isCompact.image continuous_planeSphere)
  have hinK : OnePoint.infty ∉ K := by
    intro hp
    obtain ⟨i, x, _, hx⟩ := mem_iUnion.mp hp
    exact OnePoint.coe_ne_infty (complexPlaneCoordinates x) hx
  have hZ : IsOpen (G \ K) := hG.sdiff hK.isClosed
  obtain ⟨E, hE, _, hinE, hEZ⟩ := exists_compact_closed_between
    (isCompact_singleton (x := (OnePoint.infty : Sphere))) hZ
    (singleton_subset_iff.mpr ⟨hinf, hinK⟩)
  obtain ⟨A, _, hA, hEA, hAG⟩ := exists_compact_closed_between hE hG (hEZ.trans sdiff_subset)
  refine ⟨E, A, hE, hA, hEA, hAG, hinE (mem_singleton _), ?_⟩
  intro i p hp
  have hpK := (hEZ hp).2
  cases p using OnePoint.rec with
  | infty => simp [sphereFromPlaneFunction]
  | coe z =>
    rw [sphereFromPlaneFunction_coe]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hpK (mem_iUnion.mpr ⟨i, complexPlaneCoordinates.symm z, hz, by
      simp only [planeSphere, ContinuousLinearEquiv.apply_symm_apply]⟩)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PointDustContourSelection ===
section
open Set Function Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem continuous_sphereFromPlaneFunction {p : EuclideanPlane → ℝ}
    (hp : Continuous p) (hs : HasCompactSupport p) : Continuous (sphereFromPlaneFunction p) := by
  exact continuousOn_univ.mp (sphereFromPlaneFunction_continuousOn isOpen_univ hp.continuousOn
    hs.isCompact (fun _ hx => image_eq_zero_of_notMem_tsupport hx))
 theorem exists_point_dust_subordinate_contours
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G W : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (hW : IsOpen W) (hBW : Gᶜ ⊆ W)
    (Q : {z : Sphere // z ∈ Gᶜ} → Set Sphere)
    (hQ : ∀ a, IsOpen (Q a)) (haQ : ∀ a, a.val ∈ Q a) :
    ∃ (n : ℕ) (J : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      ({z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (J i)) ∧
      ∀ i, closure (jordanInterior (J i)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' W ∧
        ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (J i)) = range (γ i) ∧
        (∀ z ∈ frontier (jordanInterior (J i)), (z : Sphere) ∈ G) ∧
        ∃ a : {z : Sphere // z ∈ Gᶜ}, closure (jordanInterior (J i)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' Q a := by
  have hr : ∀ z w : Sphere, id z = id w ↔ z = w ∨
      (z ∈ Gᶜ ∧ w ∈ connectedComponentIn Gᶜ z) := by
    intro z w
    constructor
    · exact Or.inl
    · rintro (he | he)
      · exact he
      · exact (point_component_eq_of_totallyDisconnected hTD z w he.2).symm
  obtain ⟨n,J,γ,hcover,_,hdata⟩ := exists_subordinate_smooth_physical_dust_cover
    hsard hsch G id continuous_id (Homeomorph.refl Sphere).isClosedMap surjective_id
    (B := Gᶜ) (A := Gᶜ) (W := W) hr hG.isClosed_compl hTD hG.isClosed_compl.isCompact
    (subset_refl _) (by rw [sdiff_self]; exact isClosed_empty) hW hBW
    (not_not.mpr hinf) (fun _ hx => hx) Q hQ haQ
  refine ⟨n,J,γ,hcover,?_⟩
  intro i
  obtain ⟨hi,hs,he,hfront,ha,hsub⟩ := hdata i
  exact ⟨hi,hs,he,hfront,fun z hz => (ha z hz).1,hsub⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SmallImageDustContours ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem exists_small_image_dust_contours
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (p q : EuclideanPlane → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hps : HasCompactSupport p) (hqs : HasCompactSupport q)
    {D r : ℝ} (hBD : ∀ z : ℂ, (z : Sphere) ∉ G → z ∈ ball 0 D) (hr : 0 < r) :
    ∃ (n : ℕ) (J : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ) (b : Fin n → Sphere),
      ({z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (J i)) ∧
      (∀ i, b i ∈ Gᶜ) ∧
      (∀ i, closure (jordanInterior (J i)) ⊆ ball 0 D) ∧
      (∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (J i)) = range (γ i) ∧ ∀ z ∈ range (γ i), (z : Sphere) ∈ G) ∧
      ∀ i z, z ∈ closure (jordanInterior (J i)) →
        ‖planePair (p (complexPlaneCoordinates.symm z)) (q (complexPlaneCoordinates.symm z))-
          planePair (sphereFromPlaneFunction p (b i)) (sphereFromPlaneFunction q (b i))‖ < r := by
  have hpc := continuous_sphereFromPlaneFunction hp hps
  have hqc := continuous_sphereFromPlaneFunction hq hqs
  let P := fun z => planePair (sphereFromPlaneFunction p z) (sphereFromPlaneFunction q z)
  have hP : Continuous P := continuous_planePair hpc hqc
  let W : Set Sphere := ((↑) : ℂ → Sphere) '' ball 0 D
  have hBW : Gᶜ ⊆ W := by
    intro z hz
    cases z using OnePoint.rec with
    | infty => exact (hz hinf).elim
    | coe z => exact ⟨z,hBD z hz,rfl⟩
  have hW : IsOpen W := OnePoint.isOpen_image_coe.mpr isOpen_ball
  let Q : {z : Sphere // z ∈ Gᶜ} → Set Sphere :=
    fun a => P ⁻¹' ball (P a.val) r
  have hQ (a : {z : Sphere // z ∈ Gᶜ}) : IsOpen (Q a) :=
    isOpen_ball.preimage hP
  have haQ (a : {z : Sphere // z ∈ Gᶜ}) : a.val ∈ Q a := by
    change dist (P a.val) (P a.val) < r
    simpa only [dist_self] using hr
  obtain ⟨n,J,γ,hcover,hdata⟩ := exists_point_dust_subordinate_contours
    (G := G) (W := W) hsard hsch hG hinf hTD hW hBW Q hQ haQ
  have hcover' : {z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (J i) :=
    fun _ hz => hcover hz
  have hcenter (i : Fin n) : ∃ b : Sphere, b ∈ Gᶜ ∧ ∀ z ∈ closure (jordanInterior (J i)),
      ‖P (z : Sphere)-P b‖ < r := by
    obtain ⟨b,hb⟩ := (hdata i).2.2.2.2.2
    refine ⟨b,b.property,?_⟩
    intro z hz
    have hh := hb hz
    change dist (P (z : Sphere)) (P b) < r at hh
    simpa only [dist_eq_norm] using hh
  choose b hb hclose using hcenter
  refine ⟨n,J,γ,b,hcover',hb,?_,?_,?_⟩
  · intro i z hz
    obtain ⟨w,hw,he⟩ := (hdata i).1 hz
    exact OnePoint.coe_injective he ▸ hw
  · intro i
    refine ⟨(hdata i).2.1,(hdata i).2.2.1,(hdata i).2.2.2.1,?_⟩
    intro z hz
    exact (hdata i).2.2.2.2.1 z ((hdata i).2.2.2.1 ▸ hz)
  · intro i z hz
    simpa only [P, sphereFromPlaneFunction_coe] using hclose i z hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.StableBarrierContours ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem exists_stable_barrier_contours
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G)
    (hinf : OnePoint.infty ∈ G) (hTD : IsTotallyDisconnected Gᶜ)
    (p q : EuclideanPlane → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hps : HasCompactSupport p) (hqs : HasCompactSupport q)
    (Φ : EuclideanPlane → ℝ) {r D : ℝ} (hr : 0 < r)
    (hplateau : ∀ y, ‖y‖ ≤ r → Φ y = 1)
    (hBD : ∀ z : ℂ, (z : Sphere) ∉ G → z ∈ ball 0 D) :
    ∃ (n : ℕ) (J : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ)
      (b : Fin n → Sphere) (V : Fin n → Set ℂ),
      ({z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (J i)) ∧
      (∀ i, b i ∈ Gᶜ) ∧
      (∀ i, closure (jordanInterior (J i)) ⊆ ball 0 D) ∧
      (∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (J i)) = range (γ i) ∧ ∀ z ∈ range (γ i), (z : Sphere) ∈ G) ∧
      (∀ i, IsOpen (V i) ∧ closure (jordanInterior (J i)) ⊆ V i ∧
        ∀ A' : ℂ → EuclideanPlane,
          (∀ z ∈ V i, ‖A' z-planePair (p (complexPlaneCoordinates.symm z))
            (q (complexPlaneCoordinates.symm z))‖ < r/4) →
          ∀ z ∈ V i, Φ (A' z-planePair (sphereFromPlaneFunction p (b i))
            (sphereFromPlaneFunction q (b i))) = 1) := by
  obtain ⟨n,J,γ,b,hcover,hb,hD,hγ,hclose⟩ := exists_small_image_dust_contours
    hsard hsch hG hinf hTD p q hp hq hps hqs hBD (half_pos hr)
  let A := fun z : ℂ => planePair (p (complexPlaneCoordinates.symm z)) (q (complexPlaneCoordinates.symm z))
  have hA : Continuous A := continuous_planePair
    (hp.comp complexPlaneCoordinates.symm.continuous) (hq.comp complexPlaneCoordinates.symm.continuous)
  have hv (i : Fin n) := saved_barrier_one_on_neighborhood A hA
    (planePair (sphereFromPlaneFunction p (b i)) (sphereFromPlaneFunction q (b i)))
    Φ (closure (jordanInterior (J i))) hr hplateau (fun z hz => (hclose i z hz).le)
  choose V hVo hJV hVs using hv
  exact ⟨n,J,γ,b,V,hcover,hb,hD,hγ,fun i => ⟨hVo i,hJV i,hVs i⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SavedAppendingContours ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem AppendingPairData.exists_saved_contours
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {a δ η : ℝ} (D : AppendingPairData G u Wold a δ η)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a) :
    ∃ (n : ℕ) (J : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ)
      (b : Fin n → Sphere) (V : Fin n → Set ℂ),
      ({z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (J i)) ∧
      (∀ i, b i ∈ Gᶜ) ∧
      (∀ i, closure (jordanInterior (J i)) ⊆ ball 0 (64*a)) ∧
      (∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (J i)) = range (γ i) ∧ ∀ z ∈ range (γ i), (z : Sphere) ∈ G) ∧
      (∀ i, IsOpen (V i) ∧ closure (jordanInterior (J i)) ⊆ V i ∧
        ∀ A' : ℂ → EuclideanPlane,
          (∀ z ∈ V i, ‖A' z-planePair (D.p (complexPlaneCoordinates.symm z))
            (D.q (complexPlaneCoordinates.symm z))‖ < D.radius/8) →
          ∀ z ∈ V i, D.barrier (A' z-planePair (sphereFromPlaneFunction D.p (b i))
            (sphereFromPlaneFunction D.q (b i))) = 1) ∧
      (∀ i (A' : ℂ → EuclideanPlane),
        (∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
          ‖A' z-planePair (D.p (complexPlaneCoordinates.symm z))
            (D.q (complexPlaneCoordinates.symm z))‖ < a/2) →
        ∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
          D.barrier (A' z-planePair (sphereFromPlaneFunction D.p (b i))
            (sphereFromPlaneFunction D.q (b i))) = 0) ∧
      (∀ i, ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => D.barrier
        (planePair (D.p x) (D.q x)-planePair (sphereFromPlaneFunction D.p (b i))
          (sphereFromPlaneFunction D.q (b i))))
        (physicalPlaneDomain G ∩ ball 0 (65*a)),
        (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η) := by
  have hplateau : ∀ y : EuclideanPlane, ‖y‖ ≤ D.radius/2 → D.barrier y = 1 := by
    intro y hy
    exact D.barrier_one y (mem_ball_zero_iff.mpr (hy.trans_lt (half_lt_self D.radius_pos)))
  obtain ⟨n,J,γ,b,V,hcover,hb,hJD,hγ,hV⟩ := exists_stable_barrier_contours hsard hsch
    hG hinf hTD D.p D.q D.p_continuous D.q_continuous D.p_compact D.q_compact
    D.barrier (half_pos D.radius_pos) hplateau
    (fun z hz => (ball_subset_ball (show a ≤ 64*a by linarith)) (hBa hz))
  refine ⟨n,J,γ,b,V,hcover,hb,hJD,hγ,?_,?_,fun i => D.small_energy _⟩
  · intro i
    refine ⟨(hV i).1,(hV i).2.1,?_⟩
    intro A' hA
    apply (hV i).2.2 A'
    simpa only [show D.radius/2/4 = D.radius/8 by ring] using hA
  · intro i A' hchange z hz hz63 hz65
    have hc := D.trace_bound (b i) (hb i)
    have hz63' : 63*a ≤ ‖complexPlaneCoordinates.symm z‖ := by
      simpa only [← complexPlaneCoordinates_norm (complexPlaneCoordinates.symm z),
        complexPlaneCoordinates.apply_symm_apply] using hz63
    have hz65' : ‖complexPlaneCoordinates.symm z‖ ≤ 65*a := by
      simpa only [← complexPlaneCoordinates_norm (complexPlaneCoordinates.symm z),
        complexPlaneCoordinates.apply_symm_apply] using hz65
    have hm := D.outer_margin (complexPlaneCoordinates.symm z)
      (show complexPlaneCoordinates.symm z ∈ physicalPlaneDomain G from by
        simpa only [physicalPlaneDomain, mem_preimage, planeSphere,
          complexPlaneCoordinates.apply_symm_apply] using hz)
      hz63' hz65' _ hc
    have hc' := hchange z hz hz63 hz65
    have ht : ‖planePair (D.p (complexPlaneCoordinates.symm z)) (D.q (complexPlaneCoordinates.symm z))-
        planePair (sphereFromPlaneFunction D.p (b i)) (sphereFromPlaneFunction D.q (b i))‖ ≤
      ‖A' z-planePair (D.p (complexPlaneCoordinates.symm z)) (D.q (complexPlaneCoordinates.symm z))‖+
      ‖A' z-planePair (sphereFromPlaneFunction D.p (b i)) (sphereFromPlaneFunction D.q (b i))‖ := by
      have h := norm_add_le
        (planePair (D.p (complexPlaneCoordinates.symm z)) (D.q (complexPlaneCoordinates.symm z))-A' z)
        (A' z-planePair (sphereFromPlaneFunction D.p (b i)) (sphereFromPlaneFunction D.q (b i)))
      simpa only [sub_add_sub_cancel, norm_sub_rev _ (A' z)] using h
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hlt := mem_ball_zero_iff.mp (D.barrier_support hs)
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SavedBarrierEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem saved_barrier_energy_stability
    {U : Set EuclideanPlane} (hU : IsOpen U) (hUf : volume U ≠ ∞)
    {p q x y : EuclideanPlane → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hx : Continuous x) (hy : Continuous y)
    (Wp : DeGiorgi.MemW1pWitness 2 p U) (Wq : DeGiorgi.MemW1pWitness 2 q U)
    (Wx : DeGiorgi.MemW1pWitness 2 x U) (Wy : DeGiorgi.MemW1pWitness 2 y U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B M₁ M₂ e : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (he : 0 ≤ e)
    (hΦb : ∀ z, ‖Φ z‖ ≤ B) (hbound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M₁)
    (hlip : ∀ z w, ‖fderiv ℝ Φ z-fderiv ℝ Φ w‖ ≤ M₂*‖z-w‖)
    (hclose : ∀ z ∈ U, ‖planePair (p z) (q z)-planePair (x z) (y z)‖ ≤ e)
    (V : DeGiorgi.MemW1pWitness 2 (fun z => Φ (planePair (x z) (y z))) U) :
    ∃ W : DeGiorgi.MemW1pWitness 2 (fun z => Φ (planePair (p z) (q z))) U,
      (eLpNorm (fun z => W.weakGrad z-V.weakGrad z) 2 (volume.restrict U)).toReal ≤
        M₁*((eLpNorm (fun z => Wp.weakGrad z-Wx.weakGrad z) 2 (volume.restrict U)).toReal+
          (eLpNorm (fun z => Wq.weakGrad z-Wy.weakGrad z) 2 (volume.restrict U)).toReal)+
        (M₂*e)*(eLpNorm (fun z => weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z))
          2 (volume.restrict U)).toReal := by
  let V' := localPairChainWitness hU hUf hx hy Wx Wy hΦ hB hM₁ hΦb hbound
  have hv := V.ae_eq hU V'
  obtain ⟨W,hW,hn⟩ := local_weak_barrier_bound (S := ∅) hU hUf MeasurableSet.empty hp hq Wp Wq Wx Wy
    hΦ hB hM₁ hM₂ he hΦb hbound hlip (fun z hz _ => hclose z hz)
  have heq : (fun z => W.weakGrad z-V.weakGrad z) =ᵐ[volume.restrict U]
      (fun z => W.weakGrad z-planeCovectorGradient
        ((fderiv ℝ Φ (planePair (x z) (y z))).comp
          (weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z)))) := by
    filter_upwards [hv] with z hz
    rw [hz, localPairChainWitness_covector hU hUf hx hy Wx Wy hΦ hB hM₁ hΦb hbound]
  refine ⟨W,?_⟩
  rw [eLpNorm_congr_ae heq]
  simpa only [indicator_empty, show (fun _ : EuclideanPlane => (0 : ℝ)) = 0 from rfl, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] using hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SavedBarrierEnergySlack ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_saved_barrier_energy_tolerance
    {U : Set EuclideanPlane} (hU : IsOpen U) (hUf : volume U ≠ (⊤ : ℝ≥0∞))
    {x y : EuclideanPlane → ℝ} (hx : Continuous x) (hy : Continuous y)
    (Wx : DeGiorgi.MemW1pWitness 2 x U) (Wy : DeGiorgi.MemW1pWitness 2 y U)
    {Φ : EuclideanPlane → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {B M₁ M₂ η : ℝ} (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hΦb : ∀ z, ‖Φ z‖ ≤ B) (hbound : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M₁)
    (hlip : ∀ z w, ‖fderiv ℝ Φ z-fderiv ℝ Φ w‖ ≤ M₂*‖z-w‖)
    (V : DeGiorgi.MemW1pWitness 2 (fun z => Φ (planePair (x z) (y z))) U)
    (hV : (eLpNorm V.weakGrad 2 (volume.restrict U)).toReal < η) :
    ∃ t > 0, ∀ (p q : EuclideanPlane → ℝ), Continuous p → Continuous q →
      ∀ (Wp : DeGiorgi.MemW1pWitness 2 p U) (Wq : DeGiorgi.MemW1pWitness 2 q U),
      (∀ z ∈ U, ‖planePair (p z) (q z)-planePair (x z) (y z)‖ ≤ t) →
      (eLpNorm (fun z => Wp.weakGrad z-Wx.weakGrad z) 2 (volume.restrict U)).toReal ≤ t →
      (eLpNorm (fun z => Wq.weakGrad z-Wy.weakGrad z) 2 (volume.restrict U)).toReal ≤ t →
      ∃ W : DeGiorgi.MemW1pWitness 2 (fun z => Φ (planePair (p z) (q z))) U,
        (eLpNorm W.weakGrad 2 (volume.restrict U)).toReal < η := by
  let N := (eLpNorm (fun z => weakPairDifferential (Wx.weakGrad z) (Wy.weakGrad z))
    2 (volume.restrict U)).toReal
  let C := 2*M₁+M₂*N+1
  have hC : 0 < C := by dsimp only [C,N]; positivity
  let t := (η-(eLpNorm V.weakGrad 2 (volume.restrict U)).toReal)/C
  have ht : 0 < t := div_pos (sub_pos.mpr hV) hC
  have heq : t*C = η-(eLpNorm V.weakGrad 2 (volume.restrict U)).toReal := div_mul_cancel₀ _ hC.ne'
  refine ⟨t,ht,?_⟩
  intro p q hp hq Wp Wq hclose hpE hqE
  obtain ⟨W,hW⟩ := saved_barrier_energy_stability hU hUf hp hq hx hy Wp Wq Wx Wy
    hΦ hB hM₁ hM₂ ht.le hΦb hbound hlip hclose V
  have herr : (eLpNorm (fun z => W.weakGrad z-V.weakGrad z) 2 (volume.restrict U)).toReal ≤
      M₁*(t+t)+(M₂*t)*N := hW.trans (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hpE hqE) hM₁) le_rfl)
  have hnorm := (l2_norm_le_error_add W.weakGrad_memLp V.weakGrad_memLp).trans
    (add_le_add herr le_rfl)
  have he : M₁*(t+t)+(M₂*t)*N = t*C-t := by dsimp only [C]; ring
  rw [he,heq] at hnorm
  exact ⟨W,by linarith⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.AppendingEnergyTolerance ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem exists_common_positive_fin {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ t > 0, ∀ i, t ≤ r i := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t,ht,hti⟩ := ih (fun i => r i.succ) (fun i => hr i.succ)
    refine ⟨min (r 0) t,lt_min (hr 0) ht,?_⟩
    intro i
    exact Fin.cases (min_le_left _ _) (fun j => (min_le_right _ _).trans (hti j)) i
 theorem AppendingPairData.exists_energy_tolerance
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {a δ η : ℝ} (D : AppendingPairData G u Wold a δ η)
    (hG : IsOpen G) {n : ℕ} (c : Fin n → EuclideanPlane) :
    ∃ t > 0, ∀ i (p q : EuclideanPlane → ℝ), Continuous p → Continuous q →
      ∀ (Wp : DeGiorgi.MemW1pWitness 2 p (physicalPlaneDomain G ∩ ball 0 (65*a)))
        (Wq : DeGiorgi.MemW1pWitness 2 q (physicalPlaneDomain G ∩ ball 0 (65*a))),
      (∀ z ∈ physicalPlaneDomain G ∩ ball 0 (65*a),
        ‖planePair (p z) (q z)-planePair (D.p z) (D.q z)‖ ≤ t) →
      (eLpNorm (fun z => Wp.weakGrad z-D.p_witness.weakGrad z) 2
        (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal ≤ t →
      (eLpNorm (fun z => Wq.weakGrad z-D.q_witness.weakGrad z) 2
        (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal ≤ t →
      ∃ W : DeGiorgi.MemW1pWitness 2 (fun z => D.barrier (planePair (p z) (q z)-c i))
        (physicalPlaneDomain G ∩ ball 0 (65*a)),
        (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η := by
  classical
  let U := physicalPlaneDomain G ∩ ball (0 : EuclideanPlane) (65*a)
  have hU : IsOpen U := (isOpen_physicalPlaneDomain hG).inter isOpen_ball
  have hUf : volume U ≠ (⊤ : ℝ≥0∞) :=
    ((measure_mono (inter_subset_right : U ⊆ ball 0 (65*a))).trans_lt measure_ball_lt_top).ne
  let Wx := D.p_witness.restrict hU inter_subset_left
  let Wy := D.q_witness.restrict hU inter_subset_left
  obtain ⟨C,hC⟩ := (D.barrier_compact.fderiv ℝ).exists_bound_of_continuous
    (D.barrier_smooth.continuous_fderiv (by simp))
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (D.barrier_compact.fderiv ℝ)
    (D.barrier_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (by simp)
  have hDD : ∀ x y, ‖fderiv ℝ D.barrier x-fderiv ℝ D.barrier y‖ ≤ (K : ℝ)*‖x-y‖ :=
    fun x y => by simpa only [dist_eq_norm] using hK.dist_le_mul x y
  have hdata (i : Fin n) : ∃ t > 0, ∀ (p q : EuclideanPlane → ℝ), Continuous p → Continuous q →
      ∀ (Wp : DeGiorgi.MemW1pWitness 2 p U) (Wq : DeGiorgi.MemW1pWitness 2 q U),
      (∀ z ∈ U, ‖planePair (p z) (q z)-planePair (D.p z) (D.q z)‖ ≤ t) →
      (eLpNorm (fun z => Wp.weakGrad z-Wx.weakGrad z) 2 (volume.restrict U)).toReal ≤ t →
      (eLpNorm (fun z => Wq.weakGrad z-Wy.weakGrad z) 2 (volume.restrict U)).toReal ≤ t →
      ∃ W : DeGiorgi.MemW1pWitness 2 (fun z => D.barrier (planePair (p z) (q z)-c i)) U,
        (eLpNorm W.weakGrad 2 (volume.restrict U)).toReal < η := by
    obtain ⟨V,hV⟩ := D.small_energy (c i)
    obtain ⟨hΦ,_,_,hunit,_,hD,hDD'⟩ := translatedPhysicalBarrier_data D.barrier_smooth
      D.barrier_compact D.barrier_support D.barrier_unit D.barrier_one
      (fun x => (hC x).trans (le_max_left C 0)) hDD (c i)
    exact exists_saved_barrier_energy_tolerance hU hUf D.p_continuous D.q_continuous Wx Wy
      (hΦ.of_le (by simp)) (show (0 : ℝ) ≤ 1 by norm_num) (le_max_right C 0) K.coe_nonneg
      (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hunit x).1]; exact (hunit x).2)
      hD hDD' V hV
  choose r hr hri using hdata
  obtain ⟨t,ht,htr⟩ := exists_common_positive_fin r hr
  refine ⟨t,ht,?_⟩
  intro i p q hp hq Wp Wq hclose hpE hqE
  exact hri i p q hp hq Wp Wq (fun z hz => (hclose z hz).trans (htr i))
    (hpE.trans (htr i)) (hqE.trans (htr i))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SavedSeparatingFamily ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
namespace CircleDomainRigidity
public structure SavedSeparatingFamily (G : Set Sphere) (a η : ℝ)
    (p q : EuclideanPlane → ℝ)
    (Wp : DeGiorgi.MemW1pWitness 2 p (physicalPlaneDomain G))
    (Wq : DeGiorgi.MemW1pWitness 2 q (physicalPlaneDomain G)) where
  count : ℕ
  jordan : Fin count → ℂ ≃ₜ ℂ
  curve : Fin count → Circle → ℂ
  neighborhood : Fin count → Set ℂ
  barrier : Fin count → EuclideanPlane → ℝ
  cover : {z : ℂ | (z : Sphere) ∉ G} ⊆ ⋃ i, jordanInterior (jordan i)
  inside : ∀ i, closure (jordanInterior (jordan i)) ⊆ ball 0 (64*a)
  regular : ∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (curve i) ∧ Topology.IsEmbedding (curve i) ∧
    frontier (jordanInterior (jordan i)) = range (curve i) ∧ ∀ z ∈ range (curve i), (z : Sphere) ∈ G
  open_neighborhood : ∀ i, IsOpen (neighborhood i)
  contains : ∀ i, closure (jordanInterior (jordan i)) ⊆ neighborhood i
  smooth : ∀ i, ContDiff ℝ ∞ (barrier i)
  compact : ∀ i, HasCompactSupport (barrier i)
  unit : ∀ i x, barrier i x ∈ Icc (0 : ℝ) 1
  tolerance : ℝ
  tolerance_pos : 0 < tolerance
  stable : ∀ (p' q' : EuclideanPlane → ℝ), Continuous p' → Continuous q' →
    ∀ (Wp' : DeGiorgi.MemW1pWitness 2 p' (physicalPlaneDomain G ∩ ball 0 (65*a)))
      (Wq' : DeGiorgi.MemW1pWitness 2 q' (physicalPlaneDomain G ∩ ball 0 (65*a))),
    (∀ x, ‖planePair (p' x) (q' x)-planePair (p x) (q x)‖ ≤ tolerance) →
    (eLpNorm (fun x => Wp'.weakGrad x-Wp.weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal ≤ tolerance →
    (eLpNorm (fun x => Wq'.weakGrad x-Wq.weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal ≤ tolerance →
    ∀ i,
      (∀ z ∈ neighborhood i, barrier i (planePair (p' (complexPlaneCoordinates.symm z))
        (q' (complexPlaneCoordinates.symm z))) = 1) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → 63*a ≤ ‖z‖ → ‖z‖ ≤ 65*a →
        barrier i (planePair (p' (complexPlaneCoordinates.symm z))
          (q' (complexPlaneCoordinates.symm z))) = 0) ∧
      ∃ W : DeGiorgi.MemW1pWitness 2 (fun x => barrier i (planePair (p' x) (q' x)))
        (physicalPlaneDomain G ∩ ball 0 (65*a)),
        (eLpNorm W.weakGrad 2 (volume.restrict (physicalPlaneDomain G ∩ ball 0 (65*a)))).toReal < η
 theorem AppendingPairData.exists_saved_family
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    {Wold : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)}
    {a δ η : ℝ} (D : AppendingPairData G u Wold a δ η)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ ball 0 a) :
    Nonempty (SavedSeparatingFamily G a η D.p D.q D.p_witness D.q_witness) := by
  obtain ⟨n,J,γ,b,V,hcover,hb,hJ,hγ,hV,houter,_⟩ :=
    D.exists_saved_contours hsard hsch hG hinf hTD ha hBa
  let c := fun i : Fin n => planePair (sphereFromPlaneFunction D.p (b i))
    (sphereFromPlaneFunction D.q (b i))
  obtain ⟨t,ht,henergy⟩ := D.exists_energy_tolerance hG c
  let τ := min (D.radius/8) (min (a/2) t)/2
  have hmin : 0 < min (D.radius/8) (min (a/2) t) :=
    lt_min (div_pos D.radius_pos (by norm_num)) (lt_min (half_pos ha) ht)
  have hτ : 0 < τ := half_pos hmin
  have hτr : τ < D.radius/8 := (half_lt_self hmin).trans_le
    (min_le_left _ _)
  have hτa : τ < a/2 := (half_lt_self hmin).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hτt : τ ≤ t := ((half_lt_self hmin).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))).le
  refine ⟨{
    count := n, jordan := J, curve := γ, neighborhood := V
    barrier := fun i => translatedPhysicalBarrier D.barrier (c i)
    cover := hcover, inside := hJ, regular := hγ
    open_neighborhood := fun i => (hV i).1
    contains := fun i => (hV i).2.1
    smooth := fun i => D.barrier_smooth.comp (contDiff_id.sub contDiff_const)
    compact := ?_, unit := fun i x => D.barrier_unit (x-c i)
    tolerance := τ, tolerance_pos := hτ, stable := ?_ }⟩
  · intro i
    have he : translatedPhysicalBarrier D.barrier (c i) = D.barrier ∘ Homeomorph.addRight (-c i) := by
      funext x
      change D.barrier (x-c i) = D.barrier (x+-c i)
      rw [sub_eq_add_neg]
    rw [he]
    exact D.barrier_compact.comp_homeomorph _
  · intro p q hp hq Wp Wq hclose hpE hqE i
    refine ⟨?_,?_,?_⟩
    · exact (hV i).2.2 (fun z => planePair (p (complexPlaneCoordinates.symm z)) (q (complexPlaneCoordinates.symm z)))
        (fun z _ => (hclose _).trans_lt hτr)
    · exact houter i (fun z => planePair (p (complexPlaneCoordinates.symm z)) (q (complexPlaneCoordinates.symm z)))
        (fun z _ _ _ => (hclose _).trans_lt hτa)
    · exact henergy i p q hp hq Wp Wq (fun z _ => (hclose z).trans hτt)
        (hpE.trans hτt) (hqE.trans hτt)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveTestConstruction ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public structure SavedAppendingStep {G : Set Sphere} (a : ℝ) (T : FiniteCompactTests G) (δ η : ℝ) where
  data : AppendingPairData G T.test T.witness a δ η
  saved : SavedSeparatingFamily G a η data.p data.q data.p_witness data.q_witness
public structure AppendingConstructionState (G : Set Sphere) where
  family : FiniteCompactTests G
  tolerances : List ℝ
  positive : ∀ t ∈ tolerances, 0 < t
namespace AppendingConstructionState
variable {G : Set Sphere} {a ε : ℝ}
 public def chooseStep (hsupply : FiniteAppendingSupply G a)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
    (s : AppendingConstructionState G) (n : ℕ) :
    SavedAppendingStep a s.family (recursiveTestBudget ε n s.tolerances) (1/((n:ℝ)+1)) := by
  let D := Classical.choice (hsupply s.family (recursiveTestBudget ε n s.tolerances)
    (1/((n:ℝ)+1)) (recursiveTestBudget_pos hε n s.positive) (by positivity))
  exact ⟨D,Classical.choice (D.exists_saved_family hsard hsch hG hinf hTD ha hBa)⟩
 public def next (hsupply : FiniteAppendingSupply G a)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
    (s : AppendingConstructionState G) (n : ℕ) : AppendingConstructionState G :=
  let step := s.chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε n
  { family := step.data.toTestFamily
    tolerances := step.saved.tolerance :: s.tolerances
    positive := fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact step.saved.tolerance_pos
      · exact s.positive t ht }
end AppendingConstructionState
 public def appendingStates {G : Set Sphere} {a ε : ℝ}
    (hsupply : FiniteAppendingSupply G a)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
    (T : FiniteCompactTests G) : ℕ → AppendingConstructionState G
  | 0 => ⟨T,[],fun _ ht => by simp at ht⟩
  | n+1 => (appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T n).next
      hsupply hsard hsch hG hinf hTD ha hBa hε n
 theorem appendingStates_history_length {G : Set Sphere} {a ε : ℝ}
    (hsupply : FiniteAppendingSupply G a)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
    (T : FiniteCompactTests G) (n : ℕ) :
    (appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T n).tolerances.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [appendingStates, AppendingConstructionState.next, List.length_cons] using congrArg Nat.succ ih
 theorem appendingStates_family_count {G : Set Sphere} {a ε : ℝ}
    (hsupply : FiniteAppendingSupply G a)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
    (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
    (T : FiniteCompactTests G) (n : ℕ) :
    (appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T n).family.count = T.count+2*n := by
  induction n with
  | zero => simp only [appendingStates, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    change (appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T n).family.count+2 = _
    rw [ih]
    omega
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TrackedTestSequence ===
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
 public def index (i : Fin T.count) : (n : ℕ) → Fin ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.count
  | 0 => i
  | n+1 => (index i n).succ.succ
 public def scalar (i : Fin T.count) (n : ℕ) : EuclideanPlane → ℝ :=
  ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.test ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i n)
 public def witness (i : Fin T.count) (n : ℕ) :
    DeGiorgi.MemW1pWitness 2 (scalar hsupply hsard hsch hG hinf hTD ha hBa hε T i n)
      (physicalPlaneDomain G) := ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.witness ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i n)
 theorem step_uniform (i : Fin T.count) (n : ℕ) (x : EuclideanPlane) :
    |(scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1) x-(scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n x| < recursiveTestBudget ε n ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances := by
  exact (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε n).data.old_close ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i n) x
 theorem step_gradient (i : Fin T.count) (n : ℕ) :
    (eLpNorm (fun x => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1)).weakGrad x-((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G))).toReal < recursiveTestBudget ε n ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances := by
  exact (((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).chooseStep hsupply hsard hsch hG hinf hTD ha hBa hε n).data.old_error ((index hsupply hsard hsch hG hinf hTD ha hBa hε T) i n)
 theorem scalar_continuous (i : Fin T.count) (n : ℕ) : Continuous ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n) :=
  ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.continuous _
 theorem scalar_compact (i : Fin T.count) (n : ℕ) : HasCompactSupport ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n) :=
  ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).family.compact _
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.TrackedTestLimits ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace AppendingSequence
variable {G : Set Sphere} {a ε : ℝ}
variable (hsupply : FiniteAppendingSupply G a)
  (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
  (hTD : IsTotallyDisconnected Gᶜ) (ha : 0 < a)
  (hBa : {z : ℂ | (z : Sphere) ∉ G} ⊆ Metric.ball 0 a) (hε : 0 < ε)
  (T : FiniteCompactTests G)
 public def sphereScalar (i : Fin T.count) (n : ℕ) : C(Sphere,ℝ) :=
  ⟨sphereFromPlaneFunction ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n), continuous_sphereFromPlaneFunction
    (scalar_continuous hsupply hsard hsch hG hinf hTD ha hBa hε T i n)
    (scalar_compact hsupply hsard hsch hG hinf hTD ha hBa hε T i n)⟩
 theorem exists_continuous_limit (i : Fin T.count) :
    ∃ g : C(Sphere,ℝ),
      Tendsto (sphereScalar hsupply hsard hsch hG hinf hTD ha hBa hε T i) atTop (𝓝 g) ∧
      ∀ z, |g z-sphereFromPlaneFunction (T.test i) z| ≤ ε/4 := by
  let F := sphereScalar hsupply hsard hsch hG hinf hTD ha hBa hε T i
  have hd := summable_recursive_test_budget hε (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances)
    (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive)
  have hd0 : ∀ n, 0 ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) n := fun n => (recursiveTestBudget_pos hε n ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive).le
  have hstep : ∀ n z, |F n z-F (n+1) z| ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) n := by
    intro n z
    change |sphereFromPlaneFunction ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n) z-sphereFromPlaneFunction ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1)) z| ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) n
    cases z using OnePoint.rec with
    | infty => simpa [sphereFromPlaneFunction] using hd0 n
    | coe z =>
      have hh := step_uniform hsupply hsard hsch hG hinf hTD ha hBa hε T i n
        (complexPlaneCoordinates.symm z)
      simpa only [sphereFromPlaneFunction_coe,abs_sub_comm] using hh.le
  obtain ⟨g,hg,hbound⟩ := continuous_limit_of_summable_steps F (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) hd hd0 hstep
  refine ⟨g,hg,?_⟩
  intro z
  have hb := (hbound 0 z).trans (by
    simpa only [zero_add] using tsum_recursive_test_budget_le hε
      (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances) (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive))
  change |sphereFromPlaneFunction (T.test i) z-g z| ≤ ε/4 at hb
  rwa [abs_sub_comm] at hb
 theorem exists_gradient_limit (i : Fin T.count) :
    ∃ g : Lp EuclideanPlane 2 (volume.restrict (physicalPlaneDomain G)),
      Tendsto (fun n => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad_memLp.toLp (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad)) atTop (𝓝 g) ∧
      dist ((T.witness i).weakGrad_memLp.toLp ((T.witness i).weakGrad)) g ≤ ε/4 := by
  have hd := summable_recursive_test_budget hε (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances)
    (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive)
  have hstep : ∀ n, (eLpNorm (fun x => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad x-((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1)).weakGrad x) 2
      (volume.restrict (physicalPlaneDomain G))).toReal ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) n := by
    intro n
    have he : (fun x => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad x-((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1)).weakGrad x) =
        -(fun x => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i (n+1)).weakGrad x-((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad x) := by
      funext x
      simp only [Pi.neg_apply,neg_sub]
    rw [he,eLpNorm_neg]
    exact (step_gradient hsupply hsard hsch hG hinf hTD ha hBa hε T i n).le
  obtain ⟨g,hg,hbound⟩ := lp_limit_of_summable_steps (volume.restrict (physicalPlaneDomain G))
    (fun n => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad) (fun n => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad_memLp) (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) hd hstep
  refine ⟨g,hg,?_⟩
  have hb := (hbound 0).trans (by
    simpa only [zero_add] using tsum_recursive_test_budget_le hε
      (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances) (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive))
  exact hb
end AppendingSequence
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TrackedTestBounds ===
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
 theorem finite_budget_le (n : ℕ) : ∑ j ∈ Finset.range n, (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) j ≤ ε/4 := by
  have hd := summable_recursive_test_budget hε (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances)
    (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive)
  exact (hd.sum_le_tsum (Finset.range n) (fun j _ =>
    (recursiveTestBudget_pos hε j ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) j).positive).le)).trans
    (tsum_recursive_test_budget_le hε (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).tolerances)
      (fun n => ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n).positive))
 theorem scalar_initial_error (i : Fin T.count) (n : ℕ) (x : EuclideanPlane) :
    |(scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n x-T.test i x| ≤ ε/4 := by
  have hstep (j : ℕ) : dist ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i j x) ((scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i (j+1) x) ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) j := by
    simpa only [Real.dist_eq,abs_sub_comm] using
      (step_uniform hsupply hsard hsch hG hinf hTD ha hBa hε T i j x).le
  have hh := dist_le_range_sum_of_dist_le n (fun {j} _ => hstep j)
  have hh' := hh.trans (finite_budget_le hsupply hsard hsch hG hinf hTD ha hBa hε T n)
  change |T.test i x-(scalar hsupply hsard hsch hG hinf hTD ha hBa hε T) i n x| ≤ ε/4 at hh'
  simpa only [abs_sub_comm] using hh'
 theorem gradient_norm_bound (i : Fin T.count) (n : ℕ) :
    ‖((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad_memLp.toLp (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad)‖ ≤
      ‖(T.witness i).weakGrad_memLp.toLp ((T.witness i).weakGrad)‖+ε/4 := by
  let V := fun n => ((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad_memLp.toLp (((witness hsupply hsard hsch hG hinf hTD ha hBa hε T) i n).weakGrad)
  have hstep (j : ℕ) : dist (V j) (V (j+1)) ≤ (fun n : ℕ => recursiveTestBudget ε n (AppendingConstructionState.tolerances ((appendingStates hsupply hsard hsch hG hinf hTD ha hBa hε T) n))) j := by
    rw [dist_comm,Lp.dist_edist,Lp.edist_toLp_toLp]
    exact (step_gradient hsupply hsard hsch hG hinf hTD ha hBa hε T i j).le
  have hh := (dist_le_range_sum_of_dist_le n (fun {j} _ => hstep j)).trans
    (finite_budget_le hsupply hsard hsch hG hinf hTD ha hBa hε T n)
  have hn := norm_le_norm_sub_add (V n) (V 0)
  rw [← dist_eq_norm,dist_comm] at hn
  change ‖V n‖ ≤ ‖V 0‖+ε/4
  linarith
end AppendingSequence
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Sobolev.BoundedEnergyWeakClosure ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakPartial_of_bounded_ae_pointwise_weak_limit
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (hu : ∀ n, Continuous (u n)) {C : ℝ}
    (hb : ∀ n x, ‖u n x‖ ≤ C)
    (hp : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {i : Fin 2} {g : ℕ → EuclideanPlane → ℝ}
    (hw : ∀ n, DeGiorgi.HasWeakPartialDeriv i (g n) (u n) univ)
    (G : Lp ℝ 2 (volume : Measure EuclideanPlane))
    (hG : ∀ w : Lp ℝ 2 (volume : Measure EuclideanPlane),
      Tendsto (fun n => ∫ x, g n x*w x) atTop (𝓝 (∫ x, G x*w x))) :
    DeGiorgi.HasWeakPartialDeriv i G v univ := by
  intro φ hφ hs _
  simp only [Measure.restrict_univ]
  let ψ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsψ : HasCompactSupport ψ := hs.fderiv_apply (𝕜 := ℝ) _
  have hl : Tendsto (fun n => ∫ x, u n x*ψ x) atTop (𝓝 (∫ x, v x*ψ x)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun x => C*‖ψ x‖)
    · exact fun n => (hu n).aestronglyMeasurable.mul hψ.aestronglyMeasurable
    · exact (hψ.integrable_of_hasCompactSupport hsψ).norm.const_mul C
    · exact fun n => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
    · exact hp.mono (fun x hx => hx.mul_const _)
  have hr := tendsto_pairings_with_memLp_test hG (hφ.continuous.memLp_of_hasCompactSupport hs)
  have he : (fun n => ∫ x, u n x*ψ x) = (fun n => -(∫ x, g n x*φ x)) := by
    funext n
    simpa only [Measure.restrict_univ] using hw n φ hφ hs (subset_univ _)
  rw [he] at hl
  exact tendsto_nhds_unique hl hr.neg
 theorem exists_bounded_energy_weak_gradient
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (W : ℕ → EuclideanPlane → EuclideanPlane)
    (hWL : ∀ n, MemLp (W n) 2 volume)
    (hW : ∀ n, DeGiorgi.HasWeakGrad (W n) (u n) univ)
    (hu : ∀ n, Continuous (u n)) {C : ℝ} (hb : ∀ n x, ‖u n x‖ ≤ C)
    (hp : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {B : ℝ} (hB : ∀ n, (∫ x, ‖W n x‖^2) ≤ B) :
    ∃ g : EuclideanPlane → EuclideanPlane,
      MemLp g 2 volume ∧ DeGiorgi.HasWeakGrad g v univ ∧ (∫ x, ‖g x‖^2) ≤ B := by
  let u₀ := fun n x => W n x (0 : Fin 2)
  let u₁ := fun n x => W n x (1 : Fin 2)
  have hm₀ (n : ℕ) : MemLp (u₀ n) 2 volume := by
    exact memLp_piLp_iff.mp (hWL n) 0
  have hm₁ (n : ℕ) : MemLp (u₁ n) 2 volume := by
    exact memLp_piLp_iff.mp (hWL n) 1
  have he (n : ℕ) : (∫ x, u₀ n x^2+u₁ n x^2) ≤ B := by
    simpa only [plane_norm_sq] using hB n
  have hn (n : ℕ) : ‖(hm₀ n).toLp (u₀ n)‖ ≤ B+1 ∧ ‖(hm₁ n).toLp (u₁ n)‖ ≤ B+1 := by
    have h0 : ‖(hm₀ n).toLp (u₀ n)‖^2 = ∫ x, u₀ n x^2 := by
      rw [Lp.norm_toLp,integral_sq_eq_eLpNorm_toReal_sq (hm₀ n)]
    have h1 : ‖(hm₁ n).toLp (u₁ n)‖^2 = ∫ x, u₁ n x^2 := by
      rw [Lp.norm_toLp,integral_sq_eq_eLpNorm_toReal_sq (hm₁ n)]
    have hh := he n
    rw [integral_add (hm₀ n).integrable_sq (hm₁ n).integrable_sq,← h0,← h1] at hh
    constructor <;> nlinarith [sq_nonneg (‖(hm₀ n).toLp (u₀ n)‖-1),
      sq_nonneg (‖(hm₁ n).toLp (u₁ n)‖-1),sq_nonneg ‖(hm₀ n).toLp (u₀ n)‖,
      sq_nonneg ‖(hm₁ n).toLp (u₁ n)‖]
  obtain ⟨G₀,_,s,hs,h0⟩ := exists_L2_weak_subsequence volume u₀ hm₀ (B+1) (fun n => (hn n).1)
  obtain ⟨G₁,_,t,ht,h1⟩ := exists_L2_weak_subsequence volume (u₁ ∘ s)
    (fun n => hm₁ (s n)) (B+1) (fun n => (hn (s n)).2)
  let σ := s ∘ t
  have hσ : StrictMono σ := hs.comp ht
  have h0' (w : Lp ℝ 2 (volume : Measure EuclideanPlane)) := (h0 w).comp ht.tendsto_atTop
  let g : EuclideanPlane → EuclideanPlane := fun x => planePair (G₀ x) (G₁ x)
  refine ⟨g,?_,?_,?_⟩
  · apply memLp_piLp_iff.mpr
    intro i
    fin_cases i
    · change MemLp (fun x => planePair (G₀ x) (G₁ x) 0) 2 volume
      simpa only [planePair_zero] using Lp.memLp G₀
    · change MemLp (fun x => planePair (G₀ x) (G₁ x) 1) 2 volume
      simpa only [planePair_one] using Lp.memLp G₁
  · intro i
    fin_cases i
    · change DeGiorgi.HasWeakPartialDeriv 0 (fun x => planePair (G₀ x) (G₁ x) 0) v univ
      simpa only [planePair_zero] using weakPartial_of_bounded_ae_pointwise_weak_limit (fun n => hu (σ n))
        (fun n => hb (σ n)) (hp.mono (fun _ hx => hx.comp hσ.tendsto_atTop))
        (fun n => hW (σ n) 0) G₀ h0'
    · change DeGiorgi.HasWeakPartialDeriv 1 (fun x => planePair (G₀ x) (G₁ x) 1) v univ
      simpa only [planePair_one] using weakPartial_of_bounded_ae_pointwise_weak_limit (fun n => hu (σ n))
        (fun n => hb (σ n)) (hp.mono (fun _ hx => hx.comp hσ.tendsto_atTop))
        (fun n => hW (σ n) 1) G₁ h1
  · have hh := paired_L2_energy_le (fun n => hm₀ (σ n)) (fun n => hm₁ (σ n)) G₀ G₁
      (ε := fun _ => 0) tendsto_const_nhds
      (Eventually.of_forall (fun n => by simpa only [add_zero] using he (σ n)))
      (h0' G₀) (h1 G₁)
    simpa only [g,plane_norm_sq,planePair_zero,planePair_one] using hh
 theorem exists_bounded_energy_weak_closure
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (W : ∀ n, DeGiorgi.MemW1pWitness 2 (u n) univ)
    (hu : ∀ n, Continuous (u n)) {C : ℝ} (hb : ∀ n x, ‖u n x‖ ≤ C)
    (hp : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {B : ℝ} (hB : ∀ n, (∫ x, ‖(W n).weakGrad x‖^2) ≤ B) :
    ∃ g : EuclideanPlane → EuclideanPlane,
      MemLp g 2 volume ∧ DeGiorgi.HasWeakGrad g v univ ∧ (∫ x, ‖g x‖^2) ≤ B := by
  exact exists_bounded_energy_weak_gradient (fun n => (W n).weakGrad)
    (fun n => by simpa only [Measure.restrict_univ] using (W n).weakGrad_memLp)
    (fun n => (W n).isWeakGrad) hu hb hp hB
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.StrongWeakPartialLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem weakPartial_of_bounded_pointwise_strong_limit
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (hu : ∀ n, ContinuousOn (u n) U)
    {C : ℝ} (hb : ∀ n x, x ∈ U → ‖u n x‖ ≤ C)
    (hp : ∀ x ∈ U, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {i : Fin 2} {g : ℕ → EuclideanPlane → ℝ}
    (hg : ∀ n, MemLp (g n) 2 (volume.restrict U))
    (hweak : ∀ n, DeGiorgi.HasWeakPartialDeriv i (g n) (u n) U)
    (G : Lp ℝ 2 (volume.restrict U))
    (hG : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 G)) :
    DeGiorgi.HasWeakPartialDeriv i G v U := by
  intro φ hφ hs hsub
  let ψ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsψ : HasCompactSupport ψ := hs.fderiv_apply (𝕜 := ℝ) _
  have hleft : Tendsto (fun n => ∫ x in U, u n x*ψ x) atTop
      (𝓝 (∫ x in U, v x*ψ x)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun x => C*‖ψ x‖)
    · intro n
      exact ((hu n).aestronglyMeasurable hU.measurableSet).mul hψ.aestronglyMeasurable
    · exact ((hψ.integrable_of_hasCompactSupport hsψ).restrict (s := U)).norm.const_mul C
    · intro n
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n x hx) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact (hp x hx).mul_const _
  have hφL : MemLp φ 2 (volume.restrict U) :=
    (hφ.continuous.memLp_of_hasCompactSupport hs).restrict U
  have hpair (n : ℕ) : inner ℝ ((hg n).toLp (g n)) (hφL.toLp φ) =
      ∫ x in U, g n x*φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hg n).coeFn_toLp,hφL.coeFn_toLp] with x hx hy
    simp only [Real.inner_apply,hx,hy]
  have hpairG : inner ℝ G (hφL.toLp φ) = ∫ x in U, G x*φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφL.coeFn_toLp] with x hx
    simp only [Real.inner_apply,hx]
  have hright := hG.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφL.toLp φ))
  simp only [hpair,hpairG] at hright
  have he : (fun n => ∫ x in U, u n x*ψ x) =
      (fun n => -(∫ x in U, g n x*φ x)) := funext fun n => hweak n φ hφ hs hsub
  rw [he] at hleft
  exact tendsto_nhds_unique hleft hright.neg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.StrongGradientEnergyLimit ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem energy_limit_of_strong_cauchy_partials
    {U : Set EuclideanPlane} (hU : IsOpen U)
    {u : ℕ → EuclideanPlane → ℝ} {v : EuclideanPlane → ℝ}
    (hv : MemLp v 2 (volume.restrict U))
    (hu : ∀ n, ContinuousOn (u n) U)
    {C : ℝ} (hb : ∀ n x, x ∈ U → ‖u n x‖ ≤ C)
    (hp : ∀ x ∈ U, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (g : Fin 2 → ℕ → EuclideanPlane → ℝ)
    (hg : ∀ i n, MemLp (g i n) 2 (volume.restrict U))
    (hw : ∀ i n, DeGiorgi.HasWeakPartialDeriv i (g i n) (u n) U)
    (hc : ∀ i, CauchySeq (fun n => (hg i n).toLp (g i n)))
    {B : ℝ} (he : Tendsto (fun n => ∫ x in U, g 0 n x^2+g 1 n x^2) atTop (𝓝 B)) :
    ∃ W : DeGiorgi.MemW1pWitness 2 v U,
      (∫ x in U, W.weakGrad x 0^2+W.weakGrad x 1^2) = B := by
  choose G hG using fun i => cauchySeq_tendsto_of_complete (hc i)
  let W : DeGiorgi.MemW1pWitness 2 v U := {
    memLp := hv
    weakGrad := fun x => WithLp.toLp 2 (fun i => G i x)
    weakGrad_component_memLp := fun i => Lp.memLp (G i)
    isWeakGrad := fun i => weakPartial_of_bounded_pointwise_strong_limit hU hu hb hp
      (hg i) (hw i) (G i) (hG i) }
  have ht (i : Fin 2) : Tendsto (fun n => ∫ x in U, g i n x^2) atTop
      (𝓝 (∫ x in U, G i x^2)) := by
    apply integral_sq_tendsto_of_L2 (hg i) (Lp.memLp (G i))
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (g i) (hg i) (G i) (Lp.memLp (G i))).mp
    simpa only [Lp.toLp_coeFn] using hG i
  have ht' := (ht 0).add (ht 1)
  simp only [← integral_add (hg 0 _).integrable_sq (hg 1 _).integrable_sq,
    ← integral_add (Lp.memLp (G 0)).integrable_sq (Lp.memLp (G 1)).integrable_sq] at ht'
  exact ⟨W, tendsto_nhds_unique ht' he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PairedEnergyCauchy ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
 theorem integral_sq_sub_eq_Lp_dist_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x-g x)^2 ∂μ) = dist (hf.toLp f) (hg.toLp g)^2 := by
  rw [Lp.dist_edist,Lp.edist_toLp_toLp]
  exact integral_sq_eq_eLpNorm_toReal_sq (hf.sub hg)
 theorem cauchy_partials_of_paired_energy_isometry
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (f : Fin 2 → ℕ → X → ℝ) (g : Fin 2 → ℕ → Y → ℝ)
    (hf : ∀ i n, MemLp (f i n) 2 μ) (hg : ∀ i n, MemLp (g i n) 2 ν)
    (hc : ∀ i, CauchySeq (fun n => (hf i n).toLp (f i n)))
    (he : ∀ m n,
      (∫ y, (g 0 m y-g 0 n y)^2+(g 1 m y-g 1 n y)^2 ∂ν) =
      ∫ x, (f 0 m x-f 0 n x)^2+(f 1 m x-f 1 n x)^2 ∂μ) :
    ∀ i, CauchySeq (fun n => (hg i n).toLp (g i n)) := by
  intro i
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := Metric.cauchySeq_iff.mp (hc 0) (ε/2) (half_pos hε)
  obtain ⟨N₁,hN₁⟩ := Metric.cauchySeq_iff.mp (hc 1) (ε/2) (half_pos hε)
  refine ⟨max N₀ N₁,?_⟩
  intro m hm n hn
  have h₀ := hN₀ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h₁ := hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have h := he m n
  have hig (j : Fin 2) : Integrable (fun y => (g j m y-g j n y)^2) ν :=
    ((hg j m).sub (hg j n)).integrable_sq
  have hif (j : Fin 2) : Integrable (fun x => (f j m x-f j n x)^2) μ :=
    ((hf j m).sub (hf j n)).integrable_sq
  rw [integral_add (hig 0) (hig 1), integral_add (hif 0) (hif 1),
    integral_sq_sub_eq_Lp_dist_sq (hg 0 m) (hg 0 n),
    integral_sq_sub_eq_Lp_dist_sq (hg 1 m) (hg 1 n),
    integral_sq_sub_eq_Lp_dist_sq (hf 0 m) (hf 0 n),
    integral_sq_sub_eq_Lp_dist_sq (hf 1 m) (hf 1 n)] at h
  have hb₀ := dist_nonneg (x := (hf 0 m).toLp (f 0 m)) (y := (hf 0 n).toLp (f 0 n))
  have hb₁ := dist_nonneg (x := (hf 1 m).toLp (f 1 m)) (y := (hf 1 n).toLp (f 1 n))
  have ht₀ := dist_nonneg (x := (hg 0 m).toLp (g 0 m)) (y := (hg 0 n).toLp (g 0 n))
  have ht₁ := dist_nonneg (x := (hg 1 m).toLp (g 1 m)) (y := (hg 1 n).toLp (g 1 n))
  have hf₀ := (sq_lt_sq₀ hb₀ (half_pos hε).le).mpr h₀
  have hf₁ := (sq_lt_sq₀ hb₁ (half_pos hε).le).mpr h₁
  have hsmall : dist ((hf 0 m).toLp (f 0 m)) ((hf 0 n).toLp (f 0 n))^2+
      dist ((hf 1 m).toLp (f 1 m)) ((hf 1 n).toLp (f 1 n))^2 < ε^2 := by
    nlinarith only [hf₀,hf₁,sq_pos_of_pos hε]
  have hs := h.trans_lt hsmall
  fin_cases i
  · change dist ((hg 0 m).toLp (g 0 m)) ((hg 0 n).toLp (g 0 n)) < ε
    exact (sq_lt_sq₀ ht₀ hε.le).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hs)
  · change dist ((hg 1 m).toLp (g 1 m)) ((hg 1 n).toLp (g 1 n)) < ε
    exact (sq_lt_sq₀ ht₁ hε.le).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hs)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothTransportDifferenceEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem smooth_transport_difference_energy
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hf : IsConformalOn f U) {u v : EuclideanPlane → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (physicalPlaneDomain U))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (physicalPlaneDomain U))
    (hgu : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain U)))
    (hgv : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
      2 (volume.restrict (physicalPlaneDomain U))) :
    (∫ x in physicalPlaneDomain V,
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 0 1)-
        fderiv ℝ (planeInverseTransport fi v) x (EuclideanSpace.single 0 1))^2+
      (fderiv ℝ (planeInverseTransport fi u) x (EuclideanSpace.single 1 1)-
        fderiv ℝ (planeInverseTransport fi v) x (EuclideanSpace.single 1 1))^2) =
    ∫ x in physicalPlaneDomain U,
      (fderiv ℝ u x (EuclideanSpace.single 0 1)-fderiv ℝ v x (EuclideanSpace.single 0 1))^2+
      (fderiv ℝ u x (EuclideanSpace.single 1 1)-fderiv ℝ v x (EuclideanSpace.single 1 1))^2 := by
  have hPU := isOpen_physicalPlaneDomain hU
  have hPV := isOpen_physicalPlaneDomain hV
  have hdu (x) (hx : x ∈ physicalPlaneDomain U) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hPU.mem_nhds hx)).differentiableAt (by norm_num)
  have hdv (x) (hx : x ∈ physicalPlaneDomain U) : DifferentiableAt ℝ v x :=
    (hv.contDiffAt (hPU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgs (i : Fin 2) : MemLp (fun x => fderiv ℝ (fun x => u x-v x) x
      (EuclideanSpace.single i 1)) 2 (volume.restrict (physicalPlaneDomain U)) := by
    apply MemLp.ae_eq (hf_Lp := (hgu i).sub (hgv i))
    filter_upwards [ae_restrict_mem hPU.measurableSet] with x hx
    simp only [Pi.sub_apply,fderiv_fun_sub (hdu x hx) (hdv x hx),sub_apply]
  have hs := smooth_plane_energy_transport heq hU hV hinf hfix hf (hu.sub hv) hgs
  have htu := (smooth_plane_energy_transport heq hU hV hinf hfix hf hu hgu).1
  have htv := (smooth_plane_energy_transport heq hU hV hinf hfix hf hv hgv).1
  have hsub : planeInverseTransport fi (fun x => u x-v x) =
      (fun x => planeInverseTransport fi u x-planeInverseTransport fi v x) := rfl
  rw [hsub] at hs
  calc
    _ = ∫ x in physicalPlaneDomain V,
        (fderiv ℝ (fun x => planeInverseTransport fi u x-planeInverseTransport fi v x) x
          (EuclideanSpace.single 0 1))^2+
        (fderiv ℝ (fun x => planeInverseTransport fi u x-planeInverseTransport fi v x) x
          (EuclideanSpace.single 1 1))^2 := by
      apply setIntegral_congr_fun hPV.measurableSet
      intro x hx
      have h₀ := (htu.contDiffAt (hPV.mem_nhds hx)).differentiableAt (by norm_num)
      have h₁ := (htv.contDiffAt (hPV.mem_nhds hx)).differentiableAt (by norm_num)
      simp only [fderiv_fun_sub h₀ h₁,sub_apply]
    _ = _ := hs.2.2
    _ = _ := by
      apply setIntegral_congr_fun hPU.measurableSet
      intro x hx
      simp only [fderiv_fun_sub (hdu x hx) (hdv x hx),sub_apply]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ConformalSobolevEnergyIdentity ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem sobolev_conformal_energy_identity
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (hf : IsConformalOn f U) {u v : EuclideanPlane → ℝ}
    (hu : Continuous u) (hs : HasCompactSupport u)
    (H : DeGiorgi.MemW1pWitness 2 u univ)
    (hv : EqOn v (planeInverseTransport fi u) (physicalPlaneDomain V))
    (hL : MemLp v 2 (volume.restrict (physicalPlaneDomain V))) :
    ∃ K : DeGiorgi.MemW1pWitness 2 v (physicalPlaneDomain V),
      (∫ x in physicalPlaneDomain V, K.weakGrad x 0^2+K.weakGrad x 1^2) =
        ∫ x in physicalPlaneDomain U, H.weakGrad x 0^2+H.weakGrad x 1^2 := by
  have huL : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using H.memLp
  let a := planarMollification u
  let b := fun n => planeInverseTransport fi (a n)
  have ha (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) :=
    planarMollification_smooth (huL.locallyIntegrable (by norm_num)) n
  let d := fun (i : Fin 2) n x => fderiv ℝ (a n) x (EuclideanSpace.single i 1)
  let e := fun (i : Fin 2) n x => fderiv ℝ (b n) x (EuclideanSpace.single i 1)
  have hd (i : Fin 2) (n : ℕ) : MemLp (d i n) 2
      (volume.restrict (physicalPlaneDomain U)) :=
    (planarMollification_partial_memLp H hs n i).restrict _
  have ht (n : ℕ) := smooth_plane_energy_transport heq hU hV hinf hfix hf
    (ha n).contDiffOn (fun i => hd i n)
  have he (i : Fin 2) (n : ℕ) : MemLp (e i n) 2
      (volume.restrict (physicalPlaneDomain V)) := (ht n).2.1 i
  have hdc (i : Fin 2) : CauchySeq (fun n => (hd i n).toLp (d i n)) := by
    have hg : MemLp (fun x => H.weakGrad x i) 2 (volume.restrict (physicalPlaneDomain U)) := by
      simpa only [Measure.restrict_univ] using (H.weakGrad_component_memLp i).restrict (physicalPlaneDomain U)
    have hl : Tendsto (fun n => eLpNorm (fun x => d i n x-H.weakGrad x i) 2
        (volume.restrict (physicalPlaneDomain U))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (planarMollification_tendsto_gradient_L2 H i)
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (d i) (hd i)
      (fun x => H.weakGrad x i) hg).mpr hl).cauchySeq
  have hec := cauchy_partials_of_paired_energy_isometry d e hd he hdc (fun m n =>
    smooth_transport_difference_energy heq hU hV hinf hfix hf (ha m).contDiffOn
      (ha n).contDiffOn (fun i => hd i m) (fun i => hd i n))
  obtain ⟨C,hC⟩ := hu.bounded_above_of_compact_support hs
  have hunit (x : EuclideanPlane) : u x ∈ Icc (-C) C :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x)
  have hb (n : ℕ) (x : EuclideanPlane) (_hx : x ∈ physicalPlaneDomain V) : ‖b n x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (planarMollification_mem_Icc hu.aestronglyMeasurable hunit n _)
  have hp (x : EuclideanPlane) (hx : x ∈ physicalPlaneDomain V) :
      Tendsto (fun n => b n x) atTop (𝓝 (v x)) := by
    rw [hv hx]
    exact planarMollification_tendsto_of_continuous hu _
  apply energy_limit_of_strong_cauchy_partials (isOpen_physicalPlaneDomain hV) hL
    (fun n => (ht n).1.continuousOn) hb hp e he
    (fun i n => weakPartial_of_smooth_on (isOpen_physicalPlaneDomain hV) (ht n).1 i) hec
  convert planarMollification_energy_tendsto H hs (physicalPlaneDomain U) using 1
  funext n
  exact (ht n).2.2
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactScalarCircleModelData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public structure CompactScalarCircleModel (G : Set Sphere) {m : ℕ}
    (u : Fin m → EuclideanPlane → ℝ) where
  function : ℂ → ℂ
  normalized : IsPrincipalNormalized (extendAtInfinity function)
  conformal : IsConformalEquivalence (extendAtInfinity function) G (extendAtInfinity function '' G)
  circle : IsCircleDomain (extendAtInfinity function '' G)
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
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactScalarModelFromCircle ===
section
open Set Function Filter MeasureTheory Bornology
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 namespace CompactScalarCircleModel
 variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem scalar_compact (M : CompactScalarCircleModel G u)
    (hinf : OnePoint.infty ∈ G) (hs : ∀ i, HasCompactSupport (u i)) (i : Fin m) :
    HasCompactSupport (fun x => sphereFromPlaneFunction (u i) (M.projection (planeSphere x))) := by
  have hp : M.projection OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using M.projection_inverse _ hinf
  have ht := M.projection_continuous.tendsto OnePoint.infty
  rw [hp] at ht
  have hz₀ : ∀ᶠ p in 𝓝 (OnePoint.infty : Sphere), sphereFromPlaneFunction (u i) p = 0 := by
    let K := complexPlaneCoordinates '' tsupport (u i)
    have hK : IsCompact K := (hs i).isCompact.image complexPlaneCoordinates.continuous
    have hN : (((↑) : ℂ → Sphere) '' K)ᶜ ∈ 𝓝 (OnePoint.infty : Sphere) :=
      (OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩).mem_nhds
        OnePoint.infty_notMem_image_coe
    filter_upwards [hN] with p hp
    cases p using OnePoint.rec with
    | infty => simp [sphereFromPlaneFunction]
    | coe z =>
      rw [sphereFromPlaneFunction_coe]
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hp ⟨z, ⟨complexPlaneCoordinates.symm z, hz,
        complexPlaneCoordinates.apply_symm_apply z⟩, rfl⟩
  have hz := ht.eventually hz₀
  have hC : HasCompactSupport (fun z : ℂ => sphereFromPlaneFunction (u i) (M.projection z)) := by
    rw [hasCompactSupport_iff_eventuallyEq]
    exact OnePoint.tendsto_coe_infty.eventually hz
  exact hC.comp_homeomorph complexPlaneCoordinates.toHomeomorph
 public def toCompactScalarModel (M : CompactScalarCircleModel G u)
    (hinf : OnePoint.infty ∈ G) (hs : ∀ i, HasCompactSupport (u i))
    (b : ℂ) (hb : HasPrincipalCoefficient M.function b) : CompactScalarModel G u where
  function := M.function
  coefficient := b
  coefficient_limit := hb
  conformal := M.conformal
  roundDomain := extendAtInfinity M.function '' G
  round_circle := M.circle
  deformation := Homeomorph.refl ℂ
  image_eq := by
    have he : ((Homeomorph.refl ℂ).onePointCongr : Sphere → Sphere) = id := by
      funext p
      cases p using OnePoint.rec <;> rfl
    rw [he, image_id]
  projection := M.projection
  projection_continuous := M.projection_continuous
  projection_inverse := M.projection_inverse
  projection_outside := M.projection_outside
  projection_component := M.projection_component
  witness := M.witness
  gradient_zero := M.gradient_zero
  scalar_compact := M.scalar_compact hinf hs
 end CompactScalarCircleModel
 theorem CompactScalarCircleModel.exists_coefficient
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (M : CompactScalarCircleModel G u) (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) :
    ∃ b : ℂ, HasPrincipalCoefficient M.function b := by
  have hm : ∀ᶠ z : ℂ in cobounded ℂ, (z : Sphere) ∈ G := by
    have ht : Tendsto (fun z : ℂ => (z : Sphere)) (cobounded ℂ) (𝓝 OnePoint.infty) := by
      simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
        (OnePoint.tendsto_coe_infty : Tendsto (fun z : ℂ => (z : Sphere)) _ _)
    exact ht.eventually (hG.mem_nhds hinf)
  apply exists_principal_coefficient
  · exact hm.mono fun z hz => finite_differentiable_of_sphere_conformal (M.conformal.1 _ hz)
  · simpa only [extendAtInfinity_coe, finiteCoord_coe] using M.normalized.2
 theorem nonempty_compactScalarModel_of_circle
    {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hs : ∀ i, HasCompactSupport (u i))
    (hM : Nonempty (CompactScalarCircleModel G u)) : Nonempty (CompactScalarModel G u) := by
  obtain ⟨M⟩ := hM
  obtain ⟨b, hb⟩ := M.exists_coefficient hG hinf
  exact ⟨M.toCompactScalarModel hinf hs b hb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ScalarModelExactEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
namespace CompactScalarCircleModel
variable {G : Set Sphere} {m : ℕ} {u : Fin m → EuclideanPlane → ℝ}
 theorem scalar_energy_eq (M : CompactScalarCircleModel G u)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (hu : ∀ i, Continuous (u i)) (hs : ∀ i, HasCompactSupport (u i))
    (W : ∀ i, DeGiorgi.MemW1pWitness 2 (u i) (physicalPlaneDomain G)) (i : Fin m) :
    (∫ x, ‖(M.witness i).weakGrad x‖^2) =
      ∫ x in physicalPlaneDomain G, ‖(W i).weakGrad x‖^2 := by
  let A := fun x => sphereFromPlaneFunction (u i) (M.projection (planeSphere x))
  have huc : Continuous (sphereFromPlaneFunction (u i)) := continuousOn_univ.mp
    (sphereFromPlaneFunction_continuousOn isOpen_univ (hu i).continuousOn
      (hs i).isCompact (fun x hx => image_eq_zero_of_notMem_tsupport hx))
  have hA : Continuous A := (huc.comp M.projection_continuous).comp continuous_planeSphere
  have hsA : HasCompactSupport A := M.scalar_compact hinf hs i
  obtain ⟨hfc,hmap,fi,hfic,hfimap,hl,hr⟩ := M.conformal
  have heq : IsSmoothSphereEquivalence fi (extendAtInfinity M.function)
      (extendAtInfinity M.function '' G) G :=
    ⟨fun p hp => hfic.isSmoothSphereAt M.circle.1 hp,hfimap,
      fun p hp => hfc.isSmoothSphereAt hG hp,hmap,hr,hl⟩
  have hfix : fi OnePoint.infty = OnePoint.infty := by
    simpa only [extendAtInfinity_infty] using hl _ hinf
  have hpull : EqOn (u i) (planeInverseTransport (extendAtInfinity M.function) A)
      (physicalPlaneDomain G) := by
    intro x hx
    rw [planeInverseTransport_extendAtInfinity]
    simp only [planeSphere,extendAtInfinity_coe,sphereFromPlaneFunction_coe]
    change u i x = sphereFromPlaneFunction (u i)
      (M.projection (planeSphere (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x)))))
    have he : planeSphere (complexPlaneCoordinates.symm (M.function (complexPlaneCoordinates x))) =
        extendAtInfinity M.function (planeSphere x) := by
      simp only [planeSphere,complexPlaneCoordinates.apply_symm_apply,extendAtInfinity_coe]
    rw [he,M.projection_inverse _ hx]
    simp only [planeSphere,sphereFromPlaneFunction_coe,complexPlaneCoordinates.symm_apply_apply]
  obtain ⟨K,hK⟩ := sobolev_conformal_energy_identity heq M.circle.1 hG
    ⟨_,hinf,rfl⟩ hfix hfic hA hsA (M.witness i) hpull (W i).memLp
  have hsource : (∫ x in physicalPlaneDomain G, ‖K.weakGrad x‖^2) =
      ∫ x in physicalPlaneDomain G, ‖(W i).weakGrad x‖^2 := by
    apply integral_congr_ae
    exact (K.ae_eq (isOpen_physicalPlaneDomain hG) (W i)).mono
      (fun _ he => congrArg (fun v : EuclideanPlane => ‖v‖^2) he)
  have hzero : ∀ᵐ x ∂volume, x ∉ physicalPlaneDomain (extendAtInfinity M.function '' G) →
      ‖(M.witness i).weakGrad x‖^2 = 0 := by
    filter_upwards [M.gradient_zero i 0,M.gradient_zero i 1] with x h0 h1 hx
    rw [plane_norm_sq,h0 hx,h1 hx]
    norm_num
  calc
    _ = ∫ x in physicalPlaneDomain (extendAtInfinity M.function '' G),
        ‖(M.witness i).weakGrad x‖^2 := (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
    _ = ∫ x in physicalPlaneDomain G, ‖K.weakGrad x‖^2 := by
      simpa only [plane_norm_sq] using hK.symm
    _ = _ := hsource
end CompactScalarCircleModel
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedEndsHomeomorph ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MatchedConformalEnds
variable {G : Set Sphere} {f : Sphere → Sphere} (D : MatchedConformalEnds G f)
 theorem projection_surjective (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G)) (hTD : IsTotallyDisconnected Gᶜ) :
    Surjective (D.projection hG hf) := by
  have hP := D.projection_continuous hG hf hTD
  intro q
  by_cases hq : q ∈ G
  · exact ⟨f q,D.projection_on_image hG hf hq⟩
  · obtain ⟨b,p,hp,hsource,htarget,_⟩ := corresponding_target_end_of_source hG hf.1
      hf.bijOn.injOn D.cores D.disks D.strict D.cover D.disjoint D.complement D.boundary D.side hq
    have hcaps (n : ℕ) : D.projection hG hf p ∈ closedTerminalCap ((D.cores n).disk (b n)) := by
      apply inverse_projection_matched_cap hG hP
        (fun x hx => D.projection_on_image hG hf hx)
        (fun y hy => D.projection_outside hG hf hy)
        ((D.cores n).disk (b n)) (D.disks n (b n)) (D.front_source n (b n))
        (D.boundary n (b n)) (D.side n (b n))
      exact mem_image_of_mem _ (mem_iInter.mp (htarget ▸ mem_connectedComponentIn hp) n)
    have hmem : D.projection hG hf p ∈ connectedComponentIn Gᶜ q := by
      rw [hsource]
      exact mem_iInter.mpr hcaps
    have hsingle := (hTD _ (connectedComponentIn_subset Gᶜ q)
      isPreconnected_connectedComponentIn).eq_singleton_of_mem (mem_connectedComponentIn hq)
    exact ⟨p,by simpa only [hsingle,mem_singleton_iff] using hmem⟩
 theorem projection_injective (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hTD : IsTotallyDisconnected Gᶜ) (hT : IsTotallyDisconnected (f '' G)ᶜ) :
    Injective (D.projection hG hf) := by
  have hP := D.projection_continuous hG hf hTD
  intro x y hxy
  by_cases hx : x ∈ f '' G
  · obtain ⟨z,hz,rfl⟩ := hx
    have hyz : D.projection hG hf y = z := hxy.symm.trans (D.projection_on_image hG hf hz)
    exact ((inverse_projection_fiber_on_domain
      (fun z hz => D.projection_on_image hG hf hz)
      (fun p hp => D.projection_outside hG hf hp) hz).mp hyz).symm
  · have hfiber := inverse_projection_component_eq_fiber hG hTD hf.1 hf.bijOn.injOn hP
      (fun z hz => D.projection_on_image hG hf hz)
      (fun p hp => D.projection_outside hG hf hp)
      D.cores D.disks D.strict D.cover D.disjoint D.complement D.boundary D.side hx
    have hy : y ∈ connectedComponentIn (f '' G)ᶜ x := by
      rw [hfiber]
      exact hxy.symm
    exact hT _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn hx) hy
 include D in
 theorem exists_homeomorph_extension (hG : IsOpen G)
    (hf : IsConformalEquivalence f G (f '' G))
    (hTD : IsTotallyDisconnected Gᶜ) (hT : IsTotallyDisconnected (f '' G)ᶜ) :
    ∃ H : Sphere ≃ₜ Sphere, ∀ x ∈ G, H x = f x := by
  let e : Sphere ≃ Sphere := Equiv.ofBijective (D.projection hG hf)
    ⟨D.projection_injective hG hf hTD hT,D.projection_surjective hG hf hTD⟩
  have hc : Continuous e := D.projection_continuous hG hf hTD
  let H := e.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  refine ⟨H.symm,?_⟩
  intro x hx
  apply H.injective
  rw [H.apply_symm_apply]
  change x = D.projection hG hf (f x)
  exact (D.projection_on_image hG hf hx).symm
end MatchedConformalEnds
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.BarrierCollapse ===
section
open MeasureTheory Set Filter
open scoped Topology
namespace CircleDomainRigidity
public def HasVanishingRectangleBarriers (a b : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ v : ℕ → ℝ → ℝ → ℝ,
    (∀ n, Integrable (fun p : ℝ × ℝ => deriv (v n p.1) p.2 ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-L) L)))) ∧
    (∀ n, ∀ᵐ y ∂volume.restrict (Ioc a b),
      AbsolutelyContinuousOnInterval (v n y) (-L) L ∧ v n y (-L) = 0 ∧
        ∃ c ∈ Icc (-L) L, v n y c = 1) ∧
    Tendsto (fun n => ∫ p : ℝ × ℝ, deriv (v n p.1) p.2 ^ 2
      ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-L) L))))
      atTop (𝓝 0)
theorem eq_of_vanishing_rectangle_barriers {a b : ℝ} (hab : a ≤ b)
    (hbar : HasVanishingRectangleBarriers a b) : a = b := by
  obtain ⟨L, hL, v, hEnergy, hSlices, hlimit⟩ := hbar
  have hbound : (b - a) / (2 * L) ≤ 0 :=
    ge_of_tendsto hlimit (Filter.Eventually.of_forall (fun n =>
      integrated_line_payment_of_absolutelyContinuous hL hab (hEnergy n) (hSlices n)))
  have hlength : b - a ≤ 0 := by
    simpa using (div_le_iff₀ (mul_pos (by norm_num) hL)).mp hbound
  linarith
theorem subsingleton_of_vanishing_projection_barriers {K : Set ℂ}
    (hcompact : IsCompact K) (hconnected : IsConnected K)
    (hre : HasVanishingRectangleBarriers
      (sInf (Complex.re '' K)) (sSup (Complex.re '' K)))
    (him : HasVanishingRectangleBarriers
      (sInf (Complex.im '' K)) (sSup (Complex.im '' K))) :
    K.Subsingleton := by
  have hReInterval : Complex.re '' K =
      Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    eq_Icc_of_connected_compact
      (hconnected.image Complex.re Complex.continuous_re.continuousOn)
      (hcompact.image Complex.continuous_re)
  have hImInterval : Complex.im '' K =
      Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    eq_Icc_of_connected_compact
      (hconnected.image Complex.im Complex.continuous_im.continuousOn)
      (hcompact.image Complex.continuous_im)
  have hReNonempty :
      (Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K))).Nonempty :=
    hReInterval ▸ hconnected.nonempty.image Complex.re
  have hImNonempty :
      (Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K))).Nonempty :=
    hImInterval ▸ hconnected.nonempty.image Complex.im
  have hReEq := eq_of_vanishing_rectangle_barriers (nonempty_Icc.mp hReNonempty) hre
  have hImEq := eq_of_vanishing_rectangle_barriers (nonempty_Icc.mp hImNonempty) him
  intro z hz w hw
  have hzre : z.re ∈ Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    hReInterval ▸ mem_image_of_mem Complex.re hz
  have hwre : w.re ∈ Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    hReInterval ▸ mem_image_of_mem Complex.re hw
  have hzim : z.im ∈ Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    hImInterval ▸ mem_image_of_mem Complex.im hz
  have hwim : w.im ∈ Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    hImInterval ▸ mem_image_of_mem Complex.im hw
  apply Complex.ext
  · exact le_antisymm (hzre.2.trans (hReEq ▸ hwre.1))
      (hwre.2.trans (hReEq ▸ hzre.1))
  · exact le_antisymm (hzim.2.trans (hImEq ▸ hwim.1))
      (hwim.2.trans (hImEq ▸ hzim.1))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ComponentBarriers ===
section
open Set Topology
open scoped OnePoint
namespace CircleDomainRigidity
public def planarPart (K : Set Sphere) : Set ℂ := (fun z : ℂ => (z : Sphere)) ⁻¹' K
private theorem image_planarPart {K : Set Sphere} (hinfty : ∞ ∉ K) :
    (fun z : ℂ => (z : Sphere)) '' planarPart K = K := by
  apply image_preimage_eq_of_subset
  intro p hp
  exact OnePoint.ne_infty_iff_exists.mp (fun h => hinfty (h ▸ hp))
theorem planarPart_isCompact_isConnected {K : Set Sphere}
    (hcompact : IsCompact K) (hconn : IsConnected K) (hinfty : ∞ ∉ K) :
    IsCompact (planarPart K) ∧ IsConnected (planarPart K) := by
  have heq := image_planarPart hinfty
  have hcomp : IsCompact (planarPart K) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (heq.symm ▸ hcompact)
  have hpre : IsPreconnected (planarPart K) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image.mp
      (heq.symm ▸ hconn.isPreconnected)
  have hne : (planarPart K).Nonempty := by
    obtain ⟨p, hp⟩ := hconn.nonempty
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h => hinfty (h ▸ hp))
    exact ⟨z, hp⟩
  exact ⟨hcomp, hne, hpre⟩
theorem IsComplementaryComponent.isCompact_isConnected {G K : Set Sphere}
    (hK : IsComplementaryComponent G K) (hG : IsOpen G) :
    IsCompact K ∧ IsConnected K := by
  obtain ⟨p, hp, rfl⟩ := hK
  have hclosed : IsClosed (connectedComponentIn Gᶜ p) := by
    rw [connectedComponentIn_eq_image hp]
    exact hG.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
  exact ⟨hclosed.isCompact, isConnected_connectedComponentIn_iff.mpr hp⟩
theorem IsComplementaryComponent.eq_singleton_of_barriers
    {G K : Set Sphere} (hK : IsComplementaryComponent G K)
    (hG : IsOpen G) (hinfty : ∞ ∈ G)
    (hre : HasVanishingRectangleBarriers
      (sInf (Complex.re '' planarPart K)) (sSup (Complex.re '' planarPart K)))
    (him : HasVanishingRectangleBarriers
      (sInf (Complex.im '' planarPart K)) (sSup (Complex.im '' planarPart K))) :
    ∃ p : Sphere, K = {p} := by
  have hKsub : K ⊆ Gᶜ := by
    obtain ⟨p, _, rfl⟩ := hK
    exact connectedComponentIn_subset _ _
  have hinftyK : ∞ ∉ K := fun h => hKsub h hinfty
  obtain ⟨hcompact, hconn⟩ := hK.isCompact_isConnected hG
  obtain ⟨hcompactP, hconnP⟩ := planarPart_isCompact_isConnected hcompact hconn hinftyK
  have hss := subsingleton_of_vanishing_projection_barriers hcompactP hconnP hre him
  obtain ⟨z, hz⟩ := hconnP.nonempty
  have hsingleton : planarPart K = {z} := hss.eq_singleton_of_mem hz
  refine ⟨(z : Sphere), ?_⟩
  rw [← image_planarPart hinftyK, hsingleton]
  simp
theorem isCircleDomain_of_component_barriers
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G) (hinfty : ∞ ∈ G)
    (hcontrol : ∀ K, IsComplementaryComponent G K →
      IsRoundClosedDisk K ∨
        (HasVanishingRectangleBarriers
          (sInf (Complex.re '' planarPart K)) (sSup (Complex.re '' planarPart K)) ∧
         HasVanishingRectangleBarriers
          (sInf (Complex.im '' planarPart K)) (sSup (Complex.im '' planarPart K)))) :
    IsCircleDomain G := by
  refine ⟨hG, hconn, ?_⟩
  intro p hp
  have hK : IsComplementaryComponent G (connectedComponentIn Gᶜ p) := ⟨p, hp, rfl⟩
  rcases hcontrol _ hK with hdisk | ⟨hre, him⟩
  · exact Or.inr hdisk
  · exact Or.inl (hK.eq_singleton_of_barriers hG hinfty hre him)
end CircleDomainRigidity
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m21 : Prop := ∀ (n : ℕ), 0 < OAI.CircleDomainRigidity.componentShrinkRadius n
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m21
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → OAI.CD_SM.m19 → OAI.CD_SM.m20 → OAI.CD_SM.m21 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
