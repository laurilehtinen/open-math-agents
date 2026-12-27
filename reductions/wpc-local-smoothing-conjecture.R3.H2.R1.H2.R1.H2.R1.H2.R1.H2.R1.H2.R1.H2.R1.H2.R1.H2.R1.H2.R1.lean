import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Dirichlet.DataBarriers ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem uniform_dirichlet_solution_barriers {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K) (hKne : K.Nonempty)
    {B₀ r : CoordinateSpace n 4 → ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hA : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x ∈ K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x ∈ K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x ∈ K, 0 < F x)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior K, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x ∈ K, x ∉ interior K → u x = 0) →
      ∀ x ∈ K, B * r x ≤ u x ∧ u x ≤ b * r x := by
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF hA hR hzero hFpos
  refine ⟨b, B, hb, hbB, ?_⟩
  intro u hu husol heq hubd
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
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedBarriers ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_solution_barriers_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : CoordinateSpace n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : LatticePeriodic e lat B₀) (hrper : LatticePeriodic e lat r)
    (hA : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    {m U : ℝ} (hm : 0 < m) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ F : CoordinateSpace n 4 → ℝ,
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      LatticePeriodic e lat u →
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀
  let R := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r
  have hAc : Continuous A := continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀
  have hRc : Continuous R := continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr
  obtain ⟨B, hB1, hlarge⟩ := exists_uniform_large_moore_barrier hn hK hKne
    A R (fun _ ↦ U) (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hRc).continuousOn continuousOn_const
  obtain ⟨b, hb, hb1, hsmall⟩ := exists_uniform_small_moore_barrier hK hKne
    A R (fun _ ↦ m) (fun x hx ↦ hzero x (hKD hx)) continuousOn_const (fun _ _ ↦ hm)
    (continuous_mooreAffineDifferential A R hAc hRc).continuousOn
  have hbB : b ≤ B := hb1.trans hB1
  have hboundsD (x) (hx : r x ≤ 0) :
      OAI.LinearAlgebra.Moore.mooreDet n (A x + b • R x) < m ∧ U < OAI.LinearAlgebra.Moore.mooreDet n (A x + B • R x) := by
    have hsmall' := hsmall _ (hrep x hx)
    have hlarge' := hlarge _ (hrep x hx)
    dsimp only [A, R] at hsmall' hlarge' ⊢
    simpa only [(hBper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
      (hrper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative] using And.intro hsmall' hlarge'
  refine ⟨b, B, hb, hbB, ?_⟩
  intro F hmin hmax u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hmax x hx.le).trans (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).1.le.trans (hmin x hx.le)
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Centered ===
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem translated_patch_interior {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (a : CoordinateSpace n 4) {R : ℝ} {y : CoordinateSpace n 4}
    (hy : y ∈ interior (sublevelPatch (fun z ↦ r (a + z)) R)) :
    a + y ∈ interior {z | r z ≤ 0} := by
  have hsub : sublevelPatch (fun z ↦ r (a + z)) R ⊆
      (fun z ↦ a + z) ⁻¹' {z | r z ≤ 0} := fun _ h ↦ h.1
  exact (Homeomorph.addLeft a).isOpenMap.interior_preimage_subset_preimage_interior
    (interior_mono hsub hy)
theorem boundary_mixed_hessian_centered {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {x e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a C D F r₀ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hrx : r x = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (he : fderiv ℝ r x e = 0) (hBv : fderiv ℝ r x (B v) = 0)
    (hinward : fderiv ℝ r x v < 0)
    (hA : ∀ y ∈ interior {z | r z ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (A y)).PosDef)
    (hconvex : ∀ y ∈ interior {z | r z ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r y - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ y ∈ interior {z | r z ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization A (affineDerivative u (e - B x) B) y| ≤ F * OAI.LinearAlgebra.Moore.mooreDifferential n (A y) 1)
    (hlevel : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e - B x) B y| ≤ C * ‖y - x‖ ^ 2)
    (hsize : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → |affineDerivative u (e - B x) B y| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) x v e| ≤ -((F + 8 * (C + D)) / r₀) * fderiv ℝ r x v := by
  let ut := fun y ↦ u (x + y)
  let rt := fun y ↦ r (x + y)
  let At := fun y ↦ A (x + y)
  have hut : ContDiff ℝ 3 ut := hu.comp (contDiff_const.add contDiff_id)
  have hrt : ContDiff ℝ 2 rt := hr.comp (contDiff_const.add contDiff_id)
  have hrt0 : rt 0 = 0 := by simpa [rt] using hrx
  have hfac : fderiv ℝ ut 0 = a • fderiv ℝ rt 0 := by
    simpa only [ut, rt, fderiv_comp_add_left, add_zero] using hfactor
  have het : fderiv ℝ rt 0 e = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using he
  have hBvt : fderiv ℝ rt 0 (B v) = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hBv
  have hint : fderiv ℝ rt 0 v < 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hinward
  have hXt : affineDerivative ut e B = fun y ↦ affineDerivative u (e - B x) B (x + y) := by
    funext y
    exact affineDerivative_translation u x e y B
  have h := boundary_mixed_hessian_on_patch hn (A := At) (R := 1) (by norm_num) hC hD hF hr₀
    hut hrt hrt0 hfac het hBvt hint
    (fun y hy ↦ hA (x + y) (translated_patch_interior r x hy))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hry ↦ ?_) (fun y hy ↦ ?_)
  · simpa only [ut, rt, second_fderiv_translation, fderiv_comp_add_left, add_zero, one_pow, div_one] using h
  · simpa only [rt, quaternionHessian_translation] using
      hconvex (x + y) (translated_patch_interior r x hy)
  · rw [hXt, mooreLinearization_translation]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by
      simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using (interior_subset hy).2
    exact hL (x + y) (translated_patch_interior r x hy) hy'
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    simpa only [add_sub_cancel_left] using hlevel (x + y) hy.1 hy' hry
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    exact hsize (x + y) hy.1 hy'
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Taylor ===
section
open Filter Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_le_quadratic_of_zero_jet {f : E → F} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hD0 : fderiv ℝ f 0 = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall (0 : E) R, ‖f y‖ ≤ C * ‖y‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h0 : (0 : E) ∈ closedBall 0 R := by simpa using hR
  have hgrad : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ := by
    intro y hy
    simpa only [hD0, sub_zero] using
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound h0 hy
  intro y hy
  have hyR : ‖y‖ ≤ R := by simpa using hy
  have hgrad' : ∀ z ∈ closedBall (0 : E) ‖y‖, ‖fderiv ℝ f z‖ ≤ C * ‖y‖ := by
    intro z hz
    have hzy : ‖z‖ ≤ ‖y‖ := by simpa using hz
    have hzR : z ∈ closedBall (0 : E) R := by simpa using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have h0' : (0 : E) ∈ closedBall 0 ‖y‖ := by simp
  have hy' : y ∈ closedBall (0 : E) ‖y‖ := by simp
  have h := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' h0' hy'
  simpa only [hf0, sub_zero, pow_two, mul_assoc] using h
theorem exists_quadratic_bound_of_zero_jet {f : E → F} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hD0 : fderiv ℝ f 0 = 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ y ∈ closedBall (0 : E) R, ‖f y‖ ≤ C * ‖y‖ ^ 2 := by
  let C := ‖fderiv ℝ (fderiv ℝ f) 0‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous.norm
  have hevent : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ (fderiv ℝ f) y‖ < C :=
    (hc.tendsto 0).eventually (eventually_lt_nhds (by dsimp [C]; linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  have hR : 0 < ε / 2 := by positivity
  refine ⟨C, ε / 2, hC, hR, norm_le_quadratic_of_zero_jet hf hf0 hD0 hC.le hR.le ?_⟩
  intro y hy
  have hyε : y ∈ ball (0 : E) ε := by
    have hy' : dist y 0 ≤ ε / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  exact (hball hyε).le
theorem exists_quadratic_bound_on_level_set {f r : E → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r) (hf0 : f 0 = 0) (hr0 : r 0 = 0)
    (hD : fderiv ℝ f 0 = a • fderiv ℝ r 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y ∈ closedBall (0 : E) R, r y = 0 → |f y| ≤ C * ‖y‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hg0 : g 0 = 0 := by simp [g, hf0, hr0]
  have hDg : fderiv ℝ g 0 = 0 := by
    have hd : fderiv ℝ g 0 = fderiv ℝ f 0 + (-a) • fderiv ℝ r 0 :=
      (((hf.differentiable (by norm_num)) 0).hasFDerivAt.add
        (((hr.differentiable (by norm_num)) 0).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hD]
    simp
  obtain ⟨C, R, hC, hR, hb⟩ := exists_quadratic_bound_of_zero_jet hg hg0 hDg
  refine ⟨C, R, hC, hR, ?_⟩
  intro y hy hry
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using hb y hy
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidBoundary ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem affineDerivative_quadratic_on_boundary
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hr0 : r 0 = 0)
    (hr' : fderiv ℝ r 0 ≠ 0) (e : E) (A : E →L[ℝ] E)
    (he : fderiv ℝ r 0 e = 0)
    (hjet : ∀ w, fderiv ℝ r 0 w = 0 →
      fderiv ℝ r 0 (A w) + fderiv ℝ (fderiv ℝ r) 0 w e = 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x, ‖x‖ ≤ R → r x = 0 →
      |affineDerivative r e A x| ≤ C * ‖x‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hX : ContDiff ℝ 2 (affineDerivative r e A) :=
    contDiff_affineDerivative hr (by norm_num) e A
  have hX0 : affineDerivative r e A 0 = 0 := by
    simpa only [affineDerivative, map_zero, add_zero] using he
  have hker : ∀ w, fderiv ℝ r 0 w = 0 →
      fderiv ℝ (affineDerivative r e A) 0 w = 0 := by
    intro w hw
    have hd := directionalDerivative_affineDerivative hr2 e A w 0
    simp only [directionalDerivative, map_zero, add_zero] at hd
    exact hd.trans (hjet w hw)
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel
    (fderiv ℝ (affineDerivative r e A) 0) (fderiv ℝ r 0) hr' hker
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    exists_quadratic_bound_on_level_set hX hr2 hX0 hr0 ha
end OAI.Analysis.PDE.Dirichlet
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Data ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem affineDerivative_abs_bound {u : E → ℝ} (e : E) (A : E →L[ℝ] E)
    {x : E} {G R : ℝ} (hG : 0 ≤ G) (hu : ‖fderiv ℝ u x‖ ≤ G) (hx : ‖x‖ ≤ R) :
    |affineDerivative u e A x| ≤ G * (‖e‖ + ‖A‖ * R) := by
  have hfield : ‖e + A x‖ ≤ ‖e‖ + ‖A‖ * R := by
    calc
      _ ≤ ‖e‖ + ‖A x‖ := norm_add_le _ _
      _ ≤ ‖e‖ + ‖A‖ * ‖x‖ := add_le_add le_rfl (A.le_opNorm x)
      _ ≤ ‖e‖ + ‖A‖ * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (norm_nonneg A))
  calc
    _ = ‖fderiv ℝ u x (e + A x)‖ := by simp only [affineDerivative, Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ u x‖ * ‖e + A x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * ‖e + A x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ G * (‖e‖ + ‖A‖ * R) := mul_le_mul_of_nonneg_left hfield hG
theorem affineDerivative_abs_le_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    |affineDerivative u e A x| ≤ B * |affineDerivative r e A x| := by
  obtain ⟨a, hba, haB, ha⟩ := boundary_gradient_factor_of_barriers
    hu hr hux hrx hrne hb hbB hbarriers hnear
  have hapos : 0 ≤ a := hb.trans hba
  simp only [affineDerivative, ha, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hapos]
  exact mul_le_mul_of_nonneg_right haB (abs_nonneg _)
theorem affineDerivative_quadratic_data_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B C : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K)
    (hquad : |affineDerivative r e A x| ≤ C * ‖x‖ ^ 2) :
    |affineDerivative u e A x| ≤ (B * C) * ‖x‖ ^ 2 := by
  have h := affineDerivative_abs_le_of_barriers e A hu hr hux hrx hrne hb hbB hbarriers hnear
  have hB : 0 ≤ B := hb.trans hbB
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hquad hB)
end OAI.Analysis.PDE.Dirichlet
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedField ===
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
theorem exists_adapted_quaternionic_field {n : ℕ}
    (g : CoordinateSpace n 4 →L[ℝ] ℝ) (hg : g ≠ 0)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    ∃ (c : ℝ) (ν : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q),
      0 < c ∧ ‖ν‖ = 1 ∧ g = c • innerSL ℝ ν ∧ Aᴴ = -A ∧
      g (realMatrixAction (realRepresentation A) ν) = 0 ∧
      ∀ w, g w = 0 → g (realMatrixAction (realRepresentation A) w) + H w e = 0 := by
  let G := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g
  let c := ‖G‖
  have hc : 0 < c := by
    dsimp [c, G]
    rw [(InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.norm_map]
    exact norm_pos_iff.mpr hg
  let ν : CoordinateSpace n 4 := c⁻¹ • G
  have hν : ‖ν‖ = 1 := by
    change ‖c⁻¹ • G‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact inv_mul_cancel₀ hc.ne'
  have hG (w) : ⟪G, w⟫ = g w := InnerProductSpace.toDual_symm_apply
  have hgval (w) : g w = c * ⟪ν, w⟫ := by
    dsimp [ν]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, hG]
  have hgform : g = c • innerSL ℝ ν := by
    ext w
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul] using hgval w
  let z := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e)
  have hz (w) : ⟪z, w⟫ = H w e := InnerProductSpace.toDual_symm_apply
  let v : CoordinateSpace n 4 := c⁻¹ • (z - ⟪ν, z⟫ • ν)
  have hv : ⟪ν, v⟫ = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hν]
  obtain ⟨A, hA, hAv⟩ := exists_quaternionic_rotation ν v hν hv
  refine ⟨c, ν, A, hc, hν, hgform, hA, ?_, ?_⟩
  · rw [hAv, hgval, hv, mul_zero]
  intro w hw
  have hwν : ⟪ν, w⟫ = 0 := by
    have hw' : c * ⟪ν, w⟫ = 0 := (hgval w).symm.trans hw
    exact (mul_eq_zero.mp hw').resolve_left hc.ne'
  have hvw : ⟪v, w⟫ = c⁻¹ * H w e := by
    simp only [v, real_inner_smul_left, inner_sub_left, hwν, mul_zero, sub_zero, hz]
  rw [hgval, realMatrixAction_skew (realRepresentation_skew hA), hAv, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  ring
theorem exists_adapted_boundary_field {n : ℕ} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hr0 : r 0 = 0) (hr' : fderiv ℝ r 0 ≠ 0)
    (e : CoordinateSpace n 4) (he : fderiv ℝ r 0 e = 0) :
    ∃ (c : ℝ) (ν : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q) (C R : ℝ),
      0 < c ∧ ‖ν‖ = 1 ∧ fderiv ℝ r 0 = c • innerSL ℝ ν ∧ Aᴴ = -A ∧
      fderiv ℝ r 0 (realMatrixAction (realRepresentation A) ν) = 0 ∧
      0 < C ∧ 0 < R ∧ ∀ x, ‖x‖ ≤ R → r x = 0 →
        |affineDerivative r e (realMatrixAction (realRepresentation A)) x| ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨c, ν, A, hc, hν, hg, hA, hAn, hjet⟩ :=
    exists_adapted_quaternionic_field (fderiv ℝ r 0) hr' (fderiv ℝ (fderiv ℝ r) 0) e
  obtain ⟨C, R, hC, hR, hquad⟩ :=
    affineDerivative_quadratic_on_boundary hr hr0 hr' e
      (realMatrixAction (realRepresentation A)) he hjet
  exact ⟨c, ν, A, C, R, hc, hν, hg, hA, hAn, hC, hR, hquad⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PureNormal ===
section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem inner_coordinateVector {n s : ℕ} (ν : CoordinateSpace n s) (i : Fin n × Fin s) :
    ⟪ν, coordinateVector i⟫_ℝ = ν i := by
  simp [coordinateVector, EuclideanSpace.inner_single_right]
public def realNormalRemainder {n s : ℕ} (ψ : CoordinateSpace n s → ℝ)
    (x ν : CoordinateSpace n s) : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ :=
  fun i j ↦ realHessian ψ x i j - fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j
theorem realNormalRemainder_isSymm {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (ν : CoordinateSpace n s) :
    (realNormalRemainder ψ x ν).IsSymm := by
  have hH := realHessian_isSymm hψ
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hH i) j
  change realHessian ψ x j i = realHessian ψ x i j at hij
  change realHessian ψ x j i - _ * ν j * ν i = realHessian ψ x i j - _ * ν i * ν j
  rw [hij]
  ring
theorem quaternionHessian_normal_split {n s : ℕ} (e : Fin s → Q)
    (ψ : CoordinateSpace n s → ℝ) (x ν : CoordinateSpace n s) :
    quaternionHessian e ψ x = OAI.Analysis.Calculus.Quaternion.hessianMap e (realNormalRemainder ψ x ν) +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ν) := by
  have heq : realHessian ψ x = realNormalRemainder ψ x ν +
      fderiv ℝ (fderiv ℝ ψ) x ν ν • (Matrix.of (fun i j ↦ ν i * ν j)) := by
    apply Matrix.ext
    intro i j
    simp only [realNormalRemainder, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  rw [quaternionHessian, heq, OAI.Analysis.Calculus.Quaternion.hessianMap_add, OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
  change OAI.Analysis.Calculus.Quaternion.hessianMap e (realNormalRemainder ψ x ν) +
    fderiv ℝ (fderiv ℝ ψ) x ν ν • OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ ν i * ν j) = _
  rw [OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
theorem realNormalRemainder_norm_le {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) :
    ‖realNormalRemainder ψ x ν‖ ≤ 4 * T + 4 * M := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simpa only [realNormalRemainder, realHessian, Real.norm_eq_abs, inner_coordinateVector] using h
theorem quaternionForm_outer_tangent {n : ℕ} (ν z : Fin n → Q)
    (h : quaternionPairing ν z = 0) : quaternionForm (OAI.Analysis.Calculus.Quaternion.outer ν) z = 0 := by
  change quaternionForm (Matrix.of (fun i j ↦ ν i * star (ν j))) z = 0
  rw [quaternionForm_tensor]
  change (∑ i, star (z i) * ν i) * quaternionPairing ν z = 0
  rw [h, mul_zero]
theorem pure_normal_hessian_bound (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) z).re) →
      |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)| ≤ F →
      |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C := by
  let K := hessianMapBound (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots * (4 * T + 4 * M)
  let L := ‖gradientCoordinateCLM (n := n + 1) OAI.Analysis.Calculus.Quaternion.fourSlots‖
  obtain ⟨C, hC, hbound⟩ := normal_parameter_bound_of_bounded_data n K L c F hc
  refine ⟨C, hC, ?_⟩
  intro ψ x ν hψ hν ht hm htq hdet
  let A := OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (realNormalRemainder ψ x ν)
  let g := OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν
  have hA : ‖A‖ ≤ K := (hessianMap_norm_le OAI.Analysis.Calculus.Quaternion.fourSlots _).trans
    (mul_le_mul_of_nonneg_left (realNormalRemainder_norm_le hψ hν hT hM ht hm)
      (hessianMapBound_nonneg OAI.Analysis.Calculus.Quaternion.fourSlots))
  have hg : ‖g‖ ≤ L := by simpa only [g, L, hν, mul_one] using gradientMap_norm_le OAI.Analysis.Calculus.Quaternion.fourSlots ν
  have hAH : A.IsHermitian := OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots _ (realNormalRemainder_isSymm hψ ν)
  have hunit : quaternionPairing g g = 1 := by
    simpa only [g, hν, one_pow, one_smul] using quaternionPairing_gradient_self ν
  have hsplit := quaternionHessian_normal_split OAI.Analysis.Calculus.Quaternion.fourSlots ψ x ν
  have hcoercive : ∀ z, quaternionPairing g z = 0 →
      c * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
    intro z hz
    have h := htq z hz
    rw [hsplit, quaternionForm_add, quaternionForm_smul_matrix,
      quaternionForm_outer_tangent _ _ hz, smul_zero, add_zero] at h
    exact h
  apply hbound A g _ hA hg hAH hunit hcoercive
  simpa only [A, g, ← hsplit] using hdet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Coercivity ===
section
open Filter
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionForm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q) (z : Fin n → Q) :
    quaternionForm (A - B) z = quaternionForm A z - quaternionForm B z := by
  simp only [quaternionForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
theorem quaternionForm_lower_of_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (_ : A.IsHermitian) (r : ℝ)
    (hshift : (OAI.LinearAlgebra.Moore.complexify (A - r • (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) : r * (quaternionForm 1 z).re ≤ (quaternionForm A z).re := by
  have hH : (A - r • (1 : Matrix (Fin n) (Fin n) Q)).IsHermitian :=
    OAI.LinearAlgebra.Moore.isHermitian_of_complexify hshift.isHermitian
  have h := (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff hH).mp hshift z
  rw [quaternionForm_sub, quaternionForm_smul_matrix] at h
  change 0 ≤ (quaternionForm A z).re - r * (quaternionForm 1 z).re at h
  linarith
theorem quaternionGradient_of_normal {n s : ℕ} (e : Fin s → Q)
    {r : CoordinateSpace n s → ℝ} {x ν : CoordinateSpace n s} {k : ℝ}
    (h : fderiv ℝ r x = k • innerSL ℝ ν) :
    quaternionGradient e r x = k • OAI.Analysis.Calculus.Quaternion.gradientMap e ν := by
  funext a
  simp only [quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, realGradient, h, smul_apply,
    innerSL_apply_apply, inner_coordinateVector, Pi.smul_apply, Finset.smul_sum,
    smul_smul, smul_eq_mul]
theorem quaternionPairing_smul_left {n : ℕ} (a : ℝ) (u v : Fin n → Q) :
    quaternionPairing (a • u) v = a • quaternionPairing u v := by
  simp [quaternionPairing, Finset.smul_sum]
theorem boundary_quaternionHessian_coercive {n : ℕ}
    {B₀ r u : CoordinateSpace n 4 → ℝ} {x ν : CoordinateSpace n 4}
    {a b r₀ k : ℝ} (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hnormal : fderiv ℝ r x = k • innerSL ℝ ν)
    (hb : 0 ≤ b) (hba : b ≤ a) (hr₀ : 0 ≤ r₀)
    (hbase : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
      (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef)
    (z : Fin n → Q) (hz : quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0) :
    (b * r₀) * (quaternionForm 1 z).re ≤
      (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) z).re := by
  have hz' : quaternionPairing (quaternionGradient OAI.Analysis.Calculus.Quaternion.fourSlots r x) z = 0 := by
    rw [quaternionGradient_of_normal OAI.Analysis.Calculus.Quaternion.fourSlots hnormal, quaternionPairing_smul_left, hz, smul_zero]
  have htan := boundary_quaternionHessian_tangent OAI.Analysis.Calculus.Quaternion.fourSlots hr hu hrne hzero hfactor z hz'
  have hR := quaternionForm_lower_of_shift (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hr.contDiffAt) r₀ hconvex z
  have hB := (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀.contDiffAt)).mp hbase z
  have hI : 0 ≤ (quaternionForm (1 : Matrix (Fin n) (Fin n) Q) z).re := by
    apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff Matrix.isHermitian_one).mp
    · rw [OAI.LinearAlgebra.Moore.complexify_one]
      exact Matrix.PosSemidef.one
  have heq : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x + quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    simpa only [one_smul] using quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hu 1 x
  rw [heq, quaternionForm_add, htan]
  change b * r₀ * (quaternionForm 1 z).re ≤
    (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) z).re +
      a * (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) z).re
  have ha : 0 ≤ a := hb.trans hba
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h2 := mul_le_mul_of_nonneg_right hba (mul_nonneg hr₀ hI)
  nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Tangential ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem second_fderiv_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
theorem bilinear_abs_le (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    |H v w| ≤ ‖H‖ * ‖v‖ * ‖w‖ := by
  calc
    |H v w| = ‖H v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H v‖ * ‖w‖ := (H v).le_opNorm w
    _ ≤ (‖H‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg w)
theorem boundary_tangent_hessian_bound [CompleteSpace E]
    {B₀ r u : E → ℝ} {x v w : E} {a A : ℝ}
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u)
    (hrne : fderiv ℝ r x ≠ 0) (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (ha : 0 ≤ a) (haA : a ≤ A) (hv : fderiv ℝ r x v = 0) (hw : fderiv ℝ r x w = 0) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v w| ≤
      (‖fderiv ℝ (fderiv ℝ B₀) x‖ + A * ‖fderiv ℝ (fderiv ℝ r) x‖) * ‖v‖ * ‖w‖ := by
  rw [second_fderiv_add hB₀ hu]
  simp only [add_apply]
  rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
  calc
    |fderiv ℝ (fderiv ℝ B₀) x v w + a * fderiv ℝ (fderiv ℝ r) x v w| ≤
        |fderiv ℝ (fderiv ℝ B₀) x v w| + |a * fderiv ℝ (fderiv ℝ r) x v w| := abs_add_le _ _
    _ = |fderiv ℝ (fderiv ℝ B₀) x v w| + a * |fderiv ℝ (fderiv ℝ r) x v w| := by
      rw [abs_mul, abs_of_nonneg ha]
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        a * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add (bilinear_abs_le _ v w) (mul_le_mul_of_nonneg_left (bilinear_abs_le _ v w) ha)
    _ ≤ ‖fderiv ℝ (fderiv ℝ B₀) x‖ * ‖v‖ * ‖w‖ +
        A * (‖fderiv ℝ (fderiv ℝ r) x‖ * ‖v‖ * ‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right haA (by positivity))
    _ = _ := by ring
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedContinuous ===
section
open scoped Topology InnerProductSpace Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
public def covectorNormal {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g
theorem covectorNormal_unit {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    ‖covectorNormal g‖ = 1 := by
  simp only [covectorNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    LinearIsometryEquiv.norm_map]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)
theorem covectorNormal_form {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    g = ‖g‖ • innerSL ℝ (covectorNormal g) := by
  ext w
  simp only [covectorNormal, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  exact InnerProductSpace.toDual_symm_apply.symm
public def adaptedTangent {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • realTangentProjection (covectorNormal g)
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e))
public def adaptedRotation {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  rigidMotionMatrix (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
    (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))
theorem adaptedTangent_tangent {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : ⟪covectorNormal g, adaptedTangent g H e⟫_ℝ = 0 := by
  simp only [adaptedTangent, real_inner_smul_right,
    realTangentProjection_tangent (covectorNormal_unit hg), mul_zero]
theorem adaptedRotation_spec {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    (adaptedRotation g H e)ᴴ = -adaptedRotation g H e ∧
      realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g) =
        adaptedTangent g H e := by
  have ht : (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
      (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))).re = 0 := by
    rw [quaternionPairing_gradient_re, adaptedTangent_tangent hg]
  have hu : quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
      (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g)) = 1 := by
    rw [quaternionPairing_gradient_self, covectorNormal_unit hg]
    simp
  refine ⟨rigidMotionMatrix_skew _ _ ht, ?_⟩
  have hh : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) =
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e) := by
    rw [gradientMap_realMatrixAction]
    exact rigidMotionMatrix_normal _ _ hu ht
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective hh
  ext i
  exact congrFun heq i
theorem adaptedRotation_jet {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    g (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) = 0 ∧
    ∀ w, g w = 0 → g (realMatrixAction (realRepresentation (adaptedRotation g H e)) w) + H w e = 0 := by
  obtain ⟨hskew, hact⟩ := adaptedRotation_spec hg H e
  have hgval (w) : g w = ‖g‖ * ⟪covectorNormal g, w⟫_ℝ := by
    conv_lhs => rw [covectorNormal_form hg]
    rfl
  constructor
  · rw [hact, hgval, adaptedTangent_tangent hg, mul_zero]
  intro w hw
  have hwν : ⟪covectorNormal g, w⟫_ℝ = 0 := by
    exact (mul_eq_zero.mp ((hgval w).symm.trans hw)).resolve_left (norm_ne_zero_iff.mpr hg)
  have hvw : ⟪adaptedTangent g H e, w⟫_ℝ = ‖g‖⁻¹ * H w e := by
    simp only [adaptedTangent, realTangentProjection, real_inner_smul_left,
      inner_sub_left, hwν, mul_zero, sub_zero, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  rw [hgval, realMatrixAction_skew (realRepresentation_skew hskew), hact, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  ring
section Continuity
variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}
theorem continuousAt_covectorNormal {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ covectorNormal (g y)) x := by
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hg)
theorem continuousAt_adaptedTangent {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedTangent (g y) (H y) (e y)) x := by
  have hν := continuousAt_covectorNormal hg hne
  have hf : ContinuousAt (fun y ↦ (H y).flip (e y)) x :=
    ((ContinuousLinearMap.flipₗᵢ ℝ (CoordinateSpace n 4) (CoordinateSpace n 4) ℝ).continuous.continuousAt.comp hH).clm_apply he
  have hz := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hf
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    (hz.sub ((hν.inner (𝕜 := ℝ) hz).smul hν))
theorem continuousAt_rigidMotionMatrix {ν v : X → Fin n → Q}
    (hν : ContinuousAt ν x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ rigidMotionMatrix (ν y) (v y)) x := by
  have hp : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ quaternionPairing p.1 p.2) :=
    continuous_quaternionPairing continuous_fst continuous_snd
  have hc : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ rigidMotionMatrix p.1 p.2) := by
    have hνi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hvi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (((hvi i).mul (hνi j).star).sub ((hνi i).mul (hvi j).star)).sub
      (((hνi i).mul hp).mul (hνi j).star)
  exact hc.continuousAt.comp (f := fun y ↦ (ν y, v y)) (hν.prodMk hv)
theorem continuousAt_adaptedRotation {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedRotation (g y) (H y) (e y)) x := by
  apply continuousAt_rigidMotionMatrix
  · exact (gradientCoordinateCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.continuousAt.comp
      (continuousAt_covectorNormal hg hne)
  · exact (gradientCoordinateCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.continuousAt.comp
      (continuousAt_adaptedTangent hg hH he hne)
end Continuity
theorem continuous_boundaryRotation {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ adaptedRotation (fderiv ℝ r (z p))
      (fderiv ℝ (fderiv ℝ r) (z p)) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro p
  exact continuousAt_adaptedRotation (hD.continuous.comp hz).continuousAt
    (hD2.comp hz).continuousAt he.continuousAt (hreg p)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AffineFamily ===
section
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
theorem continuous_realMatrixAction {n : ℕ} :
    Continuous (realMatrixAction (ι := Fin n × Fin 4)) :=
  (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
theorem continuous_realRepresentation {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} (hA : Continuous A) :
    Continuous (fun x ↦ realRepresentation (A x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Quaternion.continuous_re.comp
  exact (continuous_const.mul ((continuous_apply j.1).comp
    ((continuous_apply i.1).comp hA))).mul continuous_const
section Family
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem continuous_affineDerivative_family {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {e z : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ affineDerivative f (e x) (A x) (z x)) := by
  have hD : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuous
  exact (hD.comp hz).clm_apply (he.add (hA.clm_apply hz))
theorem continuous_hessian_affineDerivative_family {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {e z v w : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (affineDerivative f (e x) (A x)))
      (z x) (v x) (w x)) := by
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hD3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    (hD2.fderiv_right (m := 0) (by norm_num)).continuous
  simp_rw [hessian_affineDerivative hf]
  exact (((hD3.comp hz).clm_apply hv).clm_apply hw).clm_apply (he.add (hA.clm_apply hz)) |>.add
    (((hD2.continuous.comp hz).clm_apply hv).clm_apply (hA.clm_apply hw)) |>.add
    (((hD2.continuous.comp hz).clm_apply hw).clm_apply (hA.clm_apply hv))
end Family
theorem continuous_quaternionHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n 4}
    {A : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative f (e x) (A x)) (z x)) := by
  apply (hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const
theorem continuous_realHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n s}
    {A : X → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ realHessian (affineDerivative f (e x) (A x)) (z x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const
theorem exists_compact_family_affine_hessian_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e : P → CoordinateSpace n s} {A : P → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A)
    {S : Set (CoordinateSpace n s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x, x ∈ S →
      ‖fderiv ℝ (fderiv ℝ (affineDerivative f (e p) (A p))) x‖ ≤ C := by
  have hc : Continuous (fun z : CoordinateSpace n s × P ↦
      ‖realHessian (affineDerivative f (e z.2) (A z.2)) z.1‖) :=
    (continuous_realHessian_affineDerivative_family hf (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let B := max D 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * B + 1, by positivity, ?_⟩
  intro p x hx
  have hbound : ‖realHessian (affineDerivative f (e p) (A p)) x‖ ≤ B := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [B]; linarith [le_max_left D 0])
  have helem := (Matrix.norm_le_iff hB.le).mp hbound
  have hnorm := hessian_norm_le_of_entry_bound (affineDerivative f (e p) (A p)) x hB.le
    (by simpa only [Real.norm_eq_abs] using helem)
  linarith
theorem exists_compact_family_affine_size_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : P → E} {A : P → E →L[ℝ] E} (he : Continuous e) (hA : Continuous A)
    {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ∀ G : ℝ, 0 ≤ G →
      (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ G) → ∀ p x, x ∈ S →
        |affineDerivative u (e p) (A p) x| ≤ G * C := by
  have hc : Continuous (fun z : E × P ↦ ‖e z.2 + A z.2 z.1‖) :=
    ((he.comp continuous_snd).add ((hA.comp continuous_snd).clm_apply continuous_fst)).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u G hG hgrad p x hx
  have hfield : ‖e p + A p x‖ ≤ C := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
  calc
    |affineDerivative u (e p) (A p) x| = ‖fderiv ℝ u x (e p + A p x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖e p + A p x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * C := mul_le_mul (hgrad x hx) hfield (norm_nonneg _) hG
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FamilyForcing ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem exists_compact_family_rigid_forcing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    {e : P → CoordinateSpace n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (e p) (realMatrixAction (realRepresentation (R p)))) x| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ realMatrixAction (realRepresentation (R p))
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  let T : Set (CoordinateSpace n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : CoordinateSpace n 4 × P ↦
      ‖OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e z.2) (A z.2)) z.1)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian_affineDerivative_family hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  have hXF : Continuous (fun z : CoordinateSpace n 4 × P ↦
      |affineDerivative F (e z.2) (A z.2) z.1|) :=
    (continuous_affineDerivative_family hF (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).abs
  obtain ⟨L₀, hL₀⟩ := hT.bddAbove_image hXF.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hFle : ∀ p x, x ∈ S → |affineDerivative F (e p) (A p) x| ≤ L := by
    intro p x hx
    have h := hL₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨L / κ + K, by positivity, ?_⟩
  intro p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ (e p) (A p)) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := complexify_shift_posSemidef _
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hXB.contDiffAt) (hDle p x hx)
  exact mooreLinearization_rigid_forcing hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ hL.le hpos htrace (hFle p x hx) hp
    (by simpa only [neg_one_smul] using hm)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Fields ===
section
open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def boundaryRotation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  adaptedRotation (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e
public def boundaryFieldLinear {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  realMatrixAction (realRepresentation (boundaryRotation r x e))
public def boundaryFieldTranslation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  e - boundaryFieldLinear r x e x
public def boundaryFieldFactor {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (covectorNormal (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖
theorem boundaryField_first_jet {n : ℕ} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4} (hg : fderiv ℝ r x ≠ 0)
    (e : CoordinateSpace n 4) :
    fderiv ℝ (affineDerivative r (boundaryFieldTranslation r x e) (boundaryFieldLinear r x e)) x =
      boundaryFieldFactor r x e • fderiv ℝ r x := by
  let g := fderiv ℝ r x
  let H := fderiv ℝ (fderiv ℝ r) x
  let A := boundaryFieldLinear r x e
  let f := affineDerivative r (boundaryFieldTranslation r x e) A
  have hd (w) : fderiv ℝ f x w = g (A w) + H w e := by
    simpa only [f, A, boundaryFieldTranslation, directionalDerivative, sub_add_cancel] using
      directionalDerivative_affineDerivative hr (boundaryFieldTranslation r x e) A w x
  have hj := adaptedRotation_jet hg H e
  have hker : ∀ w, g w = 0 → fderiv ℝ f x w = 0 := by
    intro w hw
    rw [hd]
    exact hj.2 w hw
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ f x) g hg hker
  have hv : g (covectorNormal g) = ‖g‖ := by
    have hv' := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g))
      (covectorNormal_form (g := g) hg)
    simpa [innerSL_apply_apply, covectorNormal_unit (g := g) hg] using hv'
  have heval := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g)) ha
  rw [hd] at heval
  change g (A (covectorNormal g)) + H (covectorNormal g) e = a * g (covectorNormal g) at heval
  have hnormal : g (A (covectorNormal g)) = 0 := hj.1
  rw [hnormal, zero_add, hv] at heval
  have haeq : a = boundaryFieldFactor r x e :=
    (eq_div_iff (norm_ne_zero_iff.mpr hg)).mpr heval.symm
  exact ha.trans (by rw [haeq])
theorem exists_uniform_boundary_field_forcing {n : ℕ}
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    {S K : Set (CoordinateSpace n 4)} (hS : IsCompact S) (hK : IsCompact K)
    (hreg : ∀ x ∈ S, fderiv ℝ r x ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ e : CoordinateSpace n 4, ‖e‖ ≤ 1 →
      ∀ u, ContDiff ℝ 3 u → ∀ y ∈ K,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)).PosDef →
      κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y) 1 →
      (fun z ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun w ↦ B₀ w + u w) z)) =ᶠ[𝓝 y] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (boundaryFieldTranslation r x e) (boundaryFieldLinear r x e)) y| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y) 1 := by
  let P := S × closedBall (0 : CoordinateSpace n 4) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z : P → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e₀ : P → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e₀ := continuous_subtype_val.comp continuous_snd
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e₀ p)
  have hR : Continuous R := continuous_boundaryRotation hr hz he (fun p ↦ hreg _ p.1.2)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦
    (adaptedRotation_spec (hreg _ p.1.2) _ _).1
  have hA : Continuous (fun p : P ↦ boundaryFieldLinear r (z p) (e₀ p)) :=
    continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have htrans : Continuous (fun p : P ↦ boundaryFieldTranslation r (z p) (e₀ p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨C, hC, hbound⟩ := exists_compact_family_rigid_forcing hB₀ hF htrans hR hskew hK hκ
  refine ⟨C, hC, ?_⟩
  intro x hx e he₁ u hu y hy hpos htrace heq
  have he' : e ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using he₁
  exact hbound (⟨x, hx⟩, ⟨e, he'⟩) u hu y hy hpos htrace heq
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Taylor ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_le_quadratic_of_zero_jet_at {f : E → F} (hf : ContDiff ℝ 2 f)
    {x : E} (hfx : f x = 0) (hDx : fderiv ℝ f x = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall x R, ‖f y‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hx : x ∈ closedBall x R := mem_closedBall_self hR
  have hgrad : ∀ y ∈ closedBall x R, ‖fderiv ℝ f y‖ ≤ C * ‖y - x‖ := by
    intro y hy
    simpa only [hDx, sub_zero] using
      (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound hx hy
  intro y hy
  have hyR : ‖y - x‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hgrad' : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hzy : ‖z - x‖ ≤ ‖y - x‖ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzR : z ∈ closedBall x R := by simpa only [mem_closedBall, dist_eq_norm] using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have hx' : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ closedBall x ‖y - x‖ := by simp [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' hx' hy'
  simpa only [hfx, sub_zero, pow_two, mul_assoc] using h
theorem second_fderiv_const_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a • f y)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  have hD : fderiv ℝ (fun y ↦ a • f y) = fun y ↦ a • fderiv ℝ f y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.const_smul a).fderiv
  rw [hD]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x).hasFDerivAt.const_smul a).fderiv
theorem quadratic_level_set_bound_from_data {f r : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hr : ContDiff ℝ 2 r) {x : E} {a A C D R : ℝ}
    (hfx : f x = 0) (hrx : r x = 0) (hDx : fderiv ℝ f x = a • fderiv ℝ r x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (ha : |a| ≤ A)
    (hfbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C)
    (hrbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ D) :
    ∀ y ∈ closedBall x R, r y = 0 → |f y| ≤ (C + A * D) * ‖y - x‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hgx : g x = 0 := by simp [g, hfx, hrx]
  have hDgx : fderiv ℝ g x = 0 := by
    have hd : fderiv ℝ g x = fderiv ℝ f x + (-a) • fderiv ℝ r x :=
      ((hf.differentiable (by norm_num) x).hasFDerivAt.add
        ((hr.differentiable (by norm_num) x).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hDx]
    simp
  have hgbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C + A * D := by
    intro y hy
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y + (-a) • r y)) y‖ ≤ _
    rw [second_fderiv_add hf (hr.const_smul (-a)), second_fderiv_const_smul hr]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + ‖(-a) • fderiv ℝ (fderiv ℝ r) y‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + |a| * ‖fderiv ℝ (fderiv ℝ r) y‖ := by
        apply add_le_add le_rfl
        simpa only [Real.norm_eq_abs, abs_neg] using
          ContinuousLinearMap.opNorm_smul_le (-a) (fderiv ℝ (fderiv ℝ r) y)
      _ ≤ C + A * D := add_le_add (hfbound y hy)
        (mul_le_mul ha (hrbound y hy) (ContinuousLinearMap.opNorm_nonneg _) hA)
  intro y hy hry
  have h := norm_le_quadratic_of_zero_jet_at hg hgx hDgx (by positivity) hR hgbound y hy
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using h
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Quadratic ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
theorem continuous_boundaryFieldFactor {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ boundaryFieldFactor r (z p) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  have hν : Continuous (fun p ↦ covectorNormal (fderiv ℝ r (z p))) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact continuousAt_covectorNormal (hD.continuous.comp hz).continuousAt (hreg p)
  exact (((hD2.comp hz).clm_apply hν).clm_apply he).div (hD.continuous.comp hz).norm
    (fun p ↦ norm_ne_zero_iff.mpr (hreg p))
theorem exists_compact_boundary_quadratic
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, r (z p) = 0 → fderiv ℝ r (z p) (e p) = 0 →
      ∀ y, ‖y - z p‖ ≤ 1 → r y = 0 →
        |affineDerivative r (boundaryFieldTranslation r (z p) (e p))
          (boundaryFieldLinear r (z p) (e p)) y| ≤ C * ‖y - z p‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hRot := continuous_boundaryRotation hr2 hz he hreg
  have hA : Continuous (fun p ↦ boundaryFieldLinear r (z p) (e p)) :=
    continuous_realMatrixAction.comp (continuous_realRepresentation hRot)
  have htrans : Continuous (fun p ↦ boundaryFieldTranslation r (z p) (e p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hz.norm.continuousOn
  let R := max R₀ 0 + 2
  let W := closedBall (0 : CoordinateSpace n 4) R
  have hW : IsCompact W := isCompact_closedBall _ _
  have hball : ∀ p, closedBall (z p) 1 ⊆ W := by
    intro p y hy
    have hzR : ‖z p‖ ≤ R₀ := hR₀ (mem_image_of_mem _ (mem_univ p))
    have hyz : ‖y - z p‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hn : ‖y‖ ≤ ‖y - z p‖ + ‖z p‖ := by simpa only [sub_add_cancel] using norm_add_le (y - z p) (z p)
    change dist y 0 ≤ R
    rw [dist_zero_right]
    dsimp [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨D, hD, hDf⟩ := exists_compact_family_affine_hessian_bound hr htrans hA hW
  have hD2 : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) :=
    (((hr2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨B₀, hB₀⟩ := hW.bddAbove_image hD2.continuousOn
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hDr : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ B := by
    intro y hy
    have h := hB₀ (mem_image_of_mem _ hy)
    exact h.trans (by dsimp [B]; linarith [le_max_left B₀ 0])
  have hfac := continuous_boundaryFieldFactor hr2 hz he hreg
  obtain ⟨L₀, hL₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hfac.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hfactor : ∀ p, |boundaryFieldFactor r (z p) (e p)| ≤ L := by
    intro p
    have h := hL₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨D + L * B, by positivity, ?_⟩
  intro p hrp hep y hy hry
  have hfx : affineDerivative r (boundaryFieldTranslation r (z p) (e p))
      (boundaryFieldLinear r (z p) (e p)) (z p) = 0 := by
    simpa only [affineDerivative, boundaryFieldTranslation, sub_add_cancel] using hep
  apply quadratic_level_set_bound_from_data
    (contDiff_affineDerivative hr (by norm_num) _ _) hr2 hfx hrp
    (boundaryField_first_jet hr2 (hreg p) (e p)) hL.le hD.le hB.le (by norm_num)
    (hfactor p) (fun t ht ↦ hDf p t (hball p ht)) (fun t ht ↦ hDr t (hball p ht)) y
    (by simpa only [mem_closedBall, dist_eq_norm] using hy) hry
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Mixed ===
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem compact_family_mixed_hessian_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ : ℝ}
    (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (covectorNormal (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (CoordinateSpace n 4) :=
    (fun p : P × CoordinateSpace n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : CoordinateSpace n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e p)
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ boundaryFieldLinear r (z p) (e p)
  let t : P → CoordinateSpace n 4 := fun p ↦ boundaryFieldTranslation r (z p) (e p)
  have hR : Continuous R := continuous_boundaryRotation hr2 hz he hregp
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (adaptedRotation_spec (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := exists_compact_family_rigid_forcing hB₀ hF ht hR hskew hK hκ
  obtain ⟨D, hD, hquad⟩ := exists_compact_boundary_quadratic hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := exists_compact_family_affine_size_bound ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := covectorNormal (fderiv ℝ r x)
  have hnear (y : CoordinateSpace n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l ν)
      (covectorNormal_form (hregp p))
    simpa [ν, x, innerSL_apply_apply, covectorNormal_unit (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (adaptedRotation_jet (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := affineDerivative_abs_le_of_barriers (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, boundaryFieldTranslation, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y))
        (affineDerivative u (e p - A p x) (A p)) y| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := boundary_mixed_hessian_centered hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AllMixed ===
section
open Set Metric
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem linear_bound_on_kernel_of_unit_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l g : E →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ v, g v = 0 → ‖v‖ ≤ 1 → |l v| ≤ C) :
    ∀ v, g v = 0 → |l v| ≤ C * ‖v‖ := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn.ne']
  have hgw : g w = 0 := by simp [w, hv]
  have hb := h w hgw hw.le
  have heq : l v = ‖v‖ * l w := by
    simp only [w, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos hn]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hn.le
theorem uniform_mixed_hessian_bound {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let S := {x | r x = 0}
  have hS : IsCompact S := hK.of_isClosed_subset
    (isClosed_eq hr.continuous continuous_const) (fun _ hx ↦ le_of_eq hx)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : P → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : P → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound hn hr hB₀ hF hreg
    hz he hcenter hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro u hu huz hub hug hup hutr hueq x hx
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  exact hbound u hu huz hub hug hup hutr hueq (⟨x, hx⟩, ⟨v, hv'⟩) hv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FullNormal ===
section
open scoped InnerProductSpace Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem hessian_norm_of_normal_components {n s : ℕ} {ψ : CoordinateSpace n s → ℝ}
    {x ν : CoordinateSpace n s} (hψ : ContDiffAt ℝ 2 ψ x) (hν : ‖ν‖ = 1)
    {T M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ht : ∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
      |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖)
    (hn : |fderiv ℝ (fderiv ℝ ψ) x ν ν| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * (4 * T + 4 * M + C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  intro i j
  have hv : |ν i| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector i)
  have hw : |ν j| ≤ 1 := by
    simpa only [inner_coordinateVector, hν, norm_coordinateVector, mul_one] using
      abs_real_inner_le_norm ν (coordinateVector j)
  have hrem := normal_remainder_abs_bound (fderiv ℝ (fderiv ℝ ψ) x) hν
    (le_of_eq (norm_coordinateVector i)) (le_of_eq (norm_coordinateVector j))
    (hψ.isSymmSndFDerivAt (by norm_num)).eq hT hM ht hm
  simp only [inner_coordinateVector] at hrem
  have hprod : |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| ≤ C := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul hn hv (abs_nonneg _) hC) hw
        (abs_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring
  calc
    |realHessian ψ x i j| = |(fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j) +
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := by rw [sub_add_cancel]; rfl
    _ ≤ |fderiv ℝ (fderiv ℝ ψ) x (coordinateVector i) (coordinateVector j) -
        fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| +
        |fderiv ℝ (fderiv ℝ ψ) x ν ν * ν i * ν j| := abs_add_le _ _
    _ ≤ 4 * T + 4 * M + C := add_le_add hrem hprod
theorem full_hessian_bound_of_tangential_data (n : ℕ) (T M c F : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CoordinateSpace (n + 1) 4 → ℝ)
      (x ν : CoordinateSpace (n + 1) 4),
      ContDiffAt ℝ 2 ψ x → ‖ν‖ = 1 →
      (∀ v w, ⟪ν, v⟫_ℝ = 0 → ⟪ν, w⟫_ℝ = 0 →
        |fderiv ℝ (fderiv ℝ ψ) x v w| ≤ T * ‖v‖ * ‖w‖) →
      (∀ v, ⟪ν, v⟫_ℝ = 0 → |fderiv ℝ (fderiv ℝ ψ) x ν v| ≤ M * ‖v‖) →
      (∀ z, quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots ν) z = 0 →
        c * (quaternionForm 1 z).re ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) z).re) →
      |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)| ≤ F →
      ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ C := by
  obtain ⟨N, hN, hn⟩ := pure_normal_hessian_bound n T M c F hT hM hc
  let C := (Fintype.card (Fin (n + 1) × Fin 4) : ℝ) ^ 2 * (4 * T + 4 * M + N)
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  intro ψ x ν hψ hν ht hm hq hdet
  exact (hessian_norm_of_normal_components hψ hν hT hM hN.le ht hm
    (hn ψ x ν hψ hν ht hm hq hdet)).trans (by dsimp [C]; linarith)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.C2 ===
section
open Set Filter
open scoped Topology InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem exists_compact_second_derivative_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  have hc : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ f) x‖) :=
    (((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])
theorem boundary_hessian_bound_from_mixed_of_fixed_bounds {n : ℕ}
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀)
    {K₀ Kᵣ : ℝ} (hK₀ : 0 < K₀) (hKᵣ : 0 < Kᵣ)
    (hD₀ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ B₀) x‖ ≤ K₀)
    (hDᵣ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ Kᵣ)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hB : 0 ≤ B := hb.le.trans hbB
  obtain ⟨C, hC, hfull⟩ := full_hessian_bound_of_tangential_data n
    (K₀ + B * Kᵣ) (K₀ + M) (b * r₀) F
    (show 0 ≤ K₀ + B * Kᵣ by positivity) (show 0 ≤ K₀ + M by positivity)
    (mul_pos hb hr₀)
  refine ⟨C, hC, ?_⟩
  intro u hu huz hub hum hud x hx
  let ν := covectorNormal (fderiv ℝ r x)
  have hg := hreg x hx
  have hν : ‖ν‖ = 1 := covectorNormal_unit hg
  have hnormal : fderiv ℝ r x = ‖fderiv ℝ r x‖ • innerSL ℝ ν := covectorNormal_form hg
  have hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Eventually.of_forall (fun y hy ↦ huz y (hy.trans hx))
  obtain ⟨a, hba, haB, hfactor⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr.differentiable (by norm_num) x)
    (huz x hx) hx hg hb.le hbB hub (Eventually.of_forall (fun _ hy ↦ hy.le))
  have htangent : ∀ v, ⟪ν, v⟫_ℝ = 0 → fderiv ℝ r x v = 0 := by
    intro v hv
    have he := congrArg (fun l : CoordinateSpace (n + 1) 4 →L[ℝ] ℝ ↦ l v) hnormal
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, hv, mul_zero] using he
  apply hfull _ x ν (hB₀.add hu).contDiffAt hν
  · intro v w hv hw
    have ht := boundary_tangent_hessian_bound hB₀ hr hu hg hzero hfactor
      (hb.le.trans hba) haB (htangent v hv) (htangent w hw)
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add (hD₀ x hx) (mul_le_mul_of_nonneg_left (hDᵣ x hx) hB))
        (norm_nonneg v)) (norm_nonneg w))
  · intro v hv
    rw [second_fderiv_add hB₀ hu]
    simp only [add_apply]
    calc
      |fderiv ℝ (fderiv ℝ B₀) x ν v + fderiv ℝ (fderiv ℝ u) x ν v| ≤
          |fderiv ℝ (fderiv ℝ B₀) x ν v| + |fderiv ℝ (fderiv ℝ u) x ν v| := abs_add_le _ _
      _ ≤ K₀ * ‖v‖ + M * ‖v‖ := add_le_add
        ((bilinear_abs_le _ ν v).trans (by
          rw [hν, mul_one]
          exact mul_le_mul_of_nonneg_right (hD₀ x hx) (norm_nonneg v)))
        (hum x hx v (htangent v hv))
      _ = (K₀ + M) * ‖v‖ := (add_mul _ _ _).symm
  · intro z hz
    exact boundary_quaternionHessian_coercive hB₀ hr hu hg hzero hfactor hnormal
      hb.le hba hr₀.le (hbase x hx) (hconvex x hx) z hz
  · exact hud x hx
theorem boundary_hessian_bound_from_mixed {n : ℕ}
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀) (hK : IsCompact {x | r x ≤ 0})
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hS : IsCompact {x | r x = 0} := hK.of_isClosed_subset
    (isClosed_eq hr.continuous continuous_const) (fun _ hx ↦ le_of_eq hx)
  obtain ⟨K₀, hK₀, hD₀⟩ := exists_compact_second_derivative_bound hB₀ hS
  obtain ⟨Kᵣ, hKᵣ, hDᵣ⟩ := exists_compact_second_derivative_bound hr hS
  exact boundary_hessian_bound_from_mixed_of_fixed_bounds hr hB₀ hK₀ hKᵣ hD₀ hDᵣ
    hreg hb hbB hr₀ hM hbase hconvex
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Linearized ===
section
open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem moore_strict_maximum_principle_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    obtain ⟨C, hAC, hCA⟩ := OAI.LinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A y) (hA y hyneg)
    have hnonpos := mooreLinearization_nonpos_of_localMax C (hA y hyneg) hAC hCA
      (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A y) (hA y hyneg)).le hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem moore_maximum_principle_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_principle_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul A hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
theorem moore_linearized_upper_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x + c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ B) :
    ∀ x, r x ≤ 0 → f x ≤ B - c * r x := by
  have hbound := moore_maximum_principle_lattice e lat hC hr (hf.add (hr.const_smul c))
    hrper (hfper.add (hrper.smul c)) hbounded hA
    (fun x hx ↦ by rw [mooreLinearization_add_smul A hf hr]; exact hL x hx) hrL
    (fun x hx ↦ by simpa only [hx, smul_zero, add_zero] using hbd x hx)
  intro x hx
  have h := hbound x hx
  change f x + c * r x ≤ B at h
  linarith
theorem moore_linearized_barrier_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → |f x| ≤ B) :
    ∀ x, r x ≤ 0 → |f x| ≤ B - c * r x := by
  have hp := moore_linearized_upper_estimate_lattice e lat hC hr hf hrper hfper hbounded hA
    (fun x hx ↦ by have := (abs_le.mp (hL x hx)).1; linarith) hrL
    (fun x hx ↦ (le_abs_self _).trans (hbd x hx))
  have hm := moore_linearized_upper_estimate_lattice e lat hC hr (hf.const_smul (-1 : ℝ))
    hrper (hfper.smul (-1)) hbounded hA
    (fun x hx ↦ by
      rw [mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith) hrL
    (fun x hx ↦ by simpa using (neg_le_abs _).trans (hbd x hx))
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  change -1 * f x ≤ B - c * r x at hm'
  exact abs_le.mpr ⟨by linarith, hp'⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Interior ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem quaternionic_gradient_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F {x | r x < 0})
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 → |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x, r x = 0 → |directionalDerivative ψ v x| ≤ B) :
    ∀ x, r x ≤ 0 → |directionalDerivative ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  apply moore_linearized_barrier_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hψ (by norm_num) v) hrper
    (hψper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    rw [mooreLinearization_directional_eq_on_open hψ
      (isOpen_lt hr.continuous continuous_const) hF heq v hx]
    calc
      |directionalDerivative F v x| ≤ L := hdata x hx
      _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
theorem quaternionic_second_directional_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 →
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x, r x = 0 →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B) :
    ∀ x, r x ≤ 0 → directionalDerivative (directionalDerivative ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvper : LatticePeriodic e lat (directionalDerivative ψ v) :=
    hψper.fderiv.comp (fun D ↦ D v)
  apply moore_linearized_upper_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hv3 (by norm_num) v) hrper
    (hvper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    have hsecond := mooreLinearization_second_directional_ge hψ
      (isOpen_lt hr.continuous continuous_const) hA heq v hx
    have hc := mul_le_mul_of_nonneg_left (hcoercive x hx)
      (div_nonneg (mul_nonneg hL hM) hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at hc
    change 0 ≤ _ + ((L * M) / κ) * _
    nlinarith
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Gradient ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_gradient_bound_from_barriers_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hFper : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ G : ℝ, 0 < G ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  obtain ⟨m, hm, hmin⟩ := exists_lattice_positive_lower e lat hC hr.continuous
    hrper hbounded hne hF.continuous.continuousOn hFper hFpos
  obtain ⟨U, hU, hFU⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hF.continuous.continuousOn hFper
  obtain ⟨L, hL, hFL⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hF.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hFper.fderiv
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (boundary_gradient_norm_add_of_barriers
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB hub (Eventually.of_forall (fun _ ht ↦ ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |directionalDerivative F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |directionalDerivative (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := quaternionic_gradient_estimate_lattice hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL.le (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hFU z hz.le)⟩)
      hconvex hd hbv x hx
    change |directionalDerivative (fun z ↦ B₀ z + u z) v x| ≤ _
    convert hv using 1 ; dsimp [c] ; ring
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedGradient ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_gradient_bound_from_bounded_densities_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∀ {m U L : ℝ}, 0 < m → 0 ≤ U → 0 ≤ L →
    ∃ G : ℝ, 0 < G ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) →
      (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  intro m U L hm hU hL
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (boundary_gradient_norm_add_of_barriers
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB hub (Eventually.of_forall (fun _ ht ↦ ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |directionalDerivative F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |directionalDerivative (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := quaternionic_gradient_estimate_lattice hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, hFU z hz.le⟩)
      hconvex hd hbv x hx
    change |directionalDerivative (fun z ↦ B₀ z + u z) v x| ≤ _
    convert hv using 1 ; dsimp [c] ; ring
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedForcing ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem exists_bounded_density_rigid_forcing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀)
    {e : P → CoordinateSpace n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ L) →
      ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (e p) (realMatrixAction (realRepresentation (R p)))) x| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ realMatrixAction (realRepresentation (R p))
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  let T : Set (CoordinateSpace n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : CoordinateSpace n 4 × P ↦
      ‖OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e z.2) (A z.2)) z.1)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian_affineDerivative_family hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  obtain ⟨D, hDpos, hsize⟩ := exists_compact_family_affine_size_bound he hA hS
  refine ⟨L * D / κ + K, by positivity, ?_⟩
  intro F hF hFL p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ (e p) (A p)) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := complexify_shift_posSemidef _
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hXB.contDiffAt) (hDle p x hx)
  exact mooreLinearization_rigid_forcing hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ (mul_nonneg hL hDpos.le) hpos htrace (hsize F L hL hFL p x hx) hp
    (by simpa only [neg_one_smul] using hm)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedMixed ===
section
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem compact_family_mixed_hessian_bound_bounded_density
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (covectorNormal (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (CoordinateSpace n 4) :=
    (fun p : P × CoordinateSpace n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : CoordinateSpace n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e p)
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ boundaryFieldLinear r (z p) (e p)
  let t : P → CoordinateSpace n 4 := fun p ↦ boundaryFieldTranslation r (z p) (e p)
  have hR : Continuous R := continuous_boundaryRotation hr2 hz he hregp
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (adaptedRotation_spec (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := exists_bounded_density_rigid_forcing hB₀ ht hR hskew hK hκ hL₀
  obtain ⟨D, hD, hquad⟩ := exists_compact_boundary_quadratic hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := exists_compact_family_affine_size_bound ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro F hF hFL u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := covectorNormal (fderiv ℝ r x)
  have hnear (y : CoordinateSpace n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l ν)
      (covectorNormal_form (hregp p))
    simpa [ν, x, innerSL_apply_apply, covectorNormal_unit (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (adaptedRotation_jet (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := affineDerivative_abs_le_of_barriers (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, boundaryFieldTranslation, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y))
        (affineDerivative u (e p - A p x) (A p)) y| ≤
        C * OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce F hF (fun w hw ↦ hFL w hw.2) p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := boundary_mixed_hessian_centered hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedPeriodicMixed ===
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_mixed_hessian_bound_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (split : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := latticeSublevelCell split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := isCompact_latticeSublevelCell split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : T → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : T → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound_bounded_density hn hr hB₀ hreg
    hz he hcenter hL₀ hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro F hF hFL u hu huper huz hub hug hup hutr hueq x hx
  let y := latticeRepresentative split lat x
  have hy : y ∈ S := ⟨latticeRepresentative_mem_sublevelCell split lat hrper hbounded hx.le,
    by change r (latticeRepresentative split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  have h := hbound F hF hFL u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (covectorNormal (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Barriers ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_dirichlet_solution_barriers_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : CoordinateSpace n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : LatticePeriodic e lat B₀) (hrper : LatticePeriodic e lat r)
    (hFper : LatticePeriodic e lat F)
    (hA : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      LatticePeriodic e lat u →
      (∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    (fun x hx ↦ hzero x (hKD hx)) (fun x hx ↦ hFpos x (hKD hx))
  have hboundsD (x) (hx : r x ≤ 0) := hbounds _ (hrep x hx)
  simp only [(hBper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
    (hrper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative, hFper.representative] at hboundsD
  refine ⟨b, B, hb, hbB, ?_⟩
  intro u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).1.le
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Mixed ===
section
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_mixed_hessian_bound_lattice {n : ℕ} (hn : 1 ≤ n)
    (split : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hrper : LatticePeriodic split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := latticeSublevelCell split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := isCompact_latticeSublevelCell split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : T → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : T → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound hn hr hB₀ hF hreg
    hz he hcenter hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro u hu huper huz hub hug hup hutr hueq x hx
  let y := latticeRepresentative split lat x
  have hy : y ∈ S := ⟨latticeRepresentative_mem_sublevelCell split lat hrper hbounded hx.le,
    by change r (latticeRepresentative split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  have h := hbound u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (covectorNormal (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedBoundaryC2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_boundary_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ m U L : ℝ} (hm : 0 < m) (hU : 0 ≤ U) (hL : 0 ≤ L) (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_bounded_densities_lattice hn e lat hK hr2 hB₀
    hrper hBper hbounded hreg hb.le hbB hr₀ (fun x hx ↦ hconvex x hx.le) hm hU hL
  let κ := m / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨M, hM, hmixed⟩ := uniform_mixed_hessian_bound_bounded_density_lattice hn e lat hK hr hB₀
    hrper hbounded hreg hL hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hB2 hBper
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hr2 hrper
  obtain ⟨C, hC, hfull⟩ := boundary_hessian_bound_from_mixed_of_fixed_bounds hr2 hB2 hD₀ hDᵣ
    (fun x hx ↦ hBD x hx.le) (fun x hx ↦ hrD x hx.le) hreg hb hbB hr₀ hM.le hbase
    (fun x hx ↦ hconvex x hx.le) (F := U)
  refine ⟨C, hC, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq
  have hupi : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef :=
    fun x hx ↦ hup x (neg_of_mem_interior_regular_sublevel hreg hx)
  have hug := hgrad F hF hmin hFU hFL u hu huper huz hub hup (fun x hx ↦ hueq x hx.le)
  have hutr : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ OAI.LinearAlgebra.Moore.mooreDifferential (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have hxD : r x ≤ 0 := interior_subset (s := {x | r x ≤ 0}) hx
    have hupper : F x ≤ U := hFU x hxD
    have h := mooreDifferential_one_lower hn
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) (hupi x hx)
      (M := U)
      (by rw [hueq x hxD]; exact hupper)
    rw [hueq x hxD] at h
    exact (div_le_div_of_nonneg_right (hmin x hxD) (by positivity)).trans h
  apply hfull u (hu.of_le (by norm_num)) huz hub
    (hmixed F hF hFL u hu huper huz hub hug hupi hutr hueq)
  intro x hx
  rw [hueq x hx.le]
  rw [abs_of_pos (hm.trans_le (hmin x hx.le))]
  exact hFU x hx.le
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LogData ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem second_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hnear := ht.eventually (hf.eventually (by norm_num))
  have heq : deriv (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ f (x + t • v) v := by
    filter_upwards [hnear] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [heq.deriv_eq]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := hline 0
  have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hD.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v))
      (fderiv ℝ (fderiv ℝ f) x v) 0 := by
    exact hD'.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, add_zero, map_zero] using
    (hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv
theorem exists_log_second_directional_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {K : Set E} (hK : IsCompact K) (hpos : ∀ x ∈ K, 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x ∈ K, ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x := by
    intro x hx
    exact hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖) K := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.bddAbove_image hc
  let L := max D 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [second_deriv_line (hloc x hx)]
  have hb : ‖fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x‖ ≤ L :=
    (hD (mem_image_of_mem _ hx)).trans (by dsimp [L]; linarith [le_max_left D 0])
  have h := (bilinear_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg v)) (norm_nonneg v))
  have hlow := (neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v))
  nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.LogData ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_log_first_derivative_bound_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hFper : LatticePeriodic e lat F)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, r x ≤ 0 → ‖fderiv ℝ (fun z ↦ Real.log (F z)) x‖ ≤ L := by
  have hc : ContinuousOn (fun x ↦ fderiv ℝ (fun z ↦ Real.log (F z)) x)
      {x | r x ≤ 0} := by
    intro x hx
    exact ((hF.contDiffAt.log (hpos x hx).ne').fderiv_right
      (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  exact exists_lattice_norm_bound e lat hC hr hrper hbounded hc
    (hFper.comp Real.log).fderiv
theorem exists_log_second_directional_bound_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hFper : LatticePeriodic e lat F)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 := by
  have hloc : ∀ x, r x ≤ 0 → ContDiffAt ℝ 2 (fun z ↦ Real.log (F z)) x :=
    fun x hx ↦ hF.contDiffAt.log (hpos x hx).ne'
  have hc : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x)
      {x | r x ≤ 0} := by
    intro x hx
    exact (((hloc x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L, hL, hbound⟩ := exists_lattice_norm_bound e lat hC hr hrper hbounded hc
    (hFper.comp Real.log).fderiv.fderiv
  refine ⟨L, hL, ?_⟩
  intro x hx v
  rw [second_deriv_line (hloc x hx)]
  have h := (bilinear_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x) v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound x hx)
      (norm_nonneg v)) (norm_nonneg v))
  have hlow := neg_abs_le (fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (F z))) x v v)
  nlinarith
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.BoundedC2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ m M L₁ L : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m) (hM : 0 ≤ M)
    (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ M) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₁) →
      (∀ x, r x ≤ 0 → ∀ v, -L * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef := by
    intro x hx
    have hu : (OAI.LinearAlgebra.Moore.complexify (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← OAI.LinearAlgebra.Moore.complexify_add, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_solution_barriers_bounded_density_lattice hn e lat hK hne
    hB2 hr2 hbounded hBper hrper hbase hR hdet (U := M) hm
  obtain ⟨D, hD, hbnd⟩ := uniform_boundary_hessian_bound_bounded_density_lattice e lat hK hr
    (hB₀.of_le (by norm_num)) hrper hBper hbounded hreg hm hM hL₁ hb hbB hr₀
    (fun x hx ↦ hbase x hx.le) hconvex
  obtain ⟨R, hRpos, hrR⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let c := (L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  let H := d ^ 2 * ((d + 2) * (D + c * R))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨D + H + 1, by positivity, ?_⟩
  intro F hF hmin hFM hFL hlog u hu huper huz hup hueq x hx
  have hψ : ContDiff ℝ 4 (fun y ↦ B₀ y + u y) := hB₀.add hu
  have heqD : ∀ z, r z ≤ 0 →
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) z) = F z :=
    equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hψ.of_le (by norm_num)))
      hF.continuous (fun z hz ↦ hueq z (neg_of_mem_interior_regular_sublevel hreg hz))
  have hub := hbar F hmin hFM u (hu.of_le (by norm_num)) huper hup hueq huz
  have hboundary := hbnd F (hF.of_le (by norm_num)) hmin hFM hFL u (hu.of_le (by norm_num)) huper huz hub hup heqD
  by_cases hx0 : r x = 0
  · exact (hboundary x hx0).trans (by linarith)
  have hxneg : r x < 0 := lt_of_le_of_ne hx hx0
  have hrx : -r x ≤ R := (neg_le_abs _).trans
    (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hinner : D - c * r x ≤ D + c * R := by
    nlinarith [mul_le_mul_of_nonneg_left hrx hc]
  have hnorm : ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ H := by
    apply hessian_norm_le_of_quaternion_and_upper (hψ.of_le (by norm_num)).contDiffAt
      (hup x hxneg).posSemidef (show 0 ≤ D + c * R by positivity)
    intro v
    have hbdir (z) (hz : r z = 0) :
        directionalDerivative (directionalDerivative (fun y ↦ B₀ y + u y) v) v z ≤ D * ‖v‖ ^ 2 := by
      rw [directionalDerivative_twice (hψ.of_le (by norm_num))]
      calc
        _ ≤ |fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z v v| := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) z‖ * ‖v‖ * ‖v‖ := bilinear_abs_le _ _ _
        _ ≤ D * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hboundary z hz) (norm_nonneg v)) (norm_nonneg v)
        _ = _ := by ring
    have hv := quaternionic_second_directional_estimate_lattice hn e lat hK hψ hr2 hrper
      (hBper.add huper) hbounded hup hueq v hm hM hr₀ (mul_nonneg hL (sq_nonneg ‖v‖))
      (fun z hz ↦ ⟨hmin z hz.le, hFM z hz.le⟩)
      (fun z hz ↦ hconvex z hz.le)
      (fun z hz ↦ by simpa only [neg_mul] using hlog z hz.le v) hbdir x hx
    rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
    have hv' : fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x v v ≤ (D - c * r x) * ‖v‖ ^ 2 := by
      convert hv using 1 ; dsimp [c] ; ring
    exact hv'.trans (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
  exact hnorm.trans (by linarith)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DensityPath ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def densityPath (F₀ F₁ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (1 - t) * F₀ x + t * F₁ x
theorem contDiff_densityPath {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) (t : ℝ) :
    ContDiff ℝ 2 (densityPath F₀ F₁ t) :=
  (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
theorem contDiff_densityPath_joint {F₀ F₁ : E → ℝ}
    (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁) :
    ContDiff ℝ 2 (fun p : ℝ × E ↦ densityPath F₀ F₁ p.1 p.2) :=
  ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
    (contDiff_fst.mul (h₁.comp contDiff_snd))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem densityPath_pos {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < densityPath F₀ F₁ t x := by
  dsimp [densityPath]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)
omit [Fintype ι] in
theorem densityPath_periodic (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {F₀ F₁ : E → ℝ} (h₀ : LatticePeriodic e lat F₀) (h₁ : LatticePeriodic e lat F₁)
    (t : ℝ) : LatticePeriodic e lat (densityPath F₀ F₁ t) := by
  unfold densityPath
  exact (h₀.smul (1 - t)).add (h₁.smul t)
theorem densityPath_uniform_bounds_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ m U L : ℝ, 0 < m ∧ 0 < U ∧ 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 →
      m ≤ densityPath F₀ F₁ t x ∧ densityPath F₀ F₁ t x ≤ U ∧
      ‖fderiv ℝ (densityPath F₀ F₁ t) x‖ ≤ L := by
  obtain ⟨m₀, hm₀, hmin₀⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₀.continuous.continuousOn hp₀ hpos₀
  obtain ⟨m₁, hm₁, hmin₁⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₁.continuous.continuousOn hp₁ hpos₁
  obtain ⟨U₀, hU₀, hmax₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₀.continuous.continuousOn hp₀
  obtain ⟨U₁, hU₁, hmax₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₁.continuous.continuousOn hp₁
  obtain ⟨L₀, hL₀, hD₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₀.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₀.fderiv
  obtain ⟨L₁, hL₁, hD₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₁.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₁.fderiv
  refine ⟨min m₀ m₁, U₀ + U₁, L₀ + L₁, lt_min hm₀ hm₁, by positivity, by positivity, ?_⟩
  intro t ht x hx
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hl₀ := (min_le_left m₀ m₁).trans (hmin₀ x hx)
  have hl₁ := (min_le_right m₀ m₁).trans (hmin₁ x hx)
  have hu₀ : F₀ x ≤ U₀ := (le_abs_self _).trans (hmax₀ x hx)
  have hu₁ : F₁ x ≤ U₁ := (le_abs_self _).trans (hmax₁ x hx)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hl₀ ht', mul_le_mul_of_nonneg_left hl₁ ht.1]
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hu₀ ht', mul_le_mul_of_nonneg_left hu₁ ht.1,
      mul_nonneg ht.1 hU₀.le, mul_nonneg ht' hU₁.le]
  · have hd := (((h₀.differentiable (by norm_num) x).hasFDerivAt.const_smul (1 - t)).add
        ((h₁.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (densityPath F₀ F₁ t) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖(1 - t) • fderiv ℝ F₀ x‖ + ‖t • fderiv ℝ F₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖fderiv ℝ F₀ x‖ + t * ‖fderiv ℝ F₁ x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
      _ ≤ (1 - t) * L₀ + t * L₁ := add_le_add
        (mul_le_mul_of_nonneg_left (hD₀ x hx) ht') (mul_le_mul_of_nonneg_left (hD₁ x hx) ht.1)
      _ ≤ L₀ + L₁ := by nlinarith [mul_nonneg ht.1 hL₀.le, mul_nonneg ht' hL₁.le]
theorem densityPath_uniform_log_second_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 → ∀ v : E,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
        Real.log (densityPath F₀ F₁ t (x + s • v)))) 0 := by
  let C := latticeSublevelCell e lat K r
  have hC : IsCompact C := isCompact_latticeSublevelCell e lat hK hr
  let G : ℝ × E → ℝ := fun p ↦ densityPath F₀ F₁ p.1 p.2
  have hG : ContDiff ℝ 2 G := contDiff_densityPath_joint h₀ h₁
  obtain ⟨L, hL, hbound⟩ := exists_log_second_directional_bound hG
    (isCompact_Icc.prod hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ C))
    (fun p hp ↦ densityPath_pos (hpos₀ p.2 hp.2.2) (hpos₁ p.2 hp.2.2) hp.1)
  refine ⟨L, hL, ?_⟩
  intro t ht x hx v
  let y := latticeRepresentative e lat x
  have hy : y ∈ C := latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hraw := hbound (t, y) ⟨ht, hy⟩ (0, v)
  have hres : -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun s : ℝ ↦
      Real.log (densityPath F₀ F₁ t (y + s • v)))) 0 := by
    simpa [G, Prod.norm_def, max_eq_right (norm_nonneg v)] using hraw
  have hp := densityPath_periodic e lat hp₀ hp₁ t
  have hloc (z) (hz : r z ≤ 0) :
      ContDiffAt ℝ 2 (fun w ↦ Real.log (densityPath F₀ F₁ t w)) z :=
    (contDiff_densityPath h₀ h₁ t).contDiffAt.log
      (densityPath_pos (hpos₀ z hz) (hpos₁ z hz) ht).ne'
  rw [second_deriv_line (hloc x hx)]
  rw [second_deriv_line (hloc y hy.2)] at hres
  have heq := ((hp.comp Real.log).fderiv.fderiv).representative x
  change fderiv ℝ (fderiv ℝ (fun w ↦ Real.log (densityPath F₀ F₁ t w))) y = _ at heq
  rwa [heq] at hres
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.C2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem uniform_hessian_bound_densityPath_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  obtain ⟨m, U, L₁, hm, hU, hL₁, hb⟩ := densityPath_uniform_bounds_lattice e lat hK
    hr.continuous hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨L₂, hL₂, hlog⟩ := densityPath_uniform_log_second_lattice e lat hK
    hr.continuous hrper hbounded hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨C, hC, hbound⟩ := uniform_hessian_bound_bounded_density_lattice e lat hK
    hr hB₀ hrper hBper hbounded hne hreg hr₀ hm hU.le hL₁.le hL₂.le hbase hdet hconvex
  refine ⟨C, hC, ?_⟩
  intro t ht
  exact hbound (densityPath F₀ F₁ t) (contDiff_densityPath hF₀ hF₁ t)
    (fun x hx ↦ (hb t ht x hx).1) (fun x hx ↦ (hb t ht x hx).2.1)
    (fun x hx ↦ (hb t ht x hx).2.2) (hlog t ht)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InitialDensity ===
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem contDiff_quaternionHessian_two {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 4 ψ) :
    ContDiff ℝ 2 (quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hH : ContDiff ℝ 2 (realHessian ψ) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (hessianMatrixCLM e).contDiff.comp hH
public def initialDensity {n : ℕ} (B₀ r : CoordinateSpace n 4 → ℝ) (x : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + r y) x)
theorem contDiff_initialDensity {n : ℕ} {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : ContDiff ℝ 4 B₀) (hr : ContDiff ℝ 4 r) :
    ContDiff ℝ 2 (initialDensity B₀ r) :=
  (OAI.LinearAlgebra.Moore.contDiff_mooreDet n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots (hB.add hr))
theorem initialDensity_pos {n : ℕ} {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4}
    (hbase : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    0 < initialDensity B₀ r x := by
  apply OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef
  have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB hr (1 : ℝ) x
  simp only [one_smul] at hadd
  rw [hadd, OAI.LinearAlgebra.Moore.complexify_add]
  exact Matrix.PosDef.posSemidef_add hbase hconvex
theorem initialDensity_periodic {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {B₀ r : CoordinateSpace n 4 → ℝ}
    (hB : LatticePeriodic e lat B₀) (hr : LatticePeriodic e lat r) :
    LatticePeriodic e lat (initialDensity B₀ r) :=
  ((hB.add hr).quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp (OAI.LinearAlgebra.Moore.mooreDet n)
theorem initialDensity_path_zero {n : ℕ} (B₀ r F : CoordinateSpace n 4 → ℝ) :
    densityPath (initialDensity B₀ r) F 0 = initialDensity B₀ r := by
  funext x
  simp [densityPath]
theorem initialDensity_path_one {n : ℕ} (B₀ r F : CoordinateSpace n 4 → ℝ) :
    densityPath (initialDensity B₀ r) F 1 = F := by
  funext x
  simp [densityPath]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.Solution ===
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public structure SmoothPathSolution {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) where
  t : ℝ
  parameter : t ∈ Icc (0 : ℝ) 1
  u : CoordinateSpace n 4 → ℝ
  smooth : ContDiff ℝ 4 u
  periodic : LatticePeriodic e lat u
  zero : ∀ x, r x = 0 → u x = 0
  positive : ∀ x, r x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef
  equation : ∀ x, r x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = densityPath F₀ F₁ t x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InitialSolution ===
section
open Set Module
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def SmoothPathSolution.initial {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F : CoordinateSpace n 4 → ℝ)
    (hr : ContDiff ℝ 4 r) (hB : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r)
    (hbase : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    SmoothPathSolution e lat r B₀ (initialDensity B₀ r) F where
  t := 0
  parameter := by constructor <;> norm_num
  u := r
  smooth := hr
  periodic := hrper
  zero := fun _ hx ↦ hx
  positive := by
    intro x hx
    have hadd := quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots
      (hB.of_le (by norm_num)) (hr.of_le (by norm_num)) (1 : ℝ) x
    simp only [one_smul] at hadd
    rw [hadd, OAI.LinearAlgebra.Moore.complexify_add]
    exact Matrix.PosDef.posSemidef_add (hbase x hx.le) (hpos x hx.le)
  equation := by
    intro x _
    simp [densityPath, initialDensity]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Method ===
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet
theorem continuity_method_interval (P : ℝ → Prop) (hzero : P 0)
    (hclosed : ∀ (s : ℕ → ℝ) (t : ℝ), (∀ k, s k ∈ Icc (0 : ℝ) 1) →
      (∀ k, P (s k)) → t ∈ Icc (0 : ℝ) 1 → Tendsto s atTop (𝓝 t) → P t)
    (hopen : ∀ t ∈ Icc (0 : ℝ) 1, P t →
      ∀ᶠ y in 𝓝 t, y ∈ Icc (0 : ℝ) 1 → P y) :
    ∀ t ∈ Icc (0 : ℝ) 1, P t := by
  let S : Set (Icc (0 : ℝ) 1) := {t | P t}
  have hSclosed : IsClosed S := IsSeqClosed.isClosed (by
    intro s t hs ht
    exact hclosed (fun k => (s k).val) t (fun k => (s k).property) hs t.property
      ((continuous_subtype_val.tendsto t).comp ht))
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [(continuous_subtype_val.tendsto t).eventually
      (hopen t t.property ht)] with y hy
    exact hy y.property
  have hfull : S = univ := (show IsClopen S from ⟨hSclosed,hSopen⟩).eq_univ
    ⟨⟨0,by constructor <;> norm_num⟩,hzero⟩
  intro t ht
  have hm : (⟨t,ht⟩ : Icc (0 : ℝ) 1) ∈ S := hfull ▸ mem_univ _
  exact hm
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def SmoothPathSolvable
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ) (t : ℝ) : Prop :=
  ∃ s : SmoothPathSolution e lat r B₀ F₀ F₁, s.t = t
theorem SmoothPathSolvable.all_parameters
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ}
    (hzero : SmoothPathSolvable e lat r B₀ F₀ F₁ 0)
    (hclosed : ∀ (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 → Tendsto (fun k => (s k).t) atTop (𝓝 t) →
      SmoothPathSolvable e lat r B₀ F₀ F₁ t)
    (hopen : ∀ s : SmoothPathSolution e lat r B₀ F₀ F₁,
      ∀ᶠ y in 𝓝 s.t, y ∈ Icc (0 : ℝ) 1 → SmoothPathSolvable e lat r B₀ F₀ F₁ y) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  apply continuity_method_interval _ hzero
  · intro a t _ ha ht hat
    choose s hs using ha
    apply hclosed s t ht
    simpa only [hs] using hat
  · intro t _ ht
    obtain ⟨s,rfl⟩ := ht
    exact hopen s
open scoped ComplexOrder Matrix.Norms.Elementwise
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem SmoothPathSolvable.of_classical_potential
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hB₀ : ContDiff ℝ 4 B₀) (hB₀p : LatticePeriodic e lat B₀)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 4 ψ)
    (hψp : LatticePeriodic e lat ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψeq : ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) =
      densityPath F₀ F₁ t x) :
    SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  have hfun : (fun x => B₀ x+(ψ x-B₀ x)) = ψ := by funext x; ring
  refine ⟨{
    t := t
    parameter := ht
    u := fun x => ψ x-B₀ x
    smooth := hψ.sub hB₀
    periodic := by
      intro x l
      change ψ (e.symm ((e x).1+(l:P),(e x).2)) -
        B₀ (e.symm ((e x).1+(l:P),(e x).2)) = ψ x-B₀ x
      rw [hψp x l,hB₀p x l]
    zero := fun x hx => sub_eq_zero.mpr (hψbd x hx)
    positive := ?_
    equation := ?_
  },rfl⟩
  · intro x hx
    rw [hfun]
    exact hψpos x hx.le
  · intro x hx
    rw [hfun]
    exact hψeq x hx.le
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonInverse ===
section
noncomputable section
open _root_.MeasureTheory Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
public def poissonNormalization (m : ℕ) : ℝ :=
  (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)
theorem poissonNormalization_ne_zero {m : ℕ} (hm : 3 ≤ m) : poissonNormalization m ≠ 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero (mul_ne_zero (by linarith) hV.ne') (by linarith)
public def poissonPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (poissonNormalization m)⁻¹ • newtonianPotential f
theorem contDiff_poissonPotential {m : ℕ} (hm : 1 ≤ m) {k : ℕ∞}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (poissonPotential f) := by
  simpa only [poissonPotential, Pi.smul_apply] using!
    (contDiff_newtonianPotential hm f hf hfc).const_smul (poissonNormalization m)⁻¹
theorem laplacian_poissonPotential {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (poissonPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x = f x := by
  rw [poissonPotential, laplacian_smul _
    (contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc).contDiffAt,
    laplacian_newtonianPotential (show 2 ≤ m by omega) f hf hfc x]
  change (poissonNormalization m)⁻¹ * (poissonNormalization m * f x) = f x
  rw [← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonSharp ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
theorem second_fderiv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (c • f) = c • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by norm_num) y) c
  rw [he]
  exact fderiv_const_smul (hDf.differentiable one_ne_zero x) c
theorem poissonPotential_hessian_holder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_hessian_holder (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh x z) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Representation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_laplacian {m : ℕ} (hm : 2 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin m)) :
    newtonianPotential (laplacian u) x = poissonNormalization m * u x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => newtonianKernel m y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) := by
    apply newtonianPotential_integrable (show 1 ≤ m by omega)
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) _ _ x
    · exact (hDD.clm_apply continuous_const).clm_apply continuous_const
    · exact ((huc.fderiv ℝ).fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  calc
    _ = ∫ y, ∑ i : Fin m, newtonianKernel m y *
        fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
      simp only [newtonianPotential, laplacian_coordinate, Finset.mul_sum]
    _ = ∑ i : Fin m, newtonianPotential (fun y => fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = laplacian (newtonianPotential u) x := by
      rw [laplacian_coordinate]
      apply Finset.sum_congr rfl
      intro i hi
      exact (second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) u hu huc x _ _).symm
    _ = _ := laplacian_newtonianPotential hm u hu huc x
theorem poissonPotential_laplacian {m : ℕ} (hm : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    poissonPotential (laplacian u) = u := by
  funext x
  change (poissonNormalization m)⁻¹ * newtonianPotential (laplacian u) x = u x
  rw [newtonianPotential_laplacian (show 2 ≤ m by omega) u hu huc,
    ← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]
theorem contDiff_laplacian_of_four {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (laplacian u) := by
  have hD : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ContDiff.sum fun i _ => (hDD.clm_apply contDiff_const).clm_apply contDiff_const
theorem hasCompactSupport_laplacian {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (huc : HasCompactSupport u) : HasCompactSupport (laplacian u) := by
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ((huc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      ∑ i : Fin m, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (by simp)
theorem compact_schauder_estimate {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 4 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := poissonPotential_hessian_holder hm hα hα1
  refine ⟨C, hC, ?_⟩
  intro u hu huc H hH hh x z
  have h := hb (laplacian u) (contDiff_laplacian_of_four u hu) (hasCompactSupport_laplacian u huc) H hH hh x z
  rw [poissonPotential_laplacian hm u (hu.of_le (by norm_num)) huc] at h
  exact h
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Compact ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem continuous_laplacian_of_two {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
theorem laplacian_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    laplacian (smoothData φ u) = smoothData φ (laplacian u) := by
  funext x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => φ.normed volume y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed ((hDD.clm_apply continuous_const).clm_apply continuous_const).locallyIntegrable x
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_smoothData φ u hu huc]
  simp only [smoothData, scalarConvolution]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [laplacian_coordinate, Finset.mul_sum]
theorem compact_schauder_estimate_C2 {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate hm hα hα1
  refine ⟨(m : ℝ) * m * C + 1, by positivity, ?_⟩
  intro u hu huc H hH hh x z
  have hk (k : ℕ) : ‖fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
      fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
    apply hb _ ((contDiff_smoothData _ u hu.continuous).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hasCompactSupport_smoothData _ u huc) H hH
    intro a b
    rw [laplacian_smoothData _ u hu huc]
    exact smoothData_holder _ _ (continuous_laplacian_of_two u hu) hh a b
  have he (i j : Fin m) : |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖z - x‖ ^ α := by
    have ht := ((second_fderiv_smoothData_tendsto u hu huc z
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).sub
      (second_fderiv_smoothData_tendsto u hu huc x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))).abs
    have hb' (k : ℕ) := (euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
       fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x) i j).trans (hk k)
    simpa using le_of_tendsto ht (Eventually.of_forall fun k => by simpa using hb' k)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C * H * ‖z - x‖ ^ α :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (m : ℝ) * m * C * H * ‖z - x‖ ^ α := by simp; ring
    _ ≤ ((m : ℝ) * m * C + 1) * H * ‖z - x‖ ^ α := by gcongr; linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def levelGlue (ℓ : E → ℝ) (f g : E → F) (x : E) : F :=
  if 0 ≤ ℓ x then f x else g x
theorem hasFDerivAt_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (x : E) (f' g' : E →L[ℝ] F) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hval : ∀ y, ℓ y = 0 → f y = g y) (hder : ℓ x = 0 → f' = g') :
    HasFDerivAt (levelGlue ℓ f g) (if 0 ≤ ℓ x then f' else g') x := by
  rcases lt_trichotomy 0 (ℓ x) with hx | hx | hx
  · rw [if_pos hx.le]
    apply hf.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hℓ).mem_nhds hx] with y hy
    exact if_pos (le_of_lt hy)
  · have hx0 : ℓ x = 0 := hx.symm
    rw [if_pos (by linarith)]
    have hp : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | 0 ≤ ℓ y} x := by
      apply hf.hasFDerivWithinAt.congr'
      · intro y hy
        exact if_pos hy
      · exact hx0.ge
    have hm : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | ℓ y ≤ 0} x := by
      rw [hder hx0]
      apply hg.hasFDerivWithinAt.congr'
      · intro y hy
        by_cases hh : 0 ≤ ℓ y
        · exact (if_pos hh).trans (hval y (le_antisymm hy hh))
        · exact if_neg hh
      · exact hx0.le
    have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = Set.univ := by
      ext y
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (ℓ y)
    simpa only [hu, hasFDerivWithinAt_univ] using hp.union hm
  · rw [if_neg (not_le.mpr hx)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hℓ continuous_const).mem_nhds hx] with y hy
    exact if_neg (not_le.mpr hy)
theorem contDiff_one_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) :
    ContDiff ℝ 1 (levelGlue ℓ f g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g), ?_, ?_⟩
  · exact (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      continuous_const hℓ (fun x hx => hder x hx.symm)
  · intro x
    exact hasFDerivAt_levelGlue ℓ hℓ f g x _ _
      (hf.differentiable one_ne_zero x).hasFDerivAt
      (hg.differentiable one_ne_zero x).hasFDerivAt hval (hder x)
theorem fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) (x : E) :
    fderiv ℝ (levelGlue ℓ f g) x = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) x :=
  (hasFDerivAt_levelGlue ℓ hℓ f g x _ _ (hf x).hasFDerivAt (hg x).hasFDerivAt
    hval (hder x)).fderiv
theorem contDiff_two_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    ContDiff ℝ 2 (levelGlue ℓ f g) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (levelGlue ℓ f g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_levelGlue ℓ hℓ f g (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) hval hder).differentiable one_ne_zero, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
      funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) hval hder)
    rw [he]
    exact contDiff_one_levelGlue ℓ hℓ _ _ (hf.fderiv_right (by norm_num))
      (hg.fderiv_right (by norm_num)) hder hsec
theorem second_fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y)
    (x : E) : fderiv ℝ (fderiv ℝ (levelGlue ℓ f g)) x =
      levelGlue ℓ (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x := by
  have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
    funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) hval hder)
  rw [he]
  exact fderiv_levelGlue ℓ hℓ _ _ ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hder hsec x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f : E → F)
    (hp : ContinuousOn f {x | 0 ≤ ℓ x}) (hm : ContinuousOn f {x | ℓ x ≤ 0}) :
    Continuous f := by
  have hu : {x | 0 ≤ ℓ x} ∪ {x | ℓ x ≤ 0} = univ := by
    ext x
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  have h := (continuousOn_union_iff_of_isClosed
    (isClosed_le continuous_const hℓ) (isClosed_le hℓ continuous_const)).mpr ⟨hp, hm⟩
  simpa only [hu, continuousOn_univ] using h
theorem hasFDerivAt_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f : E → F) (D : E → E →L[ℝ] F)
    (hp : ∀ x, 0 ≤ ℓ x → HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x)
    (hm : ∀ x, ℓ x ≤ 0 → HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x)
    (x : E) : HasFDerivAt f (D x) x := by
  have hpos : HasFDerivWithinAt f (D x) {y | 0 ≤ ℓ y} x := by
    by_cases hx : 0 ≤ ℓ x
    · exact hp x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le continuous_const hℓ).closure_eq, Set.mem_ofPred_eq] using hx
  have hneg : HasFDerivWithinAt f (D x) {y | ℓ y ≤ 0} x := by
    by_cases hx : ℓ x ≤ 0
    · exact hm x hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa only [(isClosed_le hℓ continuous_const).closure_eq, Set.mem_ofPred_eq] using hx
  have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = univ := by
    ext y
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  simpa only [hu, hasFDerivWithinAt_univ] using hpos.union hneg
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_levelGlue_of_closed_halves (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    (f g : E → F) (hf : ContinuousOn f {x | 0 ≤ ℓ x})
    (hg : ContinuousOn g {x | ℓ x ≤ 0})
    (heq : ∀ x, ℓ x = 0 → f x = g x) : Continuous (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g) := by
  apply continuous_of_closed_halves ℓ hℓ
  · apply hf.congr
    intro x hx
    exact if_pos hx
  · apply hg.congr
    intro x hx
    by_cases hp : 0 ≤ ℓ x
    · exact (if_pos hp).trans (heq x (le_antisymm hx hp))
    · exact if_neg hp
theorem hasFTaylorSeriesUpTo_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ)
    {N : ℕ} (f g : E → F) (p q : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x})
    (hq : HasFTaylorSeriesUpToOn N g q {x | ℓ x ≤ 0})
    (heq : ∀ m ≤ N, ∀ x, ℓ x = 0 → p x m = q x m) :
    HasFTaylorSeriesUpTo N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f g)
      (fun x m => OAI.Analysis.PDE.Schauder.levelGlue ℓ (fun y => p y m) (fun y => q y m) x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ ℓ x
    · simpa only [OAI.Analysis.PDE.Schauder.levelGlue, if_pos hx] using hp.zero_eq x hx
    · simpa only [OAI.Analysis.PDE.Schauder.levelGlue, if_neg hx] using hq.zero_eq x (le_of_not_ge hx)
  · intro m hm
    have hmN : m < N := by exact_mod_cast hm
    apply hasFDerivAt_of_closed_halves ℓ hℓ
    · intro x hx
      simp only [OAI.Analysis.PDE.Schauder.levelGlue, if_pos hx]
      apply (hp.fderivWithin m hm x hx).congr'
      · intro y hy
        exact if_pos hy
      · exact hx
    · intro x hx
      have hd : OAI.Analysis.PDE.Schauder.levelGlue ℓ (fun y => p y m.succ) (fun y => q y m.succ) x = q x m.succ := by
        by_cases hp0 : 0 ≤ ℓ x
        · exact (if_pos hp0).trans (heq _ (by omega) x (le_antisymm hx hp0))
        · exact if_neg hp0
      rw [hd]
      apply (hq.fderivWithin m hm x hx).congr'
      · intro y hy
        by_cases hp0 : 0 ≤ ℓ y
        · exact (if_pos hp0).trans (heq m (by omega) y (le_antisymm hy hp0))
        · exact if_neg hp0
      · exact hx
  · intro m hm
    apply continuous_levelGlue_of_closed_halves ℓ hℓ _ _ (hp.cont m hm) (hq.cont m hm)
    exact heq m (by exact_mod_cast hm)
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients ===
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
public def reflectionNode {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)
public def reflectionCoefficient (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ reflectionNode j).eval 1
theorem reflectionNode_negative {N : ℕ} (j : Fin N) : reflectionNode j<0 := by
  dsimp [reflectionNode]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]
theorem reflectionNode_injective (N : ℕ) : Function.Injective (@reflectionNode N) := by
  intro i j hij
  apply Fin.ext
  dsimp [reflectionNode] at hij
  have hc : (i.val:ℝ)=j.val := by linarith
  exact_mod_cast hc
theorem reflectionCoefficient_moment {N r : ℕ} (hr : r<N) :
    ∑ j : Fin N, reflectionCoefficient N j * reflectionNode j ^ r = 1 := by
  have hinj : Set.InjOn (@reflectionNode N) (Finset.univ : Finset (Fin N)) :=
    (reflectionNode_injective N).injOn
  have hdeg : ((X : ℝ[X])^r).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have he := congrArg (Polynomial.eval (1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectionCoefficient]
  ring
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments ===
section
noncomputable section
open Set
open scoped BigOperators
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.Normed.Function.Sobolev
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem multilinear_piecewise_smul {q : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F)
    (t v : Fin q → E) (s : Finset (Fin q)) (a : ℝ) :
    A (s.piecewise (fun i => a • v i) t) = a ^ s.card • A (s.piecewise v t) := by
  classical
  have he : s.piecewise (fun i => a • v i) t =
      s.piecewise (fun i => a • s.piecewise v t i) (s.piecewise v t) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [he, A.map_piecewise_smul]
  simp
theorem reflection_multilinear_moments {N q : ℕ} (hq : q < N)
    (A : MultilinearMap ℝ (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A (fun i => t i + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • v i)) = A (fun i => t i + v i) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he, A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact multilinear_piecewise_smul A t v s a
  simp_rw [hexpand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hm (s : Finset (Fin q)) :
      (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j * OAI.Analysis.Normed.Function.Sobolev.reflectionNode j ^ s.card) = 1 := by
    apply OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient_moment
    have hcard : s.card ≤ q := by simpa using s.card_le_univ
    omega
  simp_rw [← Finset.sum_smul, hm, one_smul]
  have he : (fun i => t i + v i) = v + t := by funext i; simp only [Pi.add_apply, add_comm]
  rw [he, A.map_add_univ]
theorem reflection_continuousMultilinear_moments {N q : ℕ} (hq : q < N)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (T R : E →L[ℝ] E) (hTR : T + R = ContinuousLinearMap.id ℝ E) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => T + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • R)) = A := by
  classical
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    A (fun i => T (v i) + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • R (v i))) = A v
  calc
    _ = A (fun i => T (v i) + R (v i)) :=
      reflection_multilinear_moments hq A.toMultilinearMap (fun i => T (v i)) (fun i => R (v i))
    _ = A v := by
      congr 1
      funext i
      exact congrArg (fun L : E →L[ℝ] E => L (v i)) hTR
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map ===
section
noncomputable section
open Set
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def reflectionLinear (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν
theorem reflectionLinear_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) (x : E) :
    reflectionLinear ℓ ν a x = x - ℓ x • ν + a • (ℓ x • ν) := rfl
theorem reflectionLinear_normal (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (a : ℝ) (x : E) : ℓ (reflectionLinear ℓ ν a x) = a * ℓ x := by
  simp only [reflectionLinear_apply, map_add, map_sub, map_smul, hν, smul_eq_mul, mul_one]
  ring
theorem reflectionLinear_boundary (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ)
    {x : E} (hx : ℓ x = 0) : reflectionLinear ℓ ν a x = x := by
  simp only [reflectionLinear_apply, hx, zero_smul, sub_zero, smul_zero, add_zero]
theorem reflectionLinear_maps_negative (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {a : ℝ} (ha : a ≤ 0) :
    MapsTo (reflectionLinear ℓ ν a) {x | ℓ x ≤ 0} {x | 0 ≤ ℓ x} := by
  intro x hx
  change 0 ≤ ℓ (reflectionLinear ℓ ν a x)
  rw [reflectionLinear_normal ℓ ν hν]
  exact mul_nonneg_of_nonpos_of_nonpos ha hx
theorem reflectionLinear_jet_moments {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N q : ℕ} (hq : q < N) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))) = A :=
  reflection_continuousMultilinear_moments hq A _ _ (sub_add_cancel _ _)
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor ===
section
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.Normed.Function.Sobolev OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem taylor_zero (N : ℕ) (s : Set E) :
    HasFTaylorSeriesUpToOn N (fun _ : E => (0 : F))
      (fun _ : E => (0 : FormalMultilinearSeries ℝ E F)) s := by
  constructor
  · intro x hx
    rfl
  · intro m hm x hx
    have h := (hasFDerivAt_const (𝕜 := ℝ)
      (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) x).hasFDerivWithinAt (s := s)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl)
  · intro m hm
    exact continuousOn_const
theorem taylor_const_smul {N : ℕ} {s : Set E} {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hp : HasFTaylorSeriesUpToOn N f p s) (c : ℝ) :
    HasFTaylorSeriesUpToOn N (fun x => c • f x) (fun x m => c • p x m) s := by
  constructor
  · intro x hx
    change c • (p x 0).curry0 = c • f x
    rw [hp.zero_eq x hx]
  · intro m hm x hx
    have h := (hp.fderivWithin m hm x hx).const_smul c
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => rfl)
  · intro m hm
    exact (hp.cont m hm).const_smul c
theorem taylor_finset_sum {N : ℕ} {s : Set E} {ι : Type*} (t : Finset ι)
    (f : ι → E → F) (p : ι → E → FormalMultilinearSeries ℝ E F)
    (hp : ∀ i ∈ t, HasFTaylorSeriesUpToOn N (f i) (p i) s) :
    HasFTaylorSeriesUpToOn N (fun x => ∑ i ∈ t, f i x)
      (fun x m => ∑ i ∈ t, p i x m) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine (taylor_zero (F := F) N s).congr_series ?_ |>.congr ?_
    · intro m hm x hx
      simp
    · intro x hx
      simp
  | @insert i t hi ih =>
    have hh := (hp i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
    refine (hh.congr ?_).congr_series ?_
    · intro x hx
      simp only [Finset.sum_insert hi, Pi.add_apply]
    · intro m hm x hx
      simp [Finset.sum_insert hi]
      rfl
public def reflectedValue (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j • f (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x)
public def reflectedTaylor (N : ℕ) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (p : E → FormalMultilinearSeries ℝ E F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun m => ∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    (p (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j) x) m).compContinuousLinearMap
      (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))
theorem reflectedTaylor_boundary {N m : ℕ} (hm : m < N)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (p : E → FormalMultilinearSeries ℝ E F)
    {x : E} (hx : ℓ x = 0) : reflectedTaylor N ℓ ν p x m = p x m := by
  unfold reflectedTaylor
  simp_rw [reflectionLinear_boundary ℓ ν _ hx]
  exact reflectionLinear_jet_moments hm ℓ ν (p x m)
theorem reflectedTaylor_hasFTaylor {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    HasFTaylorSeriesUpToOn N (reflectedValue (N+1) ℓ ν f)
      (reflectedTaylor (N+1) ℓ ν p) {x | ℓ x ≤ 0} := by
  apply taylor_finset_sum
  intro j hj
  apply taylor_const_smul
  apply (hp.compContinuousLinearMap (reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))).mono
  exact reflectionLinear_maps_negative ℓ ν hν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode_negative j).le
theorem contDiff_finite_reflection {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (f : E → F) (p : E → FormalMultilinearSeries ℝ E F)
    (hp : HasFTaylorSeriesUpToOn N f p {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) := by
  apply HasFTaylorSeriesUpTo.contDiff
  apply hasFTaylorSeriesUpTo_levelGlue ℓ ℓ.continuous f _ p _ hp
    (reflectedTaylor_hasFTaylor ℓ ν hν f p hp)
  intro m hm x hx
  exact (reflectedTaylor_boundary (by omega) ℓ ν p hx).symm
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem uniqueDiffOn_positive_halfspace (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) :
    UniqueDiffOn ℝ {x | 0 ≤ ℓ x} := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge
      (show IsLinearMap ℝ (fun x => ℓ x) from ⟨ℓ.map_add, ℓ.map_smul⟩) 0
  · refine ⟨ν, ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hopen : IsOpen {x : E | (0 : ℝ) < ℓ x} :=
      isOpen_lt continuous_const ℓ.continuous
    have hmem : ν ∈ {x : E | (0 : ℝ) < ℓ x} := by
      simpa only [Set.mem_ofPred_eq, hν] using (zero_lt_one : (0 : ℝ) < 1)
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro x hx
    change 0 ≤ ℓ x
    exact le_of_lt hx
theorem contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ContDiff ℝ N (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) ∧
      EqOn (OAI.Analysis.PDE.Schauder.levelGlue ℓ f (reflectedValue (N+1) ℓ ν f)) f {x | 0 ≤ ℓ x} := by
  refine ⟨contDiff_finite_reflection ℓ ν hν f _
    (hf.ftaylorSeriesWithin (uniqueDiffOn_positive_halfspace ℓ ν hν)), ?_⟩
  intro x hx
  exact if_pos hx
theorem exists_contDiff_extension_of_contDiffOn_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1) (f : E → F)
    (hf : ContDiffOn ℝ N f {x | 0 ≤ ℓ x}) :
    ∃ g : E → F, ContDiff ℝ N g ∧ EqOn g f {x | 0 ≤ ℓ x} :=
  ⟨_, contDiff_extension_of_contDiffOn_halfspace ℓ ν hν f hf⟩
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem contDiffOn_cutoff_smul {N : ℕ} {s U : Set E} (hU : IsOpen U)
    (f : E → F) (hf : ContDiffOn ℝ N f (s ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ContDiffOn ℝ N (fun x => η x • f x) s := by
  intro x hx
  by_cases hxU : x ∈ U
  · have hfx : ContDiffWithinAt ℝ N f s x :=
      (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx, hxU⟩)
    exact hη.contDiffAt.contDiffWithinAt.smul hfx
  · have hnot : x ∉ tsupport η := fun h => hxU (hsupport h)
    have he : (fun y => η y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
theorem exists_contDiff_extension_of_local_halfspace {N : ℕ}
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ U))
    (η : E → ℝ) (hη : ContDiff ℝ N η) (hsupport : tsupport η ⊆ U) :
    ∃ g : E → F, ContDiff ℝ N g ∧
      ∀ x, 0 ≤ ℓ x → η x = 1 → g x = f x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_contDiffOn_halfspace ℓ ν hν
    (fun x => η x • f x) (contDiffOn_cutoff_smul hU f hf η hη hsupport)
  refine ⟨g, hg, ?_⟩
  intro x hx hηx
  simpa only [hηx, one_smul] using heq hx
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_halfball
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/2)) := by
  let b : ContDiffBump (0 : (EuclideanSpace ℝ (Fin m))) := ⟨R/2, 3*R/4, by positivity, by linarith⟩
  have hb : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ ball 0 R := by
    have hs : tsupport (b : (EuclideanSpace ℝ (Fin m)) → ℝ) ⊆ closedBall 0 (3*R/4) := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      change b x ≠ 0 at hx
      by_contra hn
      have hdist : 3*R/4 ≤ dist x 0 := (lt_of_not_ge hn).le
      exact hx (b.zero_of_le_dist hdist)
    exact hs.trans (closedBall_subset_ball (by linarith))
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_of_local_halfspace ℓ ν hν
    isOpen_ball f hf b b.contDiff hb
  refine ⟨g, hg, ?_⟩
  intro x hx
  exact heq x hx.1 (b.one_of_mem_closedBall hx.2)
theorem exists_contDiff_extension_coordinate_halfball
    (k : Fin m) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ x k} ∩ ball 0 R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ x k} ∩ closedBall 0 (R/2)) := by
  exact exists_contDiff_extension_halfball (EuclideanSpace.proj k)
    (EuclideanSpace.single k 1) (by simp) hR f hf
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Chart ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_in_chart
    (k : Fin m) (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (f : (EuclideanSpace ℝ (Fin m)) → F)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (G P : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ N G) (hP : ContDiff ℝ N P)
    {a : (EuclideanSpace ℝ (Fin m))} (hPa : P a = 0) {U V : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (h0U : 0 ∈ U) (hV : IsOpen V) (haV : a ∈ V)
    (hGP : ∀ x ∈ V, G (P x) = x)
    (hside : ∀ z ∈ U, r (G z) ≤ 0 ↔ 0 ≤ z k) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  have hfg : ContDiffOn ℝ N (fun z => f (G z))
      ({z | 0 ≤ z k} ∩ ball 0 R) := by
    exact hf.comp hG.contDiffOn (fun z hz => (hside z (hRU hz.2)).mpr hz.1)
  obtain ⟨g, hg, hgeq⟩ := exists_contDiff_extension_coordinate_halfball k hR
    (fun z => f (G z)) hfg
  refine ⟨V ∩ P ⁻¹' ball 0 (R/2), hV.inter (isOpen_ball.preimage hP.continuous),
    ⟨haV, ?_⟩, fun x => g (P x), hg.comp hP, ?_⟩
  · simpa only [mem_preimage, hPa, mem_ball, dist_self] using (show 0 < R/2 by positivity)
  · intro x hx hxr
    have hxU : P x ∈ U := hRU (ball_subset_ball (by linarith) hx.2)
    have hpos : 0 ≤ P x k := (hside (P x) hxU).mp (by simpa only [hGP x hx.1] using hxr)
    exact (hgeq ⟨hpos, ball_subset_closedBall hx.2⟩).trans (congrArg f (hGP x hx.1))
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Local ===
section
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_contDiff_extension_of_local {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i _ ↦ (hg i).contDiffAt)
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
theorem exists_contDiff_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Flattening ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def flatteningMap (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w
theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]
theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring
theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)
theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Bounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩
theorem eventually_derivative_close_id {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (hD : fderiv ℝ f x = ContinuousLinearMap.id ℝ E) :
    ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hc : ContinuousAt (fun y => ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).continuousAt.sub continuousAt_const).norm
  have hh : ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by rw [hD]; norm_num
  exact (hc.tendsto.eventually (eventually_lt_nhds hh)).mono (fun _ h => h.le)
theorem exists_bounded_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R C : ℝ), 0 < R ∧ 0 < C ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ y ∈ Metric.closedBall 0 R,
        ContDiffAt ℝ 3 F y ∧
        flatteningMap r x (fderiv ℝ r x) w (F y) = y ∧
        r (F y) - r x = fderiv ℝ r x y ∧
        ‖fderiv ℝ F y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
        ‖fderiv ℝ (flatteningMap r x (fderiv ℝ r x) w) (F y) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
        ‖fderiv ℝ F y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 F y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 F y‖ ≤ C ∧
        ‖fderiv ℝ (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C := by
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hinv, hlevel⟩ := exists_boundary_flattening hr x hg
  have h00 : (0 : E) ∈ Metric.closedBall 0 R := by simp [hR.le]
  have hFbase := hF 0 h00
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hDP : fderiv ℝ P x = ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w).fderiv
  obtain ⟨C1, hC1, hbF⟩ := eventually_C3_derivative_bounds hFbase
  obtain ⟨C2, hC2, hbP⟩ := eventually_C3_derivative_bounds hP
  have hlim : Tendsto F (𝓝 0) (𝓝 x) := by simpa only [hF0] using hFbase.continuousAt.tendsto
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.closedBall 0 R ∧
      (ContDiffAt ℝ 3 F y ∧ ‖fderiv ℝ F y‖ ≤ C1 ∧ ‖iteratedFDeriv ℝ 2 F y‖ ≤ C1 ∧
        ‖iteratedFDeriv ℝ 3 F y‖ ≤ C1) ∧
      (ContDiffAt ℝ 3 P (F y) ∧ ‖fderiv ℝ P (F y)‖ ≤ C2 ∧ ‖iteratedFDeriv ℝ 2 P (F y)‖ ≤ C2 ∧
        ‖iteratedFDeriv ℝ 3 P (F y)‖ ≤ C2) ∧
      ‖fderiv ℝ F y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
      ‖fderiv ℝ P (F y) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hR, hbF, hlim.eventually hbP,
      eventually_derivative_close_id hFbase hDF.fderiv,
      hlim.eventually (eventually_derivative_close_id hP hDP)] with y hy hyF hyP hcloseF hcloseP
    exact ⟨hy, hyF, hyP, hcloseF, hcloseP⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨w, F, ε / 2, max C1 C2, by positivity, lt_max_of_lt_left hC1,
    hw, hF0, hDF, ?_⟩
  intro y hy
  have hs := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
  exact ⟨hs.2.1.1, hinv y hs.1, hlevel y hs.1, hs.2.2.2.1, hs.2.2.2.2,
    hs.2.1.2.1.trans (le_max_left _ _), hs.2.1.2.2.1.trans (le_max_left _ _),
    hs.2.1.2.2.2.trans (le_max_left _ _), hs.2.2.1.2.1.trans (le_max_right _ _),
    hs.2.2.1.2.2.1.trans (le_max_right _ _), hs.2.2.1.2.2.2.trans (le_max_right _ _)⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PullbackEllipticity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def pullbackEllipticOperator (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)
theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm
omit [CompleteSpace E] in
theorem near_identity_norm_bounds (T : E →L[ℝ] E)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (v : E) :
    ‖v‖ / 2 ≤ ‖T v‖ ∧ ‖T v‖ ≤ (3 / 2) * ‖v‖ := by
  have hd : ‖T v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    have hh := (T - ContinuousLinearMap.id ℝ E).le_opNorm v
    simp only [sub_apply, ContinuousLinearMap.id_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  have hh := abs_le.mp ((abs_norm_sub_norm_le (T v) v).trans hd)
  constructor <;> linarith
theorem adjoint_near_identity (T : E →L[ℝ] E)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ‖T.adjoint - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hh : ‖(T - ContinuousLinearMap.id ℝ E).adjoint‖ ≤ 1 / 2 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hT
  simpa only [map_sub, ContinuousLinearMap.adjoint_id] using hh
theorem pullbackEllipticOperator_bounds (T A : E →L[ℝ] E)
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) (v : E) :
    (lam / 4) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (9 * L / 4) * ‖v‖ ^ 2 := by
  rw [pullbackEllipticOperator_form]
  have hn := near_identity_norm_bounds T.adjoint (adjoint_near_identity T hT) v
  have hslo : ‖v‖ ^ 2 / 4 ≤ ‖T.adjoint v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg (T.adjoint v)]
  have hshi : ‖T.adjoint v‖ ^ 2 ≤ (9 / 4) * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg (T.adjoint v)]
  have hl := (mul_le_mul_of_nonneg_left hslo hlam).trans (hlo (T.adjoint v))
  have hh := (hhi (T.adjoint v)).trans (mul_le_mul_of_nonneg_left hshi hL)
  constructor <;> nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ChainRule ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter
open scoped Topology
theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Pullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w
theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PullbackBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith
theorem abs_trace_le_finrank_norm (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (T (b i))| ≤ ∑ i, |inner ℝ (b i) (T (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_real_inner_le_norm (b i) (T (b i))
      rw [b.orthonormal.norm_eq_one i, one_mul] at hh
      exact hh.trans (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using T.le_opNorm (b i))
    _ = _ := by simp []
theorem ellipticTrace_linear_comp_bound (A : E → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    {g : E → E} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    |ellipticTrace A (fun y => L (g y)) x| ≤
      Module.finrank ℝ E * ‖A x‖ * ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  unfold ellipticTrace
  have htrace := abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient (fun y => L (g y))) x))
  have hnorm := ((A x).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hessian_linear_comp_norm L hg) (norm_nonneg _))
  have hh := htrace.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  simpa only [mul_assoc] using hh
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InversePullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]
theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he
theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]
theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]
theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl
theorem ellipticTrace_inverse_pullback_bound (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    |ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y| ≤
    |ellipticTrace A u (F y)| +
      Module.finrank ℝ E * ‖pullbackEllipticOperator (fderiv ℝ P (F y)) (A (F y))‖ *
        ‖fderiv ℝ u (F y)‖ * ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [ellipticTrace_inverse_pullback A hP hF hu hinv]
  exact (abs_add_le _ _).trans (add_le_add_right (ellipticTrace_linear_comp_bound _ _ hF) _)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Normal ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp
omit [FiniteDimensional ℝ E] in
theorem inverse_lower_norm (T D : E →L[ℝ] E) {C : ℝ}
    (hDT : D.comp T = ContinuousLinearMap.id ℝ E) (hD : ‖D‖ ≤ C) (v : E) :
    ‖v‖ ≤ C * ‖T v‖ := by
  have h := D.le_opNorm (T v)
  have he : D (T v) = v := congrArg (fun L : E →L[ℝ] E => L v) hDT
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
theorem pullbackEllipticOperator_bounds_of_inverse (T D A : E →L[ℝ] E)
    {C lam L : ℝ} (hC : 0 < C) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hTD : T.comp D = ContinuousLinearMap.id ℝ E) (hT : ‖T‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hlo : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    ∀ v, (lam / C ^ 2) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (L * C ^ 2) * ‖v‖ ^ 2 := by
  intro v
  rw [pullbackEllipticOperator_form]
  have hda : D.adjoint.comp T.adjoint = ContinuousLinearMap.id ℝ E := by
    have h := congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → (E →L[ℝ] E)) hTD
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h
  have hd : ‖v‖ ≤ C * ‖T.adjoint v‖ := inverse_lower_norm T.adjoint D.adjoint hda
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hD) v
  have ht : ‖T.adjoint v‖ ≤ C * ‖v‖ :=
    (T.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT) (norm_nonneg v))
  have hsq : ‖v‖ ^ 2 ≤ C ^ 2 * ‖T.adjoint v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg v) hd]
  have hsq' : ‖T.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by nlinarith [mul_self_le_mul_self (norm_nonneg (T.adjoint v)) ht]
  constructor
  · apply le_trans _ (hlo (T.adjoint v))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq hlam
    nlinarith
  · exact (hhi (T.adjoint v)).trans (by nlinarith [mul_le_mul_of_nonneg_left hsq' hL])
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalizedChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c0, hv, hc0, hnormal⟩ := exists_inward_unit_normal (fderiv ℝ r x) hg
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hright, hlevel⟩ := exists_boundary_flattening hr x hg
  have hFU : ∀ᶠ y in 𝓝 (0 : E), F y ∈ U := by
    have hh := hDF.continuousAt.tendsto.eventually (hU.mem_nhds (show F 0 ∈ U by simpa [hF0]))
    exact hh
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.ball 0 R ∧ F y ∈ U :=
    Filter.Eventually.and (Metric.ball_mem_nhds (0 : E) hR) hFU
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let S : E → E := fun z => F (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w y
  have hscaled (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.ball (0 : E) ε := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    dsimp [ρ]
    nlinarith
  have hinR (z : E) (hz : ‖z‖ ≤ 4) : ρ • z ∈ Metric.closedBall (0 : E) R :=
    Metric.ball_subset_closedBall (heps (hscaled z hz)).1
  have hS (z : E) (hz : z ∈ Metric.closedBall (0 : E) 2) : ContDiffAt ℝ 3 S z := by
    have hz' : ‖z‖ ≤ 4 := by have := Metric.mem_closedBall.mp hz; simp only [dist_zero_right] at this; linarith
    exact (hF _ (hinR z hz')).comp z (contDiffAt_const.smul contDiffAt_id)
  obtain ⟨G, hG, hGS⟩ := exists_contDiff_extension_near_compact (k := 3) (isCompact_closedBall (0 : E) 2)
    (fun z hz => by simpa using hS z hz)
  have hG0 : G 0 = x := by
    rw [(hGS 0 (by simp)).eq_of_nhds]
    simpa [S] using hF0
  have hP : ContDiff ℝ 3 P := contDiff_const.smul (contDiff_flatteningMap hr x _ w)
  refine ⟨v, ρ * c0, G, P, hv, mul_pos hρ hc0, by simpa using hG, hP, hG0, ?_⟩
  intro z hz
  have hz1 : ‖z‖ ≤ 2 := by simpa using hz
  have hGSz := (hGS z hz).eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hGSz]
    exact (heps (hscaled z (by linarith))).2
  · have hznear : z ∈ Metric.ball (0 : E) 4 := by simpa using (show ‖z‖ < 4 by linarith)
    filter_upwards [hGS z hz, Metric.isOpen_ball.mem_nhds hznear] with y hy hyball
    rw [hy]
    have hnorm : ‖y‖ ≤ 4 := by have := Metric.mem_ball.mp hyball; simp only [dist_zero_right] at this; exact this.le
    change ρ⁻¹ • flatteningMap r x (fderiv ℝ r x) w (F (ρ • y)) = y
    rw [hright _ (hinR y hnorm), smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · rw [hGSz]
    change r (F (ρ • z)) - r x = _
    rw [hlevel _ (hinR z (by linarith)), hnormal]
    simp only [real_inner_smul_right]
    ring
theorem exists_normalized_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 1,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  exact ⟨v, c, G, P, hv, hc, hG, hP, hG0, fun z hz =>
    hchart z (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hz)⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Constants ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩
theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SmoothInverse ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem exists_smooth_inverse_chart
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by simp)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by simp) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := OAI.Analysis.PDE.Green.contDiff_cutoff_smul isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.SmoothNormalizedChart ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_smooth_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := exists_inward_unit_normal g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hg) 1
  let P₀ := flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := flatteningMap_level r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Linear ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
theorem second_fderiv_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w = fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) := (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ L) y w) = fun y => fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (L y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _) L.differentiableAt,
    L.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]
theorem bilinear_trace_pullback {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (p : Fin m → EuclideanSpace ℝ (Fin m)) :
    (∑ k, B (p k) (p k)) = ∑ i : Fin m, ∑ j : Fin m,
      (∑ k, p k i * p k j) * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have he : (∑ k, B (p k) (p k)) = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (p k i * p k j) * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
    Finset.sum_congr rfl (fun k _ => euclidean_bilinear_expansion B (p k) (p k))
  rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
public def linearEllipticMatrix {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ := fun i j =>
      ∑ k : Fin m, (L (EuclideanSpace.single k (1 : ℝ))) i * (L (EuclideanSpace.single k (1 : ℝ))) j
theorem laplacian_comp_linear {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (u ∘ L) x = ∑ i : Fin m, ∑ j : Fin m,
      linearEllipticMatrix L i j * fderiv ℝ (fderiv ℝ u) (L x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_comp_linear u hu L]
  exact bilinear_trace_pullback _ _
theorem bilinear_norm_le_pullback {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ v w, A v w = B (L v) (L w)) :
    ‖A‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * ‖L v‖) * ‖L w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by gcongr <;> exact L.le_opNorm _
    _ = _ := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Interpolation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem smoothData_hessian_kernel {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w =
      ∫ y, fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y) := by
  rw [second_fderiv_smoothData φ u hu huc]
  have hg : ContDiff ℝ 2 (fun y => u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  have hgc := huc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_second_fderiv_compact (φ.normed volume) (fun y => u (x - y))
    φ.contDiff_normed hg hgc v w
  simpa only [smoothData, scalarConvolution, second_fderiv_reflect_translate u hu] using h
theorem mollifier_hessian_integrable {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (v w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (φ.normed volume)) y v w) := by
  have hK : ContDiff ℝ 2 (φ.normed volume) := φ.contDiff_normed
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ.normed volume)) := hK.fderiv_right (by norm_num)
  exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (((φ.hasCompactSupport_normed.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp))
theorem mollifier_hessian_bound {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, |u x| ≤ M) (x v w : EuclideanSpace ℝ (Fin m)) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y => M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h
theorem hessian_interpolation_mollifier {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' (a b : EuclideanSpace ℝ (Fin m)) :
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a - b‖ ^ α :=
      (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans (hh a b)
    have he := smoothData_error φ (fun y => fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x
    rw [← second_fderiv_smoothData φ u hu huc x v w] at he
    have hb := mollifier_hessian_bound φ u hu huc hM hbound x v w
    have ht' := abs_add_le (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w)
    rw [sub_add_cancel, abs_sub_comm] at ht'
    exact ht'.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]; ring
theorem hessian_interpolation {m : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun k => (m : ℝ) * m * (standardMollifier m k).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul ((m : ℝ) * m)
  obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := hessian_interpolation_mollifier (standardMollifier m k) hα.le
  refine ⟨B + 1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x
  exact (hb u hu huc H M hH hM hbound hh x).trans
    (add_le_add (mul_le_mul_of_nonneg_right hk.le hH) (mul_le_mul_of_nonneg_right (by linarith) hM))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Perturbation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
public def nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
theorem laplacian_sub_nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian u x - nondivergenceOperator A u x =
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then 1 else 0) - A x i j) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [nondivergenceOperator, laplacian_coordinate]
theorem laplacian_perturbation_holder {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α θ M H K F : ℝ}
    (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x i j, |(if i = j then 1 else 0) - A x i j| ≤ θ)
    (hA : ∀ x y i j, |A x i j - A y i j| ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x y, |nondivergenceOperator A u x - nondivergenceOperator A u y| ≤ F * ‖x - y‖ ^ α) :
    ∀ x y, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  intro x y
  let D (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :=
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  let R (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) := ((if i = j then 1 else 0) - A x i j) * D x i j
  have he (i j : Fin m) : |R x i j - R y i j| ≤ (θ * H + M * K) * ‖x - y‖ ^ α := by
    have hd := (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i j).trans (hHu x y)
    have hy := (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) y) i j).trans (hDu y)
    change |D x i j - D y i j| ≤ H * ‖x - y‖ ^ α at hd
    change |D y i j| ≤ K at hy
    have ha : |A y i j - A x i j| ≤ M * ‖x - y‖ ^ α := by simpa only [abs_sub_comm] using hA x y i j
    have hid : R x i j - R y i j =
        ((if i = j then 1 else 0) - A x i j) * (D x i j - D y i j) +
          (A y i j - A x i j) * D y i j := by dsimp [R]; ring
    calc
      _ ≤ |(if i = j then 1 else 0) - A x i j| * |D x i j - D y i j| +
          |A y i j - A x i j| * |D y i j| := by
        rw [hid]
        simpa only [abs_mul] using abs_add_le
          (((if i = j then 1 else 0) - A x i j) * (D x i j - D y i j))
          ((A y i j - A x i j) * D y i j)
      _ ≤ θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K :=
        add_le_add (mul_le_mul (hclose x i j) hd (abs_nonneg _) hθ)
          (mul_le_mul ha hy (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)))
      _ = _ := by ring
  have hres : |(laplacian u x - nondivergenceOperator A u x) -
      (laplacian u y - nondivergenceOperator A u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [laplacian_sub_nondivergenceOperator, laplacian_sub_nondivergenceOperator]
    change |(∑ i, ∑ j, R x i j) - (∑ i, ∑ j, R y i j)| ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ∑ j, |R x i j - R y i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (θ * H + M * K) * ‖x - y‖ ^ α :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp; ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator A u x - nondivergenceOperator A u y) +
        ((laplacian u x - nondivergenceOperator A u x) - (laplacian u y - nondivergenceOperator A u y)) := by ring
  rw [hid]
  calc
    _ ≤ |nondivergenceOperator A u x - nondivergenceOperator A u y| +
        |(laplacian u x - nondivergenceOperator A u x) - (laplacian u y - nondivergenceOperator A u y)| := abs_add_le _ _
    _ ≤ F * ‖x - y‖ ^ α + (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := add_le_add (hLu x y) hres
    _ = _ := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Constant ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
theorem compact_constant_coefficient_schauder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ F, 0 ≤ F →
      (∀ x y, |nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u x -
        nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u y| ≤ F * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * F * ‖x - y‖ ^ α := by
  obtain ⟨S, hS, hs⟩ := compact_schauder_estimate_C2 hm hα hα1
  let a : ℝ := ‖L.toContinuousLinearMap‖ ^ α
  let b : ℝ := ‖L.symm.toContinuousLinearMap‖ ^ α
  let c : ℝ := ‖L.symm.toContinuousLinearMap‖ ^ 2
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ c := sq_nonneg _
  refine ⟨S * a * b * c + 1, by positivity, ?_⟩
  intro u hu huc F hF hforce x y
  let g := u ∘ L.toContinuousLinearMap
  have hg : ContDiff ℝ 2 g := hu.comp L.contDiff
  have hgc : HasCompactSupport g := huc.comp_homeomorph L.toHomeomorph
  have hlap : laplacian g = fun z => nondivergenceOperator (fun _ => linearEllipticMatrix L.toContinuousLinearMap) u (L z) := by
    funext z
    unfold nondivergenceOperator
    exact laplacian_comp_linear u hu L.toContinuousLinearMap z
  have hgf (z w : EuclideanSpace ℝ (Fin m)) : |laplacian g z - laplacian g w| ≤ (F * a) * ‖z - w‖ ^ α := by
    rw [hlap]
    have hnorm : ‖L z - L w‖ ≤ ‖L.toContinuousLinearMap‖ * ‖z - w‖ := by
      simpa only [map_sub] using! L.toContinuousLinearMap.le_opNorm (z - w)
    calc
      _ ≤ F * ‖L z - L w‖ ^ α := hforce _ _
      _ ≤ F * (‖L.toContinuousLinearMap‖ * ‖z - w‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hα.le) hF
      _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; dsimp [a]; ring
  have hnorm : ‖L.symm x - L.symm y‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x - y‖ := by
    simpa only [map_sub] using! L.symm.toContinuousLinearMap.le_opNorm (x - y)
  have hdiff := hs g hg hgc (F * a) (mul_nonneg hF ha) hgf (L.symm y) (L.symm x)
  have hpull : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (L.symm x) - fderiv ℝ (fderiv ℝ g) (L.symm y)‖ * c := by
    apply bilinear_norm_le_pullback _ _ L.symm.toContinuousLinearMap
    intro v w
    change fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ u) y v w =
      fderiv ℝ (fderiv ℝ g) (L.symm x) (L.symm v) (L.symm w) -
      fderiv ℝ (fderiv ℝ g) (L.symm y) (L.symm v) (L.symm w)
    dsimp only [g]
    rw [second_fderiv_comp_linear u hu, second_fderiv_comp_linear u hu]
    simp
  calc
    _ ≤ (S * (F * a) * ‖L.symm x - L.symm y‖ ^ α) * c :=
      hpull.trans (mul_le_mul_of_nonneg_right hdiff hc)
    _ ≤ (S * (F * a) * (‖L.symm.toContinuousLinearMap‖ * ‖x - y‖) ^ α) * c := by
      gcongr
    _ = (S * a * b * c) * F * ‖x - y‖ ^ α := by
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      dsimp [b]
      ring
    _ ≤ (S * a * b * c + 1) * F * ‖x - y‖ ^ α := by gcongr; linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Normalization ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder
theorem toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp
theorem linearEllipticMatrix_toEuclideanCLM {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A * A.transpose := by
  ext i j
  simp only [linearEllipticMatrix, toEuclideanCLM_single, Matrix.mul_apply, Matrix.transpose_apply]
theorem exists_elliptic_normalization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ∀ x, ‖L x‖ ^ 2 = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) S) :=
    hSunit.map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hunit
  let L := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin m)) U
  have hL : L.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
    exact hU
  have hsym : S.transpose = S := by
    have he : S.conjTranspose = S := hS.isHermitian
    simpa using he
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨L, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_toEuclideanCLM, hsym, hsq]
  · intro x
    change ‖L.toContinuousLinearMap x‖ ^ 2 = _
    rw [hL]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) S) = Matrix.toEuclideanCLM (𝕜 := ℝ) S
      rw [← map_star]
      congr 1
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      rw [hadj]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) S * Matrix.toEuclideanCLM (𝕜 := ℝ) S = _
      rw [← map_mul, hsq]
    simpa only [hcomp, RCLike.re_to_real] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).apply_norm_sq_eq_inner_adjoint_right x
theorem exists_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, hL, henergy⟩ := exists_elliptic_normalization A hA
  refine ⟨L, hL, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    have he := (henergy x).trans_le (hupper x)
    have hs := Real.sq_sqrt hΛ
    have hx : ‖L x‖ ≤ Real.sqrt Λ * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Λ) (norm_nonneg _))).mp
      nlinarith
    exact hx
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    have he := hlower (L.symm x)
    rw [← henergy, L.apply_symm_apply] at he
    have hs := Real.sq_sqrt hell.le
    have hsp : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
    have hx : Real.sqrt ell * ‖L.symm x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hsp.le (norm_nonneg _)) (norm_nonneg _)).mp
      nlinarith
    change ‖L.symm x‖ ≤ _
    calc
      ‖L.symm x‖ ≤ ‖x‖ / Real.sqrt ell := (le_div_iff₀ hsp).mpr (by nlinarith)
      _ = _ := by ring
theorem compact_posDef_schauder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ F, 0 ≤ F →
      (∀ x y, |nondivergenceOperator (fun _ => A) u x -
        nondivergenceOperator (fun _ => A) u y| ≤ F * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * F * ‖x - y‖ ^ α := by
  obtain ⟨L, hL, _⟩ := exists_elliptic_normalization A hA
  simpa only [hL] using compact_constant_coefficient_schauder hm hα hα1 L
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.SchauderNormalization ===
section
noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder
theorem linearEllipticMatrix_eq_inner_adjoint {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    linearEllipticMatrix L i j =
      ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ := by
  have he (i k : Fin m) : L.adjoint (EuclideanSpace.single i 1) k =
      L (EuclideanSpace.single k 1) i := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      L.adjoint_inner_left (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  simp [linearEllipticMatrix, PiLp.inner_apply, he, mul_comm]
theorem linearEllipticMatrix_comp_isometry {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    linearEllipticMatrix (L.comp (Q : _ →L[ℝ] _)) = linearEllipticMatrix L := by
  ext i j
  rw [linearEllipticMatrix_eq_inner_adjoint, linearEllipticMatrix_eq_inner_adjoint,
    ContinuousLinearMap.adjoint_comp, Q.adjoint_eq_symm]
  exact Q.symm.inner_map_map _ _
theorem exists_normal_row_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, ⟪e, L (Q x)⟫ = c * ⟪e, x⟫) := by
  let w := L.toContinuousLinearMap.adjoint e
  have hw : w ≠ 0 := by
    intro hzero
    have h := L.toContinuousLinearMap.adjoint_inner_left (L.symm e) e
    change ⟪w, L.symm e⟫ = ⟪e, L (L.symm e)⟫ at h
    simp [hzero, he] at h
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hc.ne']
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  have hscale : w = ‖w‖ • Q e := by
    rw [hQ]
    simp [v, smul_smul, hc.ne']
  refine ⟨Q, ‖w‖, hc, ?_⟩
  intro x
  calc
    ⟪e, L (Q x)⟫ = ⟪w, Q x⟫ :=
      (L.toContinuousLinearMap.adjoint_inner_left (Q x) e).symm
    _ = ‖w‖ * ⟪Q e, Q x⟫ := by
      conv_lhs => rw [hscale, real_inner_smul_left]
    _ = ‖w‖ * ⟪e, x⟫ := by rw [Q.inner_map_map]
theorem exists_boundary_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ),
      0 < c ∧ linearEllipticMatrix L.toContinuousLinearMap = A ∧
      (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L₀, hL₀, hnorm, hinv⟩ :=
    exists_elliptic_normalization_bounded A hA hell hΛ hlower hupper
  obtain ⟨Q, c, hc, hQ⟩ := exists_normal_row_isometry L₀
    (EuclideanSpace.single k 1) (by simp)
  let L := Q.toContinuousLinearEquiv.trans L₀
  have hL : L.toContinuousLinearMap = L₀.toContinuousLinearMap.comp (Q : _ →L[ℝ] _) := rfl
  refine ⟨L, c, hc, ?_, ?_, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_comp_isometry, hL₀]
  · intro x
    simpa [L, EuclideanSpace.inner_single_left] using hQ x
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    change ‖L₀ (Q x)‖ ≤ _
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖Q x‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt Λ * ‖x‖ := by rw [Q.norm_map]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    change ‖Q.symm (L₀.symm x)‖ ≤ _
    rw [Q.symm.norm_map]
    exact (L₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.SmoothCoordinateChart ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
theorem compact_C4_derivative_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := compact_C3_derivative_bounds (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩
theorem exists_smooth_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_smooth_doubled_boundary_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := compact_C4_derivative_bounds (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := compact_C4_derivative_bounds (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Coverage ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'
theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.PeriodicChartCoverage ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2
theorem exists_coordinate_chart_coverage {m : ℕ} (k : Fin m)
    {P G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin m)} {r : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] id)
    (hlevel : ∀ z ∈ Metric.closedBall 0 2, r (G z) - r a = -c * z k)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set (EuclideanSpace ℝ (Fin m)),
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      (∀ x ∈ V, r x = -c * (P x) k) ∧
      MapsTo P (Metric.closedBall a R ∩ {x | r x ≤ 0})
        (Metric.ball 0 δ ∩ {z | 0 ≤ z k}) := by
  obtain ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  have hformula : ∀ x ∈ V, r x = -c * (P x) k := by
    intro x hx
    have hb : P x ∈ Metric.closedBall 0 2 := by
      have hsmall : ‖P x‖ < min δ 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hx
      have hnorm : ‖P x‖ ≤ 2 := by
        have := hsmall.trans_le (min_le_right δ 1)
        linarith
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    simpa only [hleft x hx, hra, sub_zero] using hlevel (P x) hb
  refine ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hformula, ?_⟩
  intro x hx
  have hxV : x ∈ V := hRV hx.1
  refine ⟨?_, ?_⟩
  · exact Metric.ball_subset_ball (min_le_left δ 1) (hPV hxV)
  · change 0 ≤ (P x) k
    have hsub : r x ≤ 0 := hx.2
    rw [hformula x hxV] at hsub
    nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Sublevel ===
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace OAI.Analysis.Calculus.FiniteExtension
open OAI.Analysis.PDE.Elliptic
variable {m N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_local_extension_regular_sublevel (hm : 0 < m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0})
    (a : (EuclideanSpace ℝ (Fin m))) (ha : r a ≤ 0) :
    ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ a ∈ W ∧
      ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiffOn ℝ N g W ∧ ∀ x ∈ W, r x ≤ 0 → g x = f x := by
  by_cases hlt : r a < 0
  · refine ⟨{x | r x < 0}, isOpen_lt hr.continuous continuous_const, hlt,
      f, hf.mono (fun x hx => (show r x ≤ 0 from le_of_lt hx)), ?_⟩
    intro x hx hxr
    rfl
  · have hra : r a = 0 := le_antisymm ha (le_of_not_gt hlt)
    let k : Fin m := ⟨0, hm⟩
    obtain ⟨c, C, G, P, hc, hC, hG, hP, hG0, hchart⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_smooth_bounded_coordinate_chart k hr a (hreg a hra) isOpen_univ (mem_univ a)
    have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
    obtain ⟨hPa, R, hR, V, hV, haV, hRV, hGP, hPV⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
        hG0 hinv (show (0 : ℝ) < 1 by norm_num)
    have hside : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 2, r (G z) ≤ 0 ↔ 0 ≤ z k := by
      intro z hz
      have he := (hchart z (ball_subset_closedBall hz)).2.2.1
      rw [hra, sub_zero] at he
      rw [he]
      constructor <;> intro h <;> nlinarith
    obtain ⟨W, hW, haW, g, hg, hgf⟩ := exists_contDiff_extension_in_chart k r f hf
      G P (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hPa isOpen_ball
      (mem_ball_self (by norm_num)) hV haV hGP hside
    exact ⟨W, hW, haW, g, hg.contDiffOn, hgf⟩
theorem exists_contDiff_extension_regular_sublevel (hm : 0 < m)
    (r : (EuclideanSpace ℝ (Fin m)) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → F, ContDiff ℝ N g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  apply OAI.Analysis.Calculus.SmoothExtension.exists_contDiff_extension_of_local_on
    (isClosed_le hr.continuous continuous_const) N f
  intro x hx
  obtain ⟨W, hW, hxW, g, hg, hgf⟩ :=
    exists_local_extension_regular_sublevel hm r hr hreg f hf x hx
  exact ⟨W, hW, hxW, g, hg, fun y hy => hgf y hy.2 hy.1⟩
end OAI.Analysis.Calculus.FiniteExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Average ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Variational
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem exists_periodic_extension_of_weight
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {q : ℕ} {K : Set E} (hK : ∀x ∈ K, ∀z, x + L z ∈ K)
    (u g ρ : E → ℝ) (hu : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hg : ContDiff ℝ q g) (hgu : ∀x ∈ K, g x = u x)
    (hρ : ContDiff ℝ q ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀x, 0 ≤ ρ x) (hρ1 : ∀x ∈ K, ∃z, ρ (x + L z) = 1) :
    ∃f : E → ℝ, ContDiff ℝ q f ∧
      (∀x z, f (x + L z) = f x) ∧ ∀x ∈ K, f x = u x := by
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x ↦ ρ x * g x)
  have hDc : ContDiff ℝ q D := contDiff_discretePeriodization_order L hL hρ hρc
  have hBc : ContDiff ℝ q B :=
    contDiff_discretePeriodization_order L hL (hρ.mul hg) hρc.mul_right
  refine ⟨fun x ↦ smoothReciprocal (D x) * B x,
    ((contDiff_smoothReciprocal.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))).comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D,B,OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · intro x hx
    have hD1 : 1 ≤ D x := by
      obtain ⟨z,hz⟩ := hρ1 x hx
      rw [← hz]
      exact (summable_discrete_translates L hL hρc x).le_tsum z (fun j _ ↦ hρ0 _)
    have hB : B x = D x * u x := by
      calc
        B x = ∑'z, ρ (x + L z) * u x := by
          apply tsum_congr
          intro z
          change ρ (x + L z) * g (x + L z) = _
          rw [hgu _ (hK x hx z),hu x hx z]
        _ = D x * u x := by rw [tsum_mul_right]; rfl
    change smoothReciprocal (D x) * B x = u x
    rw [hB,← mul_assoc,smoothReciprocal_mul hD1,one_mul]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Compact ===
section
open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_smooth_compact_one_on_compact {C : Set E} (hC : IsCompact C) :
    ∃ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀x, 0 ≤ ρ x) ∧ ∀x ∈ C, ρ x = 1 := by
  obtain ⟨R,hR,hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball,dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hC.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,?_,?_,fun x ↦ (hρ x).1,fun x hx ↦ hρ1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.mp ρ.contMDiff
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hρ0
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
theorem exists_periodic_contDiff_extension_of_local
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
theorem exists_periodic_contDiff_extension_of_local_on
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Lattice ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeShiftHom (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun l := e.symm ((l : P),0)
  map_zero' := by simp
  map_add' l m := by
    change e.symm ((l : P) + (m : P),0) = _
    rw [← map_add]
    simp
omit [FiniteDimensional ℝ E] in
theorem finite_latticeShiftHom_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (R : ℝ) :
    {z | ‖latticeShiftHom e b z‖ ≤ R}.Finite := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := (0 : P)) (r := ‖e.toContinuousLinearMap‖ * R))
  have hsub : (fun z : Submodule.span ℤ (Set.range b) ↦ (z : P)) ''
      {z | ‖latticeShiftHom e b z‖ ≤ R} ⊆
      Metric.closedBall (0 : P) (‖e.toContinuousLinearMap‖ * R) ∩ Submodule.span ℤ (Set.range b) := by
    rintro y ⟨z,hz,rfl⟩
    refine ⟨?_,z.property⟩
    simp only [Metric.mem_closedBall,dist_zero_right]
    have h0 : ‖(z : P)‖ ≤ ‖e (latticeShiftHom e b z)‖ := by
      simp [latticeShiftHom]
    exact h0.trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  exact (hf.subset hsub).of_finite_image Subtype.val_injective.injOn
theorem exists_latticePeriodic_contDiff_extension_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (hrep : ∀x ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀x ∈ K, g x = u x := by
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using
      (OAI.Analysis.PDE.Dirichlet.lattice_translate_eq e x (z : P)).symm
  have hcover : ∀x ∈ K, ∃z, x + latticeShiftHom e b z ∈ C := by
    intro x hx
    refine ⟨-ZSpan.floor b (e x).1,?_⟩
    rw [hshift]
    simpa only [OAI.Analysis.PDE.Dirichlet.latticeRepresentative,ZSpan.fract_apply,Submodule.coe_neg,sub_eq_add_neg]
      using hrep x hx
  obtain ⟨g,hg,hgp,hgK⟩ := exists_periodic_contDiff_extension_of_local
    (latticeShiftHom e b) (finite_latticeShiftHom_norm e b) hK hC
    (fun x hx z ↦ by rw [hshift]; exact Eq.mpr (hKper x z) hx)
    hcover q u (fun x _ z ↦ by rw [hshift]; exact huper x z) hl
  refine ⟨g,hg,?_,hgK⟩
  intro x z
  rw [← hshift]
  exact hgp x z
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Sublevel ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_contDiff_sublevel_extension
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  apply exists_latticePeriodic_contDiff_extension_of_local e b
    (isClosed_le hr continuous_const) (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr)
    (hrper.comp (fun t ↦ t ≤ 0))
    (fun x hx ↦ OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx) q u huper
  intro x hx
  obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
  exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩
theorem exists_latticePeriodic_contDiff_sublevel_extension_on
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀x, r x ≤ 0 → (e x).2 ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hl : ∀x, r x ≤ 0 → ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ U, r y ≤ 0 → g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀x, r x ≤ 0 → g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on
    (isClosed_le hr continuous_const) q u (by
      intro x hx
      obtain ⟨U,hU,hxU,g,hg,hgu⟩ := hl x hx
      exact ⟨U,hU,hxU,g,hg,fun y hy ↦ hgu y hy.2 hy.1⟩)
  apply exists_latticePeriodic_contDiff_sublevel_extension e b hC hr hrper hbounded q u huper
  intro x hx
  exact ⟨univ,isOpen_univ,mem_univ x,g,hg,fun y _ hy ↦ hgu y hy⟩
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoordinateTransport ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]
public def coordinateReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
@[simp] theorem coordinateReindex_symm_apply {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : EuclideanSpace ℝ I) :
    coordinateReindex e.symm (coordinateReindex e x) = x := by
  have he : coordinateReindex e.symm = (coordinateReindex e).symm := by
    exact (LinearIsometryEquiv.piLpCongrLeft_symm e).symm
  rw [he, LinearIsometryEquiv.symm_apply_apply]
@[simp] theorem coordinateReindex_single {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (c : ℝ) :
    coordinateReindex e (EuclideanSpace.single i c) = EuclideanSpace.single (e i) c :=
  EuclideanSpace.piLpCongrLeft_single e i c
public def indexedNondivergenceOperator {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j * fderiv ℝ (fderiv ℝ u) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem indexedNondivergenceOperator_reindex {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (A : EuclideanSpace ℝ J → Matrix J J ℝ)
    (u : EuclideanSpace ℝ J → ℝ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator
      (fun y i j ↦ A (coordinateReindex e y) (e i) (e j))
      (u ∘ coordinateReindex e) x =
      indexedNondivergenceOperator A u (coordinateReindex e x) := by
  let L := (coordinateReindex e).toContinuousLinearEquiv.toContinuousLinearMap
  have hD (i j : I) : fderiv ℝ (fderiv ℝ (u ∘ coordinateReindex e)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
        (EuclideanSpace.single (e i) 1) (EuclideanSpace.single (e j) 1) := by
    simpa only [L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, coordinateReindex_single] using
      second_fderiv_comp_between u hu L x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  unfold indexedNondivergenceOperator
  simp_rw [hD]
  calc
    _ = ∑ i : I, ∑ j : J, A (coordinateReindex e x) (e i) j *
        fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
          (EuclideanSpace.single (e i) 1) (EuclideanSpace.single j 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j : J ↦ A (coordinateReindex e x) (e i) j *
        fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
          (EuclideanSpace.single (e i) 1) (EuclideanSpace.single j 1))
    _ = _ := e.sum_comp (fun i : J ↦ ∑ j : J, A (coordinateReindex e x) i j *
      fderiv ℝ (fderiv ℝ u) (coordinateReindex e x)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
public def flattenFourSlots (n : ℕ) :
    CoordinateSpace n 4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * 4)) :=
  coordinateReindex finProdFinEquiv
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.GlobalSchauderGeometry ===
section
open Set Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem LatticePeriodic.comp_domain_equiv {W : Type*}
    {e : F ≃L[ℝ] P × V} {b : Basis ι ℝ P} {f : F → W}
    (hf : LatticePeriodic e b f) (L : E ≃L[ℝ] F) :
    LatticePeriodic (L.trans e) b (f ∘ L) := by
  intro x l
  simpa [Function.comp_def] using hf (L x) l
theorem regular_level_comp_equiv (L : E ≃L[ℝ] F) {r : F → ℝ}
    (hr : Differentiable ℝ r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ∀ x, (r ∘ L) x = 0 → fderiv ℝ (r ∘ L) x ≠ 0 := by
  intro x hx hz
  apply hreg (L x) hx
  have hcomp : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap := by
    rw [fderiv_comp x (hr (L x)) L.differentiableAt, L.fderiv]
  rw [hcomp] at hz
  ext v
  have hv := congrArg (fun A : E →L[ℝ] ℝ => A (L.symm v)) hz
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    L.apply_symm_apply, zero_apply] using hv
theorem sublevel_transverse_bound_comp_equiv
    (L : E ≃L[ℝ] F) (e : F ≃L[ℝ] P × V)
    {K : Set V} {r : F → ℝ}
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K) :
    ∀ x, (r ∘ L) x ≤ 0 → ((L.trans e) x).2 ∈ K := by
  intro x hx
  exact hbound (L x) hx
omit [Fintype ι] in
theorem fourSlot_schauder_geometry {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hbound : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    ContDiff ℝ 3 (r ∘ (flattenFourSlots n).symm) ∧
    LatticePeriodic ((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) b
      (r ∘ (flattenFourSlots n).symm) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x ≤ 0 →
      (((flattenFourSlots n).symm.toContinuousLinearEquiv.trans e) x).2 ∈ K) ∧
    (∀ x, (r ∘ (flattenFourSlots n).symm) x = 0 →
      fderiv ℝ (r ∘ (flattenFourSlots n).symm) x ≠ 0) := by
  refine ⟨hr.comp (flattenFourSlots n).symm.contDiff,
    hrp.comp_domain_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv,
    sublevel_transverse_bound_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv e hbound, ?_⟩
  exact regular_level_comp_equiv (flattenFourSlots n).symm.toContinuousLinearEquiv
    (hr.differentiable (by norm_num)) hreg
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Regular ===
section
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.FiniteExtension
variable {m N : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem exists_latticePeriodic_extension_regular_sublevel (hm : 0 < m)
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    (r : EuclideanSpace ℝ (Fin m) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ N g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧ ∀ x, r x ≤ 0 → g x = f x := by
  apply exists_latticePeriodic_contDiff_sublevel_extension_on e b hC hr.continuous
    hrp hbounded N f hfp
  exact OAI.Analysis.Calculus.FiniteExtension.exists_local_extension_regular_sublevel hm r hr hreg f hf
theorem exists_latticePeriodic_extension_regular_sublevel_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {C : Set V} (hC : IsCompact C)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : E → ℝ) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hf : ContDiffOn ℝ N f {x | r x ≤ 0}) :
    ∃ g : E → ℝ, ContDiff ℝ N g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, r x ≤ 0 → g x = f x := by
  obtain ⟨g, hg, hgp, hgf⟩ := exists_latticePeriodic_extension_regular_sublevel hm
    (L.trans e) b hC (r ∘ L) (hr.comp L.contDiff) (hrp.comp_domain_equiv L)
    (OAI.Analysis.PDE.Dirichlet.sublevel_transverse_bound_comp_equiv L e hbounded)
    (OAI.Analysis.PDE.Dirichlet.regular_level_comp_equiv L (hr.differentiable (by simp)) hreg)
    (f ∘ L) (hfp.comp_domain_equiv L) (hf.comp L.contDiff.contDiffOn (fun _ hx => hx))
  refine ⟨g ∘ L.symm, hg.comp L.symm.contDiff, ?_, ?_⟩
  · have he : L.symm.trans (L.trans e) = e := by
      apply ContinuousLinearEquiv.ext
      funext x
      change e (L (L.symm x)) = e x
      rw [L.apply_symm_apply]
    have hp := hgp.comp_domain_equiv L.symm
    rw [he] at hp
    exact hp
  · intro x hx
    have hx' : (r ∘ L) (L.symm x) ≤ 0 := by
      simpa only [Function.comp_apply, L.apply_symm_apply] using hx
    simpa only [Function.comp_apply, L.apply_symm_apply] using hgf (L.symm x) hx'
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.SmoothPeriodicExtensionJets ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extensionJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extensionJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extensionJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance extensionJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem classical_extension_derivatives (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (U : C2Holder (F := F) hΩK α) (g : E → F) (hg : ContDiff ℝ 2 g)
    (heq : ∀ x : K, g x = C2Holder.value U x) :
    (∀ x : K, fderiv ℝ g x = C2Holder.firstDerivative U x) ∧
      ∀ x : K, fderiv ℝ (fderiv ℝ g) x = C2Holder.secondDerivative U x := by
  have hfirst : EqOn (boundedZeroExtension (C2Holder.firstDerivative U)) (fderiv ℝ g) Ω := by
    intro x hx
    have he : g =ᶠ[𝓝 x] boundedZeroExtension (C2Holder.value U) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact heq ⟨y, hΩK hy⟩
    exact (C2Holder.hasFDerivAt_value_extension U hx).fderiv.symm.trans he.fderiv_eq.symm
  have hg₁ : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  have hfirstK := hfirst.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative U)) hg₁.continuous.continuousOn
    hΩK hKΩ
  have hsecond : EqOn
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative U))
      (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have he : boundedZeroExtension (C2Holder.firstDerivative U) =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hfirst hy
    exact (C2Holder.hasFDerivAt_first_extension U hx).fderiv.symm.trans he.fderiv_eq
  have hsecondK := hsecond.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative U))
    hg₂.continuous.continuousOn hΩK hKΩ
  constructor
  · intro x
    simpa only [boundedZeroExtension_apply _ x.property] using (hfirstK x.property).symm
  · intro x
    simpa only [boundedZeroExtension_apply _ x.property] using (hsecondK x.property).symm
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Interpolation ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
theorem half_holder_bound {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith
namespace HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem value_half_holder (f : HolderMap X F α) :
    ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤
      Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply half_holder_bound (HolderMap.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (HolderMap.value f).norm_coe_le_norm x
    have hy := (HolderMap.value f).norm_coe_le_norm y
    exact (_root_.norm_sub_le _ _).trans (by linarith)
  · exact HolderMap.norm_sub_le f
public def lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) : HolderMap X F (α / 2) :=
  HolderMap.ofBounded (by positivity) (HolderMap.value f) (HolderMap.value_half_holder f)
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) :
    HolderMap.value (HolderMap.lowerHalf hα f) = HolderMap.value f := rfl
theorem norm_lowerHalf_le (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ max ‖HolderMap.value f‖ (Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖)) :=
  HolderMap.norm_ofBounded_le (by positivity) _ (Real.sqrt_nonneg _) (HolderMap.value_half_holder f)
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ 2 * ‖f‖ := by
  apply (HolderMap.norm_lowerHalf_le hα f).trans
  apply max_le
  · linarith [HolderMap.value_norm_le f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [HolderMap.value_norm_le f, norm_nonneg f]
public def lowerHalfLinear (hα : 0 ≤ α) : HolderMap X F α →ₗ[ℝ] HolderMap X F (α / 2) where
  toFun := HolderMap.lowerHalf hα
  map_add' _ _ := HolderMap.value_injective rfl
  map_smul' _ _ := HolderMap.value_injective rfl
public def lowerHalfCLM (hα : 0 ≤ α) : HolderMap X F α →L[ℝ] HolderMap X F (α / 2) :=
  (HolderMap.lowerHalfLinear hα).mkContinuous 2 (HolderMap.norm_lowerHalf_le_twice hα)
end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Cauchy ===
section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}
theorem cauchySeq_lowerHalf (hα : 0 ≤ α) (f : ℕ → HolderMap X F α)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ HolderMap.value (f n))) :
    CauchySeq (fun n ↦ HolderMap.lowerHalf hα (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc : Continuous (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have hs : ∀ᶠ t : ℝ in 𝓝 0, max t (Real.sqrt (2 * t * (2 * M))) < ε := by
    exact ht.eventually (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn
  let g := f m - f n
  have hg : ‖g‖ ≤ 2 * M := (_root_.norm_sub_le _ _).trans (by linarith [hf m, hf n])
  have hvg : ‖HolderMap.value g‖ < δ := by
    change ‖HolderMap.value (f m) - HolderMap.value (f n)‖ < δ
    simpa only [dist_eq_norm] using hN m hm n hn
  have hnear : ‖HolderMap.value g‖ ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_norm] using hvg
  have hbound : ‖HolderMap.lowerHalf hα g‖ ≤ max ‖HolderMap.value g‖ (Real.sqrt (2 * ‖HolderMap.value g‖ * (2 * M))) := by
    apply (HolderMap.norm_lowerHalf_le hα g).trans
    apply max_le_max le_rfl
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg (by positivity))
  have heq : HolderMap.lowerHalf hα g = HolderMap.lowerHalf hα (f m) - HolderMap.lowerHalf hα (f n) :=
    (HolderMap.lowerHalfCLM hα).map_sub (f m) (f n)
  rw [dist_eq_norm, ← heq]
  exact hbound.trans_lt (hsmall hnear)
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hα : 0 ≤ α) (f : ℕ → HolderMap X F α) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M) (v : X →ᵇ F)
    (hv : Tendsto (fun n ↦ HolderMap.value (f n)) atTop (𝓝 v)) :
    ∃ g : HolderMap X F (α / 2),
      Tendsto (fun n ↦ HolderMap.lowerHalf hα (f n)) atTop (𝓝 g) ∧ HolderMap.value g = v := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (HolderMap.cauchySeq_lowerHalf hα f hM hf hv.cauchySeq)
  refine ⟨g, hg, ?_⟩
  have hval := ((HolderMap.valueCLM (X := X) (F := F) (α := α / 2)).continuous.tendsto g).comp hg
  exact tendsto_nhds_unique hval hv
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderCompactLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
public def lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder (F := F) hΩK (α / 2) :=
  ⟨(u.val.1, u.val.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2), u.property⟩
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.value (C2Holder.lowerHalf hα u) = C2Holder.value u := rfl
@[simp] theorem firstDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.firstDerivative (C2Holder.lowerHalf hα u) = C2Holder.firstDerivative u := rfl
@[simp] theorem secondDerivative_lowerHalf (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    C2Holder.secondDerivative (C2Holder.lowerHalf hα u) = C2Holder.secondDerivative u := rfl
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (u : C2Holder (F := F) hΩK α) :
    ‖C2Holder.lowerHalf hα u‖ ≤ 2 * ‖u‖ := by
  change max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα u.val.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · exact (C2Holder.norm_value_le u).trans (by linarith [norm_nonneg u])
  · exact (C2Holder.norm_firstDerivative_le u).trans (by linarith [norm_nonneg u])
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα u.val.2.2).trans
      (mul_le_mul_of_nonneg_left (C2Holder.norm_hessianCLM_apply_le u) (by norm_num))
theorem norm_lowerHalf_limit_le (hα : 0 ≤ α)
    {f : ℕ → C2Holder (F := F) hΩK α} {g : C2Holder (F := F) hΩK (α / 2)}
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M)
    (hlim : Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g)) : ‖g‖ ≤ 2 * M := by
  exact le_of_tendsto hlim.norm (Eventually.of_forall (fun n ↦
    (C2Holder.norm_lowerHalf_le_twice hα (f n)).trans
      (mul_le_mul_of_nonneg_left (hf n) (by norm_num))))
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : ℕ → C2Holder (F := F) hΩK α)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ C2Holder.value (f n)))
    (hG : CauchySeq (fun n ↦ C2Holder.firstDerivative (f n)))
    (hH : CauchySeq (fun n ↦ C2Holder.secondDerivative (f n))) :
    ∃ g : C2Holder (F := F) hΩK (α / 2),
      Tendsto (fun n ↦ C2Holder.lowerHalf hα (f n)) atTop (𝓝 g) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hG
  have hH' : CauchySeq (fun n ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα (f n).val.2.2) :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.cauchySeq_lowerHalf hα (fun n ↦ (f n).val.2.2) hM
      (fun n ↦ (C2Holder.norm_hessianCLM_apply_le (f n)).trans (hf n)) hH
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hH'
  have ht : Tendsto (fun n ↦ (C2Holder.lowerHalf hα (f n)).val) atTop
      (𝓝 (v, G, H)) := hv.prodMk_nhds (hG.prodMk_nhds hH)
  have hg : (v, G, H) ∈ secondJetGraph (F := F) hΩK (α / 2) :=
    (isClosed_secondJetGraph hΩ hΩK (α / 2)).mem_of_tendsto ht
      (Eventually.of_forall (fun n ↦ (C2Holder.lowerHalf hα (f n)).property))
  refine ⟨⟨(v, G, H), hg⟩, ?_⟩
  exact tendsto_subtype_rng.mpr ht
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderEquationLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
theorem value_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {f : ℕ → C2Holder (F := F) hΩK α} {g : C2Holder (F := F) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) :=
  ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp C2Holder.valueCLM.continuous).tendsto g |>.comp h
end OAI.Analysis.Normed.Function.Holder.C2Holder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
theorem quaternionHessianField_tendsto {n s : ℕ} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots (f k)) x)
      atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x)) := by
  have hc : Continuous (fun u : C2Holder (F := ℝ) hΩK α ↦
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots u) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots).continuous)
  exact (hc.tendsto g).comp h
theorem mooreField_equation_posDef_limit {n : ℕ} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ}
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) {F : ℕ → ℝ} {b : ℝ}
    (hF : Tendsto F atTop (𝓝 b)) (hb : 0 < b)
    (heq : ∀ k, OAI.LinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x) = F k)
    (hpos : ∀ k, (OAI.LinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x)).PosDef) :
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = b ∧
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).PosDef := by
  have hA := OAI.Analysis.PDE.Dirichlet.quaternionHessianField_tendsto OAI.Analysis.Calculus.Quaternion.fourSlots h x
  have hd := (OAI.LinearAlgebra.Moore.continuous_mooreDet n).continuousAt.tendsto.comp hA
  have he : OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = b := by
    apply tendsto_nhds_unique hd
    change Tendsto (fun k ↦ OAI.LinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x)) atTop (𝓝 b)
    simpa only [heq] using hF
  have hsem := OAI.Analysis.PDE.Dirichlet.complexify_posSemidef_of_tendsto hA (fun k ↦ (hpos k).posSemidef)
  exact ⟨he, OAI.Analysis.PDE.Dirichlet.complexify_posDef_of_posSemidef_mooreDet_pos _ hsem (by rwa [he])⟩
theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : K)
    (h : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x = OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap slots (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  rw [h]
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.LimitProperties ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
theorem densityPath_banach_limit_properties {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β : ℝ}
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hslim : Tendsto (fun k ↦ (s k).t) atTop (𝓝 t))
    (ψ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β)
    (hlim : Tendsto ψ atTop (𝓝 g))
    (hv : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k) x = B₀ x + (s k).u x)
    (hH : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (ψ k) x =
      fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + (s k).u y)) x)
    (hp : ∀ k, LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k)))) :
    LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) ∧
      (∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value g x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0},
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots g) x) =
          densityPath F₀ F₁ t x ∧
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).PosDef) ∧
      ∀ x : {x | r x ≤ 0},
        Tendsto (fun k ↦ B₀ x + (s k).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value g x)) := by
  have hpoint (x : {x | r x ≤ 0}) :
      Tendsto (fun k ↦ B₀ x + (s k).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value g x)) := by
    simpa only [hv] using OAI.Analysis.Normed.Function.Holder.C2Holder.value_tendsto hlim x
  have hperiod : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) := by
    apply (OAI.Analysis.Normed.Function.Holder.isClosed_latticeBCF e lat).mem_of_tendsto
      (OAI.Analysis.Normed.Function.Holder.C2Holder.valueCLM.continuous.tendsto g |>.comp hlim)
    exact Eventually.of_forall hp
  have hboundary (x : {x | r x ≤ 0}) (hx : r x = 0) : OAI.Analysis.Normed.Function.Holder.C2Holder.value g x = B₀ x := by
    apply tendsto_nhds_unique (hpoint x)
    simpa only [(s _).zero x hx, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ B₀ x) atTop (𝓝 (B₀ x)))
  have hfield (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots (ψ k)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (ψ k) _ x (hH k x)
  have heq (k) (x : {x | r x ≤ 0}) :
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x) =
        densityPath F₀ F₁ (s k).t x := by
    exact equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add (s k).smooth).of_le (by norm_num)))
      (contDiff_densityPath hF₀ hF₁ _).continuous
      (fun y hy ↦ (s k).equation y (neg_of_mem_interior_regular_sublevel hreg hy)) x x.property
  have hpositive (k) (x : {x | r x ≤ 0}) :
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x)).PosDef :=
    quaternionHessian_posDef_on_regular_sublevel (hr.of_le (by norm_num)) hreg
      ((hB₀.add (s k).smooth).of_le (by norm_num))
      (contDiff_densityPath hF₀ hF₁ _).continuous
      (fun y hy ↦ densityPath_pos (hpos₀ y hy) (hpos₁ y hy) (s k).parameter)
      (s k).positive (s k).equation x x.property
  refine ⟨hperiod, hboundary, ?_, hpoint⟩
  intro x
  have hc : Continuous (fun t : ℝ ↦ densityPath F₀ F₁ t x) := by
    unfold densityPath
    fun_prop
  apply mooreField_equation_posDef_limit hlim x ((hc.tendsto t).comp hslim)
    (densityPath_pos (hpos₀ x x.property) (hpos₁ x x.property) ht)
  · intro k
    rw [hfield]
    exact heq k x
  · intro k
    rw [hfield]
    exact hpositive k x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.LimitData ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
public structure BanachPathLimit {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (β : ℝ)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ) where
  value : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β
  periodic : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value value))
  boundary : ∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value value x = B₀ x
  admissible : ∀ x : {x | r x ≤ 0},
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x) =
      densityPath F₀ F₁ t x ∧
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x)).PosDef
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  converges : ∀ x : {x | r x ≤ 0},
    Tendsto (fun k ↦ B₀ x + (s (subsequence k)).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value value x))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Poincare ===
section
open Set _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Variational
open OAI.Analysis.PDE.Green
variable {m : ℕ}
theorem cell_weighted_energy_identity
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - a j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x ↦ if i = j then x j - a j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      have h : ContDiff ℝ 1 (fun x : Fin (m + 1) → ℝ ↦ x j - a j) :=
        (contDiff_apply ℝ ℝ j).sub contDiff_const
      simpa [F] using h
    · simpa only [F, if_neg hi] using (contDiff_const : ContDiff ℝ 1 (fun _ :
        (Fin (m + 1) → ℝ) ↦ (0 : ℝ)))
  have hdF (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.sub_const (a j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : Fin (m + 1) → ℝ) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdu]
  ring
theorem cell_poincare_directional
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b) (j : Fin (m + 1))
    {u : (Fin (m + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - a j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - a j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ x j - a j := sub_nonneg.mpr (hx.1 j)
    have htL : x j - a j ≤ b j - a j := sub_le_sub_right (hx.2 j) (a j)
    have hL : (x j - a j) ^ 2 ≤ (b j - a j) ^ 2 :=
      pow_le_pow_left₀ ht htL 2
    have hs := sq_nonneg (u x + 2 * (x j - a j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_identity a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CellL2 ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public abbrev CellCoordinates (m : ℕ) := Fin (m + 1) → ℝ
public abbrev CellVectors (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
public def cellGradient (u : CellCoordinates m → ℝ) (x : CellCoordinates m) : CellVectors m :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ u x (Pi.single i 1))
@[simp] theorem cellGradient_apply (u : CellCoordinates m → ℝ) (x : CellCoordinates m)
    (i : Fin (m + 1)) : cellGradient u x i = fderiv ℝ u x (Pi.single i 1) := rfl
theorem continuous_cellGradient {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (cellGradient u) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single i 1))
theorem cellGradient_add {u v : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    cellGradient (u + v) = cellGradient u + cellGradient v := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_add (hu x) (hv x), add_apply]
  rfl
theorem cellGradient_smul (c : ℝ) {u : CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) : cellGradient (c • u) = c • cellGradient u := by
  funext x
  ext i
  simp only [cellGradient_apply, fderiv_const_smul (hu x), smul_apply]
  rfl
theorem memLp_continuous_cell {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f : CellCoordinates m → H} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).integrableOn_Icc
public def cellToL2 {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    Lp H 2 (volume.restrict (Icc a b)) := (memLp_continuous_cell a b hf).toLp f
theorem cellToL2_congr {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) {f g : CellCoordinates m → H}
    (hf : Continuous f) (hg : Continuous g) (h : f = g) :
    cellToL2 a b f hf = cellToL2 a b g hg := by subst g; rfl
theorem cellGradientToL2_add (a b : CellCoordinates m) {u v : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    cellToL2 a b (cellGradient (u+v)) (continuous_cellGradient (hu.add hv)) =
      cellToL2 a b (cellGradient u) (continuous_cellGradient hu) +
      cellToL2 a b (cellGradient v) (continuous_cellGradient hv) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.add hv))
    ((continuous_cellGradient hu).add (continuous_cellGradient hv))
    (cellGradient_add (hu.differentiable (by norm_num))
      (hv.differentiable (by norm_num)))).trans rfl
theorem cellGradientToL2_smul (a b : CellCoordinates m) (c : ℝ)
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u) :
    cellToL2 a b (cellGradient (c • u)) (continuous_cellGradient (hu.const_smul c)) =
      c • cellToL2 a b (cellGradient u) (continuous_cellGradient hu) := by
  exact (cellToL2_congr a b (continuous_cellGradient (hu.const_smul c))
    ((continuous_cellGradient hu).const_smul c)
    (cellGradient_smul c (hu.differentiable (by norm_num)))).trans rfl
theorem norm_sq_toLp_eq_integral {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure X} {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
theorem norm_sq_cellToL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f) :
    ‖cellToL2 a b f hf‖ ^ 2 = ∫ x in Icc a b, ‖f x‖ ^ 2 :=
  norm_sq_toLp_eq_integral (memLp_continuous_cell a b hf)
theorem cell_poincare_gradient
    (a b : CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (b j) y) = 0) :
    ‖cellToL2 a b u hu.continuous‖ ≤
      (2 * (b j - a j)) * ‖cellToL2 a b (cellGradient u) (continuous_cellGradient hu)‖ := by
  have hp := cell_poincare_directional a b hab j hu hzero
  have hdir : (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) ≤
      ∫ x in Icc a b, ‖cellGradient u x‖ ^ 2 := by
    apply setIntegral_mono_on
      ((OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)).pow 2).integrableOn_Icc
      (((continuous_cellGradient hu).norm).pow 2).integrableOn_Icc measurableSet_Icc
    intro x _
    change (fderiv ℝ u x (Pi.single j 1)) ^ 2 ≤ ‖cellGradient u x‖ ^ 2
    have hn := PiLp.norm_apply_le (cellGradient u x) j
    simpa only [cellGradient_apply, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hv := norm_sq_cellToL2 a b u hu.continuous
  simp only [Real.norm_eq_abs, sq_abs] at hv
  have hg := norm_sq_cellToL2 a b (cellGradient u) (continuous_cellGradient hu)
  have hc : 0 ≤ 4 * (b j - a j) ^ 2 := by positivity
  have hsq := hp.trans (mul_le_mul_of_nonneg_left hdir hc)
  rw [← hv, ← hg] at hsq
  have hL : 0 ≤ b j - a j := sub_nonneg.mpr (hab j)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [hsq]
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Completion ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {T H Y : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
public abbrev GradientCompletion (g : T →ₗ[ℝ] H) := ↥g.range.topologicalClosure
public def testGradient (g : T →ₗ[ℝ] H) : T →ₗ[ℝ] GradientCompletion g :=
  g.codRestrict g.range.topologicalClosure
    (fun t ↦ g.range.le_topologicalClosure (LinearMap.mem_range_self g t))
@[simp] theorem coe_testGradient (g : T →ₗ[ℝ] H) (t : T) :
    (testGradient g t : H) = g t := rfl
theorem denseRange_testGradient (g : T →ₗ[ℝ] H) : DenseRange (testGradient g) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  have hx : (x : H) ∈ closure (Set.range g) := x.property
  obtain ⟨y, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨t, ht⟩
public def completedValue (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y) :
    GradientCompletion g →L[ℝ] Y := v.extendOfNorm (testGradient g)
theorem completedValue_testGradient (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (t : T) :
    completedValue g v (testGradient g t) = v t :=
  LinearMap.extendOfNorm_eq (denseRange_testGradient g) ⟨C, hC⟩ t
theorem norm_completedValue_le (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖) (u : GradientCompletion g) :
    ‖completedValue g v u‖ ≤ C * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_testGradient g) C hC u
theorem completedValue_pairing (g : T →ₗ[ℝ] H) (v : T →ₗ[ℝ] Y)
    {C : ℝ} (hC : ∀ t, ‖v t‖ ≤ C * ‖g t‖)
    (A : Y →L[ℝ] ℝ) (B : H →L[ℝ] ℝ)
    (h : ∀ t, A (v t) = B (g t)) (u : GradientCompletion g) :
    A (completedValue g v u) = B (u : H) := by
  have heq := (denseRange_testGradient g).equalizer
    (A.continuous.comp (completedValue g v).continuous)
    (B.continuous.comp continuous_subtype_val)
    (funext fun t ↦ by
      simpa only [Function.comp_apply, completedValue_testGradient g v hC, coe_testGradient] using h t)
  exact congrFun heq u
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.Tests ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def periodicTestSubmodule (Ω P : Set (CellCoordinates m)) :
    Submodule ℝ (CellCoordinates m → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ (∀ x ∉ Ω, u x = 0) ∧
    ∀ p ∈ P, ∀ x, u (x + p) = u x}
  zero_mem' := ⟨contDiff_const, by simp, by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨hu.1.add hv.1, by intro x hx; simp [hu.2.1 x hx, hv.2.1 x hx],
      by intro p hp x; simp only [Pi.add_apply, hu.2.2 p hp, hv.2.2 p hp]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨hu.1.const_smul c, by intro x hx; simp [hu.2.1 x hx],
      by intro p hp x; simp only [Pi.smul_apply, hu.2.2 p hp]⟩
public abbrev PeriodicTests (Ω P : Set (CellCoordinates m)) := periodicTestSubmodule Ω P
theorem periodicTest_contDiff {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ ∞ (u : CellCoordinates m → ℝ) := u.property.1
theorem periodicTest_contDiff_one {Ω P : Set (CellCoordinates m)} (u : PeriodicTests Ω P) :
    ContDiff ℝ 1 (u : CellCoordinates m → ℝ) := u.property.1.of_le (by norm_num)
public def testValueMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b u (periodicTest_contDiff u).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def testGradientMap (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] Lp (CellVectors m) 2 (volume.restrict (Icc a b)) where
  toFun u := cellToL2 a b (cellGradient u)
    (continuous_cellGradient (periodicTest_contDiff_one u))
  map_add' u v := by
    exact cellGradientToL2_add a b (periodicTest_contDiff_one u) (periodicTest_contDiff_one v)
  map_smul' c u := by
    exact cellGradientToL2_smul a b c (periodicTest_contDiff_one u)
theorem testValueMap_poincare (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    ‖testValueMap a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖testGradientMap a b Ω P u‖ := by
  apply cell_poincare_gradient a b hab j (periodicTest_contDiff_one u)
  intro y hy
  exact u.property.2.1 _ (hface y hy)
public abbrev PeriodicH10 (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :=
  GradientCompletion (testGradientMap a b Ω P)
public def periodicTestEmbedding (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicTests Ω P →ₗ[ℝ] PeriodicH10 a b Ω P := testGradient (testGradientMap a b Ω P)
public def periodicValue (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m)) :
    PeriodicH10 a b Ω P →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  completedValue (testGradientMap a b Ω P) (testValueMap a b Ω P)
theorem periodicValue_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicTests Ω P) :
    periodicValue a b Ω P (periodicTestEmbedding a b Ω P u) = testValueMap a b Ω P u :=
  completedValue_testGradient _ _ (testValueMap_poincare a b hab Ω P j hface) u
theorem norm_periodicValue_le (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (j : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      j.insertNth (b j) y ∉ Ω) (u : PeriodicH10 a b Ω P) :
    ‖periodicValue a b Ω P u‖ ≤ (2 * (b j-a j)) * ‖u‖ :=
  norm_completedValue_le _ _ (testValueMap_poincare a b hab Ω P j hface) u
theorem denseRange_periodicTestEmbedding (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m)) : DenseRange (periodicTestEmbedding a b Ω P) :=
  denseRange_testGradient _
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.WeakGradient ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem cell_integration_by_parts (a b : CellCoordinates m) (hab : a ≤ b)
    (j : Fin (m+1)) {u φ : CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, fderiv ℝ φ x (Pi.single j 1) * u x) =
      -(∫ x in Icc a b, φ x * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m+1) → CellCoordinates m → ℝ := fun i x ↦ if i=j then u x else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i=j
    · simpa [F, hi] using hu
    · simpa [F, hi] using (contDiff_const : ContDiff ℝ 1 (fun _ : CellCoordinates m ↦ (0:ℝ)))
  have h := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF hφ (by
    intro i y hy
    by_cases hi : i=j
    · subst i
      simp [(hface y hy).1, (hface y hy).2]
    · simp [F, hi])
  have hd (x : CellCoordinates m) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = fderiv ℝ u x (Pi.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp [F]
    · intro i _ hi
      simp [F, hi]
    · simp
  simp_rw [hd] at h
  have hf (x : CellCoordinates m) :
      (∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) =
        fderiv ℝ φ x (Pi.single j 1) * u x := by simp [F]
  simp_rw [hf] at h
  linarith
theorem inner_cellToL2_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f : CellCoordinates m → H) (hf : Continuous f)
    (g : Lp H 2 (volume.restrict (Icc a b))) :
    inner ℝ (cellToL2 a b f hf) g = ∫ x in Icc a b, inner ℝ (f x) (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_continuous_cell a b hf).coeFn_toLp] with x hx
  simp only [cellToL2]
  rw [hx]
theorem inner_cellToL2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : CellCoordinates m) (f g : CellCoordinates m → H)
    (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (cellToL2 a b f hf) (cellToL2 a b g hg) =
      ∫ x in Icc a b, inner ℝ (f x) (g x) := by
  rw [inner_cellToL2_left]
  apply integral_congr_ae
  filter_upwards [(memLp_continuous_cell a b hg).coeFn_toLp] with x hx
  simp only [cellToL2]
  rw [hx]
public def coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) : CellVectors m := φ x • EuclideanSpace.single j 1
theorem continuous_coordinateTestVector (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : Continuous φ) : Continuous (coordinateTestVector j φ) :=
  hφ.smul continuous_const
@[simp] theorem inner_coordinateTestVector (j : Fin (m+1)) (φ : CellCoordinates m → ℝ)
    (x : CellCoordinates m) (v : CellVectors m) :
    inner ℝ (coordinateTestVector j φ x) v = φ x * v j := by
  rw [coordinateTestVector, real_inner_smul_left]
  simp [EuclideanSpace.inner_single_left]
theorem periodicValue_weak_derivative (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicH10 a b Ω P) (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0) :
    (∫ x in Icc a b, fderiv ℝ φ x (Pi.single j 1) * periodicValue a b Ω P u x) =
      -(∫ x in Icc a b, φ x * (u.val x) j) := by
  let dφ := cellToL2 a b (fun x ↦ fderiv ℝ φ x (Pi.single j 1))
    (OAI.Analysis.PDE.Green.continuous_directional hφ (Pi.single j 1))
  let vφ := cellToL2 a b (coordinateTestVector j φ)
    (continuous_coordinateTestVector j hφ.continuous)
  have htest (v : PeriodicTests Ω P) :
      inner ℝ dφ (testValueMap a b Ω P v) = -inner ℝ vφ (testGradientMap a b Ω P v) := by
    change inner ℝ dφ (cellToL2 a b (v : CellCoordinates m → ℝ)
      (periodicTest_contDiff v).continuous) =
      -inner ℝ vφ (cellToL2 a b (cellGradient v)
        (continuous_cellGradient (periodicTest_contDiff_one v)))
    dsimp [dφ, vφ]
    rw [inner_cellToL2, inner_cellToL2]
    simp only [inner_coordinateTestVector, cellGradient_apply,
      RCLike.inner_apply, conj_trivial]
    simpa only [mul_comm] using cell_integration_by_parts a b hab j
      (periodicTest_contDiff_one v) hφ hface
  have h := completedValue_pairing (testGradientMap a b Ω P) (testValueMap a b Ω P)
    (testValueMap_poincare a b hab Ω P k hΩ) (innerSL ℝ dφ) (-(innerSL ℝ vφ)) htest u
  change inner ℝ dφ (periodicValue a b Ω P u) = -inner ℝ vφ u.val at h
  dsimp [dφ, vφ] at h
  rw [inner_cellToL2_left, inner_cellToL2_left] at h
  simpa only [inner_coordinateTestVector, RCLike.inner_apply, conj_trivial, mul_comm] using h
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.ZeroExtension ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def cellInterior (a b : CellCoordinates m) : Set (CellCoordinates m) :=
  {x | ∀ i, a i < x i ∧ x i < b i}
public def cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    CellCoordinates m → H := (Icc a b).indicator f
theorem memLp_cellZeroExtension {H : Type*} [NormedAddCommGroup H]
    (a b : CellCoordinates m) (f : Lp H 2 (volume.restrict (Icc a b))) :
    MemLp (cellZeroExtension a b f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp f)
theorem cellInterior_test_face_zero (a b : CellCoordinates m)
    {φ : CellCoordinates m → ℝ} (hφ : tsupport φ ⊆ cellInterior a b)
    (j : Fin (m+1)) (y : Fin m → ℝ) :
    φ (j.insertNth (a j) y) = 0 ∧ φ (j.insertNth (b j) y) = 0 := by
  constructor
  · by_contra hx
    have h := hφ (subset_tsupport _ hx) j
    simpa only [Fin.insertNth_apply_same, lt_self_iff_false] using h.1
  · by_contra hx
    have h := hφ (subset_tsupport _ hx) j
    simpa only [Fin.insertNth_apply_same, lt_self_iff_false] using h.2
theorem integral_mul_cellZeroExtension (a b : CellCoordinates m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (g : CellCoordinates m → ℝ) :
    (∫ x, g x * cellZeroExtension a b f x) = ∫ x in Icc a b, g x * f x := by
  have h : (fun x ↦ g x * cellZeroExtension a b f x) =
      (Icc a b).indicator (fun x ↦ g x * f x) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [cellZeroExtension, hx]
  rw [h, integral_indicator measurableSet_Icc]
theorem integral_coordinate_cellZeroExtension (a b : CellCoordinates m)
    (f : Lp (CellVectors m) 2 (volume.restrict (Icc a b)))
    (g : CellCoordinates m → ℝ) (j : Fin (m+1)) :
    (∫ x, g x * (cellZeroExtension a b f x) j) = ∫ x in Icc a b, g x * (f x) j := by
  have h : (fun x ↦ g x * (cellZeroExtension a b f x) j) =
      (Icc a b).indicator (fun x ↦ g x * (f x) j) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [cellZeroExtension, hx]
  rw [h, integral_indicator measurableSet_Icc]
theorem cellZeroExtension_weak_derivative (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : PeriodicH10 a b Ω P) (j : Fin (m+1)) {φ : CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ cellInterior a b) :
    (∫ x, fderiv ℝ φ x (Pi.single j 1) * cellZeroExtension a b (periodicValue a b Ω P u) x) =
      -(∫ x, φ x * (cellZeroExtension a b u.val x) j) := by
  rw [integral_mul_cellZeroExtension, integral_coordinate_cellZeroExtension]
  exact periodicValue_weak_derivative a b hab Ω P k hΩ u j hφ
    (fun y _ ↦ cellInterior_test_face_zero a b hs j y)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.CoordinateLattice ===
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def coordinatePeriodShift (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    (J → ℤ) →+ CellCoordinates m where
  toFun z i := if hi : i ∈ J then (z ⟨i,hi⟩ : ℝ) * L i else 0
  map_zero' := by ext i; simp
  map_add' z w := by
    ext i
    by_cases hi : i∈J <;> simp [hi, add_mul]
@[simp] theorem coordinatePeriodShift_apply (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (z : J → ℤ) (i : J) :
    coordinatePeriodShift J L z i = (z i : ℝ) * L i := by
  simp [coordinatePeriodShift, i.property]
theorem finite_coordinatePeriodShift_norm (J : Finset (Fin (m+1)))
    (L : CellCoordinates m) (hL : ∀ i∈J, 0<L i) (R : ℝ) :
    {z : J → ℤ | ‖coordinatePeriodShift J L z‖ ≤ R}.Finite := by
  let N : J → ℤ := fun i ↦ ⌈R / L i⌉
  have hf : (Set.Icc (fun i : J ↦ -(N i)) N).Finite := Set.finite_Icc _ _
  apply hf.subset
  intro z hz
  have hboth (i : J) : -(N i) ≤ z i ∧ z i ≤ N i := by
    have hn := (norm_le_pi_norm (coordinatePeriodShift J L z) i.val).trans hz
    rw [coordinatePeriodShift_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hL i i.property)] at hn
    have hdiv : |(z i : ℝ)| ≤ R / L i := (le_div_iff₀ (hL i i.property)).mpr hn
    have hceil : R / L i ≤ (N i : ℝ) := Int.le_ceil _
    have hu : (z i : ℝ) ≤ (N i : ℝ) := (le_abs_self _).trans (hdiv.trans hceil)
    have hl : (-(N i) : ℝ) ≤ (z i : ℝ) := by
      have := neg_le_abs (z i : ℝ)
      linarith
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  exact ⟨fun i ↦ (hboth i).1, fun i ↦ (hboth i).2⟩
public def coordinatePeriodSet (J : Finset (Fin (m+1))) (L : CellCoordinates m) :
    Set (CellCoordinates m) := Set.range (coordinatePeriodShift J L)
theorem coordinate_translate_off_cell (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) (z : J → ℤ) (hz : z≠0) :
    φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, z i≠0 := by
    by_contra h
    apply hz
    ext i
    simpa using not_exists.mp h i
  have hy := hs (subset_tsupport _ hne) i
  simp only [Pi.add_apply, coordinatePeriodShift_apply, Pi.sub_apply] at hy
  have hai := hx.1 i
  have hbi := hx.2 i
  have hlen := hL i i.property
  rcases (show z i ≤ -1 ∨ 1 ≤ z i by omega) with hneg | hpos
  · have hzR : (z i : ℝ) ≤ -1 := by exact_mod_cast hneg
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]
  · have hzR : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast hpos
    nlinarith [mul_le_mul_of_nonneg_right hzR (sub_nonneg.mpr hlen.le)]
theorem coordinatePeriodization_eq (J : Finset (Fin (m+1)))
    (a b : CellCoordinates m) (hL : ∀ i∈J, a i<b i)
    {φ : CellCoordinates m → ℝ} (hs : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    discretePeriodization (coordinatePeriodShift J (b-a)) φ x = φ x :=
  discretePeriodization_eq_self _ _ _ (coordinate_translate_off_cell J a b hL hs hx)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.PeriodizedTests ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem isOpen_cellInterior (a b : CellCoordinates m) : IsOpen (cellInterior a b) := by
  change IsOpen {x : CellCoordinates m | ∀ i, a i < x i ∧ x i < b i}
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)
theorem cellInterior_subset_Icc (a b : CellCoordinates m) : cellInterior a b ⊆ Icc a b := by
  intro x hx
  exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2.le⟩
theorem ae_cellInterior (a b : CellCoordinates m) :
    ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ cellInterior a b := by
  have h : cellInterior a b =ᵐ[volume] Icc a b := by
    simpa only [cellInterior, Set.pi, Set.mem_univ, forall_const, volume_pi, Set.mem_Ioo] using
      (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (m+1) ↦ (volume : Measure ℝ))
        (f := a) (g := b))
  rw [Measure.restrict_congr_set h.symm]
  exact ae_restrict_mem (isOpen_cellInterior a b).measurableSet
public def periodizedTest (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : PeriodicTests Ω (coordinatePeriodSet J (b-a)) := by
  refine ⟨discretePeriodization (coordinatePeriodShift J (b-a)) φ, ?_, ?_, ?_⟩
  · exact contDiff_discretePeriodization _
      (finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi))) hφ hc
  · intro x hx
    have hzero (z : J → ℤ) : φ (x + coordinatePeriodShift J (b-a) z) = 0 := by
      by_contra hne
      exact hx (hΩ z x (hs (subset_tsupport _ hne)))
    change (∑' z, φ (x + coordinatePeriodShift J (b-a) z)) = 0
    simp only [hzero, tsum_zero]
  · rintro p ⟨z, rfl⟩ x
    exact discretePeriodization_add _ _ z x
theorem periodizedTest_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈Icc a b) :
    (periodizedTest J a b hL Ω hΩ φ hφ hc hs).val x = φ x :=
  coordinatePeriodization_eq J a b hL hcell hx
theorem periodizedTest_gradient_eq (J : Finset (Fin (m+1))) (a b : CellCoordinates m)
    (hL : ∀ i∈J, a i<b i) (Ω : Set (CellCoordinates m))
    (hΩ : ∀ (z : J → ℤ) (x : CellCoordinates m),
      x + coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (φ : CellCoordinates m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hcell : tsupport φ ⊆ cellInterior a b)
    {x : CellCoordinates m} (hx : x∈cellInterior a b) :
    cellGradient (periodizedTest J a b hL Ω hΩ φ hφ hc hs) x = cellGradient φ x := by
  have heq : (periodizedTest J a b hL Ω hΩ φ hφ hc hs : CellCoordinates m → ℝ) =ᶠ[𝓝 x] φ := by
    filter_upwards [(isOpen_cellInterior a b).mem_nhds hx] with y hy
    exact periodizedTest_eq J a b hL Ω hΩ φ hφ hc hs hcell (cellInterior_subset_Icc a b hy)
  ext i
  simp only [cellGradient_apply, heq.fderiv_eq]
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.L2Coefficient ===
section
open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
theorem coefficient_memLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    MemLp (fun x ↦ A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · have hc : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hAM] with x hx
    exact ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
public def coefficientLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) : Lp E 2 μ :=
  (coefficient_memLp A hA hAM f).toLp (fun x ↦ A x (f x))
theorem coefficientLp_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLp A hA hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  (coefficient_memLp A hA hAM f).coeFn_toLp
theorem norm_coefficientLp_le (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (_ : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    ‖coefficientLp A hA hAM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae A hA hAM f, hAM] with x hx hAx
  rw [hx]
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
public def coefficientLpLinear (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun := coefficientLp A hA hAM
  map_add' f g := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (f + g), coefficientLp_ae A hA hAM f,
      coefficientLp_ae A hA hAM g, Lp.coeFn_add f g,
      Lp.coeFn_add (coefficientLp A hA hAM f) (coefficientLp A hA hAM g)] with x hsum hf hg hadd hout
    simp only [hsum, hout, hf, hg, hadd, Pi.add_apply, map_add]
  map_smul' c f := by
    ext1
    filter_upwards [coefficientLp_ae A hA hAM (c • f), coefficientLp_ae A hA hAM f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (coefficientLp A hA hAM f)] with x hsmul hf hin hout
    simp only [hsmul, hout, hf, hin, Pi.smul_apply, map_smul, RingHom.id_apply]
public def coefficientLpCLM (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (coefficientLpLinear A hA hAM).mkContinuous M (norm_coefficientLp_le A hA hM hAM)
theorem coefficientLpCLM_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (f : Lp E 2 μ) :
    coefficientLpCLM A hA hM hAM f =ᵐ[μ] fun x ↦ A x (f x) :=
  coefficientLp_ae A hA hAM f
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.VariationalEnergy ===
section
open _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
public def coefficientEnergy (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  (((innerSL ℝ (E := Lp E 2 μ)).flip).comp (coefficientLpCLM A hA hM hAM)).flip
theorem coefficientEnergy_apply (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = inner ℝ g (coefficientLpCLM A hA hM hAM h) := rfl
theorem coefficientEnergy_eq_integral (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    coefficientEnergy A hA hM hAM g h = ∫ x, inner ℝ (g x) (A x (h x)) ∂μ := by
  rw [coefficientEnergy_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]
theorem integrable_coefficient_pairing (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    Integrable (fun x ↦ inner ℝ (g x) (A x (h x))) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) g (coefficientLpCLM A hA hM hAM h)).congr
  filter_upwards [coefficientLpCLM_ae A hA hM hAM h] with x hx
  rw [hx]
theorem norm_coefficientEnergy_apply_le (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (g h : Lp E 2 μ) :
    ‖coefficientEnergy A hA hM hAM g h‖ ≤ M * ‖g‖ * ‖h‖ := by
  rw [coefficientEnergy_apply]
  calc
    _ ≤ ‖g‖ * ‖coefficientLpCLM A hA hM hAM h‖ := norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (M * ‖h‖) := mul_le_mul_of_nonneg_left
      (norm_coefficientLp_le A hA hM hAM h) (norm_nonneg _)
    _ = _ := by ring
theorem coefficientEnergy_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : Lp E 2 μ) : lam * ‖g‖ ^ 2 ≤ coefficientEnergy A hA hM hAM g g := by
  rw [coefficientEnergy_eq_integral]
  calc
    lam * ‖g‖ ^ 2 = ∫ x, lam * inner ℝ (g x) (g x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (g x) (A x (g x)) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) g g).const_mul lam)
        (integrable_coefficient_pairing A hA hM hAM g g)
      filter_upwards [hell] with x hx
      simpa only [real_inner_self_eq_norm_sq] using hx (g x)
theorem coefficientEnergy_isCoercive (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂μ, ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    IsCoercive (coefficientEnergy A hA hM hAM) := by
  refine ⟨lam, hlam, ?_⟩
  intro g
  simpa only [pow_two, mul_assoc] using
    coefficientEnergy_lower_bound A hA hM hAM hell g
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Variational.LaxMilgram ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
omit [CompleteSpace V] in
theorem isCoercive_flip (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    IsCoercive B.flip := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, h⟩
public def laxMilgramSolution (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) : V :=
  hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l)
theorem laxMilgramSolution_eq (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) (v : V) : B (laxMilgramSolution B hB l) v = l v := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp [laxMilgramSolution, InnerProductSpace.toDual_symm_apply]
theorem laxMilgramSolution_unique (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (l : V →L[ℝ] ℝ) {u : V} (hu : ∀ v, B u v = l v) :
    u = laxMilgramSolution B hB l := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply,
    hB.continuousLinearEquivOfBilin_apply, hu, laxMilgramSolution_eq]
theorem exists_unique_bilinear_solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (l : V →L[ℝ] ℝ) : ∃! u, ∀ v, B u v = l v :=
  ⟨laxMilgramSolution B hB l, laxMilgramSolution_eq B hB l,
    fun _ h ↦ laxMilgramSolution_unique B hB l h⟩
end Hilbert
variable {m : ℕ}
public def periodicEnergy (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ) :
    PeriodicH10 a b Ω P →L[ℝ] PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  B.bilinearComp (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
    (testGradientMap a b Ω P).range.topologicalClosure.subtypeL
theorem periodicEnergy_isCoercive (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (B : Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ]
      Lp (CellVectors m) 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ)
    (hB : IsCoercive B) : IsCoercive (periodicEnergy a b Ω P B) := by
  obtain ⟨C, hC, h⟩ := hB
  exact ⟨C, hC, fun u ↦ h u.val⟩
public def periodicLoad (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) : PeriodicH10 a b Ω P →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (periodicValue a b Ω P)
theorem periodicLoad_eq_integral (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (v : PeriodicH10 a b Ω P) :
    periodicLoad a b Ω P f v = ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  change inner ℝ f (periodicValue a b Ω P v) = _
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
theorem periodicEnergy_coefficient (a b : CellCoordinates m) (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M)
    (u v : PeriodicH10 a b Ω P) :
    periodicEnergy a b Ω P (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip u v =
      ∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x)) :=
  OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral A hA hM hAM v.val u.val
theorem exists_unique_periodic_weak_solution (a b : CellCoordinates m)
    (Ω P : Set (CellCoordinates m))
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃! u : PeriodicH10 a b Ω P, ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x := by
  let B := (OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM).flip
  have hB : IsCoercive B := isCoercive_flip _
    (OAI.Analysis.PDE.Dirichlet.coefficientEnergy_isCoercive A hA hM hAM hlam hell)
  have h := exists_unique_bilinear_solution (periodicEnergy a b Ω P B)
    (periodicEnergy_isCoercive a b Ω P B hB) (periodicLoad a b Ω P f)
  simpa only [B, periodicEnergy_coefficient, periodicLoad_eq_integral] using h
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Variational.WeakSolution ===
section
open Set _root_.MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodic_weak_solution_test (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x)
    (φ : PeriodicTests Ω P) :
    (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
      ∫ x in Icc a b, f x * φ.val x := by
  have h := hu (periodicTestEmbedding a b Ω P φ)
  rw [periodicValue_test a b hab Ω P k hΩ φ] at h
  have hg : (fun x ↦ testGradientMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      cellGradient φ := (memLp_continuous_cell a b
        (continuous_cellGradient (periodicTest_contDiff_one φ))).coeFn_toLp
  have hv : (fun x ↦ testValueMap a b Ω P φ x) =ᵐ[volume.restrict (Icc a b)]
      (φ : CellCoordinates m → ℝ) :=
    (memLp_continuous_cell a b (periodicTest_contDiff φ).continuous).coeFn_toLp
  calc
    _ = ∫ x in Icc a b,
        inner ℝ ((periodicTestEmbedding a b Ω P φ).val x) (A x (u.val x)) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      change inner ℝ _ _ = inner ℝ (testGradientMap a b Ω P φ x) _
      rw [hx]
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
theorem periodic_weak_solution_bound (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (_ : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (u : PeriodicH10 a b Ω P)
    (hu : ∀ v : PeriodicH10 a b Ω P,
      (∫ x in Icc a b, inner ℝ (v.val x) (A x (u.val x))) =
        ∫ x in Icc a b, f x * periodicValue a b Ω P v x) :
    lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  have henergy : lam * ‖u‖^2 ≤ ‖f‖ * ((2 * (b k-a k)) * ‖u‖) := by
    calc
      _ ≤ OAI.Analysis.PDE.Dirichlet.coefficientEnergy A hA hM hAM u.val u.val :=
        OAI.Analysis.PDE.Dirichlet.coefficientEnergy_lower_bound A hA hM hAM hell u.val
      _ = inner ℝ f (periodicValue a b Ω P u) := by
        rw [OAI.Analysis.PDE.Dirichlet.coefficientEnergy_eq_integral, hu u, L2.inner_def]
        congr 1
        funext x
        simp [RCLike.inner_apply, mul_comm]
      _ ≤ ‖f‖ * ‖periodicValue a b Ω P u‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_periodicValue_le a b hab Ω P k hΩ u) (norm_nonneg _)
  by_cases hz : ‖u‖=0
  · rw [hz, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hab k))) (norm_nonneg _)
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz))).mp
    nlinarith [henergy]
theorem exists_periodic_weak_solution (a b : CellCoordinates m) (hab : a ≤ b)
    (Ω P : Set (CellCoordinates m)) (k : Fin (m+1))
    (hΩ : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : CellCoordinates m → CellVectors m →L[ℝ] CellVectors m)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    {M lam : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ᵐ x ∂volume.restrict (Icc a b), ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ v : CellVectors m,
      lam * ‖v‖^2 ≤ inner ℝ v (A x v))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : PeriodicH10 a b Ω P,
      (∀ φ : PeriodicTests Ω P,
        (∫ x in Icc a b, inner ℝ (cellGradient φ x) (A x (u.val x))) =
          ∫ x in Icc a b, f x * φ.val x) ∧
      lam * ‖u‖ ≤ (2 * (b k-a k)) * ‖f‖ := by
  obtain ⟨u, hu, _⟩ := exists_unique_periodic_weak_solution a b Ω P A hA hM hAM hlam hell f
  exact ⟨u, periodic_weak_solution_test a b hab Ω P k hΩ A f u hu,
    periodic_weak_solution_bound a b hab Ω P k hΩ A hA hM hAM hlam hell f u hu⟩
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderPullback ===
section
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
public def holderIsometricPullbackValue (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous ⟨g, hg.continuous⟩)
    (fun x y => by
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ ‖f‖ * (dist x y) ^ α
      rw [← hg.dist_eq x y]
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))
public def holderIsometricPullback (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g) :
    OAI.Analysis.Normed.Function.Holder.HolderMap Y F α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  LinearMap.mkContinuous {
    toFun := holderIsometricPullbackValue hα g hg
    map_add' := by
      intro f f'
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl
    map_smul' := by
      intro c f
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      ext x
      rfl } 1 (by
    intro f
    simp only [one_mul]
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
    · intro x
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
    · intro x y
      change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
      simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y))
@[simp] theorem holderIsometricPullback_apply (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderIsometricPullback hα g hg f) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) := rfl
theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderApprox ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem holder_lower_exponent_of_uniform_bound {E : Type*} [NormedAddCommGroup E]
    (g : E → ℝ) {α β ρ H U : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hU : 0 ≤ U) (hu : ∀ x, |g x| ≤ U)
    (hh : ∀ x y, |g x - g y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |g x - g y| ≤ (H * ρ ^ (α - β) + 2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpow : ‖x - y‖ ^ α = ‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  by_cases hsmall : ‖x - y‖ ≤ ρ
  · calc
      _ ≤ H * ‖x - y‖ ^ α := hh x y
      _ = H * (‖x - y‖ ^ (α - β) * ‖x - y‖ ^ β) := by rw [hpow]
      _ ≤ H * (ρ ^ (α - β) * ‖x - y‖ ^ β) := by
        gcongr
      _ ≤ _ := by
        have hb : 0 ≤ 2 * U / ρ ^ β := by positivity
        nlinarith [mul_nonneg hb (Real.rpow_nonneg hd.le β)]
  · have hlarge : ρ ^ β ≤ ‖x - y‖ ^ β :=
      Real.rpow_le_rpow hρ.le (le_of_not_ge hsmall) hβ.le
    have hb : |g x - g y| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hu x, hu y])
    have hrpow : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ β
    have hquot : 2 * U ≤ (2 * U / ρ ^ β) * ‖x - y‖ ^ β := by
      calc
        2 * U = (2 * U / ρ ^ β) * ρ ^ β := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
    exact hb.trans (hquot.trans (by
      have : 0 ≤ (H * ρ ^ (α - β)) * ‖x - y‖ ^ β := by positivity
      nlinarith))
theorem smoothData_lower_holder_error {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {α β H : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∀ x y, |(smoothData φ f x - f x) - (smoothData φ f y - f y)| ≤
      (4 * H * φ.rOut ^ (α - β)) * ‖x - y‖ ^ β := by
  have ha : 0 ≤ α := hβ.le.trans hβα
  have hρ : 0 < φ.rOut := φ.rIn_pos.trans φ.rIn_lt_rOut
  have herror := holder_lower_exponent_of_uniform_bound (fun x => smoothData φ f x - f x)
    hβ hβα hρ (by positivity : 0 ≤ 2 * H) (by positivity : 0 ≤ H * φ.rOut ^ α)
    (smoothData_error φ f hf hH ha hh) (fun x y => ?_)
  · intro x y
    have hp : φ.rOut ^ α = φ.rOut ^ (α - β) * φ.rOut ^ β := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    have he : 2 * H * φ.rOut ^ (α - β) + 2 * (H * φ.rOut ^ α) / φ.rOut ^ β =
        4 * H * φ.rOut ^ (α - β) := by
      rw [hp]
      field_simp
      ; ring
    simpa only [he] using herror x y
  · have hg := smoothData_holder φ f hf hh x y
    have hid : (smoothData φ f x - f x) - (smoothData φ f y - f y) =
        (smoothData φ f x - smoothData φ f y) - (f x - f y) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [hh x y])
theorem smoothData_lower_holder_rate_tendsto (m : ℕ) {α β H : ℝ} (hβα : β < α) :
    Tendsto (fun k => 4 * H * (standardMollifier m k).rOut ^ (α - β)) atTop (𝓝 0) := by
  simpa using (standardMollifier_radius_tendsto m).rpow_const_nhds_zero (sub_pos.mpr hβα) |>.const_mul (4 * H)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationSupport ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution Pointwise
namespace OAI.Analysis.PDE.Schauder
theorem support_smoothData_subset_ball {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {R : ℝ}
    (hf : Function.support f ⊆ ball 0 R) :
    Function.support (smoothData φ f) ⊆ ball 0 (φ.rOut + R) := by
  intro x hx
  have hs := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
  change x ∈ Function.support (φ.normed volume) + Function.support f at hs
  obtain ⟨y, hy, z, hz, rfl⟩ := hs
  rw [φ.support_normed_eq] at hy
  have hy' : ‖y‖ < φ.rOut := by simpa using hy
  have hz' : ‖z‖ < R := by simpa using hf hz
  simpa using (norm_add_le y z).trans_lt (add_lt_add hy' hz')
theorem standardMollifier_support_uniform {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    ∃ R > 0, Function.support f ⊆ ball 0 R ∧
      ∀ k, Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 R := by
  obtain ⟨R, hR, hs⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 0
  have hf : Function.support f ⊆ ball 0 R := subset_closure.trans hs
  refine ⟨1 + R, by linarith, hf.trans (ball_subset_ball (by linarith)), ?_⟩
  intro k
  have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (support_smoothData_subset_ball _ f hf).trans (ball_subset_ball (by linarith))
theorem integral_abs_le_of_support_ball {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) {R U : ℝ}
    (hs : Function.support g ⊆ ball 0 R) (hb : ∀ x, |g x| ≤ U) :
    (∫ x, |g x|) ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R) * U := by
  have he : (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R, |g x|) = ∫ x, |g x| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hg : g x = 0 := by
      by_contra hg
      exact hx (hs hg)
    simp [hg]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => |g x|) (C := U)
    (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin m)) R) < ⊤)
    (fun x (_ : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R) => by simpa using hb x)
  rw [he] at h
  have hi0 : 0 ≤ ∫ x, |g x| := integral_nonneg (fun x => abs_nonneg (g x))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hi0, mul_comm] using h
theorem standardMollifier_integral_error {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ V ≥ 0, ∀ k, (∫ x, |smoothData (standardMollifier m k) f x - f x|) ≤
      V * (H * (standardMollifier m k).rOut ^ α) := by
  obtain ⟨R, hR, hs, hsk⟩ := standardMollifier_support_uniform f hfc
  refine ⟨volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) R), ENNReal.toReal_nonneg, ?_⟩
  intro k
  apply integral_abs_le_of_support_ball _ _ (smoothData_error _ f hf hH hα hh)
  intro x hx
  by_contra h
  have h1 : smoothData (standardMollifier m k) f x = 0 := by
    by_contra h1
    exact h (hsk k h1)
  have h2 : f x = 0 := by
    by_contra h2
    exact h (hs h2)
  exact hx (by simp [h1, h2])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DataCauchy ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem smoothData_pairwise_bounds {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ k l,
      (∀ x y, |(smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x) -
        (smoothData (standardMollifier m k) f y - smoothData (standardMollifier m l) f y)| ≤
        (r k + r l) * ‖x - y‖ ^ β) ∧
      (∀ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| ≤ r k + r l) ∧
      ((∫ x, |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x|) ≤ r k + r l) := by
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let a (k : ℕ) := 4 * H * (standardMollifier m k).rOut ^ (α - β)
  let r (k : ℕ) := a k + (1 + V) * e k
  have he0 (k) : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
  have ha0 (k) : 0 ≤ a k := mul_nonneg (by positivity) (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le (α - β))
  have he (k) : e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k, mul_nonneg hV (he0 k)]
  have ha (k) : a k ≤ r k := le_add_of_nonneg_right (mul_nonneg (by linarith) (he0 k))
  have hv (k) : V * e k ≤ r k := by dsimp [r]; nlinarith [he0 k, ha0 k]
  have heT : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H
  have haT : Tendsto a atTop (𝓝 0) := smoothData_lower_holder_rate_tendsto m hβα
  have hrT : Tendsto r atTop (𝓝 0) := by
    simpa [r] using haT.add (heT.const_mul (1 + V))
  refine ⟨r, fun k => (he0 k).trans (he k), hrT, ?_⟩
  intro k l
  let d (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) := smoothData (standardMollifier m k) f x - f x
  have hd (k x) : |d k x| ≤ e k := smoothData_error _ f hf hH hα.le hh x
  have hdh (k x y) : |d k x - d k y| ≤ a k * ‖x - y‖ ^ β :=
    smoothData_lower_holder_error _ f hf hβ hβα.le hH hh x y
  have hdiff (x) : smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x = d k x - d l x := by
    dsimp [d]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hdiff x, hdiff y]
    have hid : (d k x - d l x) - (d k y - d l y) = (d k x - d k y) - (d l x - d l y) := by ring
    rw [hid]
    calc
      _ ≤ |d k x - d k y| + |d l x - d l y| := abs_sub _ _
      _ ≤ a k * ‖x - y‖ ^ β + a l * ‖x - y‖ ^ β := add_le_add (hdh k x y) (hdh l x y)
      _ ≤ (r k + r l) * ‖x - y‖ ^ β := by
        have hn := Real.rpow_nonneg (norm_nonneg (x - y)) β
        nlinarith [mul_le_mul_of_nonneg_right (ha k) hn, mul_le_mul_of_nonneg_right (ha l) hn]
  · intro x
    rw [hdiff x]
    exact (abs_sub _ _).trans ((add_le_add (hd k x) (hd l x)).trans (add_le_add (he k) (he l)))
  · have hdi (k) : Integrable (fun x => |d k x|) :=
      (((contDiff_smoothData _ f hf).continuous.sub hf).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub hfc)).norm
    have hdiffi : Integrable (fun x => |d k x - d l x|) :=
      (((contDiff_smoothData (standardMollifier m k) f hf).continuous.sub
        (contDiff_smoothData (standardMollifier m l) f hf).continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_smoothData _ f hfc).sub (hasCompactSupport_smoothData _ f hfc))).norm.congr
          (Filter.Eventually.of_forall (fun x => by
            change |smoothData (standardMollifier m k) f x - smoothData (standardMollifier m l) f x| = |d k x - d l x|
            rw [hdiff x]))
    simp_rw [hdiff]
    calc
      _ ≤ ∫ x, |d k x| + |d l x| := integral_mono hdiffi ((hdi k).add (hdi l)) (fun x => abs_sub _ _)
      _ = (∫ x, |d k x|) + ∫ x, |d l x| := integral_add (hdi k) (hdi l)
      _ ≤ V * e k + V * e l := add_le_add (hL1 k) (hL1 l)
      _ ≤ r k + r l := add_le_add (hv k) (hv l)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HessianBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Schauder
theorem truncatedNewtonianEntry_unit_bound {m : ℕ}
    (v w y : EuclideanSpace ℝ (Fin m)) :
    |truncatedNewtonianEntry m v w 1 y| ≤ newtonianSizeConstant m * ‖v‖ * ‖w‖ := by
  have hD := newtonianSizeConstant_nonneg m
  by_cases hy : ‖y‖ ≤ 1
  · rw [truncatedNewtonianEntry_zero m v w (by norm_num) hy, abs_zero]
    positivity
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hb := newtonianEntry_bound m hy0 v w
  have hp : ‖y‖ ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hc : |1 - radialCutoff 1 y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one 1 y))]
    linarith [radialCutoff_nonneg 1 y]
  change |(1 - radialCutoff 1 y) * newtonianSecond m y v w| ≤ _
  rw [abs_mul]
  calc
    _ ≤ 1 * |newtonianSecond m y v w| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by simpa using hb
    _ ≤ _ := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hp hD
theorem scalarConvolution_bound_of_bounded_kernel {m : ℕ}
    (K f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f)
    {B : ℝ} (hb : ∀ y, |K y| ≤ B) (x : EuclideanSpace ℝ (Fin m)) :
    |scalarConvolution K f x| ≤ B * ∫ y, |f y| := by
  change ‖∫ y, K y * f (x - y)‖ ≤ _
  have hi : Integrable (fun y => B * |f (x - y)|) := (hf.comp_sub_left x).norm.const_mul B
  have hmajor : ∀ᵐ y, ‖K y * f (x - y)‖ ≤ B * |f (x - y)| := by
    filter_upwards with y
    simpa only [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hb y) (abs_nonneg (f (x - y)))
  have h := norm_integral_le_of_norm_le hi hmajor
  have he : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  rw [integral_const_mul, he] at h
  exact h
theorem newtonianPotential_hessian_entry_bound {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {H U I : ℝ}
    (hH : 0 ≤ H) (hU : 0 ≤ U) (_ : 0 ≤ I)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (hu : ∀ x, |f x| ≤ U) (hi : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      H * newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α +
        newtonianSizeConstant m * I +
        U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
  rw [newtonianPotential_hessian_near_far hm f hf hfc x i j (by norm_num : (0 : ℝ) < 1)]
  have hn := nearSingularPart_bound (show 1 ≤ m by omega) f x
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    (by norm_num : (0 : ℝ) < 1) hH hα (fun y => by simpa only [sub_sub_cancel_left, norm_neg] using hh (x - y) x)
  simp only [mul_one, PiLp.norm_single, norm_one] at hn
  have hfar := scalarConvolution_bound_of_bounded_kernel
    (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1)
    f (hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun y => by simpa using (truncatedNewtonianEntry_unit_bound
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y)) x
  have hfar' : |scalarConvolution
      (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 1) f x| ≤
      newtonianSizeConstant m * I := hfar.trans (mul_le_mul_of_nonneg_left hi (newtonianSizeConstant_nonneg m))
  have hdelta : |f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)| ≤
      U * |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)| := by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hu x) (abs_nonneg _)
    · simp only [mul_zero, abs_zero]
      positivity
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hn hfar')) hdelta)
theorem newtonianPotential_hessian_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * (H + U + I) := by
  let a := newtonianSizeConstant m * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * 3 ^ α
  let b := newtonianSizeConstant m
  let c := |volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m)|
  have ha : 0 ≤ a := by dsimp [a]; exact mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg volume α)) (Real.rpow_nonneg (by norm_num) _)
  have hb : 0 ≤ b := newtonianSizeConstant_nonneg m
  have hc : 0 ≤ c := abs_nonneg _
  refine ⟨(m : ℝ) * m * (a + b + c) + 1, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have he (i j : Fin m) : |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      (a + b + c) * (H + U + I) := by
    have h := newtonianPotential_hessian_entry_bound hm hα f hf hfc hH hU hI hh hu hi x i j
    have haU := mul_nonneg ha hU
    have haI := mul_nonneg ha hI
    have hbH := mul_nonneg hb hH
    have hbU := mul_nonneg hb hU
    have hcH := mul_nonneg hc hH
    have hcI := mul_nonneg hc hI
    change _ ≤ H * newtonianSizeConstant m * rieszBallMass volume α * 3 ^ α + b * I + U * c at h
    dsimp only [a] at *
    nlinarith
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (a + b + c) * (H + U + I) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = (m : ℝ) * m * (a + b + c) * (H + U + I) := by simp; ring
    _ ≤ _ := by nlinarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.GradientBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem gradient_bound_of_function_hessian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) {U K : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hub : ∀ x, |u x| ≤ U) (hKb : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ 2 * U + K := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ u) := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hLip (x y : E) : ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ K * ‖y - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD x) (fun x _ => hKb x) (mem_univ x) (mem_univ y)
  intro x
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let g : E → ℝ := fun y => u y - fderiv ℝ u x y
  have hg : Differentiable ℝ g := hu1.sub (fderiv ℝ u x).differentiable
  have hgd (y : E) : fderiv ℝ g y = fderiv ℝ u y - fderiv ℝ u x := by
    exact ((hu1 y).hasFDerivAt.sub (fderiv ℝ u x).hasFDerivAt).fderiv
  have hgb (y : E) (hy : y ∈ closedBall x 1) : ‖fderiv ℝ g y‖ ≤ K := by
    rw [hgd]
    have hn : ‖y - x‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    exact (hLip x y).trans (by nlinarith)
  have hx : x ∈ closedBall x 1 := mem_closedBall_self (by norm_num)
  have hxv : x + v ∈ closedBall x 1 := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, le_refl]
  have hm := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) hgb hx hxv
  have he : g (x + v) - g x = (u (x + v) - u x) - fderiv ℝ u x v := by
    dsimp [g]
    rw [map_add]
    ring
  rw [he, add_sub_cancel_left, hv, mul_one, Real.norm_eq_abs] at hm
  have hd : |u (x + v) - u x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hub (x + v), hub x])
  rw [Real.norm_eq_abs]
  have := abs_sub (u (x + v) - u x) ((u (x + v) - u x) - fderiv ℝ u x v)
  rw [sub_sub_cancel] at this
  linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_bound {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f) {U I : ℝ}
    (_ : 0 ≤ U) (hub : ∀ y, |f y| ≤ U) (hI : (∫ y, |f y|) ≤ I)
    (x : EuclideanSpace ℝ (Fin m)) :
    |newtonianPotential f x| ≤ U * rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + I := by
  let N : EuclideanSpace ℝ (Fin m) → ℝ :=
    (ball 0 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ)))
  have hNi : Integrable N := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (by simpa using (show 1 ≤ m by omega)) (by norm_num : (0 : ℝ) < 2) 1)
  have hmajor : Integrable (fun y => U * N y + |f (x - y)|) :=
    (hNi.const_mul U).add (hf.comp_sub_left x).norm
  have hb : ∀ᵐ y, ‖newtonianKernel m y * f (x - y)‖ ≤ U * N y + |f (x - y)| := by
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, newtonianKernel_eq_norm_rpow,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1
    · have hN : N y = ‖y‖ ^ (2 - (m : ℝ)) := Set.indicator_of_mem hy _
      rw [hN]
      have he := mul_le_mul_of_nonneg_left (hub (x - y)) (Real.rpow_nonneg (norm_nonneg y) (2 - (m : ℝ)))
      nlinarith [abs_nonneg (f (x - y))]
    · have hN : N y = 0 := Set.indicator_of_notMem hy _
      rw [hN, mul_zero, zero_add]
      have hn : 1 ≤ ‖y‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hy
      have he : ‖y‖ ^ (2 - (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn (by exact_mod_cast (show (2 : ℤ) - m ≤ 0 by omega))
      simpa using mul_le_mul_of_nonneg_right he (abs_nonneg (f (x - y)))
  have hb' := norm_integral_le_of_norm_le hmajor hb
  have hNint : (∫ y, N y) = rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 := by
    rw [show N = (ball (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun y => ‖y‖ ^ (2 - (m : ℝ))) from rfl,
      integral_indicator measurableSet_ball]
    simpa only [finrank_euclideanSpace_fin, Real.one_rpow, one_mul] using
      (integral_riesz_majorant_ball (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 (by norm_num : (0 : ℝ) < 1))
  have hfint : (∫ y, |f (x - y)|) = ∫ y, |f y| := integral_sub_left_eq_self (fun y => |f y|) volume x
  have hfi : Integrable (fun y => |f (x - y)|) := (hf.comp_sub_left x).norm
  rw [integral_add (hNi.const_mul U) hfi, integral_const_mul, hNint, hfint] at hb'
  change ‖∫ y, newtonianKernel m y * f (x - y)‖ ≤ _
  exact hb'.trans (add_le_add le_rfl hI)
theorem newtonianPotential_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (fun x => f x - g x) = fun x => newtonianPotential f x - newtonianPotential g x := by
  funext x
  unfold newtonianPotential
  simp_rw [mul_sub]
  exact integral_sub (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)
theorem newtonianPotential_gradient_bound {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x| ≤ U) → (∫ y, |f y|) ≤ I →
      ∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * (H + U + I) := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_bound hm hα
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  refine ⟨2 * (B + 1) + C, by positivity, ?_⟩
  intro f hf hfc H U I hH hU hI hh hu hi x
  have hpot := newtonianPotential_bound hm f (hf.continuous.integrable_of_hasCompactSupport hfc) hU hu hi
  have hHess := hc f hf hfc H U I hH hU hI hh hu hi
  have hgrad := gradient_bound_of_function_hessian_bound (newtonianPotential f)
    (contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc)
    (by positivity : 0 ≤ U * B + I) (by positivity : 0 ≤ C * (H + U + I)) hpot hHess x
  exact hgrad.trans (by nlinarith [mul_nonneg hB hH, mul_nonneg hB hI])
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Stability ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
theorem newtonianPotential_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential (fun y => f y - g y)) x =
      fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact (((contDiff_newtonianPotential hm f hf hfc).differentiable (by norm_num) x).hasFDerivAt.sub
    ((contDiff_newtonianPotential hm g hg hgc).differentiable (by norm_num) x).hasFDerivAt).fderiv
theorem newtonianPotential_second_derivative_sub {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential (fun y => f y - g y))) x =
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential g)) x := by
  rw [newtonianPotential_sub hm f g hf.continuous hg.continuous hfc hgc]
  exact second_fderiv_sub _ _ (contDiff_newtonianPotential hm f hf hfc) (contDiff_newtonianPotential hm g hg hgc) x
theorem newtonian_solution_stability {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f g : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 2 g → HasCompactSupport f → HasCompactSupport g →
      ∀ H U I, 0 ≤ H → 0 ≤ U → 0 ≤ I →
      (∀ x y, |(f x - g x) - (f y - g y)| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, |f x - g x| ≤ U) → (∫ y, |f y - g y|) ≤ I →
      (∀ x, |newtonianPotential f x - newtonianPotential g x| ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x - fderiv ℝ (newtonianPotential g) x‖ ≤ C * (H + U + I)) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x‖ ≤ C * (H + U + I)) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) x) -
        (fderiv ℝ (fderiv ℝ (newtonianPotential f)) y -
        fderiv ℝ (fderiv ℝ (newtonianPotential g)) y)‖ ≤ C * H * ‖x - y‖ ^ α) := by
  obtain ⟨C₁, hC₁, hc₁⟩ := newtonianPotential_gradient_bound hm hα
  obtain ⟨C₂, hC₂, hc₂⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨C₃, hC₃, hc₃⟩ := newtonianPotential_hessian_holder hm hα hα1
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have hB : 0 ≤ B := rieszBallMass_nonneg volume 2
  let C := B + 1 + C₁ + C₂ + C₃
  have hC : 0 < C := by dsimp [C]; positivity
  have h1 : C₁ ≤ C := by dsimp [C]; linarith
  have h2 : C₂ ≤ C := by dsimp [C]; linarith
  have h3 : C₃ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfc hgc H U I hH hU hI hh hu hi
  let q := fun y => f y - g y
  have hq : ContDiff ℝ 2 q := hf.sub hg
  have hqc : HasCompactSupport q := hfc.sub hgc
  have hm1 : 1 ≤ m := by omega
  have hpot := newtonianPotential_sub hm1 f g hf.continuous hg.continuous hfc hgc
  have hgrad := newtonianPotential_derivative_sub hm1 f g hf hg hfc hgc
  have hhess := newtonianPotential_second_derivative_sub hm1 f g hf hg hfc hgc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := newtonianPotential_bound hm q (hq.continuous.integrable_of_hasCompactSupport hqc) hU hu hi x
    dsimp only [q] at h
    rw [hpot] at h
    apply h.trans
    have hU' := mul_nonneg (show 0 ≤ C - B by dsimp [C]; linarith) hU
    have hI' := mul_nonneg (show 0 ≤ C - 1 by dsimp [C]; linarith) hI
    nlinarith [mul_nonneg hC.le hH]
  · intro x
    have h := hc₁ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hgrad] at h
    exact h.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  · intro x
    have h := hc₂ q hq hqc H U I hH hU hI hh hu hi x
    dsimp only [q] at h
    rw [hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · intro x y
    have h := hc₃ q hq hqc H hH hh y x
    dsimp only [q] at h
    rw [hhess, hhess] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hH) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.SolutionCauchy ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
public def mollifiedNewtonianPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (k : ℕ) :=
  newtonianPotential (smoothData (standardMollifier m k) f)
theorem contDiff_mollifiedNewtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifiedNewtonianPotential f k) :=
  contDiff_newtonianPotential hm _ (contDiff_smoothData _ f hf) (hasCompactSupport_smoothData _ f hfc)
theorem mollifiedNewtonianPotential_cauchy {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α β : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hβα : β < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ r : ℕ → ℝ, (∀ k, 0 ≤ r k) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ k l,
      (∀ x, |mollifiedNewtonianPotential f k x - mollifiedNewtonianPotential f l x| ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (mollifiedNewtonianPotential f k) x - fderiv ℝ (mollifiedNewtonianPotential f l) x‖ ≤ r k + r l) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x‖ ≤ r k + r l) ∧
      (∀ x y, ‖(fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) x) -
        (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f l)) y)‖ ≤
        (r k + r l) * ‖x - y‖ ^ β) := by
  obtain ⟨s, hs, hsT, hdata⟩ := smoothData_pairwise_bounds f hf hfc hH hβ hβα hh
  obtain ⟨C, hC, hc⟩ := newtonian_solution_stability hm hβ (hβα.trans hα1)
  refine ⟨fun k => 3 * C * s k, fun k => mul_nonneg (by positivity) (hs k), ?_, ?_⟩
  · simpa using hsT.const_mul (3 * C)
  · intro k l
    obtain ⟨hholder, hsup, hL1⟩ := hdata k l
    obtain ⟨hv, hg, hhess, hhessH⟩ := hc
      (smoothData (standardMollifier m k) f) (smoothData (standardMollifier m l) f)
      ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hasCompactSupport_smoothData _ f hfc) (hasCompactSupport_smoothData _ f hfc)
      (s k + s l) (s k + s l) (s k + s l) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l)) (add_nonneg (hs k) (hs l))
      hholder hsup hL1
    have he : C * (s k + s l + (s k + s l) + (s k + s l)) = 3 * C * s k + 3 * C * s l := by ring
    have he' : C * (s k + s l) ≤ 3 * C * s k + 3 * C * s l := by
      nlinarith [mul_nonneg hC.le (hs k), mul_nonneg hC.le (hs l)]
    refine ⟨fun x => (hv x).trans_eq he, fun x => (hg x).trans_eq he,
      fun x => (hhess x).trans_eq he, ?_⟩
    intro x y
    exact (hhessH x y).trans (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg (norm_nonneg _) _))
theorem mollifiedNewtonianPotential_tendsto {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => mollifiedNewtonianPotential f k x) atTop (𝓝 (newtonianPotential f x)) := by
  obtain ⟨V, hV, hL1⟩ := standardMollifier_integral_error f hf hfc hH hα.le hh
  let e (k : ℕ) := H * (standardMollifier m k).rOut ^ α
  let B := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2
  have ht : Tendsto (fun k => (B + V) * e k) atTop (𝓝 0) := by
    simpa [e] using (((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul H).const_mul (B + V)
  have hb (k : ℕ) : |mollifiedNewtonianPotential f k x - newtonianPotential f x| ≤ (B + V) * e k := by
    let q := fun y => smoothData (standardMollifier m k) f y - f y
    have hq : Continuous q := (contDiff_smoothData _ f hf).continuous.sub hf
    have hqc : HasCompactSupport q := (hasCompactSupport_smoothData _ f hfc).sub hfc
    have hu := smoothData_error (standardMollifier m k) f hf hH hα.le hh
    have he0 : 0 ≤ e k := mul_nonneg hH (Real.rpow_nonneg (standardMollifier m k).rOut_pos.le α)
    have h := newtonianPotential_bound hm q (hq.integrable_of_hasCompactSupport hqc) he0 hu (hL1 k) x
    dsimp only [q] at h
    rw [newtonianPotential_sub (show 1 ≤ m by omega) _ f (contDiff_smoothData _ f hf).continuous hf
      (hasCompactSupport_smoothData _ f hfc) hfc] at h
    exact h.trans_eq (by dsimp [B, e]; ring)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with k hk
  rw [dist_eq_norm, Real.norm_eq_abs]
  exact (hb k).trans_lt hk
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformLimit ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem clm_apply_tendsto {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    (hf : Tendsto f atTop (𝓝 g)) (v : E) :
    Tendsto (fun k => f k v) atTop (𝓝 (g v)) :=
  ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto g).comp hf
theorem norm_sub_tendsto {F : Type*} [NormedAddCommGroup F]
    {f g : ℕ → F} {a b : F}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun k => ‖f k - g k‖) atTop (𝓝 ‖a - b‖) := (hf.sub hg).norm
theorem exists_uniform_limit_of_pairwise_bound {X F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → X → F) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ k l x, ‖f k x - f l x‖ ≤ r k + r l) :
    ∃ g : X → F, (∀ k x, ‖f k x - g x‖ ≤ r k) ∧ TendstoUniformly f g atTop := by
  have hc (x : X) : CauchySeq (fun k => f k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    exact (hb k l x).trans_lt (by linarith [hN k hk, hN l hl])
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hbg (k : ℕ) (x : X) : ‖f k x - g x‖ ≤ r k := by
    have ht := (((hg x).const_sub (f k x)).norm).sub (hr.const_add (r k))
    have ht' : Tendsto (fun l => ‖f k x - f l x‖ - (r k + r l)) atTop (𝓝 (‖f k x - g x‖ - r k)) := by
      simpa using ht
    have h := le_of_tendsto ht' (Filter.Eventually.of_forall (fun l => sub_nonpos.mpr (hb k l x)))
    linarith
  refine ⟨g, hbg, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hr.eventually (Iio_mem_nhds hε)] with k hk
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact (hbg k x).trans_lt hk
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderSolution ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_C2_limit {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (newtonianPotential f) ∧
      TendstoUniformly (fun k => fderiv ℝ (mollifiedNewtonianPotential f k))
        (fderiv ℝ (newtonianPotential f)) atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)))
        (fderiv ℝ (fderiv ℝ (newtonianPotential f))) atTop := by
  obtain ⟨r, hr, hrT, hc⟩ := mollifiedNewtonianPotential_cauchy hm f hf hfc hH
    (half_pos hα) (half_lt_self hα) hα1 hh
  obtain ⟨G, hGb, hG⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (mollifiedNewtonianPotential f k)) r hrT (fun k l x => (hc k l).2.1 x)
  obtain ⟨J, hJb, hJ⟩ := exists_uniform_limit_of_pairwise_bound
    (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k))) r hrT (fun k l x => (hc k l).2.2.1 x)
  have hs (k : ℕ) : ContDiff ℝ 2 (mollifiedNewtonianPotential f k) :=
    (contDiff_mollifiedNewtonianPotential (show 1 ≤ m by omega) f hf hfc k).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hDf (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt (newtonianPotential f) (G x) x :=
    hasFDerivAt_of_tendstoUniformly hG
      (fun k x => ((hs k).differentiable (by norm_num) x).hasFDerivAt)
      (mollifiedNewtonianPotential_tendsto hm f hf hfc hH hα hh) x
  have hDG (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt G (J x) x :=
    hasFDerivAt_of_tendstoUniformly hJ
      (fun k x => (((hs k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
      (fun x => hG.tendsto_at x) x
  have hGid : fderiv ℝ (newtonianPotential f) = G := funext (fun x => (hDf x).fderiv)
  have hJid : fderiv ℝ (fderiv ℝ (newtonianPotential f)) = J := by
    rw [hGid]
    exact funext (fun x => (hDG x).fderiv)
  have hJcont : Continuous J := hJ.continuous (Frequently.of_forall (fun k =>
    (((hs k).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous))
  have hGc : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun x => (hDG x).differentiableAt, by simpa only [funext (fun x => (hDG x).fderiv)] using hJcont⟩
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ (1 + 1) (newtonianPotential f)
    rw [contDiff_succ_iff_fderiv]
    exact ⟨fun x => (hDf x).differentiableAt, by simp, by simpa only [hGid] using hGc⟩
  · simpa only [hGid] using hG
  · simpa only [hJid] using hJ
theorem newtonianPotential_holder_hessian {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      ∀ H, 0 ≤ H → (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_hessian_holder hm hα hα1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℝ) * m * C, by positivity, ?_⟩
  intro f hf hfc H hH hh x y
  have hJ := (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).2.2
  have he (i j : Fin m) :
      |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖x - y‖ ^ α := by
    have ht (z : EuclideanSpace ℝ (Fin m)) :
        Tendsto (fun k => fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) :=
      clm_apply_tendsto (clm_apply_tendsto (hJ.tendsto_at z) (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
    change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ (newtonianPotential f)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
    apply le_of_tendsto ((ht x).sub (ht y)).abs
    filter_upwards with k
    have hentry := euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) x -
        fderiv ℝ (fderiv ℝ (mollifiedNewtonianPotential f k)) y) i j
    exact hentry.trans (hc (smoothData (standardMollifier m k) f)
      ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hasCompactSupport_smoothData _ f hfc)
      H hH (smoothData_holder _ f hf hh) y x)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) x - fderiv ℝ (fderiv ℝ (newtonianPotential f)) y)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C * H * ‖x - y‖ ^ α :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = _ := by simp; ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PoissonHolder ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem laplacian_newtonianPotential_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (newtonianPotential f) x = poissonNormalization m * f x := by
  have hJ := (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).2.2
  have ht : Tendsto (fun k => laplacian (mollifiedNewtonianPotential f k) x) atTop
      (𝓝 (laplacian (newtonianPotential f) x)) := by
    simp only [laplacian_coordinate]
    apply tendsto_finsetSum
    intro i _
    exact clm_apply_tendsto (clm_apply_tendsto (hJ.tendsto_at x) (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  have he (k : ℕ) : laplacian (mollifiedNewtonianPotential f k) x =
      poissonNormalization m * smoothData (standardMollifier m k) f x :=
    laplacian_newtonianPotential hm _ ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
      (hasCompactSupport_smoothData _ f hfc) x
  simp only [he] at ht
  exact tendsto_nhds_unique ht ((smoothData_tendsto f hf x).const_mul (poissonNormalization m))
theorem contDiff_poissonPotential_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ContDiff ℝ 2 (poissonPotential f) := by
  simpa only [poissonPotential, Pi.smul_apply] using!
    (newtonianPotential_C2_limit hm f hf hfc hH hα hα1 hh).1.const_smul (poissonNormalization m)⁻¹
theorem laplacian_poissonPotential_holder {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α < 1)
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) : laplacian (poissonPotential f) x = f x := by
  have hu := (newtonianPotential_C2_limit (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh).1
  rw [poissonPotential, laplacian_smul _ hu.contDiffAt,
    laplacian_newtonianPotential_holder (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh x]
  change (poissonNormalization m)⁻¹ * (poissonNormalization m * f x) = f x
  rw [← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]
theorem poissonPotential_holder_hessian {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      Continuous f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_holder_hessian (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := (newtonianPotential_C2_limit (show 2 ≤ m by omega) f hf hfc hH hα hα1 hh).1
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh z x) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.LowerHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
theorem holder_of_bounded_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hu : ∀ x, ‖f x‖ ≤ U)
    (hl : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∀ x y, ‖f x - f y‖ ≤ (L + 2 * U) * ‖x - y‖ ^ α := by
  intro x y
  by_cases hd : ‖x - y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x - y)) hd hα1
    calc
      _ ≤ L * ‖x - y‖ := hl x y
      _ ≤ L * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hp hL
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hp : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x - f y‖ ≤ 2 * U := (norm_sub_le _ _).trans (by linarith [hu x, hu y])
    calc
      _ ≤ 2 * U := hb
      _ ≤ 2 * U * ‖x - y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
theorem compact_C1_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, (∀ x, ‖f x‖ ≤ C) ∧ (∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by
  obtain ⟨U, hu⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hl⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
  have hU : 0 ≤ U := (norm_nonneg (f 0)).trans (hu 0)
  have hL : 0 ≤ L := (norm_nonneg (fderiv ℝ f 0)).trans (hl 0)
  have hLip : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hl z)
      (mem_univ y) (mem_univ x)
  refine ⟨L + 2 * U + 1, by positivity, ?_, ?_⟩
  · intro x
    exact (hu x).trans (by linarith)
  · intro x y
    exact (holder_of_bounded_lipschitz f hα hα1 hU hL hu hLip x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderExt ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance extFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance extFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance extSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance extSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
theorem value_injective (hKΩ : K ⊆ closure Ω) :
    Function.Injective (C2Holder.value (F := F) (hΩK := hΩK) (α := α)) := by
  intro f g hfg
  have hG : EqOn (boundedZeroExtension (C2Holder.firstDerivative f))
      (boundedZeroExtension (C2Holder.firstDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_value_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_value_extension g hx).fderiv, hfg]
  have hGK := hG.of_subset_closure
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative f))
    (continuousOn_boundedZeroExtension (C2Holder.firstDerivative g)) hΩK hKΩ
  have hGval : C2Holder.firstDerivative f = C2Holder.firstDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hGK x.property
  have hH : EqOn (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
      (boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) Ω := by
    intro x hx
    rw [← (C2Holder.hasFDerivAt_first_extension f hx).fderiv,
      ← (C2Holder.hasFDerivAt_first_extension g hx).fderiv, hGval]
  have hHK := hH.of_subset_closure
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative f))
    (continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F) (C2Holder.secondDerivative g)) hΩK hKΩ
  have hHval : C2Holder.secondDerivative f = C2Holder.secondDerivative g := by
    apply BoundedContinuousFunction.ext
    intro x
    simpa only [boundedZeroExtension_apply _ x.property] using hHK x.property
  apply Subtype.ext
  apply Prod.ext hfg
  apply Prod.ext hGval
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective hHval
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.HolderBound ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem newtonianPotential_holder_bounds {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), Continuous f → HasCompactSupport f →
      Function.support f ⊆ ball 0 R → ∀ N, 0 ≤ N →
      (∀ x, |f x| ≤ N) → (∀ x y, |f x - f y| ≤ N * ‖x - y‖ ^ α) →
      (∀ x, |newtonianPotential f x| ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (newtonianPotential f) x‖ ≤ C * N) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * N) ∧
      (∀ x y, ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) y‖ ≤ C * N * ‖x - y‖ ^ α) := by
  obtain ⟨B, hB, hb⟩ := newtonianPotential_hessian_bound hm hα
  obtain ⟨S, hS, hs⟩ := newtonianPotential_holder_hessian hm hα hα1
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) (1 + R))
  let B₀ := rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) 2 + V
  let B₂ := (m : ℝ) * m * B * (3 + 2 * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B₀ := add_nonneg (rieszBallMass_nonneg volume 2) hV
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  refine ⟨3 * B₀ + 2 * B₂ + S + 1, by positivity, ?_⟩
  intro f hf hfc hsupport N hN hu hh
  have hsupport' : Function.support f ⊆ ball 0 (1 + R) :=
    hsupport.trans (ball_subset_ball (by linarith))
  have hI : (∫ x, |f x|) ≤ V * N := integral_abs_le_of_support_ball f hsupport' hu
  have hzero (x) : |newtonianPotential f x| ≤ B₀ * N := by
    have h := newtonianPotential_bound hm f (hf.integrable_of_hasCompactSupport hfc) hN hu hI x
    dsimp only [B₀]
    nlinarith
  have hreg := newtonianPotential_C2_limit hm f hf hfc hN hα hα1 hh
  have htwo (x) : ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ B₂ * N := by
    have hentry (i j : Fin m) :
        |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
          B * (3 + 2 * V) * N := by
      have ht := clm_apply_tendsto (clm_apply_tendsto (hreg.2.2.tendsto_at x)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
      apply le_of_tendsto ht.abs
      filter_upwards with k
      have hrad : (standardMollifier m k).rOut ^ α ≤ 1 :=
        Real.rpow_le_one (le_of_lt (standardMollifier m k).rOut_pos)
          (pow_le_one₀ (by norm_num) (by norm_num)) hα.le
      have hus (z) : |smoothData (standardMollifier m k) f z| ≤ 2 * N := by
        have he := smoothData_error (standardMollifier m k) f hf hN hα.le hh z
        have hle := mul_le_mul_of_nonneg_left hrad hN
        have ht := abs_add_le (smoothData (standardMollifier m k) f z - f z) (f z)
        rw [sub_add_cancel] at ht
        linarith [hu z]
      have hss : Function.support (smoothData (standardMollifier m k) f) ⊆ ball 0 (1 + R) := by
        apply (support_smoothData_subset_ball _ f hsupport).trans
        apply ball_subset_ball
        have hk : (standardMollifier m k).rOut ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have his : (∫ z, |smoothData (standardMollifier m k) f z|) ≤ V * (2 * N) :=
        integral_abs_le_of_support_ball _ hss hus
      have hess := hb (smoothData (standardMollifier m k) f)
        ((contDiff_smoothData _ f hf).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) (hasCompactSupport_smoothData _ f hfc)
        N (2 * N) (V * (2 * N)) hN (by positivity) (by positivity)
        (smoothData_holder _ f hf hh) hus his x
      exact (euclidean_bilinear_entry_le_norm _ i j).trans (hess.trans (by ring_nf; rfl))
    calc
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
        euclidean_bilinear_norm_le_sum _
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B * (3 + 2 * V) * N :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
      _ = B₂ * N := by simp [B₂]; ring
  have hone := gradient_bound_of_function_hessian_bound _ hreg.1
    (mul_nonneg hB₀ hN) (mul_nonneg hB₂ hN) hzero htwo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hzero x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x
    exact (hone x).trans (by nlinarith)
  · intro x
    exact (htwo x).trans (mul_le_mul_of_nonneg_right (by linarith) hN)
  · intro x y
    exact (hs f hf hfc N hN hh x y).trans (by gcongr; linarith)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachData ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public def supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    Submodule ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) where
  carrier := {f | ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]
public abbrev SupportedHolder (m : ℕ) (α R : ℝ) := ↥(supportedHolderSubmodule m α R)
public instance instSupportedHolderNormedGroup (m : ℕ) (α R : ℝ) :
    NormedAddCommGroup (SupportedHolder m α R) := inferInstance
public instance instSupportedHolderNormedSpace (m : ℕ) (α R : ℝ) :
    NormedSpace ℝ (SupportedHolder m α R) := inferInstance
theorem isClosed_supportedHolderSubmodule (m : ℕ) (α R : ℝ) :
    IsClosed (supportedHolderSubmodule m α R : Set (OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)) := by
  change IsClosed {f : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α |
    ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_eq ((OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).continuous.comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous) continuous_const
public instance (m : ℕ) (α R : ℝ) : CompleteSpace (SupportedHolder m α R) :=
  (isClosed_supportedHolderSubmodule m α R).isComplete.completeSpace_coe
namespace SupportedHolder
variable {m : ℕ} {α R : ℝ}
public def value (f : SupportedHolder m α R) : EuclideanSpace ℝ (Fin m) → ℝ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val
theorem continuous (f : SupportedHolder m α R) : Continuous (SupportedHolder.value f) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val).continuous
theorem support_subset (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ closedBall 0 R := by
  intro x hx
  by_contra hc
  exact hx (f.property x hc)
theorem hasCompactSupport (f : SupportedHolder m α R) : HasCompactSupport (SupportedHolder.value f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (SupportedHolder.support_subset f)
theorem support_subset_ball (f : SupportedHolder m α R) :
    Function.support (SupportedHolder.value f) ⊆ ball 0 (R + 1) :=
  (SupportedHolder.support_subset f).trans (closedBall_subset_ball (by linarith))
theorem norm_value_le (f : SupportedHolder m α R) (x) : |SupportedHolder.value f x| ≤ ‖f‖ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f.val x
theorem holder (f : SupportedHolder m α R) (x y) :
    |SupportedHolder.value f x - SupportedHolder.value f y| ≤ ‖f‖ * ‖x - y‖ ^ α := by
  change |OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x - OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val y| ≤ ‖f.val‖ * ‖x - y‖ ^ α
  simpa only [SupportedHolder.value, Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val x y
@[simp] theorem value_add (f g : SupportedHolder m α R) : SupportedHolder.value (f + g) = SupportedHolder.value f + SupportedHolder.value g := rfl
@[simp] theorem value_smul (c : ℝ) (f : SupportedHolder m α R) : SupportedHolder.value (c • f) = c • SupportedHolder.value f := rfl
end SupportedHolder
public abbrev GlobalC2Holder (m : ℕ) (α : ℝ) :=
  OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl) α
public instance instGlobalC2HolderNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
public instance instGlobalC2HolderNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.BanachInverse ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Laplacian
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance inverseFirstNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseFirstNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseSecondNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseSecondNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance inverseGlobalNormedGroup (m : ℕ) (α : ℝ) :
    NormedAddCommGroup (GlobalC2Holder m α) := inferInstance
local instance inverseGlobalNormedSpace (m : ℕ) (α : ℝ) :
    NormedSpace ℝ (GlobalC2Holder m α) := inferInstance
theorem newtonianPotential_add {m : ℕ} (hm : 1 ≤ m)
    (f g : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    newtonianPotential (f + g) = newtonianPotential f + newtonianPotential g := by
  funext x
  simp only [newtonianPotential, Pi.add_apply, mul_add]
  exact integral_add (newtonianPotential_integrable hm f hf hfc x)
    (newtonianPotential_integrable hm g hg hgc x)
theorem newtonianPotential_smul {m : ℕ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential (c • f) = c • newtonianPotential f := by
  funext x
  simp only [newtonianPotential, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _
theorem exists_newtonianHolder_operator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    ∃ T : SupportedHolder m α R →L[ℝ] GlobalC2Holder m α,
      ∀ f x, OAI.Analysis.Normed.Function.Holder.C2Holder.value (T f) ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x := by
  obtain ⟨C, hC, hc⟩ := newtonianPotential_holder_bounds hm hα hα1 (R + 1)
  have hlift (f : SupportedHolder m α R) :
      ∃ u : GlobalC2Holder m α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩ = newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x) ∧
        ‖u‖ ≤ C * ‖f‖ := by
    have hb := hc (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous f.hasCompactSupport
      f.support_subset_ball ‖f‖ (norm_nonneg f) f.norm_value_le f.holder
    have hreg := (newtonianPotential_C2_limit hm (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) f.continuous
      f.hasCompactSupport (norm_nonneg f) hα hα1 f.holder).1
    let u : GlobalC2Holder m α := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ Subset.rfl hα.le
      (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f)) hreg
      (fun x _ => hb.1 x) (fun x _ => hb.2.1 x) (fun x _ => hb.2.2.1 x)
      (fun x _ y _ => by simpa only [dist_eq_norm] using hb.2.2.2 x y)
    refine ⟨u, fun x => rfl, ?_⟩
    apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα.le (mul_nonneg hC.le (norm_nonneg f))
    · intro x
      exact hb.1 x
    · intro x
      exact hb.2.1 x
    · intro x
      exact hb.2.2.1 x
    · intro x y
      change ‖fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) x -
        fderiv ℝ (fderiv ℝ (newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f))) y‖ ≤
          C * ‖f‖ * (dist x y) ^ α
      simpa only [Subtype.dist_eq, dist_eq_norm] using! hb.2.2.2 x y
  choose u hu hn using hlift
  have hinj : Function.Injective (OAI.Analysis.Normed.Function.Holder.C2Holder.value (F := ℝ)
      (hΩK := (show (univ : Set (EuclideanSpace ℝ (Fin m))) ⊆ univ from Subset.rfl)) (α := α)) :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  let T : SupportedHolder m α R →ₗ[ℝ] GlobalC2Holder m α := {
    toFun := u
    map_add' := by
      intro f g
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (f + g)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x + OAI.Analysis.Normed.Function.Holder.C2Holder.value (u g) x
      rw [hu, hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_add,
        newtonianPotential_add (show 1 ≤ m by omega) _ _ f.continuous g.continuous f.hasCompactSupport g.hasCompactSupport]
      rfl
    map_smul' := by
      intro c f
      apply hinj
      apply BoundedContinuousFunction.ext
      intro x
      change OAI.Analysis.Normed.Function.Holder.C2Holder.value (u (c • f)) x = c * OAI.Analysis.Normed.Function.Holder.C2Holder.value (u f) x
      rw [hu, hu, OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul, newtonianPotential_smul]
      rfl }
  refine ⟨T.mkContinuous C (fun f => hn f), ?_⟩
  intro f x
  exact hu f x
public def newtonianHolderOperator {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (exists_newtonianHolder_operator hm hα hα1 R).choose
theorem newtonianHolderOperator_value {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (newtonianHolderOperator hm hα hα1 R f) ⟨x, mem_univ x⟩ =
      newtonianPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x :=
  (exists_newtonianHolder_operator hm hα hα1 R).choose_spec f x
public def poissonHolderOperator {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ) :
    SupportedHolder m α R →L[ℝ] GlobalC2Holder m α :=
  (newtonianHolderOperator (m := m) (by omega) hα hα1 R).comp
    ((poissonNormalization m)⁻¹ • ContinuousLinearMap.id ℝ (SupportedHolder m α R))
theorem poissonHolderOperator_value {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value (poissonHolderOperator hm hα hα1 R f) ⟨x, mem_univ x⟩ =
      poissonPotential (OAI.Analysis.PDE.Schauder.SupportedHolder.value f) x := by
  change OAI.Analysis.Normed.Function.Holder.C2Holder.value (newtonianHolderOperator (m := m) (by omega) hα hα1 R
    ((poissonNormalization m)⁻¹ • f)) ⟨x, mem_univ x⟩ = _
  rw [newtonianHolderOperator_value, OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul, newtonianPotential_smul]
  rfl
theorem poissonHolderOperator_solves {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (R : ℝ)
    (f : SupportedHolder m α R) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (fun y => OAI.Analysis.Normed.Function.Holder.C2Holder.value (poissonHolderOperator hm hα hα1 R f) ⟨y, mem_univ y⟩) x =
      OAI.Analysis.PDE.Schauder.SupportedHolder.value f x := by
  simp only [poissonHolderOperator_value]
  exact laplacian_poissonPotential_holder hm _ f.continuous f.hasCompactSupport
    (norm_nonneg f) hα hα1 f.holder x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Coefficient ===
section
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
public abbrev EuclideanHessian (m : ℕ) :=
  EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ
public instance instEuclideanHessianNormedGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) :=
  inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
public instance instEuclideanHessianNormedSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) :=
  inferInstanceAs (NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
public instance instEuclideanHessianFunctionalNormedGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
public instance instEuclideanHessianFunctionalNormedSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
public def globalC2Value {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩
theorem globalC2Value_eq_extension {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) :
    globalC2Value u = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (mem_univ x)).symm
theorem contDiff_globalC2Value {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α) :
    ContDiff ℝ 2 (globalC2Value u) := by
  rw [globalC2Value_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)
public def globalHessianHolder {m : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    GlobalC2Holder m α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α :=
  (holderIsometricPullback hα (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM
theorem globalHessianHolder_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x = fderiv ℝ (fderiv ℝ (globalC2Value u)) x := by
  change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ = _
  rw [globalC2Value_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2.symm
theorem norm_globalHessianHolder_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (u : GlobalC2Holder m α) :
    ‖globalHessianHolder hα u‖ ≤ ‖u‖ :=
  (norm_holderIsometricPullback_le hα
    (fun x => (⟨x, mem_univ x⟩ : (univ : Set (EuclideanSpace ℝ (Fin m)))))
    (fun _ _ => rfl) (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM u)).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le u)
public def supportedCoefficientAction {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0) :
    GlobalC2Holder m α →L[ℝ] SupportedHolder m α R := by
  let A := (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp (globalHessianHolder hα)
  refine A.codRestrict (supportedHolderSubmodule m α R) ?_
  intro u x hx
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x) = 0
  rw [ha x hx]
  rfl
theorem supportedCoefficientAction_apply {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (u : GlobalC2Holder m α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.PDE.Schauder.SupportedHolder.value (supportedCoefficientAction hα a ha u) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (fderiv ℝ (fderiv ℝ (globalC2Value u)) x) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value a x (OAI.Analysis.Normed.Function.Holder.HolderMap.value (globalHessianHolder hα u) x) = _
  rw [globalHessianHolder_apply]
theorem norm_supportedCoefficientAction_le {m : ℕ} {α R : ℝ} (hα : 0 ≤ α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α)
    (ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0)
    (u : GlobalC2Holder m α) :
    ‖supportedCoefficientAction hα a ha u‖ ≤ 2 * ‖a‖ * ‖u‖ := by
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα a (globalHessianHolder hα u)‖ ≤ 2 * ‖a‖ * ‖u‖
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα a (globalHessianHolder hα u)).trans
    (mul_le_mul_of_nonneg_left (norm_globalHessianHolder_le hα u) (by positivity))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MatrixFunctional ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance functionalMatrixNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance functionalMatrixNormedSpace (m : ℕ) :
    NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public def matrixHessianFunctional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanHessian m →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun B := ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by
      intro B C
      simp only [add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c B
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
    (∑ i : Fin m, ∑ j : Fin m, |A i j|) (by
      intro B
      change |∑ i : Fin m, ∑ j : Fin m,
        A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
      calc
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| * ‖B‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (euclidean_bilinear_entry_le_norm B i j) (abs_nonneg _)
        _ = _ := by simp only [Finset.sum_mul])
theorem matrixHessianFunctional_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : EuclideanHessian m) :
    matrixHessianFunctional A B = ∑ i : Fin m, ∑ j : Fin m,
      A i j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
theorem norm_matrixHessianFunctional_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixHessianFunctional A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  have hb : ‖matrixHessianFunctional A‖ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  apply hb.trans
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Matrix.norm_entry_le_entrywise_sup_norm A
    _ = _ := by simp; ring
public def matrixHessianFunctionalCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (EuclideanHessian m →L[ℝ] ℝ) :=
  LinearMap.mkContinuous {
    toFun := matrixHessianFunctional
    map_add' := by
      intro A B
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.add_apply, add_mul,
        add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      ext H
      simp only [matrixHessianFunctional_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_apply, Finset.mul_sum, mul_assoc] }
    ((m : ℝ) * m) norm_matrixHessianFunctional_le
public def matrixCoefficientField {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixHessianFunctionalCLM m) A
theorem norm_matrixCoefficientField_le {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    ‖matrixCoefficientField A‖ ≤ (m : ℝ) * m * ‖A‖ := by
  change max ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.1‖
    ‖(matrixHessianFunctionalCLM m).compLeftContinuousBounded _ A.val.2‖ ≤ _
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖matrixHessianFunctional (A.val.1 x)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x) (by positivity))
  · apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro q
    change ‖matrixHessianFunctional (A.val.2 q)‖ ≤ _
    exact (norm_matrixHessianFunctional_le _).trans
      (mul_le_mul_of_nonneg_left
        ((A.val.2.norm_coe_le_norm q).trans (le_max_right _ _)) (by positivity))
theorem matrixCoefficientField_zero {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixCoefficientField A) x = 0 := by
  change matrixHessianFunctionalCLM m (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) = 0
  rw [hx, map_zero]
theorem matrixCoefficientField_apply {m : ℕ} {α : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (matrixCoefficientField A) x (fderiv ℝ (fderiv ℝ u) x) =
      nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) u x := rfl
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decay ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
theorem compactSupport_tendsto_zero {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (hfc : HasCompactSupport f) : Tendsto f (cocompact E) (𝓝 0) := by
  have he : f =ᶠ[cocompact E] (fun _ => 0) := by
    filter_upwards [hfc.isCompact.compl_mem_cocompact] with x hx
    by_contra h
    exact hx (subset_closure h)
  exact tendsto_const_nhds.congr' he.symm
theorem newtonianPotential_far_bound {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Integrable f)
    {R : ℝ} (hR : 0 < R) (hs : Function.support f ⊆ ball 0 R)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 2 * R ≤ ‖x‖) :
    |newtonianPotential f x| ≤ (‖x‖ / 2) ^ (2 - (m : ℝ)) * ∫ y, |f y| := by
  have he : newtonianPotential f x = ∫ y, newtonianKernel m (x - y) * f y := by
    have h := integral_sub_left_eq_self (fun y => newtonianKernel m y * f (x - y)) volume x
    simpa only [sub_sub_cancel, newtonianPotential] using h.symm
  rw [he]
  have hi : Integrable (fun y => (‖x‖ / 2) ^ (2 - (m : ℝ)) * |f y|) := hf.norm.const_mul _
  have hb : ∀ᵐ y, ‖newtonianKernel m (x - y) * f y‖ ≤
      (‖x‖ / 2) ^ (2 - (m : ℝ)) * |f y| := by
    filter_upwards with y
    by_cases hy : f y = 0
    · simp [hy]
    have hyn : ‖y‖ < R := by simpa using hs hy
    have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have ht := norm_sub_norm_le x y
      linarith
    have hxpos : 0 < ‖x‖ / 2 := by linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, newtonianKernel_eq_norm_rpow,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hxpos hxy (by
        have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
        linarith))
      (abs_nonneg _)
  simpa only [integral_const_mul, Real.norm_eq_abs] using norm_integral_le_of_norm_le hi hb
theorem newtonianPotential_tendsto_zero {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (newtonianPotential f) (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
  obtain ⟨R, hR, hs⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 0
  have hsupport : Function.support f ⊆ ball 0 R := subset_closure.trans hs
  have hp : 0 < (m : ℝ) - 2 := by
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin m) => (‖x‖ / 2) ^ (2 - (m : ℝ)))
      (cocompact _) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hp).comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
        (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin m))))
    change Tendsto (fun x : EuclideanSpace ℝ (Fin m) => (‖x‖ / 2) ^ (-((m : ℝ) - 2)))
      (cocompact _) (𝓝 0) at h
    simpa only [neg_sub] using h
  have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin m) in cocompact _, 2 * R ≤ ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  apply squeeze_zero_norm' ?_ (by simpa using ht.mul_const (∫ y, |f y|))
  filter_upwards [hev] with x hx
  exact newtonianPotential_far_bound hm f (hf.integrable_of_hasCompactSupport hfc) hR hsupport x hx
theorem poissonPotential_tendsto_zero {m : ℕ} (hm : 3 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (poissonPotential f) (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
  change Tendsto (fun x => (poissonNormalization m)⁻¹ * newtonianPotential f x) _ _
  simpa only [mul_zero] using
    (newtonianPotential_tendsto_zero hm f hf hfc).const_mul (poissonNormalization m)⁻¹
end OAI.Analysis.PDE.Schauder
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m11 : Prop := ∀ (f : OAI.Analysis.Normed.Function.Holder.C2Holder (E := ℝ) (F := ℝ) (Ω := Set.univ) (K := Set.univ) (Set.Subset.refl _) (1 / 2 : ℝ)), ‖OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f‖ ≤ ‖f‖
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m11
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
