import OMAStatements.S_mo_512153

open Filter Topology Metric Set MeasureTheory
open scoped BigOperators Manifold ContDiff

namespace MO512153

section EuclideanHelpers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Part 1: Locality of `iteratedFDeriv`, Subtraction, and Local Higher-Order Chain Rule -/

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

private lemma infty_add_natCast (k : ℕ) : (∞ : WithTop ℕ∞) + (k : WithTop ℕ∞) = ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

private lemma one_add_natCast_le_infty (k : ℕ) : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 + k : ℕ∞) ≤ ⊤)

lemma iteratedFDeriv_eq_of_eventuallyEq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F} {x : E} (h : f₁ =ᶠ[𝓝 x] f₂) :
    ∀ k : ℕ, iteratedFDeriv ℝ k f₁ x = iteratedFDeriv ℝ k f₂ x := by
  intro k
  induction k generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ k ih =>
    ext m
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hev : iteratedFDeriv ℝ k f₁ =ᶠ[𝓝 x] iteratedFDeriv ℝ k f₂ :=
      h.eventually_nhds.mono fun y hy => ih hy
    rw [hev.fderiv_eq]

lemma iteratedFDeriv_sub_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F} {x : E} :
    ∀ k : ℕ, ContDiffAt ℝ (k : WithTop ℕ∞) f₁ x → ContDiffAt ℝ (k : WithTop ℕ∞) f₂ x →
      iteratedFDeriv ℝ k (fun z => f₁ z - f₂ z) x =
        iteratedFDeriv ℝ k f₁ x - iteratedFDeriv ℝ k f₂ x := by
  intro k
  induction k generalizing x with
  | zero =>
    intro _ _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro hf₁ hf₂
    have hev : iteratedFDeriv ℝ k (fun z => f₁ z - f₂ z) =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ k f₁ z - iteratedFDeriv ℝ k f₂ z := by
      have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f₁ z := hf₁.eventually (by simp)
      have h2 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f₂ z := hf₂.eventually (by simp)
      filter_upwards [h1, h2] with z hz1 hz2
      exact ih (hz1.of_le (by exact_mod_cast Nat.le_succ k)) (hz2.of_le (by exact_mod_cast Nat.le_succ k))
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f₁) x :=
      (hf₁.iteratedFDeriv_right (m := 1) (by push_cast; rw [add_comm])).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f₂) x :=
      (hf₂.iteratedFDeriv_right (m := 1) (by push_cast; rw [add_comm])).differentiableAt (by simp)
    have hfd_sub : fderiv ℝ (fun z => iteratedFDeriv ℝ k f₁ z - iteratedFDeriv ℝ k f₂ z) x =
        fderiv ℝ (iteratedFDeriv ℝ k f₁) x - fderiv ℝ (iteratedFDeriv ℝ k f₂) x :=
      (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hfd_sub]
    simp only [sub_apply, iteratedFDeriv_succ_apply_left]

/-- Local higher-order chain rule via bump localization and Mathlib's `norm_iteratedFDeriv_comp_le`. -/
lemma norm_iteratedFDeriv_comp_le_at {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump E] [HasContDiffBump F]
    {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g (f x))
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) f x)
    (k : ℕ) {C D : ℝ}
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial : ℝ) * C * D ^ k := by
  have hmk_glob : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [HasContDiffBump X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : X → Y) (a : X),
      ContDiffAt ℝ (∞ : WithTop ℕ∞) h a →
      ∃ h_glob : X → Y, ContDiff ℝ (k : WithTop ℕ∞) h_glob ∧ h_glob =ᶠ[𝓝 a] h := by
    intro X Y _ _ _ _ _ h a hh
    obtain ⟨U, hU_nhds, hU_cd⟩ := hh.contDiffOn (m := (k : WithTop ℕ∞)) (natCast_le_infty k) (by simp)
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let b : ContDiffBump a := ⟨R / 4, R / 2, by linarith, by linarith⟩
    refine ⟨fun z => b z • h z, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ ball a (3 * R / 4)
      · have hcd_h : ContDiffAt ℝ (k : WithTop ℕ∞) h z := by
          have hz_lt : dist z a < R := lt_trans (mem_ball.mp hz) (by linarith)
          have hball_nhds : ball a R ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball.mpr hz_lt)
          exact (hU_cd.mono hR_sub).contDiffAt hball_nhds
        exact (b.contDiff (n := (k : ℕ∞))).contDiffAt.smul hcd_h
      · have hzero : (fun w => b w • h w) =ᶠ[𝓝 z] (fun _ => (0 : Y)) := by
          have hmem : (closedBall a (R / 2))ᶜ ∈ 𝓝 z :=
            isClosed_closedBall.isOpen_compl.mem_nhds (by
              simp only [Set.mem_compl_iff, mem_closedBall, not_le]
              simp only [mem_ball, not_lt] at hz
              linarith)
          filter_upwards [hmem] with w hw
          have hbw : b w = 0 := b.zero_of_le_dist (by
            simp only [Set.mem_compl_iff, mem_closedBall, not_le] at hw
            exact hw.le)
          simp [hbw]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hmem : ball a (R / 4) ∈ 𝓝 a := isOpen_ball.mem_nhds (by simp; linarith)
      filter_upwards [hmem] with z hz
      have hbz : b z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
      simp [hbz]
  obtain ⟨f_glob, hf_glob, hf_eq⟩ := hmk_glob f x hf
  obtain ⟨g_glob, hg_glob, hg_eq⟩ := hmk_glob g (f x) hg
  have hcomp_eq : g_glob ∘ f_glob =ᶠ[𝓝 x] g ∘ f := by
    have hf_cont : ContinuousAt f x := hf.continuousAt
    have h1 : ∀ᶠ z in 𝓝 x, g_glob (f z) = g (f z) := hf_cont.eventually hg_eq
    filter_upwards [hf_eq, h1] with z hz1 hz2
    simp only [Function.comp_apply, hz1, hz2]
  rw [← iteratedFDeriv_eq_of_eventuallyEq hcomp_eq k]
  have hfgx : f_glob x = f x := hf_eq.eq_of_nhds
  refine norm_iteratedFDeriv_comp_le hg_glob hf_glob (le_refl (k : WithTop ℕ∞)) x ?_ ?_
  · intro i hi
    rw [hfgx, iteratedFDeriv_eq_of_eventuallyEq hg_eq i]
    exact hC i hi
  · intro i hi1 hik
    rw [iteratedFDeriv_eq_of_eventuallyEq hf_eq i]
    exact hD i hi1 hik

/-! ### Part 2: Forward-Difference Characterization of `‖iteratedFDeriv ℝ k g y‖ ≤ M` -/

/-- `k`-th iterated forward difference of `g` at `y` with steps `h : Fin k → E`. -/
def fwdDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (k : ℕ) → (E → F) → (Fin k → E) → E → F
  | 0, g, _, y => g y
  | k + 1, g, h, y =>
      fwdDiff k g (Fin.init h) (y + h (Fin.last k)) - fwdDiff k g (Fin.init h) y

lemma fwdDiff_clm_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (L : E → (E →L[ℝ] F)) (h : Fin k → E) (y v : E) :
    (fwdDiff k L h y) v = fwdDiff k (fun w => L w v) h y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, sub_apply, ih]

omit [NormedSpace ℝ E] in
lemma fwdDiff_continuousOn {T F : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (Φ : T → E → F) (s : Set T) (h : Fin k → E) (y : E)
    (hcont : ∀ S : Finset (Fin k), ContinuousOn (fun t => Φ t (y + ∑ i ∈ S, h i)) s) :
    ContinuousOn (fun t => fwdDiff k (Φ t) h y) s := by
  induction k generalizing y with
  | zero =>
    simpa [fwdDiff] using hcont ∅
  | succ k ih =>
    simp only [fwdDiff]
    have h1 : ContinuousOn (fun t => fwdDiff k (Φ t) (Fin.init h) (y + h (Fin.last k))) s := by
      refine ih (Fin.init h) (y + h (Fin.last k)) fun S => ?_
      have hS := hcont (insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))))
      have hsum : y + h (Fin.last k) + ∑ i ∈ S, Fin.init h i =
          y + ∑ i ∈ insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))), h i := by
        rw [Finset.sum_insert (by simp), Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, Fin.init_def]
        abel
      simpa only [hsum] using hS
    have h2 : ContinuousOn (fun t => fwdDiff k (Φ t) (Fin.init h) y) s := by
      refine ih (Fin.init h) y fun S => ?_
      have hS := hcont (S.map (Fin.castSuccEmb (n := k)))
      have hsum : y + ∑ i ∈ S, Fin.init h i =
          y + ∑ i ∈ S.map (Fin.castSuccEmb (n := k)), h i := by
        rw [Finset.sum_map]; rfl
      simpa only [hsum] using hS
    exact h1.sub h2

lemma hasFDerivAt_fwdDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    (h : Fin k → E) {y : E} (hy : ∀ S : Finset (Fin k), y + ∑ i ∈ S, h i ∈ U) :
    HasFDerivAt (fun z => fwdDiff k g h z) (fwdDiff k (fderiv ℝ g) h y) y := by
  induction k generalizing y with
  | zero =>
    simp only [fwdDiff]
    have hyU : y ∈ U := by simpa using hy ∅
    exact ((hg.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
  | succ k ih =>
    simp only [fwdDiff]
    have h1 : HasFDerivAt (fun z => fwdDiff k g (Fin.init h) (z + h (Fin.last k)))
        (fwdDiff k (fderiv ℝ g) (Fin.init h) (y + h (Fin.last k))) y := by
      have hy1 : ∀ S : Finset (Fin k), y + h (Fin.last k) + ∑ i ∈ S, Fin.init h i ∈ U := by
        intro S
        have hS := hy (insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))))
        have hsum : y + h (Fin.last k) + ∑ i ∈ S, Fin.init h i =
            y + ∑ i ∈ insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))), h i := by
          rw [Finset.sum_insert (by simp), Finset.sum_map]
          simp only [Fin.castSuccEmb_apply, Fin.init_def]
          abel
        rwa [hsum]
      have hcomp := (ih (Fin.init h) hy1).comp y ((hasFDerivAt_id y).add_const (h (Fin.last k)))
      simpa [Function.comp_def] using hcomp
    have h2 : HasFDerivAt (fun z => fwdDiff k g (Fin.init h) z)
        (fwdDiff k (fderiv ℝ g) (Fin.init h) y) y := by
      refine ih (Fin.init h) fun S => ?_
      have hS := hy (S.map (Fin.castSuccEmb (n := k)))
      have hsum : y + ∑ i ∈ S, Fin.init h i =
          y + ∑ i ∈ S.map (Fin.castSuccEmb (n := k)), h i := by
        rw [Finset.sum_map]; rfl
      rwa [hsum]
    exact h1.sub h2

/-- Direction 1: `‖iteratedFDeriv ℝ k g‖ ≤ M` on a convex open set implies the `k`-th
forward-difference bound `‖fwdDiff k g h y‖ ≤ M * ∏ i, ‖h i‖`. -/
lemma norm_fwdDiff_le_of_iteratedFDeriv_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {g : E → F} {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ U, ‖iteratedFDeriv ℝ k g z‖ ≤ M)
    (h : Fin k → E) {y : E}
    (hy : ∀ S : Finset (Fin k), y + ∑ i ∈ S, h i ∈ U) :
    ‖fwdDiff k g h y‖ ≤ M * ∏ i : Fin k, ‖h i‖ := by
  induction k generalizing F g M y with
  | zero =>
    simp only [fwdDiff, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hyU : y ∈ U := by simpa using hy ∅
    simpa [norm_iteratedFDeriv_zero] using hbound y hyU
  | succ k ih =>
    simp only [fwdDiff]
    let ψ : E → F := fun z => fwdDiff k g (Fin.init h) z
    let v : E := h (Fin.last k)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ S : Finset (Fin k),
        (y + t • v) + ∑ i ∈ S, Fin.init h i ∈ U := by
      intro t ht S
      have hA : y + ∑ i ∈ S, Fin.init h i ∈ U := by
        have hS := hy (S.map (Fin.castSuccEmb (n := k)))
        have hsum : y + ∑ i ∈ S, Fin.init h i =
            y + ∑ i ∈ S.map (Fin.castSuccEmb (n := k)), h i := by
          rw [Finset.sum_map]; rfl
        rwa [hsum]
      have hB : y + v + ∑ i ∈ S, Fin.init h i ∈ U := by
        have hS := hy (insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))))
        have hsum : y + v + ∑ i ∈ S, Fin.init h i =
            y + ∑ i ∈ insert (Fin.last k) (S.map (Fin.castSuccEmb (n := k))), h i := by
          rw [Finset.sum_insert (by simp), Finset.sum_map]
          simp only [Fin.castSuccEmb_apply, Fin.init_def]
          abel
        rwa [hsum]
      have hconv := hU_conv hA hB (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : (1 - t) • (y + ∑ i ∈ S, Fin.init h i) + t • (y + v + ∑ i ∈ S, Fin.init h i) =
          (y + t • v) + ∑ i ∈ S, Fin.init h i := by
        module
      rwa [heq] at hconv
    have hderiv_seg : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => ψ (y + s • v)) ((fwdDiff k (fderiv ℝ g) (Fin.init h) (y + t • v)) v) t := by
      intro t ht
      have hf := hasFDerivAt_fwdDiff k hU_open hg (Fin.init h) (hseg t ht)
      have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      exact hf.comp_hasDerivAt t hline
    have hnorm_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(fwdDiff k (fderiv ℝ g) (Fin.init h) (y + t • v)) v‖ ≤ M * ∏ i : Fin (k + 1), ‖h i‖ := by
      intro t ht
      have hcd_fd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fderiv ℝ g) U := by
        intro z hz
        exact ((hg.contDiffAt (hU_open.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
      have hbound_fd : ∀ z ∈ U, ‖iteratedFDeriv ℝ k (fderiv ℝ g) z‖ ≤ M := by
        intro z hz
        rw [norm_iteratedFDeriv_fderiv]
        exact hbound z hz
      have hih := ih hcd_fd hM hbound_fd (Fin.init h) (hseg t ht)
      calc ‖(fwdDiff k (fderiv ℝ g) (Fin.init h) (y + t • v)) v‖
          ≤ ‖fwdDiff k (fderiv ℝ g) (Fin.init h) (y + t • v)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ∏ i : Fin k, ‖Fin.init h i‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hih (norm_nonneg _)
        _ = M * ∏ i : Fin (k + 1), ‖h i‖ := by
            rw [mul_assoc, Fin.prod_univ_castSucc]; rfl
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => ψ (y + s • v))
      (f' := fun s : ℝ => (fwdDiff k (fderiv ℝ g) (Fin.init h) (y + s • v)) v)
      (s := Icc (0 : ℝ) 1)
      (fun t ht => (hderiv_seg t ht).hasDerivWithinAt)
      (fun t ht => hnorm_deriv t ht)
      (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa [ψ, v] using hmvt

/-- Uniform convergence of scaled `k`-th forward differences to `iteratedFDeriv ℝ k g y v`. -/
lemma fwdDiff_tendsto_iteratedFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (k : ℕ) {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    {y : E} (hy : y ∈ U) (v : Fin k → E) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ ball y δ, ∀ ε ∈ Ioo (0 : ℝ) δ,
        ‖(ε ^ k)⁻¹ • fwdDiff k g (fun i => ε • v i) z - iteratedFDeriv ℝ k g y v‖ ≤ η := by
  induction k generalizing F g y η with
  | zero =>
    have hcont : ContinuousAt g y := (hg.contDiffAt (hU.mem_nhds hy)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
    refine ⟨δ, hδ_pos, fun z hz ε _ => ?_⟩
    simp only [pow_zero, inv_one, one_smul, fwdDiff, iteratedFDeriv_zero_apply]
    simpa [dist_eq_norm] using (hδ hz).le
  | succ k ih =>
    have hcd_fd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fderiv ℝ g) U := by
      intro w hw
      exact ((hg.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    let v_last : E := v (Fin.last k)
    let η' : ℝ := η / (‖v_last‖ + 1)
    have hη' : 0 < η' := div_pos hη (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih hcd_fd hy (Fin.init v) hη'
    obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU y hy
    let sumV : ℝ := ∑ i : Fin (k + 1), ‖v i‖
    let δ : ℝ := min (min (δ₁ / 2) (rU / 2)) (min (δ₁ / (2 * (‖v_last‖ + 1))) (rU / (2 * (sumV + 1))))
    have hδ_pos : 0 < δ := by
      have : 0 ≤ sumV := Finset.sum_nonneg fun _ _ => norm_nonneg _
      positivity
    refine ⟨δ, hδ_pos, fun z hz ε hε => ?_⟩
    have hδ_le1 : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ rU / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le3 : δ ≤ δ₁ / (2 * (‖v_last‖ + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le4 : δ ≤ rU / (2 * (sumV + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, z + (t * ε) • v_last ∈ ball y δ₁ := by
      intro t ht
      rw [mem_ball, dist_eq_norm]
      have htri : ‖(z + (t * ε) • v_last) - y‖ ≤ ‖z - y‖ + ‖(t * ε) • v_last‖ := by
        simpa [add_sub_right_comm] using norm_add_le (z - y) ((t * ε) • v_last)
      have h1 : ‖z - y‖ < δ₁ / 2 := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hz) hδ_le1
      have h2 : ‖(t * ε) • v_last‖ ≤ δ₁ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hε.1.le)]
        calc t * ε * ‖v_last‖ ≤ 1 * δ * ‖v_last‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul ht.2 hε.2.le hε.1.le zero_le_one) (norm_nonneg _)
          _ ≤ δ * (‖v_last‖ + 1) := by nlinarith
          _ ≤ (δ₁ / (2 * (‖v_last‖ + 1))) * (‖v_last‖ + 1) := by gcongr
          _ = δ₁ / 2 := by field_simp
      linarith
    have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, ∀ S : Finset (Fin k),
        (z + (t * ε) • v_last) + ∑ i ∈ S, ε • Fin.init v i ∈ U := by
      intro t ht S
      apply hrU_sub
      rw [mem_ball, dist_eq_norm]
      have htri : ‖((z + (t * ε) • v_last) + ∑ i ∈ S, ε • Fin.init v i) - y‖ ≤
          ‖z - y‖ + ‖(t * ε) • v_last + ∑ i ∈ S, ε • Fin.init v i‖ := by
        have heq : ((z + (t * ε) • v_last) + ∑ i ∈ S, ε • Fin.init v i) - y =
            (z - y) + ((t * ε) • v_last + ∑ i ∈ S, ε • Fin.init v i) := by abel
        rw [heq]; exact norm_add_le _ _
      have h1 : ‖z - y‖ < rU / 2 := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hz) hδ_le2
      have h2 : ‖(t * ε) • v_last + ∑ i ∈ S, ε • Fin.init v i‖ ≤ rU / 2 := by
        have hsum_nn : 0 ≤ sumV := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hterm1 : ‖(t * ε) • v_last‖ ≤ ε * ‖v_last‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hε.1.le)]
          have htε : t * ε ≤ ε := by nlinarith [ht.2, hε.1]
          exact mul_le_mul_of_nonneg_right htε (norm_nonneg _)
        have hterm2 : ∑ i ∈ S, ‖ε • Fin.init v i‖ ≤ ∑ i : Fin k, ε * ‖Fin.init v i‖ := by
          calc ∑ i ∈ S, ‖ε • Fin.init v i‖
              = ∑ i ∈ S, ε * ‖Fin.init v i‖ := Finset.sum_congr rfl fun i _ => by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.1.le]
            _ ≤ ∑ i : Fin k, ε * ‖Fin.init v i‖ :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg hε.1.le (norm_nonneg _)
        calc ‖(t * ε) • v_last + ∑ i ∈ S, ε • Fin.init v i‖
            ≤ ‖(t * ε) • v_last‖ + ‖∑ i ∈ S, ε • Fin.init v i‖ := norm_add_le _ _
          _ ≤ ‖(t * ε) • v_last‖ + ∑ i ∈ S, ‖ε • Fin.init v i‖ :=
              add_le_add (le_refl _) (norm_sum_le _ _)
          _ ≤ ε * ‖v_last‖ + ∑ i : Fin k, ε * ‖Fin.init v i‖ := add_le_add hterm1 hterm2
          _ = ε * sumV := by
              rw [← Finset.mul_sum, ← mul_add, add_comm]
              congr 1
              dsimp only [sumV]
              rw [Fin.sum_univ_castSucc]; rfl
          _ ≤ δ * (sumV + 1) := by nlinarith [hε.2.le]
          _ ≤ (rU / (2 * (sumV + 1))) * (sumV + 1) := by gcongr
          _ = rU / 2 := by
              have hpos : 0 < sumV + 1 := by linarith
              field_simp [hpos.ne']
      linarith
    let φ : ℝ → F := fun t => (ε ^ (k + 1))⁻¹ • fwdDiff k g (fun j => ε • Fin.init v j) (z + (t * ε) • v_last)
    let φ' : ℝ → F := fun t => (ε ^ k)⁻¹ • ((fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j)
        (z + (t * ε) • v_last)) v_last)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have hfd := hasFDerivAt_fwdDiff k hU hg (fun j => ε • Fin.init v j) (hseg_U t ht)
      have hline : HasDerivAt (fun s : ℝ => z + (s * ε) • v_last) (ε • v_last) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * ε) ε t := by simpa using (hasDerivAt_id t).mul_const ε
        simpa using (h1.smul_const v_last).const_add z
      have hcomp := (hfd.comp_hasDerivAt t hline).const_smul (ε ^ (k + 1))⁻¹
      have heq_f : (ε ^ (k + 1))⁻¹ • (fun w => fwdDiff k g (fun j => ε • Fin.init v j) w) ∘
          (fun s => z + (s * ε) • v_last) = φ := rfl
      have heq_d : (ε ^ (k + 1))⁻¹ • (fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j)
          (z + (t * ε) • v_last)) (ε • v_last) = φ' t := by
        simp only [φ', map_smul, smul_smul, pow_succ, mul_inv]
        have hεne : ε ≠ 0 := hε.1.ne'
        congr 1; field_simp [hεne]
      rwa [heq_f, heq_d] at hcomp
    have hcont_φ' : ContinuousOn φ' (Icc 0 1) := by
      have hshift : ∀ (m : ℕ) (L : E → (E →L[ℝ] F)) (h : Fin m → E) (a w : E),
          fwdDiff m (fun u => L (u + a)) h w = fwdDiff m L h (w + a) := by
        intro m
        induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro L h a w
          simp only [fwdDiff, ihm]
          congr 2; abel
      have hcont_fd : ContinuousOn (fun t : ℝ =>
          fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j) (z + (t * ε) • v_last)) (Icc 0 1) := by
        have hc := fwdDiff_continuousOn k (fun t w => fderiv ℝ g (w + (t * ε) • v_last)) (Icc 0 1)
          (fun j => ε • Fin.init v j) z (fun S => by
            have hcd_fd_cont : ContinuousOn (fderiv ℝ g) U := hcd_fd.continuousOn
            have hmap : ContinuousOn (fun t : ℝ => (z + ∑ i ∈ S, ε • Fin.init v i) + (t * ε) • v_last) (Icc 0 1) := by
              fun_prop
            refine hcd_fd_cont.comp hmap fun t ht => ?_
            have h := hseg_U t ht S
            simpa [add_assoc, add_comm, add_left_comm] using h)
        refine hc.congr fun t _ => (hshift k (fderiv ℝ g) (fun j => ε • Fin.init v j) ((t * ε) • v_last) z).symm
      exact continuousOn_const.smul ((ContinuousLinearMap.apply ℝ F v_last).continuous.comp_continuousOn hcont_fd)
    have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
        (hcont_φ'.intervalIntegrable_of_Icc zero_le_one)
    have hdiff_eq : (ε ^ (k + 1))⁻¹ • fwdDiff (k + 1) g (fun i => ε • v i) z = φ 1 - φ 0 := by
      simp only [φ, fwdDiff, smul_sub, one_mul, zero_mul, zero_smul, add_zero, v_last]
      rfl
    have htarget_eq : iteratedFDeriv ℝ (k + 1) g y v =
        (iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last :=
      iteratedFDeriv_succ_apply_right v
    rw [hdiff_eq, ← hftc, htarget_eq]
    have hconst_int : ∫ _t in (0 : ℝ)..1, (iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last =
        (iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last := by simp
    rw [← hconst_int, ← intervalIntegral.integral_sub (hcont_φ'.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const]
    have hbound_int : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖φ' t - (iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last‖ ≤ η := by
      intro t ht
      have hih_t := hδ₁ (z + (t * ε) • v_last) (hseg_ball t ht) ε ⟨hε.1, lt_of_lt_of_le hε.2 (by linarith)⟩
      have hsub_clm : φ' t - (iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last =
          ((ε ^ k)⁻¹ • fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j) (z + (t * ε) • v_last) -
            iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last := by
        simp [φ']
      rw [hsub_clm]
      calc ‖((ε ^ k)⁻¹ • fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j) (z + (t * ε) • v_last) -
              iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)) v_last‖
          ≤ ‖(ε ^ k)⁻¹ • fwdDiff k (fderiv ℝ g) (fun j => ε • Fin.init v j) (z + (t * ε) • v_last) -
              iteratedFDeriv ℝ k (fderiv ℝ g) y (Fin.init v)‖ * ‖v_last‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ η' * ‖v_last‖ := mul_le_mul_of_nonneg_right hih_t (norm_nonneg _)
        _ ≤ η' * (‖v_last‖ + 1) := by nlinarith [hη']
        _ = η := by simp only [η']; field_simp
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := η) fun t ht => hbound_int t (by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩)
    simpa using hint_le

/-- Direction 2: a local forward-difference bound at `y` implies `‖iteratedFDeriv ℝ k g y‖ ≤ M`. -/
lemma norm_iteratedFDeriv_le_of_fwdDiff_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (k : ℕ) {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g U)
    {y : E} (hy : y ∈ U) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hfwd : ∀ h : Fin k → E, (∑ i, ‖h i‖ ≤ r₀) → ‖fwdDiff k g h y‖ ≤ M * ∏ i : Fin k, ‖h i‖) :
    ‖iteratedFDeriv ℝ k g y‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun v => ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := fwdDiff_tendsto_iteratedFDeriv k hU hg hy v hη
  let sumV : ℝ := ∑ i : Fin k, ‖v i‖
  let ε : ℝ := min (δ / 2) (r₀ / (sumV + 1))
  have hε_pos : 0 < ε := by
    have : 0 ≤ sumV := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsum_le : ∑ i : Fin k, ‖ε • v i‖ ≤ r₀ := by
    have hsum_nn : 0 ≤ sumV := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ∑ i : Fin k, ‖ε • v i‖
        = ∑ i : Fin k, ε * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      _ = ε * sumV := (Finset.mul_sum _ _ _).symm
      _ ≤ ε * (sumV + 1) := by nlinarith [hε_pos]
      _ ≤ (r₀ / (sumV + 1)) * (sumV + 1) := by gcongr; exact min_le_right _ _
      _ = r₀ := by field_simp
  have h1 := hδ y (Metric.mem_ball_self hδ_pos) ε ⟨hε_pos, hε_lt⟩
  have h2 : ‖(ε ^ k)⁻¹ • fwdDiff k g (fun i => ε • v i) y‖ ≤ M * ∏ i : Fin k, ‖v i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hε_pos k))]
    have hf := hfwd (fun i => ε • v i) hsum_le
    have hprod : ∏ i : Fin k, ‖ε • v i‖ = ε ^ k * ∏ i : Fin k, ‖v i‖ := by
      calc ∏ i : Fin k, ‖ε • v i‖
          = ∏ i : Fin k, (ε * ‖v i‖) := Finset.prod_congr rfl fun i _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        _ = (∏ _i : Fin k, ε) * ∏ i : Fin k, ‖v i‖ := Finset.prod_mul_distrib
        _ = ε ^ k * ∏ i : Fin k, ‖v i‖ := by simp
    rw [hprod] at hf
    calc (ε ^ k)⁻¹ * ‖fwdDiff k g (fun i => ε • v i) y‖
        ≤ (ε ^ k)⁻¹ * (M * (ε ^ k * ∏ i : Fin k, ‖v i‖)) :=
          mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (pow_nonneg hε_pos.le k))
      _ = M * ∏ i : Fin k, ‖v i‖ := by
          have hne : ε ^ k ≠ 0 := (pow_pos hε_pos k).ne'
          field_simp [hne]
  have htri := norm_sub_le ((ε ^ k)⁻¹ • fwdDiff k g (fun i => ε • v i) y)
    ((ε ^ k)⁻¹ • fwdDiff k g (fun i => ε • v i) y - iteratedFDeriv ℝ k g y v)
  simp only [sub_sub_cancel] at htri
  linarith

/-! ### Part 3: Landau–Kolmogorov Taylor Interpolation and Joint Continuity -/

/-- Elementary 1-step interpolation: uniform `C⁰` bound `ε` plus Lipschitz bound `M` on `fderiv ℝ g`
over `closedBall y₀ R'` gives `‖fderiv ℝ g y‖ ≤ 2 * ε / δ + M * δ` on `closedBall y₀ r`. -/
lemma norm_fderiv_le_of_c0_and_lip_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {g : E → F} {y₀ : E} {r R' R ε M δ : ℝ}
    (hR' : R' < R) (hδ_pos : 0 < δ) (hδ_le : δ ≤ R' - r)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (ball y₀ R))
    (hc0 : ∀ z ∈ closedBall y₀ R', ‖g z‖ ≤ ε)
    (hlip : ∀ z₁ ∈ closedBall y₀ R', ∀ z₂ ∈ closedBall y₀ R', ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ M * ‖z₁ - z₂‖)
    {y : E} (hy : y ∈ closedBall y₀ r) :
    ‖fderiv ℝ g y‖ ≤ 2 * ε / δ + M * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (‖v‖)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hseg : ∀ t ∈ Icc (0 : ℝ) δ, y + t • u ∈ closedBall y₀ R' := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + t • u - y₀‖ = ‖(y - y₀) + t • u‖ := by congr 1; abel
      _ ≤ ‖y - y₀‖ + ‖t • u‖ := norm_add_le _ _
      _ ≤ r + t * 1 := by
          gcongr
          · simpa [mem_closedBall, dist_eq_norm] using hy
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm]
      _ ≤ R' := by linarith [ht.2]
  have hseg_open : ∀ t ∈ Icc (0 : ℝ) δ, y + t • u ∈ ball y₀ R :=
    fun t ht => closedBall_subset_ball hR' (hseg t ht)
  have hy_R' : y ∈ closedBall y₀ R' := by
    have h0 := hseg 0 ⟨le_refl 0, hδ_pos.le⟩
    simpa using h0
  have hderiv : ∀ t ∈ Icc (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ => g (y + s • u) - s • fderiv ℝ g y u)
        (fderiv ℝ g (y + t • u) u - fderiv ℝ g y u) t := by
    intro t ht
    have hfd : HasFDerivAt g (fderiv ℝ g (y + t • u)) (y + t • u) :=
      ((hg.contDiffAt (isOpen_ball.mem_nhds (hseg_open t ht))).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => y + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    have hlin2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ g y u) (fderiv ℝ g y u) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g y u)
    exact (hfd.comp_hasDerivAt t hline).sub hlin2
  have hcont_int : ContinuousOn (fun t : ℝ => fderiv ℝ g (y + t • u) u - fderiv ℝ g y u) (Icc 0 δ) := by
    have hcd_fd : ContinuousOn (fderiv ℝ g) (ball y₀ R) := fun z hz =>
      ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (m := 0)
        (by simp)).continuousAt.continuousWithinAt
    have hmap : ContinuousOn (fun t : ℝ => y + t • u) (Icc 0 δ) := by fun_prop
    exact ((ContinuousLinearMap.apply ℝ F u).continuous.comp_continuousOn
      (hcd_fd.comp hmap hseg_open)).sub continuousOn_const
  have hftc : ∫ t in (0 : ℝ)..δ, (fderiv ℝ g (y + t • u) u - fderiv ℝ g y u) =
      (g (y + δ • u) - δ • fderiv ℝ g y u) - g y := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by simpa [Set.uIcc_of_le hδ_pos.le] using ht))
      (hcont_int.intervalIntegrable_of_Icc hδ_pos.le)
    rw [zero_smul, add_zero, zero_smul, sub_zero] at h
    exact h
  have hlip_fd : ∀ t ∈ Icc (0 : ℝ) δ, ‖fderiv ℝ g (y + t • u) u - fderiv ℝ g y u‖ ≤ M * δ := by
    intro t ht
    have hl := hlip (y + t • u) (hseg t ht) y hy_R'
    have hdist : ‖(y + t • u) - y‖ = t := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm]
    rw [hdist] at hl
    calc ‖fderiv ℝ g (y + t • u) u - fderiv ℝ g y u‖
        = ‖(fderiv ℝ g (y + t • u) - fderiv ℝ g y) u‖ := rfl
      _ ≤ ‖fderiv ℝ g (y + t • u) - fderiv ℝ g y‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * t) * 1 := by rw [hu_norm]; gcongr
      _ ≤ M * δ := by nlinarith [ht.2]
  have hint_norm : ‖(g (y + δ • u) - δ • fderiv ℝ g y u) - g y‖ ≤ M * δ * δ := by
    rw [← hftc]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ) (C := M * δ)
      fun t ht => hlip_fd t (by
        rw [Set.uIoc_of_le hδ_pos.le] at ht
        exact ⟨ht.1.le, ht.2⟩)
    simpa [abs_of_pos hδ_pos, mul_assoc] using h
  have hrem_norm : ‖δ • fderiv ℝ g y u‖ ≤ 2 * ε + M * δ * δ := by
    have hid : δ • fderiv ℝ g y u =
        (g (y + δ • u) - g y) - ((g (y + δ • u) - δ • fderiv ℝ g y u) - g y) := by abel
    rw [hid]
    have hg1 : ‖g (y + δ • u)‖ ≤ ε := hc0 _ (hseg δ ⟨hδ_pos.le, le_refl δ⟩)
    have hg0 : ‖g y‖ ≤ ε := hc0 _ hy_R'
    calc ‖(g (y + δ • u) - g y) - ((g (y + δ • u) - δ • fderiv ℝ g y u) - g y)‖
        ≤ ‖g (y + δ • u) - g y‖ + ‖(g (y + δ • u) - δ • fderiv ℝ g y u) - g y‖ := norm_sub_le _ _
      _ ≤ (‖g (y + δ • u)‖ + ‖g y‖) + M * δ * δ := add_le_add (norm_sub_le _ _) hint_norm
      _ ≤ 2 * ε + M * δ * δ := by linarith
  have hu_bound : ‖fderiv ℝ g y u‖ ≤ 2 * ε / δ + M * δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos] at hrem_norm
    have hdiv := div_le_div_of_nonneg_right hrem_norm hδ_pos.le
    rw [mul_div_cancel_left₀ _ hδ_pos.ne'] at hdiv
    calc ‖fderiv ℝ g y u‖ ≤ (2 * ε + M * δ * δ) / δ := hdiv
      _ = 2 * ε / δ + M * δ := by field_simp [hδ_pos.ne']
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  calc ‖fderiv ℝ g y v‖ = ‖fderiv ℝ g y (‖v‖ • u)‖ := by rw [← hv_eq]
    _ = ‖v‖ * ‖fderiv ℝ g y u‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos]
    _ ≤ ‖v‖ * (2 * ε / δ + M * δ) := mul_le_mul_of_nonneg_left hu_bound hv_pos.le
    _ = (2 * ε / δ + M * δ) * ‖v‖ := mul_comm _ _

/-- Lipschitz bound on `fderiv ℝ (iteratedFDeriv ℝ j g)` from a bound on `iteratedFDeriv ℝ (j + 2) g`,
avoiding `Norm` synthesis on nested CLMs via the linear isometry `continuousMultilinearCurryLeftEquiv`. -/
lemma lip_fderiv_iteratedFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {y₀ : E} {R' R M : ℝ} (hR' : R' < R) (_hM : 0 ≤ M)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g (ball y₀ R))
    (hbound : ∀ z ∈ closedBall y₀ R', ‖iteratedFDeriv ℝ (j + 2) g z‖ ≤ M)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ closedBall y₀ R') (hz₂ : z₂ ∈ closedBall y₀ R') :
    ‖fderiv ℝ (iteratedFDeriv ℝ j g) z₁ - fderiv ℝ (iteratedFDeriv ℝ j g) z₂‖ ≤ M * ‖z₁ - z₂‖ := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
  have hcur : ∀ z : E, e.symm (fderiv ℝ (iteratedFDeriv ℝ j g) z) = iteratedFDeriv ℝ (j + 1) g z := by
    intro z; ext m
    simpa [e] using (iteratedFDeriv_succ_apply_left m).symm
  have hnorm_eq : ‖fderiv ℝ (iteratedFDeriv ℝ j g) z₁ - fderiv ℝ (iteratedFDeriv ℝ j g) z₂‖ =
      ‖iteratedFDeriv ℝ (j + 1) g z₁ - iteratedFDeriv ℝ (j + 1) g z₂‖ := by
    rw [← e.symm.norm_map, e.symm.map_sub, hcur z₁, hcur z₂]
  rw [hnorm_eq]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₂ + t • (z₁ - z₂) ∈ closedBall y₀ R' := by
    intro t ht
    have hc := (convex_closedBall y₀ R') hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : (1 - t) • z₂ + t • z₁ = z₂ + t • (z₁ - z₂) := by module
    rwa [heq] at hc
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ (j + 1) g (z₂ + s • (z₁ - z₂)))
        (fderiv ℝ (iteratedFDeriv ℝ (j + 1) g) (z₂ + t • (z₁ - z₂)) (z₁ - z₂)) t := by
    intro t ht
    have hcd_j1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ (j + 1) g) (z₂ + t • (z₁ - z₂)) :=
      (hg.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR' (hseg t ht)))).iteratedFDeriv_right
        (m := ∞) (by rw [infty_add_natCast])
    have hline : HasDerivAt (fun s : ℝ => z₂ + s • (z₁ - z₂)) (z₁ - z₂) t := by
      simpa using ((hasDerivAt_id t).smul_const (z₁ - z₂)).const_add z₂
    exact (hcd_j1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => iteratedFDeriv ℝ (j + 1) g (z₂ + s • (z₁ - z₂)))
    (f' := fun s : ℝ => fderiv ℝ (iteratedFDeriv ℝ (j + 1) g) (z₂ + s • (z₁ - z₂)) (z₁ - z₂))
    (s := Icc (0 : ℝ) 1) (C := M * ‖z₁ - z₂‖)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => by
      calc ‖fderiv ℝ (iteratedFDeriv ℝ (j + 1) g) (z₂ + t • (z₁ - z₂)) (z₁ - z₂)‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ (j + 1) g) (z₂ + t • (z₁ - z₂))‖ * ‖z₁ - z₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (j + 2) g (z₂ + t • (z₁ - z₂))‖ * ‖z₁ - z₂‖ := by
            rw [norm_fderiv_iteratedFDeriv]
        _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (hbound _ (hseg t ht)) (norm_nonneg _))
    (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmvt

/-- Inductive uniform convergence of `iteratedFDeriv ℝ k (F t)` from uniform `C⁰` convergence
and uniform `C^{k+1}` bounds. -/
lemma uniform_iteratedFDeriv_tendsto {T : Type} [TopologicalSpace T] [CompleteSpace E]
    (k : ℕ) {F : T → E → E} {s : Set T} {t₀ : T} (ht₀ : t₀ ∈ s)
    {y₀ : E} {r R : ℝ} (hrR : r < R)
    (hcd : ∀ t ∈ s, ContDiffOn ℝ (∞ : WithTop ℕ∞) (F t) (ball y₀ R))
    (hc0_unif : ∀ ε > 0, ∀ᶠ t in 𝓝[s] t₀, ∀ y ∈ closedBall y₀ ((r + R) / 2), ‖F t y - F t₀ y‖ ≤ ε)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ s, ∀ j ≤ k + 1, ∀ y ∈ closedBall y₀ ((r + R) / 2), ‖iteratedFDeriv ℝ j (F t) y‖ ≤ M) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[s] t₀, ∀ y ∈ closedBall y₀ r,
      ‖iteratedFDeriv ℝ k (F t) y - iteratedFDeriv ℝ k (F t₀) y‖ ≤ ε := by
  have hstrong : ∀ j ≤ k, ∀ ρ₁ ρ₂ : ℝ, r ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ (r + R) / 2 →
      (∀ ε > 0, ∀ᶠ t in 𝓝[s] t₀, ∀ y ∈ closedBall y₀ ρ₂,
        ‖iteratedFDeriv ℝ 0 (F t) y - iteratedFDeriv ℝ 0 (F t₀) y‖ ≤ ε) →
      ∀ ε > 0, ∀ᶠ t in 𝓝[s] t₀, ∀ y ∈ closedBall y₀ ρ₁,
        ‖iteratedFDeriv ℝ j (F t) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε := by
    intro j
    induction j with
    | zero =>
      intro _ ρ₁ ρ₂ _ h12 _ h0 ε hε
      filter_upwards [h0 ε hε] with t ht y hy
      exact ht y (closedBall_subset_closedBall h12.le hy)
    | succ j ih =>
      intro hjk ρ₁ ρ₂ hρ₁ h12 hρ₂ h0 ε hε
      set ρm : ℝ := (ρ₁ + ρ₂) / 2
      have h1m : ρ₁ < ρm := by dsimp only [ρm]; linarith
      have hm2 : ρm < ρ₂ := by dsimp only [ρm]; linarith
      have hih := ih (Nat.le_of_succ_le hjk) ρm ρ₂ (by linarith) hm2 hρ₂ h0
      let δ : ℝ := min (ρm - ρ₁) (ε / (4 * (M + 1)))
      have hδ_pos : 0 < δ := by positivity
      have hδ_le1 : δ ≤ ρm - ρ₁ := min_le_left _ _
      have hδ_le2 : δ ≤ ε / (4 * (M + 1)) := min_le_right _ _
      let ε' : ℝ := ε * δ / 4
      have hε'_pos : 0 < ε' := by positivity
      filter_upwards [hih ε' hε'_pos, self_mem_nhdsWithin] with t ht_prev hts y hy
      let diffF : E → E := fun z => F t z - F t₀ z
      have hcd_diff : ContDiffOn ℝ (∞ : WithTop ℕ∞) diffF (ball y₀ R) :=
        (hcd t hts).sub (hcd t₀ ht₀)
      have hcd_j : ContDiffOn ℝ (∞ : WithTop ℕ∞) (iteratedFDeriv ℝ j diffF) (ball y₀ R) := by
        intro z hz
        exact ((hcd_diff.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right (m := ∞)
          (by rw [infty_add_natCast])).contDiffWithinAt
      have hit_sub : ∀ m : ℕ, ∀ z ∈ ball y₀ R,
          iteratedFDeriv ℝ m diffF z = iteratedFDeriv ℝ m (F t) z - iteratedFDeriv ℝ m (F t₀) z := by
        intro m z hz
        exact iteratedFDeriv_sub_at m
          (((hcd t hts).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (natCast_le_infty m))
          (((hcd t₀ ht₀).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (natCast_le_infty m))
      have hc0_j : ∀ z ∈ closedBall y₀ ρm, ‖iteratedFDeriv ℝ j diffF z‖ ≤ ε' := by
        intro z hz
        rw [hit_sub j z (closedBall_subset_ball (by linarith) hz)]
        exact ht_prev z hz
      have hlip_j : ∀ z₁ ∈ closedBall y₀ ρm, ∀ z₂ ∈ closedBall y₀ ρm,
          ‖fderiv ℝ (iteratedFDeriv ℝ j diffF) z₁ - fderiv ℝ (iteratedFDeriv ℝ j diffF) z₂‖ ≤
            (2 * M) * ‖z₁ - z₂‖ := by
        intro z₁ hz₁ z₂ hz₂
        refine lip_fderiv_iteratedFDeriv (R' := ρm) (R := R) (by linarith) (by linarith) hcd_diff ?_ hz₁ hz₂
        intro z hz
        rw [hit_sub (j + 2) z (closedBall_subset_ball (by linarith) hz)]
        have hz' : z ∈ closedBall y₀ ((r + R) / 2) := closedBall_subset_closedBall (by linarith) hz
        calc ‖iteratedFDeriv ℝ (j + 2) (F t) z - iteratedFDeriv ℝ (j + 2) (F t₀) z‖
            ≤ ‖iteratedFDeriv ℝ (j + 2) (F t) z‖ + ‖iteratedFDeriv ℝ (j + 2) (F t₀) z‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound t hts (j + 2) (by omega) z hz')
              (hbound t₀ ht₀ (j + 2) (by omega) z hz')
          _ = 2 * M := by ring
      have hstep := norm_fderiv_le_of_c0_and_lip_fderiv (R' := ρm) (R := R) (by linarith)
        hδ_pos hδ_le1 hε'_pos.le (by linarith) hcd_j hc0_j hlip_j hy
      rw [norm_fderiv_iteratedFDeriv, hit_sub (j + 1) y (closedBall_subset_ball (by linarith) hy)] at hstep
      have hterm1 : 2 * ε' / δ = ε / 2 := by simp only [ε']; field_simp [hδ_pos.ne']; ring
      have hterm2 : 2 * M * δ ≤ ε / 2 := by
        calc 2 * M * δ ≤ 2 * (M + 1) * δ := by nlinarith [hδ_pos]
          _ ≤ 2 * (M + 1) * (ε / (4 * (M + 1))) := by gcongr
          _ = ε / 2 := by field_simp; ring
      linarith
  refine hstrong k (le_refl k) r ((r + R) / 2) (le_refl r) (by linarith) (le_refl _) ?_
  intro ε hε
  filter_upwards [hc0_unif ε hε] with t ht y hy
  have hnorm_eq : ‖iteratedFDeriv ℝ 0 (F t) y - iteratedFDeriv ℝ 0 (F t₀) y‖ = ‖F t y - F t₀ y‖ := by
    have h0 : iteratedFDeriv ℝ 0 (F t) y - iteratedFDeriv ℝ 0 (F t₀) y =
        iteratedFDeriv ℝ 0 (fun z => F t z - F t₀ z) y := by
      ext m; simp [iteratedFDeriv_zero_apply]
    rw [h0, norm_iteratedFDeriv_zero]
  rw [hnorm_eq]
  exact ht y hy

/-! ### Part 4: Baire Category + Group Shift + Iteration for Local Flows -/

/-- Main regularity theorem for a local continuous 1-parameter flow of smooth maps on a ball:
for every `k : ℕ`, `(t, y) ↦ iteratedFDeriv ℝ k (F t) y` is uniformly bounded and jointly continuous
on `Icc 0 h₀ ×ˢ closedBall y₀ (r / 4)`. -/
theorem local_flow_iteratedFDeriv_bound_and_cont [CompleteSpace E] [ProperSpace E] [HasContDiffBump E]
    {F : ℝ → E → E} {y₀ : E} {δ r h₀ : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (_hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ δ)
    (hcont : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (-3 * δ) (3 * δ) ×ˢ closedBall y₀ (2 * r)))
    (hcd : ∀ t ∈ Icc (-3 * δ) (3 * δ), ContDiffOn ℝ (∞ : WithTop ℕ∞) (F t) (ball y₀ (2 * r)))
    (hzero : ∀ y ∈ closedBall y₀ (2 * r), F 0 y = y)
    (hstay_big : ∀ t ∈ Icc (-2 * δ) (2 * δ), ∀ y ∈ closedBall y₀ r, F t y ∈ ball y₀ (3 * r / 2))
    (hgroup : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, ∀ y ∈ closedBall y₀ r, F (s + t) y = F s (F t y))
    (hstay_h0 : ∀ t ∈ Icc 0 h₀, ∀ y ∈ closedBall y₀ (r / 2), F t y ∈ ball y₀ r)
    (k : ℕ) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 h₀, ∀ y ∈ closedBall y₀ (r / 4),
      ‖iteratedFDeriv ℝ k (F t) y‖ ≤ M) ∧
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ k (F p.1) p.2)
      (Icc 0 h₀ ×ˢ closedBall y₀ (r / 4)) := by
  have hbound_all : ∀ K : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 h₀, ∀ j ≤ K,
      ∀ y ∈ closedBall y₀ (3 * r / 8), ‖iteratedFDeriv ℝ j (F t) y‖ ≤ M := by
    intro K
    let I : Set ℝ := Icc (-δ) δ
    have hI_closed : IsClosed I := isClosed_Icc
    have : CompleteSpace I := hI_closed.completeSpace_coe
    have : Nonempty I := ⟨⟨0, by linarith, by linarith⟩⟩
    let B : ℕ → Set I := fun N =>
      {t : I | ∀ j ≤ K, ∀ y ∈ closedBall y₀ r, ∀ h : Fin j → E,
        (∑ i, ‖h i‖ ≤ r / 4) → ‖fwdDiff j (F t.1) h y‖ ≤ (N : ℝ) * ∏ i : Fin j, ‖h i‖}
    have hB_closed : ∀ N : ℕ, IsClosed (B N) := by
      intro N
      have hB_eq : B N =
          ⋂ (j : {j : ℕ // j ≤ K}), ⋂ (y : {y : E // y ∈ closedBall y₀ r}),
          ⋂ (h : {h : Fin j.1 → E // ∑ i, ‖h i‖ ≤ r / 4}),
            {t : I | ‖fwdDiff j.1 (F t.1) h.1 y.1‖ ≤ (N : ℝ) * ∏ i : Fin j.1, ‖h.1 i‖} := by
        ext t; simp [B]
      rw [hB_eq]
      refine isClosed_iInter fun j => isClosed_iInter fun y => isClosed_iInter fun h => ?_
      have hcont_fwd : Continuous (fun t : I => fwdDiff j.1 (F t.1) h.1 y.1) := by
        rw [← continuousOn_univ]
        refine fwdDiff_continuousOn j.1 (fun (t : I) w => F t.1 w) Set.univ h.1 y.1 fun S => ?_
        have hmem_ball : y.1 + ∑ i ∈ S, h.1 i ∈ closedBall y₀ (2 * r) := by
          rw [mem_closedBall, dist_eq_norm]
          have hy_dist : ‖y.1 - y₀‖ ≤ r := by
            have hy' := y.2
            rwa [mem_closedBall, dist_eq_norm] at hy'
          have hsum_le : ∑ i ∈ S, ‖h.1 i‖ ≤ r / 4 :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans h.2
          calc ‖y.1 + ∑ i ∈ S, h.1 i - y₀‖ = ‖(y.1 - y₀) + ∑ i ∈ S, h.1 i‖ := by congr 1; abel
            _ ≤ ‖y.1 - y₀‖ + ‖∑ i ∈ S, h.1 i‖ := norm_add_le _ _
            _ ≤ ‖y.1 - y₀‖ + ∑ i ∈ S, ‖h.1 i‖ := add_le_add (le_refl _) (norm_sum_le _ _)
            _ ≤ r + r / 4 := add_le_add hy_dist hsum_le
            _ ≤ 2 * r := by linarith
        have hmap : ContinuousOn (fun t : I => (t.1, y.1 + ∑ i ∈ S, h.1 i)) Set.univ :=
          (continuous_subtype_val.prodMk continuous_const).continuousOn
        refine hcont.comp hmap fun t _ => ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, hmem_ball⟩
      exact isClosed_le hcont_fwd.norm continuous_const
    have hB_cover : ⋃ N : ℕ, B N = Set.univ := by
      ext ⟨t, ht⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hbound_j : ∀ j ≤ K, ∃ Mj : ℝ, ∀ z ∈ closedBall y₀ (3 * r / 2), ‖iteratedFDeriv ℝ j (F t) z‖ ≤ Mj := by
        intro j _
        have hcont_it : ContinuousOn (iteratedFDeriv ℝ j (F t)) (ball y₀ (2 * r)) := fun z hz =>
          (((hcd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
            (m := 0) (by simpa using natCast_le_infty j)).continuousAt.continuousWithinAt
        obtain ⟨Mj, hMj⟩ := (isCompact_closedBall y₀ (3 * r / 2)).exists_bound_of_continuousOn
          (hcont_it.norm.mono (closedBall_subset_ball (by linarith)))
        exact ⟨Mj, fun z hz => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMj z hz⟩
      choose Mj hMj using hbound_j
      let Mtot : ℝ := (Finset.range (K + 1)).sup' (by simp) (fun j => if hj : j ≤ K then max 0 (Mj j hj) else 0)
      obtain ⟨N, hN⟩ := exists_nat_ge Mtot
      refine ⟨N, fun j hj y hy h hh => ?_⟩
      have hM_le_N : max 0 (Mj j hj) ≤ (N : ℝ) := by
        refine le_trans ?_ hN
        have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hsup := Finset.le_sup' (f := fun j => if hj : j ≤ K then max 0 (Mj j hj) else 0) hmem
        simpa [hj] using hsup
      refine norm_fwdDiff_le_of_iteratedFDeriv_le j isOpen_ball (convex_ball y₀ (3 * r / 2))
        ((hcd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono (ball_subset_ball (by linarith)))
        (Nat.cast_nonneg N) (fun z hz => (hMj j hj z (ball_subset_closedBall hz)).trans ((le_max_right 0 _).trans hM_le_N))
        h fun S => ?_
      rw [mem_ball, dist_eq_norm]
      have hy_dist : ‖y - y₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
      have hsum_le : ∑ i ∈ S, ‖h i‖ ≤ r / 4 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans hh
      calc ‖y + ∑ i ∈ S, h i - y₀‖ = ‖(y - y₀) + ∑ i ∈ S, h i‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖∑ i ∈ S, h i‖ := norm_add_le _ _
        _ ≤ ‖y - y₀‖ + ∑ i ∈ S, ‖h i‖ := add_le_add (le_refl _) (norm_sum_le _ _)
        _ ≤ r + r / 4 := add_le_add hy_dist hsum_le
        _ < 3 * r / 2 := by linarith
    obtain ⟨N, hN_int⟩ := nonempty_interior_of_iUnion_of_closed hB_closed hB_cover
    obtain ⟨⟨a, ha⟩, ha_int⟩ := hN_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha_int
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := ha_int
    let a_lo : ℝ := max (-δ) (a - ε₁ / 2)
    let a_hi : ℝ := min δ (a + ε₁ / 2)
    have ha_lt : a_lo < a_hi := by
      simp only [a_lo, a_hi, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith [hδ], by linarith [ha.2, hε₁_pos]⟩,
        ⟨by linarith [ha.1, hε₁_pos], by linarith [hε₁_pos]⟩⟩
    let t₀ : ℝ := (a_lo + a_hi) / 2
    let η : ℝ := min ((a_hi - a_lo) / 4) δ
    have hη_pos : 0 < η := by positivity
    have hη_le_δ : η ≤ δ := min_le_right _ _
    have ht₀_mem : t₀ ∈ Icc (-δ) δ := by
      have h1 : -δ ≤ a_lo := le_max_left _ _
      have h2 : a_hi ≤ δ := min_le_left _ _
      exact ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
    have hball_N : ∀ s ∈ Icc (t₀ - η) (t₀ + η),
        s ∈ Icc (-δ) δ ∧ ∀ j ≤ K, ∀ y ∈ closedBall y₀ r, ‖iteratedFDeriv ℝ j (F s) y‖ ≤ (N : ℝ) := by
      intro s hs
      have hη_le1 : η ≤ (a_hi - a_lo) / 4 := min_le_left _ _
      have hs_lo : a_lo ≤ s := by dsimp only [t₀] at hs; linarith [hs.1]
      have hs_hi : s ≤ a_hi := by dsimp only [t₀] at hs; linarith [hs.2]
      have hsI : s ∈ I := ⟨le_trans (le_max_left _ _) hs_lo, le_trans hs_hi (min_le_left _ _)⟩
      have hs_ball : (⟨s, hsI⟩ : I) ∈ ball (⟨a, ha⟩ : I) ε₁ := by
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : a - ε₁ / 2 ≤ a_lo := le_max_right _ _
        have h2 : a_hi ≤ a + ε₁ / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have hsB := hε₁_sub hs_ball
      refine ⟨hsI, fun j hj y hy => ?_⟩
      exact norm_iteratedFDeriv_le_of_fwdDiff_le j isOpen_ball
        (hcd s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
        (closedBall_subset_ball (by linarith) hy)
        (by linarith : (0 : ℝ) < r / 4) (Nat.cast_nonneg N)
        fun h hh => hsB j hj y hy h hh
    have hbound_neg_t₀ : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ j ≤ K, ∀ w ∈ closedBall y₀ (3 * r / 2),
        ‖iteratedFDeriv ℝ j (F (-t₀)) w‖ ≤ Cg := by
      have hneg_mem : -t₀ ∈ Icc (-3 * δ) (3 * δ) := ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.1]⟩
      have hbj : ∀ j ≤ K, ∃ Mj : ℝ, ∀ w ∈ closedBall y₀ (3 * r / 2), ‖iteratedFDeriv ℝ j (F (-t₀)) w‖ ≤ Mj := by
        intro j _
        have hcont_it : ContinuousOn (iteratedFDeriv ℝ j (F (-t₀))) (ball y₀ (2 * r)) := fun z hz =>
          (((hcd (-t₀) hneg_mem).contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
            (m := 0) (by simpa using natCast_le_infty j)).continuousAt.continuousWithinAt
        obtain ⟨Mj, hMj⟩ := (isCompact_closedBall y₀ (3 * r / 2)).exists_bound_of_continuousOn
          (hcont_it.norm.mono (closedBall_subset_ball (by linarith)))
        exact ⟨Mj, fun w hw => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMj w hw⟩
      choose Mj hMj using hbj
      let Cg : ℝ := (Finset.range (K + 1)).sup' (by simp) (fun j => if hj : j ≤ K then max 0 (Mj j hj) else 0)
      have hCg_nn : 0 ≤ Cg := by
        have hmem : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K)
        have h0 := Finset.le_sup' (f := fun j => if hj : j ≤ K then max 0 (Mj j hj) else 0) hmem
        simp only [Nat.zero_le, ↓reduceDIte] at h0
        exact le_trans (le_max_left 0 _) h0
      refine ⟨Cg, hCg_nn, fun j hj w hw => (hMj j hj w hw).trans ((le_max_right 0 _).trans ?_)⟩
      have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hsup := Finset.le_sup' (f := fun j => if hj : j ≤ K then max 0 (Mj j hj) else 0) hmem
      simpa [hj] using hsup
    obtain ⟨Cg, hCg_nn, hCg⟩ := hbound_neg_t₀
    let D0 : ℝ := max 1 (N : ℝ)
    let C_loc : ℝ := (K.factorial : ℝ) * Cg * D0 ^ K
    have hloc : ∀ t ∈ Icc (-η) η, ∀ j ≤ K, ∀ y ∈ ball y₀ r, ‖iteratedFDeriv ℝ j (F t) y‖ ≤ C_loc := by
      intro t ht j hj y hy
      have htt0 : t + t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨htt0_I, hN_bound⟩ := hball_N (t + t₀) htt0
      have hneg_I : -t₀ ∈ Icc (-δ) δ := ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.1]⟩
      have hev : F t =ᶠ[𝓝 y] F (-t₀) ∘ F (t + t₀) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have h := hgroup (-t₀) hneg_I (t + t₀) htt0_I z (ball_subset_closedBall hz)
        have hadd : -t₀ + (t + t₀) = t := by ring
        rw [hadd] at h
        exact h
      rw [iteratedFDeriv_eq_of_eventuallyEq hev j]
      have hfy_in : F (t + t₀) y ∈ ball y₀ (3 * r / 2) :=
        hstay_big (t + t₀) ⟨by linarith [htt0_I.1], by linarith [htt0_I.2]⟩ y (ball_subset_closedBall hy)
      have hcd_g : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F (-t₀)) (F (t + t₀) y) :=
        (hcd (-t₀) ⟨by linarith [hneg_I.1], by linarith [hneg_I.2]⟩).contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hfy_in))
      have hcd_f : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F (t + t₀)) y :=
        (hcd (t + t₀) ⟨by linarith [htt0_I.1], by linarith [htt0_I.2]⟩).contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))
      have hcomp_le := norm_iteratedFDeriv_comp_le_at hcd_g hcd_f j (C := Cg) (D := D0)
        (fun i hi => hCg i (le_trans hi hj) _ (ball_subset_closedBall hfy_in))
        (fun i hi1 hij => by
          have h1 : ‖iteratedFDeriv ℝ i (F (t + t₀)) y‖ ≤ D0 :=
            (hN_bound i (le_trans hij hj) y (ball_subset_closedBall hy)).trans (le_max_right 1 _)
          have hD1 : (1 : ℝ) ≤ D0 := le_max_left 1 _
          have hpow : D0 ≤ D0 ^ i := by
            calc D0 = D0 ^ 1 := (pow_one D0).symm
              _ ≤ D0 ^ i := pow_le_pow_right₀ hD1 hi1
          exact h1.trans hpow)
      have hfac_le : (j.factorial : ℝ) ≤ (K.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hj
      have hpow_le : D0 ^ j ≤ D0 ^ K := pow_le_pow_right₀ (le_max_left 1 _) hj
      calc ‖iteratedFDeriv ℝ j (F (-t₀) ∘ F (t + t₀)) y‖
          ≤ (j.factorial : ℝ) * Cg * D0 ^ j := hcomp_le
        _ ≤ (K.factorial : ℝ) * Cg * D0 ^ K := by gcongr
    obtain ⟨m0, hm0⟩ := exists_nat_ge (h₀ / η)
    let m : ℕ := m0 + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m0)
    have hstep_le_η : h₀ / (m : ℝ) ≤ η := by
      rw [div_le_iff₀ hm_pos]
      have h1 : h₀ ≤ (m0 : ℝ) * η := (div_le_iff₀ hη_pos).mp hm0
      have h2 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ m0
      nlinarith
    have hiter : ∀ ℓ : ℕ, ℓ ≤ m → ∃ Mℓ : ℝ, 0 ≤ Mℓ ∧
        ∀ τ ∈ Icc (0 : ℝ) (h₀ / (m : ℝ)), ∀ j ≤ K, ∀ y ∈ ball y₀ (r / 2),
          ‖iteratedFDeriv ℝ j (F ((ℓ : ℝ) * τ)) y‖ ≤ Mℓ := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro _
        refine ⟨max 1 (‖y₀‖ + r / 2), by positivity, fun τ _ j _ y hy => ?_⟩
        have hev : F ((0 : ℕ) * τ) =ᶠ[𝓝 y] id := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          simp only [Nat.cast_zero, zero_mul, id_eq]
          exact hzero z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
        rw [iteratedFDeriv_eq_of_eventuallyEq hev j]
        rcases j with _ | (_ | j')
        · rw [norm_iteratedFDeriv_zero]
          have hy_norm : ‖y‖ ≤ ‖y₀‖ + r / 2 := by
            have h1 : ‖y - y₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hy
            calc ‖y‖ = ‖(y - y₀) + y₀‖ := by congr 1; abel
              _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
              _ ≤ ‖y₀‖ + r / 2 := by linarith
          exact hy_norm.trans (le_max_right 1 _)
        · change ‖iteratedFDeriv ℝ 1 (fun x : E => x) y‖ ≤ max 1 (‖y₀‖ + r / 2)
          rw [norm_iteratedFDeriv_one, fderiv_fun_id]
          exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 _)
        · have hcd_id : iteratedFDeriv ℝ (j' + 2) (id : E → E) y = 0 := by
            have h1 : iteratedFDeriv ℝ 1 (id : E → E) = fun _ =>
                (continuousMultilinearCurryFin1 ℝ E E).symm (ContinuousLinearMap.id ℝ E) := by
              ext w m; simp [iteratedFDeriv_one_apply]
            have h2 : ∀ n : ℕ, iteratedFDeriv ℝ (n + 2) (id : E → E) = 0 := by
              intro n
              induction n with
              | zero =>
                ext w m
                rw [iteratedFDeriv_succ_apply_left, h1, fderiv_fun_const]
                simp
              | succ n ihn =>
                ext w m
                rw [iteratedFDeriv_succ_apply_left, ihn]
                simp
            exact congr_fun (h2 j') y
          rw [hcd_id, norm_zero]
          positivity
      | succ ℓ ih =>
        intro hℓm
        obtain ⟨Mℓ, hMℓ_nn, hMℓ⟩ := ih (Nat.le_of_succ_le hℓm)
        let Dℓ : ℝ := max 1 Mℓ
        let Msucc : ℝ := (K.factorial : ℝ) * C_loc * Dℓ ^ K
        refine ⟨Msucc, by positivity, fun τ hτ j hj y hy => ?_⟩
        have hτ_I : τ ∈ Icc (-δ) δ := ⟨by linarith [hτ.1], le_trans hτ.2 (le_trans hstep_le_η hη_le_δ)⟩
        have hτ_η : τ ∈ Icc (-η) η := ⟨by linarith [hτ.1], le_trans hτ.2 hstep_le_η⟩
        have hℓτ_mem : (ℓ : ℝ) * τ ∈ Icc 0 h₀ := by
          refine ⟨mul_nonneg (Nat.cast_nonneg ℓ) hτ.1, ?_⟩
          have hℓ_le : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_succ_le hℓm
          calc (ℓ : ℝ) * τ ≤ (m : ℝ) * (h₀ / (m : ℝ)) := mul_le_mul hℓ_le hτ.2 hτ.1 (Nat.cast_nonneg m)
            _ = h₀ := mul_div_cancel₀ h₀ hm_pos.ne'
        have hℓτ_I : (ℓ : ℝ) * τ ∈ Icc (-δ) δ := ⟨by linarith [hℓτ_mem.1], le_trans hℓτ_mem.2 hh₀_le⟩
        have hev : F (((ℓ + 1 : ℕ) : ℝ) * τ) =ᶠ[𝓝 y] F τ ∘ F ((ℓ : ℝ) * τ) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          have h := hgroup τ hτ_I ((ℓ : ℝ) * τ) hℓτ_I z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
          have hadd : τ + (ℓ : ℝ) * τ = ((ℓ + 1 : ℕ) : ℝ) * τ := by push_cast; ring
          rw [hadd] at h
          exact h
        rw [iteratedFDeriv_eq_of_eventuallyEq hev j]
        have hfy_in : F ((ℓ : ℝ) * τ) y ∈ ball y₀ r :=
          hstay_h0 ((ℓ : ℝ) * τ) hℓτ_mem y (ball_subset_closedBall hy)
        have hcd_g : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F τ) (F ((ℓ : ℝ) * τ) y) :=
          (hcd τ ⟨by linarith [hτ_I.1], by linarith [hτ_I.2]⟩).contDiffAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hfy_in))
        have hcd_f : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F ((ℓ : ℝ) * τ)) y :=
          (hcd ((ℓ : ℝ) * τ) ⟨by linarith [hℓτ_I.1], by linarith [hℓτ_I.2]⟩).contDiffAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))
        have hcomp_le := norm_iteratedFDeriv_comp_le_at hcd_g hcd_f j (C := C_loc) (D := Dℓ)
          (fun i hi => hloc τ hτ_η i (le_trans hi hj) _ hfy_in)
          (fun i hi1 hij => by
            have h1 : ‖iteratedFDeriv ℝ i (F ((ℓ : ℝ) * τ)) y‖ ≤ Dℓ :=
              (hMℓ τ hτ i (le_trans hij hj) y hy).trans (le_max_right 1 _)
            have hpow : Dℓ ≤ Dℓ ^ i := by
              calc Dℓ = Dℓ ^ 1 := (pow_one Dℓ).symm
                _ ≤ Dℓ ^ i := pow_le_pow_right₀ (le_max_left 1 _) hi1
            exact h1.trans hpow)
        have hfac_le : (j.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
        have hpow_le : Dℓ ^ j ≤ Dℓ ^ K := pow_le_pow_right₀ (le_max_left 1 _) hj
        calc ‖iteratedFDeriv ℝ j (F τ ∘ F ((ℓ : ℝ) * τ)) y‖
            ≤ (j.factorial : ℝ) * C_loc * Dℓ ^ j := hcomp_le
          _ ≤ (K.factorial : ℝ) * C_loc * Dℓ ^ K := by gcongr
    obtain ⟨Mm, hMm_nn, hMm⟩ := hiter m (le_refl m)
    refine ⟨Mm, hMm_nn, fun t ht j hj y hy => ?_⟩
    let τ : ℝ := t / (m : ℝ)
    have hτ : τ ∈ Icc (0 : ℝ) (h₀ / (m : ℝ)) :=
      ⟨div_nonneg ht.1 hm_pos.le, div_le_div_of_nonneg_right ht.2 hm_pos.le⟩
    have hmt : (m : ℝ) * τ = t := mul_div_cancel₀ t hm_pos.ne'
    rw [← hmt]
    exact hMm τ hτ j hj y (closedBall_subset_ball (by linarith) hy)
  obtain ⟨M, hM_nn, hM⟩ := hbound_all (k + 1)
  refine ⟨⟨M, hM_nn, fun t ht y hy => hM t ht k (Nat.le_succ k) y (closedBall_subset_closedBall (by linarith) hy)⟩, ?_⟩
  have hcomp_dom : IsCompact (Icc (0 : ℝ) h₀ ×ˢ closedBall y₀ (3 * r / 8)) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ (3 * r / 8))
  have hcont_sub : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (0 : ℝ) h₀ ×ˢ closedBall y₀ (3 * r / 8)) :=
    hcont.mono (Set.prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (closedBall_subset_closedBall (by linarith)))
  have hunif_F := hcomp_dom.uniformContinuousOn_of_continuous hcont_sub
  rw [Metric.uniformContinuousOn_iff] at hunif_F
  intro ⟨t₀, y₁⟩ ⟨ht₀, hy₁⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hc0_unif : ∀ η > 0, ∀ᶠ t in 𝓝[Icc (0 : ℝ) h₀] t₀, ∀ y ∈ closedBall y₀ (3 * r / 8),
      ‖F t y - F t₀ y‖ ≤ η := by
    intro η hη
    obtain ⟨δu, hδu_pos, hδu⟩ := hunif_F η hη
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δu, hδu_pos, fun t ht_dist ht_mem y hy => ?_⟩
    have hd : dist (t, y) (t₀, y) < δu := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact ht_dist
    have hdist := hδu (t, y) ⟨ht_mem, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd
    simpa [dist_eq_norm] using hdist.le
  have ht_unif := uniform_iteratedFDeriv_tendsto k ht₀ (r := r / 4) (R := r / 2)
    (by linarith)
    (fun t ht => (hcd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono (ball_subset_ball (by linarith)))
    (by
      have hmid : (r / 4 + r / 2) / 2 = 3 * r / 8 := by ring
      simpa [hmid] using hc0_unif)
    hM_nn
    (by
      have hmid : (r / 4 + r / 2) / 2 = 3 * r / 8 := by ring
      simpa [hmid] using hM)
    (ε / 2) (by linarith)
  have hy_cont : ContinuousAt (iteratedFDeriv ℝ k (F t₀)) y₁ := by
    have hcd_t₀ : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F t₀) y₁ :=
      (hcd t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).contDiffAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hy₁))
    exact (hcd_t₀.iteratedFDeriv_right (m := 0) (by simpa using natCast_le_infty k)).continuousAt
  have hy_ev : ∀ᶠ y in 𝓝 y₁, ‖iteratedFDeriv ℝ k (F t₀) y - iteratedFDeriv ℝ k (F t₀) y₁‖ < ε / 2 := by
    have h := Metric.tendsto_nhds.mp hy_cont.tendsto (ε / 2) (by linarith)
    exact h.mono fun y hy => by simpa [dist_eq_norm] using hy
  rw [nhdsWithin_prod_eq]
  have hy_ev_w : ∀ᶠ y in 𝓝[closedBall y₀ (r / 4)] y₁,
      y ∈ closedBall y₀ (r / 4) ∧ ‖iteratedFDeriv ℝ k (F t₀) y - iteratedFDeriv ℝ k (F t₀) y₁‖ < ε / 2 :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds hy_ev)
  filter_upwards [Filter.Eventually.prod_mk ht_unif hy_ev_w] with ⟨t, y⟩ ⟨ht_b, hy_mem, hy_b⟩
  rw [dist_eq_norm]
  calc ‖iteratedFDeriv ℝ k (F t) y - iteratedFDeriv ℝ k (F t₀) y₁‖
      = ‖(iteratedFDeriv ℝ k (F t) y - iteratedFDeriv ℝ k (F t₀) y) +
          (iteratedFDeriv ℝ k (F t₀) y - iteratedFDeriv ℝ k (F t₀) y₁)‖ := by congr 1; abel
    _ ≤ ‖iteratedFDeriv ℝ k (F t) y - iteratedFDeriv ℝ k (F t₀) y‖ +
        ‖iteratedFDeriv ℝ k (F t₀) y - iteratedFDeriv ℝ k (F t₀) y₁‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (ht_b y hy_mem) hy_b
    _ = ε := add_halves ε

end EuclideanHelpers

section TimeAverage

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Part 1: Differentiation Under the Integral Sign to Arbitrary Order `k : ℕ` -/

omit [NormedSpace ℝ E] in
/-- Continuity of `y ↦ h⁻¹ • ∫ s in 0..h, Φ s y` from joint continuity on `Icc 0 h ×ˢ closedBall y₀ ρ`. -/
lemma continuousOn_param_intervalIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [ProperSpace E]
    {Φ : ℝ → E → F} {y₀ : E} {h ρ : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 h ×ˢ closedBall y₀ ρ)) :
    ContinuousOn (fun y => h⁻¹ • ∫ s in (0 : ℝ)..h, Φ s y) (ball y₀ ρ) := by
  have hcomp : IsCompact (Icc (0 : ℝ) h ×ˢ closedBall y₀ ρ) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ ρ)
  have hunif := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hcont)
  refine continuousOn_const.smul fun y hy => ?_
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * h)) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun z hz_dist hz_ball => ?_⟩
  have hIy : IntervalIntegrable (fun s => Φ s y) volume 0 h :=
    (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
      ⟨hs, ball_subset_closedBall hy⟩).intervalIntegrable_of_Icc hh.le
  have hIz : IntervalIntegrable (fun s => Φ s z) volume 0 h :=
    (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
      ⟨hs, ball_subset_closedBall hz_ball⟩).intervalIntegrable_of_Icc hh.le
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hIz hIy]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) h, ‖Φ s z - Φ s y‖ ≤ ε / (2 * h) := by
    intro s hs
    rw [Set.uIoc_of_le hh.le] at hs
    have hd : dist (s, z) (s, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hz_dist
    have h1 := hδ (s, z) ⟨⟨hs.1.le, hs.2⟩, ball_subset_closedBall hz_ball⟩
      (s, y) ⟨⟨hs.1.le, hs.2⟩, ball_subset_closedBall hy⟩ hd
    rw [dist_eq_norm] at h1
    exact h1.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hh] at hint
  have hlt : ε / (2 * h) * h < ε := by
    have : ε / (2 * h) * h = ε / 2 := by field_simp [hh.ne']
    linarith
  exact lt_of_le_of_lt hint hlt

/-- First Fréchet derivative under the parametric interval integral. -/
lemma hasFDerivAt_param_intervalIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {Φ : ℝ → E → F} {y₀ : E} {h ρ : ℝ} (hh : 0 < h)
    (hcd : ∀ s ∈ Icc 0 h, ContDiffOn ℝ (∞ : WithTop ℕ∞) (Φ s) (ball y₀ (2 * ρ)))
    (hcont0 : ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 h ×ˢ closedBall y₀ ρ))
    (hcont1 : ContinuousOn (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (Icc 0 h ×ˢ closedBall y₀ ρ))
    {M : ℝ} (hM : ∀ s ∈ Icc 0 h, ∀ y ∈ closedBall y₀ ρ, ‖fderiv ℝ (Φ s) y‖ ≤ M)
    {y : E} (hy : y ∈ ball y₀ ρ) :
    HasFDerivAt (fun z => h⁻¹ • ∫ s in (0 : ℝ)..h, Φ s z)
      (h⁻¹ • ∫ s in (0 : ℝ)..h, fderiv ℝ (Φ s) y) y := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) h)
  have hrew : (fun z => ∫ s in (0 : ℝ)..h, Φ s z) = fun z => ∫ s, Φ s z ∂μ := by
    ext z; exact intervalIntegral.integral_of_le hh.le
  have hrew' : (∫ s in (0 : ℝ)..h, fderiv ℝ (Φ s) y) = ∫ s, fderiv ℝ (Φ s) y ∂μ :=
    intervalIntegral.integral_of_le hh.le
  have hmeas0 : ∀ z ∈ ball y₀ ρ, AEStronglyMeasurable (fun s => Φ s z) μ := by
    intro z hz
    have hc : ContinuousOn (fun s => Φ s z) (Ioc 0 h) :=
      (hcont0.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
        ⟨⟨hs.1.le, hs.2⟩, ball_subset_closedBall hz⟩)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hint0 : Integrable (fun s => Φ s y) μ := by
    have hc : ContinuousOn (fun s => Φ s y) (Icc 0 h) :=
      hcont0.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, ball_subset_closedBall hy⟩
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmeas1 : AEStronglyMeasurable (fun s => fderiv ℝ (Φ s) y) μ := by
    have hc : ContinuousOn (fun s => fderiv ℝ (Φ s) y) (Ioc 0 h) :=
      hcont1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
        ⟨⟨hs.1.le, hs.2⟩, ball_subset_closedBall hy⟩
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hbound_ae : ∀ᵐ s ∂μ, ∀ z ∈ ball y₀ ρ, ‖fderiv ℝ (Φ s) z‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs z hz => hM s ⟨hs.1.le, hs.2⟩ z (ball_subset_closedBall hz)
  have hint_bound : Integrable (fun _ : ℝ => M) μ := integrableOn_const (by simp)
  have hdiff_ae : ∀ᵐ s ∂μ, ∀ z ∈ ball y₀ ρ, HasFDerivAt (fun w => Φ s w) (fderiv ℝ (Φ s) z) z := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs z hz => by
      have hρ_pos : 0 < ρ := by
        have h1 : 0 ≤ dist y y₀ := dist_nonneg
        have h2 : dist y y₀ < ρ := mem_ball.mp hy
        linarith
      exact (((hcd s ⟨hs.1.le, hs.2⟩).contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).differentiableAt (by simp)).hasFDerivAt
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun z s => Φ s z) (F' := fun z s => fderiv ℝ (Φ s) z) (bound := fun _ => M)
    (isOpen_ball.mem_nhds hy)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hmeas0)
    hint0 hmeas1 hbound_ae hint_bound hdiff_ae
  rw [← hrew, ← hrew'] at hmain
  exact hmain.const_smul h⁻¹

/-- Parametric interval integral of a smooth family with bounded, jointly continuous spatial
derivatives of all orders is `ContDiffOn ℝ (k : WithTop ℕ∞)` on `ball y₀ ρ` for every `k : ℕ`. -/
lemma contDiffOn_param_intervalIntegral_nat {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [ProperSpace E]
    (k : ℕ) {Φ : ℝ → E → F} {y₀ : E} {h ρ : ℝ} (hh : 0 < h) (_hρ : 0 < ρ)
    (hcd : ∀ s ∈ Icc 0 h, ContDiffOn ℝ (∞ : WithTop ℕ∞) (Φ s) (ball y₀ (2 * ρ)))
    (hbound : ∀ j ≤ k, ∃ M : ℝ, ∀ s ∈ Icc 0 h, ∀ y ∈ closedBall y₀ ρ, ‖iteratedFDeriv ℝ j (Φ s) y‖ ≤ M)
    (hcont : ∀ j ≤ k, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (Φ p.1) p.2)
      (Icc 0 h ×ˢ closedBall y₀ ρ)) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun y => h⁻¹ • ∫ s in (0 : ℝ)..h, Φ s y) (ball y₀ ρ) := by
  induction k generalizing F Φ with
  | zero =>
    change ContDiffOn ℝ 0 _ _
    rw [contDiffOn_zero]
    have hcont0 : ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 h ×ˢ closedBall y₀ ρ) := by
      have hc := hcont 0 (le_refl 0)
      have heq : (fun p : ℝ × E => Φ p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ E F) ∘ (fun p : ℝ × E => iteratedFDeriv ℝ 0 (Φ p.1) p.2) := by
        ext p; simp [continuousMultilinearCurryFin0]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn hc
    exact continuousOn_param_intervalIntegral hh hcont0
  | succ k ih =>
    -- Prove `ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)` at every `y ∈ ball y₀ ρ`
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffAt_succ_iff_hasFDerivAt]
    have hcont0 : ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 h ×ˢ closedBall y₀ ρ) := by
      have hc := hcont 0 (Nat.zero_le _)
      have heq : (fun p : ℝ × E => Φ p.1 p.2) =
          (continuousMultilinearCurryFin0 ℝ E F) ∘ (fun p : ℝ × E => iteratedFDeriv ℝ 0 (Φ p.1) p.2) := by
        ext p; simp [continuousMultilinearCurryFin0]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn hc
    have hcont1 : ContinuousOn (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (Icc 0 h ×ˢ closedBall y₀ ρ) := by
      have hc := hcont 1 (Nat.succ_le_succ (Nat.zero_le k))
      have heq : (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ E F) ∘ (fun p : ℝ × E => iteratedFDeriv ℝ 1 (Φ p.1) p.2) := by
        ext p v
        simp [continuousMultilinearCurryFin1, iteratedFDeriv_one_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hc
    obtain ⟨M1, hM1⟩ := hbound 1 (Nat.succ_le_succ (Nat.zero_le k))
    have hM1_fd : ∀ s ∈ Icc 0 h, ∀ z ∈ closedBall y₀ ρ, ‖fderiv ℝ (Φ s) z‖ ≤ M1 := by
      intro s hs z hz
      rw [← norm_iteratedFDeriv_one]
      exact hM1 s hs z hz
    refine ⟨fun z => h⁻¹ • ∫ s in (0 : ℝ)..h, fderiv ℝ (Φ s) z, ?_, ?_⟩
    · refine ⟨ball y₀ ρ, isOpen_ball.mem_nhds hy, fun z hz => ?_⟩
      exact hasFDerivAt_param_intervalIntegral hh hcd hcont0 hcont1 hM1_fd hz
    · -- Apply IH to `Φ' s := fderiv ℝ (Φ s)`
      have hcd' : ∀ s ∈ Icc 0 h, ContDiffOn ℝ (∞ : WithTop ℕ∞) (fderiv ℝ (Φ s)) (ball y₀ (2 * ρ)) := by
        intro s hs z hz
        exact (((hcd s hs).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
      have hbound' : ∀ j ≤ k, ∃ M : ℝ, ∀ s ∈ Icc 0 h, ∀ z ∈ closedBall y₀ ρ,
          ‖iteratedFDeriv ℝ j (fderiv ℝ (Φ s)) z‖ ≤ M := by
        intro j hj
        obtain ⟨M, hM⟩ := hbound (j + 1) (Nat.succ_le_succ hj)
        refine ⟨M, fun s hs z hz => ?_⟩
        rw [norm_iteratedFDeriv_fderiv]
        exact hM s hs z hz
      have hcont' : ∀ j ≤ k, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (fderiv ℝ (Φ p.1)) p.2)
          (Icc 0 h ×ˢ closedBall y₀ ρ) := by
        intro j hj
        have hc := hcont (j + 1) (Nat.succ_le_succ hj)
        let e := continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (j + 1) => E) F
        have heq : (fun p : ℝ × E => iteratedFDeriv ℝ j (fderiv ℝ (Φ p.1)) p.2) =
            e ∘ (fun p : ℝ × E => iteratedFDeriv ℝ (j + 1) (Φ p.1) p.2) := by
          ext p m v
          simp only [Function.comp_apply, e, continuousMultilinearCurryRightEquiv_apply]
          have h := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := Φ p.1) (x := p.2) (Fin.snoc m v)
          simpa using h.symm
        rw [heq]
        exact e.continuous.comp_continuousOn hc
      exact (ih hcd' hbound' hcont').contDiffAt (isOpen_ball.mem_nhds hy)

/-! ### Part 2: Invertibility of `D Φ_h (y₀)` and Local Smooth Velocity Field -/

/-- A continuous linear endomorphism on a finite-dimensional real normed space within operator norm
`< 1` of the identity is a continuous linear equivalence. -/
lemma exists_cle_of_norm_sub_id_lt_one [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : ‖A - ContinuousLinearMap.id ℝ E‖ < 1) :
    ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = A := by
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 : ‖v‖ = ‖(A - ContinuousLinearMap.id ℝ E) v‖ := by
      simp [hv]
    have h2 : ‖(A - ContinuousLinearMap.id ℝ E) v‖ ≤ ‖A - ContinuousLinearMap.id ℝ E‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    nlinarith
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- Main theorem of Module 2 (Bochner–Montgomery time-averaging trick):
for any local continuous 1-parameter flow of smooth maps `F : ℝ → E → E` on a ball around `y₀`
in finite-dimensional `E`, there exists a `C^∞` local velocity field `v : E → E` near `y₀` such that
`HasDerivAt (fun t => F t y) (v y) 0` for all `y` in a neighborhood of `y₀`. -/
theorem exists_local_smooth_velocity [FiniteDimensional ℝ E] [HasContDiffBump E]
    {F : ℝ → E → E} {y₀ : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r)
    (hcont : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (-3 * δ) (3 * δ) ×ˢ closedBall y₀ (2 * r)))
    (hcd : ∀ t ∈ Icc (-3 * δ) (3 * δ), ContDiffOn ℝ (∞ : WithTop ℕ∞) (F t) (ball y₀ (2 * r)))
    (hzero : ∀ y ∈ closedBall y₀ (2 * r), F 0 y = y)
    (hstay_big : ∀ t ∈ Icc (-2 * δ) (2 * δ), ∀ y ∈ closedBall y₀ r, F t y ∈ ball y₀ (3 * r / 2))
    (hgroup : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, ∀ y ∈ closedBall y₀ r, F (s + t) y = F s (F t y)) :
    ∃ v : E → E, ContDiffAt ℝ (∞ : WithTop ℕ∞) v y₀ ∧
      ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun t : ℝ => F t y) (v y) 0 := by
  -- Step 1: Choose `h₁ ∈ (0, δ / 2]` so `F t y ∈ ball y₀ r` for `t ∈ [0, h₁]` and `y ∈ closedBall y₀ (r / 2)`
  have hcomp_big : IsCompact (Icc (-3 * δ) (3 * δ) ×ˢ closedBall y₀ (2 * r)) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ (2 * r))
  have hunif_F := Metric.uniformContinuousOn_iff.mp (hcomp_big.uniformContinuousOn_of_continuous hcont)
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hunif_F (r / 4) (by linarith)
  let h₁ : ℝ := min (δ / 2) (η₀ / 2)
  have hh₁_pos : 0 < h₁ := by positivity
  have hh₁_le_δ : h₁ ≤ δ := le_trans (min_le_left _ _) (by linarith)
  have hstay_h₁ : ∀ t ∈ Icc (0 : ℝ) h₁, ∀ y ∈ closedBall y₀ (r / 2), F t y ∈ ball y₀ r := by
    intro t ht y hy
    have hd : dist (t, y) (0, y) < η₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h1 := hη₀ (t, y) ⟨⟨by linarith [ht.1], by linarith [ht.2, hh₁_le_δ]⟩,
      closedBall_subset_closedBall (by linarith) hy⟩
      (0, y) ⟨⟨by linarith, by linarith⟩, closedBall_subset_closedBall (by linarith) hy⟩ hd
    rw [hzero y (closedBall_subset_closedBall (by linarith) hy)] at h1
    rw [mem_ball]
    calc dist (F t y) y₀ ≤ dist (F t y) y + dist y y₀ := dist_triangle _ _ _
      _ < r / 4 + r / 2 := add_lt_add_of_lt_of_le h1 (mem_closedBall.mp hy)
      _ < r := by linarith
  -- Step 2: Get continuity of `s ↦ fderiv ℝ (F s) y₀` on `Icc 0 h₁`, and choose `h ∈ (0, h₁]`
  -- so `‖fderiv ℝ (F s) y₀ - id‖ ≤ 1 / 2` for all `s ∈ Icc 0 h`.
  have hreg1 := local_flow_iteratedFDeriv_bound_and_cont hδ hr hh₁_pos hh₁_le_δ
    hcont hcd hzero hstay_big hgroup hstay_h₁ 1
  have hcont_fd0 : ContinuousOn (fun s : ℝ => fderiv ℝ (F s) y₀) (Icc 0 h₁) := by
    have hmap : ContinuousOn (fun s : ℝ => (s, y₀)) (Icc 0 h₁) := continuousOn_id.prodMk continuousOn_const
    have hc1 := hreg1.2.comp hmap fun s hs => ⟨hs, mem_closedBall_self (by linarith)⟩
    have heq : (fun s : ℝ => fderiv ℝ (F s) y₀) =
        (continuousMultilinearCurryFin1 ℝ E E) ∘ (fun s : ℝ => iteratedFDeriv ℝ 1 (F s) y₀) := by
      ext s w; simp [continuousMultilinearCurryFin1, iteratedFDeriv_one_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn hc1
  have hfd_zero : fderiv ℝ (F 0) y₀ = ContinuousLinearMap.id ℝ E := by
    have hev : F 0 =ᶠ[𝓝 y₀] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : (0 : ℝ) < 2 * r))] with z hz
      exact hzero z (ball_subset_closedBall hz)
    rw [hev.fderiv_eq]
    exact fderiv_id
  have hlim_fd := Metric.tendsto_nhds.mp (hcont_fd0 0 ⟨le_refl 0, hh₁_pos.le⟩) (1 / 2) (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_fd
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hlim_fd
  let h : ℝ := min h₁ (η₁ / 2)
  have hh_pos : 0 < h := by positivity
  have hh_le_h₁ : h ≤ h₁ := min_le_left _ _
  have hh_le_δ : h ≤ δ := le_trans hh_le_h₁ hh₁_le_δ
  have hstay_h : ∀ t ∈ Icc (0 : ℝ) h, ∀ y ∈ closedBall y₀ (r / 2), F t y ∈ ball y₀ r :=
    fun t ht y hy => hstay_h₁ t ⟨ht.1, le_trans ht.2 hh_le_h₁⟩ y hy
  have hfd_close : ∀ s ∈ Icc (0 : ℝ) h, ‖fderiv ℝ (F s) y₀ - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    intro s hs
    have hs_dist : dist s 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h1 := hη₁ hs_dist ⟨hs.1, le_trans hs.2 hh_le_h₁⟩
    dsimp only at h1
    rw [hfd_zero, dist_eq_norm] at h1
    exact h1.le
  -- Step 3: Define `Φ_h y := h⁻¹ • ∫ s in 0..h, F s y`, prove `ContDiffOn ℝ ∞ Φ_h (ball y₀ (r / 4))`
  let Φ_h : E → E := fun y => h⁻¹ • ∫ s in (0 : ℝ)..h, F s y
  have hreg_all : ∀ k : ℕ,
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 h, ∀ y ∈ closedBall y₀ (r / 4), ‖iteratedFDeriv ℝ k (F t) y‖ ≤ M) ∧
      ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ k (F p.1) p.2) (Icc 0 h ×ˢ closedBall y₀ (r / 4)) :=
    fun k => local_flow_iteratedFDeriv_bound_and_cont hδ hr hh_pos hh_le_δ
      hcont hcd hzero hstay_big hgroup hstay_h k
  have hΦ_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) Φ_h (ball y₀ (r / 4)) := by
    rw [contDiffOn_infty]
    intro k
    refine contDiffOn_param_intervalIntegral_nat k hh_pos (by linarith)
      (fun s hs => (hcd s ⟨by linarith [hs.1], by linarith [hs.2, hh_le_δ]⟩).mono (ball_subset_ball (by linarith)))
      (fun j _ => let ⟨M, _, hM⟩ := (hreg_all j).1; ⟨M, hM⟩)
      (fun j _ => (hreg_all j).2)
  have hΦ_cdAt : ContDiffAt ℝ (∞ : WithTop ℕ∞) Φ_h y₀ :=
    hΦ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
  -- Compute `HasFDerivAt Φ_h (h⁻¹ • ∫ s in 0..h, fderiv ℝ (F s) y₀) y₀`
  have hΦ_fd : HasFDerivAt Φ_h (h⁻¹ • ∫ s in (0 : ℝ)..h, fderiv ℝ (F s) y₀) y₀ := by
    have hcont0 : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 h ×ˢ closedBall y₀ (r / 4)) :=
      hcont.mono (Set.prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, hh_le_δ]⟩)
        (closedBall_subset_closedBall (by linarith)))
    have hcont1 : ContinuousOn (fun p : ℝ × E => fderiv ℝ (F p.1) p.2) (Icc 0 h ×ˢ closedBall y₀ (r / 4)) := by
      have hc := (hreg_all 1).2
      have heq : (fun p : ℝ × E => fderiv ℝ (F p.1) p.2) =
          (continuousMultilinearCurryFin1 ℝ E E) ∘ (fun p : ℝ × E => iteratedFDeriv ℝ 1 (F p.1) p.2) := by
        ext p w; simp [continuousMultilinearCurryFin1, iteratedFDeriv_one_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn hc
    obtain ⟨M1, _, hM1⟩ := (hreg_all 1).1
    refine hasFDerivAt_param_intervalIntegral hh_pos
      (fun s hs => (hcd s ⟨by linarith [hs.1], by linarith [hs.2, hh_le_δ]⟩).mono (ball_subset_ball (by linarith)))
      hcont0 hcont1 (fun s hs z hz => by rw [← norm_iteratedFDeriv_one]; exact hM1 s hs z hz)
      (mem_ball_self (by linarith))
  -- Step 4: Show `D Φ_h (y₀)` is within `1 / 2` of `id`, hence invertible, and build local inverse `g`
  let A : E →L[ℝ] E := h⁻¹ • ∫ s in (0 : ℝ)..h, fderiv ℝ (F s) y₀
  have hA_close : ‖A - ContinuousLinearMap.id ℝ E‖ < 1 := by
    have hcont_sub : ContinuousOn (fun s : ℝ => fderiv ℝ (F s) y₀ - ContinuousLinearMap.id ℝ E) (Icc 0 h) :=
      (hcont_fd0.mono fun s hs => ⟨hs.1, le_trans hs.2 hh_le_h₁⟩).sub continuousOn_const
    have hint_fd : IntervalIntegrable (fun s : ℝ => fderiv ℝ (F s) y₀) volume 0 h :=
      (hcont_fd0.mono fun s hs => ⟨hs.1, le_trans hs.2 hh_le_h₁⟩).intervalIntegrable_of_Icc hh_pos.le
    have hsub_eq : A - ContinuousLinearMap.id ℝ E =
        h⁻¹ • ∫ s in (0 : ℝ)..h, (fderiv ℝ (F s) y₀ - ContinuousLinearMap.id ℝ E) := by
      rw [intervalIntegral.integral_sub hint_fd intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h) (C := 1 / 2)
      fun s hs => by
        rw [Set.uIoc_of_le hh_pos.le] at hs
        exact hfd_close s ⟨hs.1.le, hs.2⟩
    rw [sub_zero, abs_of_pos hh_pos] at hint_le
    calc h⁻¹ * ‖∫ s in (0 : ℝ)..h, (fderiv ℝ (F s) y₀ - ContinuousLinearMap.id ℝ E)‖
        ≤ h⁻¹ * (1 / 2 * h) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh_pos.le)
      _ = 1 / 2 := by field_simp [hh_pos.ne']
      _ < 1 := by norm_num
  obtain ⟨L, hL⟩ := exists_cle_of_norm_sub_id_lt_one A hA_close
  have hΦ_fdL : HasFDerivAt Φ_h (L : E →L[ℝ] E) y₀ := by rwa [hL]
  let g : E → E := hΦ_cdAt.localInverse hΦ_fdL (by simp)
  have hg_cdAt : ContDiffAt ℝ (∞ : WithTop ℕ∞) g (Φ_h y₀) :=
    hΦ_cdAt.to_localInverse hΦ_fdL (by simp)
  have hg_left : ∀ᶠ z in 𝓝 y₀, g (Φ_h z) = z := by
    have hstrict := hΦ_cdAt.hasStrictFDerivAt' hΦ_fdL (by simp)
    exact hstrict.eventually_left_inverse
  -- Step 5: Define `v y := fderiv ℝ g (Φ_h y) (h⁻¹ • (F h y - y))` and prove `C^∞` and `HasDerivAt`
  let v : E → E := fun y => fderiv ℝ g (Φ_h y) (h⁻¹ • (F h y - y))
  have hv_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) v y₀ := by
    have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ g) (Φ_h y₀) :=
      hg_cdAt.fderiv_right (m := ∞) (by simp)
    have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y => fderiv ℝ g (Φ_h y)) y₀ :=
      h1.comp y₀ hΦ_cdAt
    have hFh_cd : ContDiffAt ℝ (∞ : WithTop ℕ∞) (F h) y₀ :=
      (hcd h ⟨by linarith, by linarith⟩).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
    have h3 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y => h⁻¹ • (F h y - y)) y₀ :=
      (hFh_cd.sub contDiffAt_id).const_smul h⁻¹
    exact h2.clm_apply h3
  refine ⟨v, hv_cd, ?_⟩
  -- Pick neighborhood of `y₀` where `g (Φ_h z) = z`, `g` is differentiable at `Φ_h z`, and `F t y` stays in it
  have hg_diff_ev : ∀ᶠ w in 𝓝 (Φ_h y₀), DifferentiableAt ℝ g w := by
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) g (Φ_h y₀) := hg_cdAt.of_le (by simp)
    exact (hcd1.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have hgood_z : ∀ᶠ z in 𝓝 y₀, g (Φ_h z) = z ∧ DifferentiableAt ℝ g (Φ_h z) :=
    hg_left.and (hΦ_cdAt.continuousAt.eventually hg_diff_ev)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hgood_z
  let ρ₁ : ℝ := min ρ (r / 2)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  -- By continuity of `F` at `(0, y₀)`, choose `ρ₂ ∈ (0, ρ₁)` and `τ ∈ (0, h)` such that
  -- `|t| < τ` and `y ∈ ball y₀ ρ₂` implies `F t y ∈ ball y₀ ρ₁`
  have hcont_0 : ContinuousAt (fun p : ℝ × E => F p.1 p.2) (0, y₀) := by
    refine hcont.continuousAt ?_
    exact Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_ball_self (by linarith)⟩)
      (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  have hstay_small : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), F p.1 p.2 ∈ ball y₀ ρ₁ := by
    have h1 : ball y₀ ρ₁ ∈ 𝓝 (F 0 y₀) := by
      rw [hzero y₀ (mem_closedBall_self (by linarith))]
      exact isOpen_ball.mem_nhds (mem_ball_self hρ₁_pos)
    exact hcont_0.eventually h1
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hstay_small
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hstay_small
  obtain ⟨τ₀, hτ₀_pos, hτ₀_sub⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.eventually_nhds_iff.mp hQ
  let τ : ℝ := min (min τ₀ h) (δ / 2)
  have hτ_pos : 0 < τ := by positivity
  let ρ' : ℝ := min ρ₂ (min ρ₁ (r / 4))
  have hρ'_pos : 0 < ρ' := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨ρ', hρ'_pos, fun y hy => ?_⟩
  have hy_r : y ∈ closedBall y₀ r := by
    rw [mem_closedBall]
    exact le_trans (lt_of_lt_of_le hy (min_le_right _ _)).le (le_trans (min_le_right _ _) (by linarith))
  have hy_Q : Q y := hρ₂_sub (lt_of_lt_of_le hy (min_le_left _ _))
  have hy_ρ : dist y y₀ < ρ := lt_of_lt_of_le hy (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hdiff_gy : DifferentiableAt ℝ g (Φ_h y) := (hρ_sub hy_ρ).2
  -- Show `F t y = g (h⁻¹ • ∫ u in t..(t + h), F u y)` for `|t| < τ`
  let G : ℝ → E := fun t => h⁻¹ • ∫ u in t..(t + h), F u y
  have hFG_eq : (fun t : ℝ => F t y) =ᶠ[𝓝 0] (fun t : ℝ => g (G t)) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨τ, hτ_pos, fun t ht => ?_⟩
    have ht_τ₀ : dist t 0 < τ₀ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht_δ : t ∈ Icc (-δ) δ := by
      rw [Real.dist_eq, sub_zero, abs_lt] at ht
      have hτ_le : τ ≤ δ / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hFty_ball : F t y ∈ ball y₀ ρ₁ := hPQ (hτ₀_sub ht_τ₀) hy_Q
    have hFty_ρ : dist (F t y) y₀ < ρ := lt_of_lt_of_le (mem_ball.mp hFty_ball) (min_le_left _ _)
    have hleft_t : g (Φ_h (F t y)) = F t y := (hρ_sub hFty_ρ).1
    have hPhi_eq : Φ_h (F t y) = G t := by
      simp only [Φ_h, G]
      congr 1
      have hcongr : ∫ s in (0 : ℝ)..h, F s (F t y) = ∫ s in (0 : ℝ)..h, F (s + t) y := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hh_pos.le] at hs
        have hs_δ : s ∈ Icc (-δ) δ := ⟨by linarith [hs.1], le_trans hs.2 hh_le_δ⟩
        exact (hgroup s hs_δ t ht_δ y hy_r).symm
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun u => F u y) t, zero_add, add_comm h t]
    rw [← hPhi_eq, hleft_t]
  -- Differentiate `G` at `0` using FTC
  have hcont_Fu : ContinuousOn (fun u : ℝ => F u y) (Icc (-δ) (2 * δ)) := by
    have hmap : ContinuousOn (fun u : ℝ => (u, y)) (Icc (-δ) (2 * δ)) := continuousOn_id.prodMk continuousOn_const
    exact hcont.comp hmap fun u hu => ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
      closedBall_subset_closedBall (by linarith) hy_r⟩
  have hG_deriv : HasDerivAt G (h⁻¹ • (F h y - y)) 0 := by
    have hsplit : (fun t : ℝ => ∫ u in t..(t + h), F u y) =ᶠ[𝓝 0]
        (fun t : ℝ => (∫ u in (0 : ℝ)..(t + h), F u y) - (∫ u in (0 : ℝ)..t, F u y)) := by
      rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
      refine ⟨δ / 2, by linarith, fun t ht => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_lt] at ht
      have hint1 : IntervalIntegrable (fun u => F u y) volume 0 t :=
        (hcont_Fu.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun u => F u y) volume t (t + h) :=
        (hcont_Fu.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      exact eq_sub_of_add_eq' hadd
    have hsm : ∀ a ∈ Ioo (-δ) (2 * δ), StronglyMeasurableAtFilter (fun u => F u y) (𝓝 a) volume :=
      fun a ha => (hcont_Fu.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo a ha
    have hd_right_h : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..(t + h), F u y) (F h y) 0 := by
      have hint0h : IntervalIntegrable (fun u => F u y) volume 0 h :=
        (hcont_Fu.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).intervalIntegrable
      have hca_h : ContinuousAt (fun u => F u y) h :=
        hcont_Fu.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hd0 : HasDerivAt (fun w : ℝ => ∫ u in (0 : ℝ)..w, F u y) (F h y) (0 + h) := by
        simpa [zero_add] using intervalIntegral.integral_hasDerivAt_right hint0h
          (hsm h ⟨by linarith, by linarith⟩) hca_h
      have hlin : HasDerivAt (fun t : ℝ => t + h) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).add_const h
      have hcomp := hd0.scomp 0 hlin
      simpa [Function.comp_def] using hcomp
    have hd_right_0 : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, F u y) (F 0 y) 0 := by
      have hint00 : IntervalIntegrable (fun u => F u y) volume 0 0 := IntervalIntegrable.refl
      have hca_0 : ContinuousAt (fun u => F u y) 0 :=
        hcont_Fu.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      exact intervalIntegral.integral_hasDerivAt_right hint00 (hsm 0 ⟨by linarith, by linarith⟩) hca_0
    have hd_sub := (hd_right_h.sub hd_right_0).congr_of_eventuallyEq hsplit
    rw [hzero y (closedBall_subset_closedBall (by linarith) hy_r)] at hd_sub
    exact hd_sub.const_smul h⁻¹
  have hG0 : G 0 = Φ_h y := by simp [G, Φ_h]
  have hgG_deriv : HasDerivAt (fun t : ℝ => g (G t)) (v y) 0 := by
    have h1 := hdiff_gy.hasFDerivAt
    rw [← hG0] at h1
    have hcomp := h1.comp_hasDerivAt 0 hG_deriv
    simpa [v, hG0, Function.comp_def] using hcomp
  exact hgG_deriv.congr_of_eventuallyEq hFG_eq

end TimeAverage

/-- Main theorem for MO512153: every continuous one-parameter group of smooth diffeomorphisms
on a compact smooth manifold is the flow of a smooth vector field. -/
theorem main_proof :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    ∀ φ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞,
      ((φ 0 = Diffeomorph.refl (𝓡 n) M ∞ ∧
        (∀ s t : ℝ, φ (s + t) = (φ t).trans (φ s)) ∧
        Continuous (fun t : ℝ => (⟨φ t, (φ t).continuous⟩ : ContinuousMap M M))) →
        ∃ V : (x : M) → TangentSpace (𝓡 n) x,
          ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) ∧
          ∀ x : M, IsMIntegralCurve (fun t : ℝ => φ t x) V) := by
  intro n M _ _ _ _ _ _ φ ⟨h0, hadd, hcont⟩
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let E := EuclideanSpace ℝ (Fin n)
  -- Basic algebraic and joint continuity properties of `φ`
  have hφ0 : ∀ x : M, φ 0 x = x := fun x => by
    rw [h0]; rfl
  have hφadd : ∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ s (φ t x) := fun s t x => by
    rw [hadd s t]; rfl
  have hjoint : Continuous (fun p : ℝ × M => φ p.1 p.2) :=
    continuous_eval.comp (hcont.prodMap continuous_id)
  -- Core local claim around every `x₀ : M`:
  -- there exists a `C^∞` local velocity `v : E → E` in `extChartAt (𝓡 n) x₀`
  -- generating `HasDerivAt (fun t => extChartAt (𝓡 n) x₀ (φ t x)) (v (extChartAt (𝓡 n) x₀ x)) 0`
  -- for all `x` in a neighborhood of `x₀`.
  have hlocal : ∀ x₀ : M, ∃ v : E → E,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) v (extChartAt (𝓡 n) x₀ x₀) ∧
      ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun t : ℝ => extChartAt (𝓡 n) x₀ (φ t x))
        (v (extChartAt (𝓡 n) x₀ x)) 0 := by
    intro x₀
    let e := extChartAt (𝓡 n) x₀
    let y₀ : E := e x₀
    have he_src : IsOpen e.source := isOpen_extChartAt_source x₀
    have he_tgt : IsOpen e.target := isOpen_extChartAt_target x₀
    have hy₀_tgt : y₀ ∈ e.target := mem_extChartAt_target x₀
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp he_tgt y₀ hy₀_tgt
    -- Local map `(t, y) ↦ φ t (e.symm y)` is continuous at `(0, y₀)` with value `x₀ ∈ e.source`
    have hcont_symm : ContinuousAt e.symm y₀ := continuousAt_extChartAt_symm x₀
    have hφ_symm_cont : ContinuousAt (fun p : ℝ × E => φ p.1 (e.symm p.2)) (0, y₀) := by
      have h2 : ContinuousAt (fun p : ℝ × E => e.symm p.2) (0, y₀) :=
        ContinuousAt.comp (g := e.symm) (f := Prod.snd) (x := (0, y₀)) hcont_symm continuousAt_snd
      exact hjoint.continuousAt.comp (continuousAt_fst.prodMk h2)
    have hmem_src : ∀ᶠ p : ℝ × E in 𝓝 (0, y₀), φ p.1 (e.symm p.2) ∈ e.source := by
      have hval : φ 0 (e.symm y₀) ∈ e.source := by
        rw [hφ0, PartialEquiv.left_inv _ (mem_extChartAt_source x₀)]
        exact mem_extChartAt_source x₀
      exact hφ_symm_cont.eventually (he_src.mem_nhds hval)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hmem_src
    obtain ⟨Pt, hPt, Py, hPy, hPtPy⟩ := hmem_src
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hPt
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hPy
    let r : ℝ := min (r₁ / 4) (r₂ / 4)
    have hr_pos : 0 < r := by positivity
    let δ₀ : ℝ := δ₁ / 4
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hcb_tgt : closedBall y₀ (2 * r) ⊆ e.target := by
      intro y hy
      apply hr₁_sub
      rw [mem_ball]
      have h1 : dist y y₀ ≤ 2 * r := mem_closedBall.mp hy
      have h2 : r ≤ r₁ / 4 := min_le_left _ _
      linarith
    have hstay_src : ∀ t ∈ Icc (-3 * δ₀) (3 * δ₀), ∀ y ∈ closedBall y₀ (2 * r),
        φ t (e.symm y) ∈ e.source := by
      intro t ht y hy
      have ht_Pt : Pt t := hδ₁_sub (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        dsimp only [δ₀] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hy_Py : Py y := hr₂_sub (by
        have h1 : dist y y₀ ≤ 2 * r := mem_closedBall.mp hy
        have h2 : r ≤ r₂ / 4 := min_le_right _ _
        linarith)
      exact hPtPy ht_Pt hy_Py
    let F : ℝ → E → E := fun t y => e (φ t (e.symm y))
    have hcont_F0 : ContinuousOn (fun p : ℝ × E => F p.1 p.2)
        (Icc (-3 * δ₀) (3 * δ₀) ×ˢ closedBall y₀ (2 * r)) := by
      have hsymm_on : ContinuousOn (fun p : ℝ × E => e.symm p.2)
          (Icc (-3 * δ₀) (3 * δ₀) ×ˢ closedBall y₀ (2 * r)) :=
        (continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun p hp => hcb_tgt hp.2
      have hφ_on : ContinuousOn (fun p : ℝ × E => φ p.1 (e.symm p.2))
          (Icc (-3 * δ₀) (3 * δ₀) ×ˢ closedBall y₀ (2 * r)) :=
        hjoint.comp_continuousOn (continuousOn_fst.prodMk hsymm_on)
      exact (continuousOn_extChartAt x₀).comp hφ_on fun p hp => hstay_src p.1 hp.1 p.2 hp.2
    have hzero_F : ∀ y ∈ closedBall y₀ (2 * r), F 0 y = y := by
      intro y hy
      simp only [F, hφ0]
      exact e.right_inv (hcb_tgt hy)
    -- Shrink `δ ∈ (0, δ₀]` by uniform continuity so `F t y ∈ ball y₀ (3 * r / 2)` for `|t| ≤ 2 * δ` and `y ∈ closedBall y₀ r`
    have hcomp0 : IsCompact (Icc (-3 * δ₀) (3 * δ₀) ×ˢ closedBall y₀ (2 * r)) :=
      isCompact_Icc.prod (isCompact_closedBall y₀ (2 * r))
    have hunif0 := Metric.uniformContinuousOn_iff.mp (hcomp0.uniformContinuousOn_of_continuous hcont_F0)
    obtain ⟨ηu, hηu_pos, hηu⟩ := hunif0 (r / 4) (by linarith)
    let δ : ℝ := min δ₀ (ηu / 4)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hcont_F : ContinuousOn (fun p : ℝ × E => F p.1 p.2)
        (Icc (-3 * δ) (3 * δ) ×ˢ closedBall y₀ (2 * r)) :=
      hcont_F0.mono (Set.prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) Subset.rfl)
    have hstay_big : ∀ t ∈ Icc (-2 * δ) (2 * δ), ∀ y ∈ closedBall y₀ r, F t y ∈ ball y₀ (3 * r / 2) := by
      intro t ht y hy
      have hd : dist (t, y) (0, y) < ηu := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_lt]
        have h1 : δ ≤ ηu / 4 := min_le_right _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := hηu (t, y) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
        closedBall_subset_closedBall (by linarith) hy⟩
        (0, y) ⟨⟨by linarith, by linarith⟩, closedBall_subset_closedBall (by linarith) hy⟩ hd
      rw [hzero_F y (closedBall_subset_closedBall (by linarith) hy)] at h1
      rw [mem_ball]
      calc dist (F t y) y₀ ≤ dist (F t y) y + dist y y₀ := dist_triangle _ _ _
        _ < r / 4 + r := add_lt_add_of_lt_of_le h1 (mem_closedBall.mp hy)
        _ < 3 * r / 2 := by linarith
    have hcd_F : ∀ t ∈ Icc (-3 * δ) (3 * δ), ContDiffOn ℝ (∞ : WithTop ℕ∞) (F t) (ball y₀ (2 * r)) := by
      intro t ht y hy
      refine ContDiffAt.contDiffWithinAt ?_
      have hy_tgt : y ∈ e.target := hcb_tgt (ball_subset_closedBall hy)
      have hx_src : e.symm y ∈ e.source := e.map_target hy_tgt
      have hφx_src : φ t (e.symm y) ∈ e.source :=
        hstay_src t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (ball_subset_closedBall hy)
      -- Use smoothness of `φ t` in the single chart `e = extChartAt (𝓡 n) x₀`
      have hcmd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (φ t) (e.symm y) := (φ t).contMDiff.contMDiffAt
      have hsymm_cmd : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ e.symm y :=
        (contMDiffOn_extChartAt_symm x₀).contMDiffAt (he_tgt.mem_nhds hy_tgt)
      have he_cmd : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ e (φ t (e.symm y)) :=
        contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡 n) x₀])
      have hcomp_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => e (φ t (e.symm z))) y :=
        he_cmd.comp y (hcmd.comp y hsymm_cmd)
      exact hcomp_cmd.contDiffAt
    have hgroup_F : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, ∀ y ∈ closedBall y₀ r, F (s + t) y = F s (F t y) := by
      intro s hs t ht y hy
      have hφty_src : φ t (e.symm y) ∈ e.source :=
        hstay_src t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (closedBall_subset_closedBall (by linarith) hy)
      simp only [F, e.left_inv hφty_src, hφadd]
    obtain ⟨v, hv_cd, hv_deriv⟩ := exists_local_smooth_velocity hδ_pos hr_pos
      hcont_F hcd_F hzero_F hstay_big hgroup_F
    refine ⟨v, hv_cd, ?_⟩
    have he_cont : ContinuousAt e x₀ := continuousAt_extChartAt x₀
    have hev_y : ∀ᶠ x in 𝓝 x₀, HasDerivAt (fun t : ℝ => F t (e x)) (v (e x)) 0 :=
      he_cont.eventually hv_deriv
    filter_upwards [he_src.mem_nhds (mem_extChartAt_source x₀), hev_y] with x hx_src hx_d
    have hinv : e.symm (e x) = x := e.left_inv hx_src
    simpa only [F, hinv] using hx_d
  -- Step 2: Define the canonical global vector field `V x := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => φ t x) 0 1`
  let V : (x : M) → TangentSpace (𝓡 n) x :=
    fun x => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => φ t x) 0 1
  -- Establish `HasMFDerivAt` at `t = 0` for every `x : M` and compute the tangent trivialization at `x₀`
  have hmfderiv_zero : ∀ x : M,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => φ t x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (V x)) := by
    intro x
    obtain ⟨v, _, hv⟩ := hlocal x
    have hdx : HasDerivAt (fun t : ℝ => extChartAt (𝓡 n) x (φ t x)) (v (extChartAt (𝓡 n) x x)) 0 :=
      hv.self_of_nhds
    have hfd : HasFDerivAt (fun t : ℝ => extChartAt (𝓡 n) x (φ t x))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (extChartAt (𝓡 n) x x))) 0 :=
      hdx.hasFDerivAt
    have hcont_orb : ContinuousAt (fun t : ℝ => φ t x) 0 :=
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hmfd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => φ t x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (extChartAt (𝓡 n) x x))) := by
      refine ⟨hcont_orb, ?_⟩
      have hrew : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 n) 0 (fun t : ℝ => φ t x) =
          fun t => extChartAt (𝓡 n) x (φ t x) := by
        ext t; simp [writtenInExtChartAt, chartAt_self_eq, hφ0]
      rw [hrew, ModelWithCorners.range_eq_univ]
      exact hfd.hasFDerivWithinAt
    have hVx : V x = v (extChartAt (𝓡 n) x x) := by
      simp only [V, hmfd.mfderiv]
      change (1 : ℝ) • v (extChartAt (𝓡 n) x x) = v (extChartAt (𝓡 n) x x)
      rw [one_smul]
    rwa [hVx]
  -- Step 3: Prove `ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => ⟨x, V x⟩)`
  have hV_smooth : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) := by
    intro x₀
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    obtain ⟨v, hv_cd, hv_deriv⟩ := hlocal x₀
    let e := extChartAt (𝓡 n) x₀
    have he_src : IsOpen e.source := isOpen_extChartAt_source x₀
    -- Show that on a neighborhood of `x₀`, the trivialization second component equals `v (e x)`
    have htriv_eq : (fun x : M => ((trivializationAt E (TangentSpace (𝓡 n)) x₀)
        (⟨x, V x⟩ : TangentBundle (𝓡 n) M)).2) =ᶠ[𝓝 x₀] (fun x : M => v (e x)) := by
      filter_upwards [he_src.mem_nhds (mem_extChartAt_source x₀), hv_deriv] with x hx_src hx_d
      rw [TangentBundle.trivializationAt_apply]
      dsimp only
      -- Both `e` and `ex := extChartAt (𝓡 n) x` contain `x`; apply chain rule to `(e ∘ ex.symm) ∘ (ex ∘ φ · x)`
      let ex := extChartAt (𝓡 n) x
      have hx_ex : x ∈ ex.source := mem_extChartAt_source x
      have htrans_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e ∘ ex.symm) (ex x) := by
        have h1 : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ ex.symm (ex x) :=
          (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
        have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ e (ex.symm (ex x)) := by
          rw [ex.left_inv hx_ex]
          exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡 n) x₀])
        exact h2.comp (ex x) h1
      have htrans_diff : DifferentiableAt ℝ (e ∘ ex.symm) (ex x) :=
        htrans_cmd.contDiffAt.differentiableAt (by simp)
      have hmfd_x := hmfderiv_zero x
      have hfd_orb : HasFDerivAt (fun t : ℝ => ex (φ t x)) ((1 : ℝ →L[ℝ] ℝ).smulRight (V x)) 0 := by
        have h2 := hmfd_x.2
        have hrew : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 n) 0 (fun t : ℝ => φ t x) = fun t => ex (φ t x) := by
          ext s; simp [writtenInExtChartAt, chartAt_self_eq, ex, hφ0]
        rw [hrew, ModelWithCorners.range_eq_univ] at h2
        exact hasFDerivWithinAt_univ.mp h2
      have hcomp_fd : HasFDerivAt ((e ∘ ex.symm) ∘ (fun t : ℝ => ex (φ t x)))
          ((fderiv ℝ (e ∘ ex.symm) (ex x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V x))) 0 := by
        have htr : HasFDerivAt (e ∘ ex.symm) (fderiv ℝ (e ∘ ex.symm) (ex x)) (ex (φ 0 x)) := by
          rw [hφ0]; exact htrans_diff.hasFDerivAt
        exact htr.comp 0 hfd_orb
      have hev_orb : ((e ∘ ex.symm) ∘ (fun t : ℝ => ex (φ t x))) =ᶠ[𝓝 0] (fun t : ℝ => e (φ t x)) := by
        have hcont_orb : ContinuousAt (fun t : ℝ => φ t x) 0 :=
          (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt
        have hmem_ex : ∀ᶠ t in 𝓝 (0 : ℝ), φ t x ∈ ex.source :=
          hcont_orb.eventually ((isOpen_extChartAt_source x).mem_nhds (by dsimp only; rw [hφ0]; exact hx_ex))
        filter_upwards [hmem_ex] with t ht
        simp only [Function.comp_apply, ex.left_inv ht]
      have hcomp_fd2 : HasFDerivAt (fun t : ℝ => e (φ t x))
          ((fderiv ℝ (e ∘ ex.symm) (ex x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V x))) 0 :=
        hcomp_fd.congr_of_eventuallyEq hev_orb.symm
      have huniq := hcomp_fd2.unique hx_d.hasFDerivAt
      have hval1 := congr_arg (fun L : ℝ →L[ℝ] E => L 1) huniq
      change fderiv ℝ (e ∘ ex.symm) (ex x) ((1 : ℝ) • V x) = (1 : ℝ) • v (e x) at hval1
      simp only [one_smul] at hval1
      have hrange : Set.range (𝓡 n) = Set.univ := ModelWithCorners.range_eq_univ (𝓡 n)
      rw [hrange, fderivWithin_univ]
      exact hval1
    have hv_cmd : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (fun x : M => v (e x)) x₀ :=
      hv_cd.contMDiffAt.comp x₀ (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 n) x₀]; exact mem_extChartAt_source x₀))
    exact hv_cmd.congr_of_eventuallyEq htriv_eq
  -- Step 4: Prove `∀ x : M, IsMIntegralCurve (fun t => φ t x) V` via the group law
  refine ⟨V, hV_smooth, fun x t => ?_⟩
  have hcont_orb : ContinuousAt (fun u : ℝ => φ u x) t :=
    (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt
  refine ⟨hcont_orb, ?_⟩
  have hmfd0 := hmfderiv_zero (φ t x)
  have hfd0 : HasFDerivAt (fun s : ℝ => extChartAt (𝓡 n) (φ t x) (φ s (φ t x)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ t x))) (t - t) := by
    rw [sub_self]
    have h2 := hmfd0.2
    have hrew : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 n) 0 (fun s : ℝ => φ s (φ t x)) =
        fun s => extChartAt (𝓡 n) (φ t x) (φ s (φ t x)) := by
      ext s; simp [writtenInExtChartAt, chartAt_self_eq, hφ0]
    rw [hrew, ModelWithCorners.range_eq_univ] at h2
    exact hasFDerivWithinAt_univ.mp h2
  have hshift : HasFDerivAt (fun u : ℝ => u - t) (ContinuousLinearMap.id ℝ ℝ) t := by
    simpa using (hasFDerivAt_id t).sub_const t
  have hcomp := hfd0.comp (f := fun u : ℝ => u - t) t hshift
  have heq_fn : (fun s : ℝ => extChartAt (𝓡 n) (φ t x) (φ s (φ t x))) ∘ (fun u : ℝ => u - t) =
      fun u : ℝ => extChartAt (𝓡 n) (φ t x) (φ u x) := by
    ext u
    simp only [Function.comp_apply, ← hφadd, sub_add_cancel]
  rw [heq_fn, ContinuousLinearMap.comp_id] at hcomp
  have hrew : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 n) t (fun u : ℝ => φ u x) =
      fun u => extChartAt (𝓡 n) (φ t x) (φ u x) := by
    ext u; simp [writtenInExtChartAt, chartAt_self_eq]
  rw [hrew, ModelWithCorners.range_eq_univ]
  exact hcomp.hasFDerivWithinAt

end MO512153

theorem OMA.solution : type_of% @OMA.S_mo_512153.main :=
  MO512153.main_proof
