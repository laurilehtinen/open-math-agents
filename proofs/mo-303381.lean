import OMAStatements.S_mo_303381

namespace MO303381

open MeasureTheory Filter Topology
open scoped Manifold ContDiff Matrix BigOperators
open OMA.S_mo_303381

/-! ### Helper instances from LieGroup -/

lemma lieGroup_isTopologicalGroup (n : ℕ) (G : Type) [Group G] [MetricSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G] :
    IsTopologicalGroup G :=
  { continuous_mul := (contMDiff_mul 𝓘(ℝ, Model n) (∞ : ℕ∞ω)).continuous
    continuous_inv := (contMDiff_inv 𝓘(ℝ, Model n) (∞ : ℕ∞ω)).continuous }

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma self_mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq]

/-! ### Basic vector norm and unitary matrix properties -/

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {d : ℕ} (v : Fin d → ℂ) :
    (vecNorm v) ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vecNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma vecNorm_smul {d : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    vecNorm (c • v) = ‖c‖ * vecNorm v := by
  unfold vecNorm
  have h : (∑ i, ‖(c • v) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma vecNorm_eq_euclidean {d : ℕ} (v : Fin d → ℂ) :
    vecNorm v = ‖(EuclideanSpace.equiv (Fin d) ℂ).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vecNorm_add_le {d : ℕ} (u v : Fin d → ℂ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  simp only [vecNorm_eq_euclidean, map_add]
  exact norm_add_le _ _

lemma vecNorm_sub_le {d : ℕ} (u v w : Fin d → ℂ) :
    vecNorm (u - w) ≤ vecNorm (u - v) + vecNorm (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact vecNorm_add_le _ _

lemma vecNorm_single {d : ℕ} (i : Fin d) :
    vecNorm (Pi.single i (1 : ℂ)) = 1 := by
  unfold vecNorm
  have h : (∑ j : Fin d, ‖(Pi.single i (1 : ℂ) : Fin d → ℂ) j‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h, Real.sqrt_one]

lemma unitary_mul_conjTranspose {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1) :
    A * Aᴴ = 1 := by
  have hdet : Aᴴ.det * A.det = 1 := by
    rw [← Matrix.det_mul, hA, Matrix.det_one]
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have heq : Aᴴ = A⁻¹ := by
    calc
      Aᴴ = Aᴴ * 1 := (mul_one _).symm
      _ = Aᴴ * (A * A⁻¹) := by rw [hinv]
      _ = (Aᴴ * A) * A⁻¹ := by rw [mul_assoc]
      _ = A⁻¹ := by rw [hA, one_mul]
  rw [heq]
  exact hinv

lemma sum_norm_sq_mulVec_of_unitary {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1) (v : Fin d → ℂ) :
    (∑ i, ‖(A.mulVec v) i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hcast : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z => by
    exact_mod_cast (star_mul_self_eq z).symm
  simp_rw [hcast]
  calc
    ∑ i : Fin d, star (A.mulVec v i) * A.mulVec v i
        = ∑ i : Fin d, (∑ j : Fin d, star (A i j) * star (v j)) * (∑ k : Fin d, A i k * v k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    _ = ∑ j : Fin d, ∑ k : Fin d, star (v j) * ((Aᴴ * A) j k) * v k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.conjTranspose_apply]
          ring
    _ = ∑ j : Fin d, star (v j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [hA]
          · intro k _ hkj
            simp [hA, Matrix.one_apply_ne (Ne.symm hkj)]
          · intro hj
            exact absurd (Finset.mem_univ j) hj

lemma vecNorm_mulVec_of_unitary {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1) (v : Fin d → ℂ) :
    vecNorm (A.mulVec v) = vecNorm v := by
  unfold vecNorm
  rw [sum_norm_sq_mulVec_of_unitary hA]

lemma vecNorm_sub_sq_unitary {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1) (v : Fin d → ℂ) :
    (vecNorm (A.mulVec v - v)) ^ 2 =
      2 * (∑ i, star (v i) * (v i - (A.mulVec v) i)).re := by
  rw [vecNorm_sq]
  have hpt : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (star w * z).re := fun z w => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsum : ∑ i, ‖(A.mulVec v - v) i‖ ^ 2 =
      (∑ i, ‖(A.mulVec v) i‖ ^ 2) + (∑ i, ‖v i‖ ^ 2) -
        2 * (∑ i, star (v i) * (A.mulVec v) i).re := by
    simp only [Pi.sub_apply, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Complex.re_sum]
  rw [hsum, sum_norm_sq_mulVec_of_unitary hA]
  have hv : (∑ i, ‖v i‖ ^ 2) = (∑ i, star (v i) * v i).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul_self_eq, Complex.ofReal_re]
  have hsub : (∑ i, star (v i) * (v i - (A.mulVec v) i)).re =
      (∑ i, star (v i) * v i).re - (∑ i, star (v i) * (A.mulVec v) i).re := by
    simp only [mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  rw [hsub, ← hv]
  ring

lemma rep_inv_eq_conjTranspose {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Mat d) (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1) (g : G) :
    ρ g⁻¹ = (ρ g)ᴴ := by
  have h1 : ρ g * (ρ g)ᴴ = 1 := unitary_mul_conjTranspose (hunit g)
  calc
    ρ g⁻¹ = ρ g⁻¹ * 1 := (mul_one _).symm
    _ = ρ g⁻¹ * (ρ g * (ρ g)ᴴ) := by rw [h1]
    _ = (ρ g⁻¹ * ρ g) * (ρ g)ᴴ := by rw [mul_assoc]
    _ = ρ (g⁻¹ * g) * (ρ g)ᴴ := by rw [map_mul]
    _ = (ρ g)ᴴ := by simp

/-! ### Unimodularity on compact Lie groups -/

lemma compact_haar_isMulRightInvariant {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    Measure.IsMulRightInvariant μ := by
  refine ⟨fun a => ?_⟩
  let ν : Measure G := Measure.map (· * a) μ
  have hcont : Continuous (fun g : G => g * a) := continuous_mul_const a
  have hmeas : Measurable (fun g : G => g * a) := hcont.measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun g => ?_⟩
    show Measure.map (g * ·) (Measure.map (· * a) μ) = Measure.map (· * a) μ
    rw [Measure.map_map (continuous_const_mul g).measurable hmeas]
    have hcomp : ((g * ·) ∘ (· * a)) = ((· * a) ∘ (g * ·)) := by
      ext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul g).measurable,
      map_mul_left_eq_self μ g]
  have hprob : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact ⟨1, trivial⟩⟩
  have hν := Measure.haarMeasure_unique ν K₀
  have hμ := Measure.haarMeasure_unique μ K₀
  have hK : (K₀ : Set G) = Set.univ := rfl
  rw [hK, measure_univ, one_smul] at hν hμ
  exact hν.trans hμ.symm

/-! ### Schur's lemma, Schur orthogonality, and Bessel inequality -/

lemma schur_lemma {G : Type} [Group G] {d : ℕ} (hd : 0 < d)
    (ρ : G →* Mat d) (hirr : irreducible ρ) (M : Mat d)
    (hcomm : ∀ g : G, ρ g * M = M * ρ g) :
    ∃ c : ℂ, M = c • (1 : Mat d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue M.mulVecLin
  let V : Submodule ℂ (Fin d → ℂ) := Module.End.eigenspace M.mulVecLin c
  have hne : V ≠ ⊥ := hc
  have hinv : ∀ g : G, ∀ v ∈ V, (ρ g).mulVec v ∈ V := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change M.mulVec ((ρ g).mulVec v) = c • (ρ g).mulVec v
    rw [Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec]
    change (ρ g).mulVec (M.mulVecLin v) = c • (ρ g).mulVec v
    rw [hv, Matrix.mulVec_smul]
  have htop : V = ⊤ := (hirr V hinv).resolve_left hne
  refine ⟨c, ?_⟩
  ext i j
  have hv : Pi.single j (1 : ℂ) ∈ V := by rw [htop]; trivial
  rw [Module.End.mem_eigenspace_iff] at hv
  have hij := congrFun hv i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply,
    eq_comm] using hij

lemma schur_orthogonality {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (ρ : G →* Mat d) (hirr : irreducible ρ)
    (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    (a b c e : Fin d) :
    ∫ g, ρ g a b * star (ρ g c e) ∂μ = if a = c ∧ b = e then ((d : ℂ))⁻¹ else 0 := by
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  have : MeasurableMul G := ContinuousMul.measurableMul
  have hρc : ∀ i j, Continuous (fun g => ρ g i j) := fun i j => (hsmooth i j).continuous
  let M : Mat d := Matrix.of fun p q => if p = b ∧ q = e then (1 : ℂ) else 0
  let avgM : Mat d := Matrix.of fun i j => ∫ g, (ρ g * M * (ρ g)ᴴ) i j ∂μ
  have hentry_cont : ∀ i j, Continuous (fun g => (ρ g * M * (ρ g)ᴴ) i j) := by
    intro i j
    have hfun : (fun g => (ρ g * M * (ρ g)ᴴ) i j) =
        fun g => ∑ p, (∑ q, ρ g i q * M q p) * star (ρ g j p) := by
      ext g
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfun]
    exact continuous_finsetSum _ fun p _ =>
      (continuous_finsetSum _ fun q _ => (hρc i q).mul continuous_const).mul
        (continuous_star.comp (hρc j p))
  have hentry_int : ∀ i j, Integrable (fun g => (ρ g * M * (ρ g)ᴴ) i j) μ := fun i j =>
    (hentry_cont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm : ∀ x : G, ρ x * avgM = avgM * ρ x := by
    intro x
    ext i j
    have hL : (ρ x * avgM) i j = ∫ g, (ρ x * (ρ g * M * (ρ g)ᴴ)) i j ∂μ := by
      rw [Matrix.mul_apply]
      have h1 : (∑ k, ρ x i k * avgM k j) =
          ∑ k, ∫ g, ρ x i k * (ρ g * M * (ρ g)ᴴ) k j ∂μ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simpa [avgM] using (integral_const_mul (ρ x i k) _).symm
      rw [h1, ← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp [Matrix.mul_apply]
      · intro k _
        exact (hentry_int k j).const_mul _
    have hR : (avgM * ρ x) i j = ∫ g, ((ρ g * M * (ρ g)ᴴ) * ρ x) i j ∂μ := by
      rw [Matrix.mul_apply]
      have h1 : (∑ k, avgM i k * ρ x k j) =
          ∑ k, ∫ g, (ρ g * M * (ρ g)ᴴ) i k * ρ x k j ∂μ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simpa [avgM] using (integral_mul_const (ρ x k j) _).symm
      rw [h1, ← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp [Matrix.mul_apply]
      · intro k _
        exact (hentry_int i k).mul_const _
    have hshift : ∫ g, ((ρ g * M * (ρ g)ᴴ) * ρ x) i j ∂μ =
        ∫ g, ((ρ (x * g) * M * (ρ (x * g))ᴴ) * ρ x) i j ∂μ := by
      symm
      exact integral_mul_left_eq_self (fun g => ((ρ g * M * (ρ g)ᴴ) * ρ x) i j) x
    rw [hL, hR, hshift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have hmat : ρ x * (ρ g * M * (ρ g)ᴴ) = (ρ (x * g) * M * (ρ (x * g))ᴴ) * ρ x := by
      rw [map_mul, Matrix.conjTranspose_mul]
      calc
        ρ x * (ρ g * M * (ρ g)ᴴ) = ρ x * ρ g * M * (ρ g)ᴴ * 1 := by simp [mul_assoc]
        _ = ρ x * ρ g * M * (ρ g)ᴴ * ((ρ x)ᴴ * ρ x) := by rw [hunit x]
        _ = (ρ x * ρ g * M * ((ρ g)ᴴ * (ρ x)ᴴ)) * ρ x := by simp [mul_assoc]
    exact congrArg (fun A : Mat d => A i j) hmat
  obtain ⟨lam, hlam⟩ := schur_lemma hd ρ hirr avgM hcomm
  have htr : Matrix.trace avgM = Matrix.trace M := by
    calc
      Matrix.trace avgM = ∑ i, ∫ g, (ρ g * M * (ρ g)ᴴ) i i ∂μ := by
        simp [Matrix.trace, Matrix.diag, avgM]
      _ = ∫ g, ∑ i, (ρ g * M * (ρ g)ᴴ) i i ∂μ :=
        (integral_finsetSum _ fun i _ => hentry_int i i).symm
      _ = ∫ g, Matrix.trace (ρ g * M * (ρ g)ᴴ) ∂μ := rfl
      _ = ∫ _g : G, Matrix.trace M ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        rw [Matrix.trace_mul_cycle, hunit g, one_mul]
      _ = Matrix.trace M := by simp
  have hlam_eq : lam = Matrix.trace M / (d : ℂ) := by
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have htr2 : Matrix.trace avgM = (d : ℂ) * lam := by
      rw [hlam, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [mul_comm]
    rw [htr2] at htr
    exact (eq_div_iff_mul_eq hd0).mpr (by rw [mul_comm]; exact htr)
  have htrM : Matrix.trace M = if b = e then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib
      simp [hib]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hpt : ∀ g : G, (ρ g * M * (ρ g)ᴴ) a c = ρ g a b * star (ρ g c e) := by
    intro g
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single e]
    · rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp [M, Matrix.conjTranspose_apply]
      · intro q _ hqb
        simp [M, hqb]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro p _ hpe
      have h0 : (ρ g * M) a p = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun q _ => by simp [M, hpe]
      simp [h0]
    · intro he
      exact absurd (Finset.mem_univ e) he
  have hval := congrArg (fun A : Mat d => A a c) hlam
  simp only [avgM, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hpt] at hval
  rw [hval, hlam_eq, htrM]
  by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe]

lemma blockNorm_le_L2 {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (ρ : G →* Mat d) (hirr : irreducible ρ)
    (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    (φ : G → ℂ) (hφ : Continuous φ) :
    blockNorm μ ρ φ ≤ Real.sqrt (∫ g, ‖φ g‖ ^ 2 ∂μ) := by
  have hρc : ∀ i j, Continuous (fun g => ρ g i j) := fun i j => (hsmooth i j).continuous
  let c : Fin d → Fin d → ℂ := fun i j => coefficient μ ρ φ i j
  let ψ : G → ℂ := fun g => (d : ℂ) * ∑ i, ∑ j, c i j * ρ g j i
  have hψc : Continuous ψ :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (hρc j i))
  let S : ℝ := ∑ i, ∑ j, ‖c i j‖ ^ 2
  have hS_eq : ((S : ℝ) : ℂ) = ∑ i, ∑ j, c i j * star (c i j) := by
    push_cast [S]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast (self_mul_star_eq (c i j)).symm
  have h_int_φ2 : Integrable (fun g => ‖φ g‖ ^ 2) μ :=
    (hφ.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_ψ2 : Integrable (fun g => ‖ψ g‖ ^ 2) μ :=
    (hψc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_cross : Integrable (fun g => (φ g * star (ψ g)).re) μ :=
    (Complex.continuous_re.comp (hφ.mul (continuous_star.comp hψc))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_cross_c : ∫ g, φ g * star (ψ g) ∂μ = ((d : ℝ) * S : ℂ) := by
    have hfun : (fun g => φ g * star (ψ g)) =
        fun g => (d : ℂ) * ∑ i, ∑ j, star (c i j) * (φ g * star (ρ g j i)) := by
      ext g
      change φ g * star ((d : ℂ) * ∑ i, ∑ j, c i j * ρ g j i) = _
      rw [star_mul', star_natCast, star_sum, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      ring
    rw [hfun, integral_const_mul, integral_finsetSum]
    · have hinner : ∀ i : Fin d,
          ∫ g, ∑ j, star (c i j) * (φ g * star (ρ g j i)) ∂μ =
            ∑ j, star (c i j) * c i j := by
        intro i
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul]
          rfl
        · intro j _
          exact ((hφ.mul (continuous_star.comp (hρc j i))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _
      simp_rw [hinner]
      push_cast [hS_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro i _
      exact (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hφ.mul (continuous_star.comp (hρc j i)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h_cross_re : ∫ g, (φ g * star (ψ g)).re ∂μ = (d : ℝ) * S := by
    have hre : ∫ g, (φ g * star (ψ g)).re ∂μ = (∫ g, φ g * star (ψ g) ∂μ).re :=
      integral_re ((hφ.mul (continuous_star.comp hψc)).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _))
    rw [hre, h_cross_c]
    simp
  have h_ψ2_c : ∫ g, ((‖ψ g‖ ^ 2 : ℝ) : ℂ) ∂μ = ((d : ℝ) * S : ℂ) := by
    have hfun : (fun g => ((‖ψ g‖ ^ 2 : ℝ) : ℂ)) =
        fun g => (d : ℂ) * (d : ℂ) *
          ∑ i, ∑ j, ∑ i', ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i')) := by
      ext g
      rw [← self_mul_star_eq (ψ g)]
      change ((d : ℂ) * ∑ i, ∑ j, c i j * ρ g j i) *
          star ((d : ℂ) * ∑ i', ∑ j', c i' j' * ρ g j' i') = _
      rw [star_mul', star_natCast]
      have hfactor : ∀ (A B : ℂ), ((d : ℂ) * A) * ((d : ℂ) * B) = (d : ℂ) * (d : ℂ) * (A * B) :=
        fun A B => by ring
      rw [hfactor]
      congr 1
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [star_mul']
      ring
    rw [hfun, integral_const_mul]
    have hstep1 : ∫ g, ∑ i, ∑ j, ∑ i', ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i')) ∂μ =
        ∑ i, ∫ g, ∑ j, ∑ i', ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i')) ∂μ :=
      integral_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i' _ =>
          continuous_finsetSum _ fun j' _ =>
            continuous_const.mul ((hρc j i).mul (continuous_star.comp (hρc j' i')))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hstep1]
    have hstep : ∀ i : Fin d,
        ∫ g, ∑ j, ∑ i', ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i')) ∂μ =
          ∑ j, c i j * star (c i j) * (d : ℂ)⁻¹ := by
      intro i
      have hint_j : ∀ j : Fin d,
          Integrable (fun g => ∑ i', ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i'))) μ :=
        fun j => (continuous_finsetSum _ fun i' _ => continuous_finsetSum _ fun j' _ =>
          continuous_const.mul ((hρc j i).mul (continuous_star.comp (hρc j' i')))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum Finset.univ (fun j _ => hint_j j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hint_i' : ∀ i' : Fin d,
          Integrable (fun g => ∑ j', (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i'))) μ :=
        fun i' => (continuous_finsetSum _ fun j' _ =>
          continuous_const.mul ((hρc j i).mul (continuous_star.comp (hρc j' i')))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum Finset.univ (fun i' _ => hint_i' i')]
      rw [Finset.sum_eq_single i]
      · have hint_j' : ∀ j' : Fin d,
            Integrable (fun g => (c i j * star (c i j')) * (ρ g j i * star (ρ g j' i))) μ :=
          fun j' => (continuous_const.mul ((hρc j i).mul (continuous_star.comp (hρc j' i)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum Finset.univ (fun j' _ => hint_j' j')]
        rw [Finset.sum_eq_single j]
        · rw [integral_const_mul, schur_orthogonality μ hd ρ hirr hunit hsmooth j i j i]
          simp
        · intro j' _ hj'j
          rw [integral_const_mul, schur_orthogonality μ hd ρ hirr hunit hsmooth j i j' i]
          simp [Ne.symm hj'j]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'i
        have hint_j' : ∀ j' : Fin d,
            Integrable (fun g => (c i j * star (c i' j')) * (ρ g j i * star (ρ g j' i'))) μ :=
          fun j' => (continuous_const.mul ((hρc j i).mul (continuous_star.comp (hρc j' i')))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum Finset.univ (fun j' _ => hint_j' j')]
        exact Finset.sum_eq_zero fun j' _ => by
          rw [integral_const_mul, schur_orthogonality μ hd ρ hirr hunit hsmooth j i j' i']
          simp [Ne.symm hi'i]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hstep]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    push_cast [hS_eq]
    calc
      (d : ℂ) * (d : ℂ) * ∑ i, ∑ j, c i j * star (c i j) * (d : ℂ)⁻¹
          = (d : ℂ) * ((d : ℂ) * (d : ℂ)⁻¹) * ∑ i, ∑ j, c i j * star (c i j) := by
            simp_rw [← Finset.sum_mul]
            ring
      _ = (d : ℂ) * ∑ i, ∑ j, c i j * star (c i j) := by rw [mul_inv_cancel₀ hd0, mul_one]
  have h_ψ2_re : ∫ g, ‖ψ g‖ ^ 2 ∂μ = (d : ℝ) * S := by
    have hre : ∫ g, (((‖ψ g‖ ^ 2 : ℝ) : ℂ)).re ∂μ = (∫ g, ((‖ψ g‖ ^ 2 : ℝ) : ℂ) ∂μ).re :=
      integral_re ((Complex.continuous_ofReal.comp (hψc.norm.pow 2)).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _))
    simp only [Complex.ofReal_re] at hre
    rw [hre, h_ψ2_c]
    simp
  have hnonneg : 0 ≤ ∫ g, ‖φ g - ψ g‖ ^ 2 ∂μ :=
    integral_nonneg fun g => sq_nonneg _
  have hexp : ∫ g, ‖φ g - ψ g‖ ^ 2 ∂μ =
      (∫ g, ‖φ g‖ ^ 2 ∂μ) + (∫ g, ‖ψ g‖ ^ 2 ∂μ) - 2 * ∫ g, (φ g * star (ψ g)).re ∂μ := by
    have hpt : ∀ g : G, ‖φ g - ψ g‖ ^ 2 =
        ‖φ g‖ ^ 2 + ‖ψ g‖ ^ 2 - 2 * (φ g * star (ψ g)).re := fun g => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp_rw [hpt]
    have h_int_add : Integrable (fun g => ‖φ g‖ ^ 2 + ‖ψ g‖ ^ 2) μ := h_int_φ2.add h_int_ψ2
    have h_int_2c : Integrable (fun g => 2 * (φ g * star (ψ g)).re) μ := h_int_cross.const_mul 2
    rw [integral_sub h_int_add h_int_2c, integral_add h_int_φ2 h_int_ψ2, integral_const_mul]
  rw [hexp, h_ψ2_re, h_cross_re] at hnonneg
  have hle : (d : ℝ) * S ≤ ∫ g, ‖φ g‖ ^ 2 ∂μ := by linarith
  exact Real.sqrt_le_sqrt hle

/-! ### Ball averaging operator and Hölder translation bound -/

lemma ball_measureReal_pos {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    0 < μ.real (Metric.ball (1 : G) δ) := by
  have hpos : 0 < μ (Metric.ball (1 : G) δ) :=
    Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self hδ⟩
  exact ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top μ _)

noncomputable def avgBall {G : Type} [Group G] [MetricSpace G] [MeasurableSpace G]
    {d : ℕ} (μ : Measure G) (ρ : G →* Mat d) (δ : ℝ) : Mat d :=
  Matrix.of fun i j =>
    ((μ.real (Metric.ball (1 : G) δ))⁻¹ : ℂ) * ∫ h in Metric.ball (1 : G) δ, ρ h i j ∂μ

lemma exists_ball_eigenvalue {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    {d : ℕ} (hd : 0 < d) (ρ : G →* Mat d) (hirr : irreducible ρ)
    (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    {δ : ℝ} :
    ∃ lam : ℂ, avgBall μ ρ δ = lam • (1 : Mat d) := by
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  have : MeasurableMul G := ContinuousMul.measurableMul
  have : Measure.IsMulRightInvariant μ := compact_haar_isMulRightInvariant μ
  have hρc : ∀ i j, Continuous (fun g => ρ g i j) := fun i j => (hsmooth i j).continuous
  have hρint : ∀ i j, IntegrableOn (fun h => ρ h i j) (Metric.ball (1 : G) δ) μ := fun i j =>
    ((hρc i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hconj_ball : ∀ a h : G, a * h * a⁻¹ ∈ Metric.ball (1 : G) δ ↔ h ∈ Metric.ball (1 : G) δ := by
    intro a h
    simp only [Metric.mem_ball]
    have hd_eq : dist (a * h * a⁻¹) 1 = dist h 1 := by
      calc
        dist (a * h * a⁻¹) 1 = dist (a * h * a⁻¹) (a * 1 * a⁻¹) := by simp
        _ = dist (a * h) (a * 1) := (hdist (a * h) (a * 1) a⁻¹).2
        _ = dist h 1 := (hdist h 1 a).1
    rw [hd_eq]
  have hconj_int : ∀ (a : G) (F : G → ℂ),
      ∫ h in Metric.ball (1 : G) δ, F (a * h * a⁻¹) ∂μ =
        ∫ h in Metric.ball (1 : G) δ, F h ∂μ := by
    intro a F
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have h1 : ∀ h : G, (Metric.ball (1 : G) δ).indicator (fun u => F (a * u * a⁻¹)) h =
        (Metric.ball (1 : G) δ).indicator F (a * h * a⁻¹) := by
      intro h
      by_cases hh : h ∈ Metric.ball (1 : G) δ
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem ((hconj_ball a h).mpr hh)]
      · rw [Set.indicator_of_notMem hh,
          Set.indicator_of_notMem (mt (hconj_ball a h).mp hh)]
    simp_rw [h1]
    have h2 : ∫ h, (Metric.ball (1 : G) δ).indicator F (a * h * a⁻¹) ∂μ =
        ∫ h, (Metric.ball (1 : G) δ).indicator F (h * a⁻¹) ∂μ := by
      simpa [mul_assoc] using
        integral_mul_left_eq_self (fun h => (Metric.ball (1 : G) δ).indicator F (h * a⁻¹)) a
    rw [h2]
    exact integral_mul_right_eq_self (fun h => (Metric.ball (1 : G) δ).indicator F h) a⁻¹
  apply schur_lemma hd ρ hirr (avgBall μ ρ δ)
  intro a
  have hconj_mat : ρ a * avgBall μ ρ δ * (ρ a)ᴴ = avgBall μ ρ δ := by
    ext i j
    have hL : (ρ a * avgBall μ ρ δ * (ρ a)ᴴ) i j =
        ((μ.real (Metric.ball (1 : G) δ))⁻¹ : ℂ) *
          ∫ h in Metric.ball (1 : G) δ, (ρ a * ρ h * (ρ a)ᴴ) i j ∂μ := by
      have hterm : ∀ h : G, (ρ a * ρ h * (ρ a)ᴴ) i j =
          ∑ k, ∑ l, (ρ a i l * star (ρ a j k)) * ρ h l k := by
        intro h
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hterm]
      rw [integral_finsetSum]
      · have hinner : ∀ k : Fin d,
            ∫ h in Metric.ball (1 : G) δ, ∑ l, (ρ a i l * star (ρ a j k)) * ρ h l k ∂μ =
              ∑ l, (ρ a i l * star (ρ a j k)) * ∫ h in Metric.ball (1 : G) δ, ρ h l k ∂μ := by
          intro k
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
          · intro l _; exact (hρint l k).const_mul _
        simp_rw [hinner]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, avgBall, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · intro k _
        exact integrable_finsetSum _ fun l _ => (hρint l k).const_mul _
    rw [hL]
    have hmat : ∀ h : G, (ρ a * ρ h * (ρ a)ᴴ) i j = ρ (a * h * a⁻¹) i j := fun h => by
      rw [map_mul, map_mul, rep_inv_eq_conjTranspose ρ hunit a]
    simp_rw [hmat, hconj_int a (fun u => ρ u i j)]
    rfl
  calc
    ρ a * avgBall μ ρ δ = ρ a * avgBall μ ρ δ * 1 := (mul_one _).symm
    _ = ρ a * avgBall μ ρ δ * ((ρ a)ᴴ * ρ a) := by rw [hunit a]
    _ = (ρ a * avgBall μ ρ δ * (ρ a)ᴴ) * ρ a := by simp [mul_assoc]
    _ = avgBall μ ρ δ * ρ a := by rw [hconj_mat]

lemma coefficient_left_shift {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {d : ℕ} (ρ : G →* Mat d) (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    (f : G → ℂ) (hf : Continuous f) (h : G) (i j : Fin d) :
    coefficient μ ρ (fun g => f (h * g) - f g) i j =
      ∑ k, coefficient μ ρ f i k * (ρ h k j - (1 : Mat d) k j) := by
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  have : MeasurableMul G := ContinuousMul.measurableMul
  have hρc : ∀ a b, Continuous (fun g => ρ g a b) := fun a b => (hsmooth a b).continuous
  have h1 : Integrable (fun g => f (h * g) * star (ρ g j i)) μ :=
    ((hf.comp (continuous_const_mul h)).mul
      (continuous_star.comp (hρc j i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun g => f g * star (ρ g j i)) μ :=
    (hf.mul (continuous_star.comp (hρc j i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift : ∫ g, f (h * g) * star (ρ g j i) ∂μ =
      ∑ k, coefficient μ ρ f i k * ρ h k j := by
    have hinv : ∫ g, f (h * g) * star (ρ g j i) ∂μ =
        ∫ u, f u * star (ρ (h⁻¹ * u) j i) ∂μ := by
      have hsub := integral_mul_left_eq_self (μ := μ) (fun u => f u * star (ρ (h⁻¹ * u) j i)) h
      simpa [inv_mul_cancel_left] using hsub
    rw [hinv]
    have hpt : ∀ u : G, f u * star (ρ (h⁻¹ * u) j i) =
        ∑ k, (f u * star (ρ u k i)) * ρ h k j := by
      intro u
      have hm : (ρ (h⁻¹ * u))ᴴ i j = ((ρ u)ᴴ * ρ h) i j := by
        rw [map_mul, rep_inv_eq_conjTranspose ρ hunit h, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      have hst : star (ρ (h⁻¹ * u) j i) = ∑ k, star (ρ u k i) * ρ h k j := by
        simpa [Matrix.conjTranspose_apply, Matrix.mul_apply] using hm
      rw [hst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const]
      rfl
    · intro k _
      exact ((hf.mul (continuous_star.comp (hρc k i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _
  have hself : coefficient μ ρ f i j = ∑ k, coefficient μ ρ f i k * (1 : Mat d) k j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Matrix.one_apply_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  unfold coefficient
  simp_rw [sub_mul]
  rw [integral_sub h1 h2, hshift]
  have hdiff : (∑ k, coefficient μ ρ f i k * ρ h k j) -
      ∫ g, f g * star (ρ g j i) ∂μ =
      (∑ k, coefficient μ ρ f i k * ρ h k j) - coefficient μ ρ f i j := rfl
  rw [hdiff, hself, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by
    change coefficient μ ρ f i k * ρ h k j - coefficient μ ρ f i k * (1 : Mat d) k j =
      coefficient μ ρ f i k * (ρ h k j - (1 : Mat d) k j)
    ring

lemma sqrt_sum_integral_le {G : Type} [MeasurableSpace G]
    (μ : Measure G) (s : Set G) {ι : Type*} [Fintype ι]
    (g : ι → G → ℂ) (hg : ∀ p, IntegrableOn (g p) s μ)
    (hnorm : IntegrableOn (fun h => Real.sqrt (∑ p, ‖g p h‖ ^ 2)) s μ) :
    Real.sqrt (∑ p, ‖∫ h in s, g p h ∂μ‖ ^ 2) ≤
      ∫ h in s, Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ := by
  let a : ι → ℂ := fun p => ∫ h in s, g p h ∂μ
  let S : ℝ := ∑ p, ‖a p‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => sq_nonneg _
  change Real.sqrt S ≤ ∫ h in s, Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ
  by_cases hS : S = 0
  · rw [hS, Real.sqrt_zero]
    exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  have hSc : (S : ℂ) = ∫ h in s, ∑ p, star (a p) * g p h ∂μ := by
    rw [integral_finsetSum _ fun p _ => (hg p).const_mul (star (a p))]
    have hterm : ∀ p : ι, ∫ h in s, star (a p) * g p h ∂μ = ((‖a p‖ ^ 2 : ℝ) : ℂ) := fun p => by
      rw [integral_const_mul]
      exact star_mul_self_eq (a p)
    simp_rw [hterm]
    push_cast [S]
    rfl
  have hSre : S = ∫ h in s, (∑ p, star (a p) * g p h).re ∂μ := by
    have hre : ∫ h in s, (∑ p, star (a p) * g p h).re ∂μ =
        (∫ h in s, ∑ p, star (a p) * g p h ∂μ).re :=
      integral_re (integrable_finsetSum Finset.univ fun p _ => (hg p).const_mul (star (a p)))
    rw [hre, ← hSc, Complex.ofReal_re]
  have hpt : ∀ h : G, (∑ p, star (a p) * g p h).re ≤
      Real.sqrt S * Real.sqrt (∑ p, ‖g p h‖ ^ 2) := by
    intro h
    have h1 : (∑ p, star (a p) * g p h).re ≤ ∑ p, ‖a p‖ * ‖g p h‖ := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      calc
        (star (a p) * g p h).re ≤ ‖star (a p) * g p h‖ := Complex.re_le_norm _
        _ = ‖a p‖ * ‖g p h‖ := by rw [norm_mul, norm_star]
    have h2 : (∑ p, ‖a p‖ * ‖g p h‖) ^ 2 ≤ S * ∑ p, ‖g p h‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖a p‖) (fun p => ‖g p h‖)
    have h3 : ∑ p, ‖a p‖ * ‖g p h‖ ≤ Real.sqrt S * Real.sqrt (∑ p, ‖g p h‖ ^ 2) := by
      rw [← Real.sqrt_mul hS0]
      exact Real.le_sqrt_of_sq_le h2
    exact le_trans h1 h3
  have hle : S ≤ Real.sqrt S * ∫ h in s, Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ := by
    calc
      S = ∫ h in s, (∑ p, star (a p) * g p h).re ∂μ := hSre
      _ ≤ ∫ h in s, Real.sqrt S * Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ :=
        integral_mono
          ((integrable_finsetSum _ fun p _ => (hg p).const_mul (star (a p))).re)
          (hnorm.const_mul (Real.sqrt S)) hpt
      _ = Real.sqrt S * ∫ h in s, Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ :=
        integral_const_mul _ _
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hle' : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * ∫ h in s, Real.sqrt (∑ p, ‖g p h‖ ^ 2) ∂μ := by
    rwa [hsq]
  exact le_of_mul_le_mul_left hle' hsqrt_pos

lemma spectral_gap_holder_bound {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    {d : ℕ} (hd : 0 < d) (ρ : G →* Mat d) (hirr : irreducible ρ)
    (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    (f : G → ℂ) (hf : Continuous f) {H α δ : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α) (hδ : 0 < δ)
    (hhold : ∀ g h, ‖f g - f h‖ ≤ H * (dist g h) ^ α)
    {lam : ℂ} (hlam : avgBall μ ρ δ = lam • (1 : Mat d)) :
    ‖lam - 1‖ * blockNorm μ ρ f ≤ H * δ ^ α := by
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  have hmpos : 0 < μ.real (Metric.ball (1 : G) δ) := ball_measureReal_pos μ hδ
  have hρc : ∀ a b, Continuous (fun g => ρ g a b) := fun a b => (hsmooth a b).continuous
  let B : Set G := Metric.ball (1 : G) δ
  let gfun : (Fin d × Fin d) → G → ℂ :=
    fun p h => coefficient μ ρ (fun u => f (h * u) - f u) p.1 p.2
  have hg_eq : ∀ p h, gfun p h =
      ∑ k, coefficient μ ρ f p.1 k * (ρ h k p.2 - (1 : Mat d) k p.2) :=
    fun p h => coefficient_left_shift μ ρ hunit hsmooth f hf h p.1 p.2
  have hg_cont : ∀ p, Continuous (gfun p) := by
    intro p
    have hfun : gfun p = fun h =>
        ∑ k, coefficient μ ρ f p.1 k * (ρ h k p.2 - (1 : Mat d) k p.2) := funext (hg_eq p)
    rw [hfun]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((hρc k p.2).sub continuous_const)
  have hg_int : ∀ p, IntegrableOn (gfun p) B μ := fun p =>
    ((hg_cont p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hnorm_cont : Continuous (fun h => Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ => (hg_cont p).norm.pow 2)
  have hnorm_int : IntegrableOn (fun h => Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2)) B μ :=
    (hnorm_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint_g : ∀ p : Fin d × Fin d,
      ∫ h in B, gfun p h ∂μ =
        ((μ.real B : ℂ) * (lam - 1)) * coefficient μ ρ f p.1 p.2 := by
    intro p
    simp_rw [hg_eq p]
    rw [integral_finsetSum]
    · have hterm : ∀ k : Fin d,
          ∫ h in B, coefficient μ ρ f p.1 k * (ρ h k p.2 - (1 : Mat d) k p.2) ∂μ =
            coefficient μ ρ f p.1 k * ((μ.real B : ℂ) * (lam - 1) * (1 : Mat d) k p.2) := by
        intro k
        rw [integral_const_mul, integral_sub]
        · have havg : ∫ h in B, ρ h k p.2 ∂μ = (μ.real B : ℂ) * (lam * (1 : Mat d) k p.2) := by
            have hv := congrArg (fun A : Mat d => A k p.2) hlam
            simp only [avgBall, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hv
            have hm0 : (μ.real B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmpos)
            calc
              ∫ h in B, ρ h k p.2 ∂μ
                  = (μ.real B : ℂ) * (((μ.real B : ℂ))⁻¹ * ∫ h in B, ρ h k p.2 ∂μ) := by
                    rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
              _ = (μ.real B : ℂ) * (lam * (1 : Mat d) k p.2) := by
                    simpa [B] using congrArg ((μ.real B : ℂ) * ·) hv
          have hone : ∫ _h in B, (1 : Mat d) k p.2 ∂μ = (μ.real B : ℂ) * (1 : Mat d) k p.2 := by
            rw [setIntegral_const, Complex.real_smul]
          rw [havg, hone]
          ring
        · exact ((hρc k p.2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
        · exact integrableOn_const
      simp_rw [hterm]
      rw [Finset.sum_eq_single p.2]
      · simp; ring
      · intro k _ hkp; simp [Matrix.one_apply_ne hkp]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    · intro k _
      exact (((hρc k p.2).sub continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn.const_mul _
  have hmink := sqrt_sum_integral_le μ B gfun hg_int hnorm_int
  have hLHS : Real.sqrt (∑ p : Fin d × Fin d, ‖∫ h in B, gfun p h ∂μ‖ ^ 2) =
      μ.real B * ‖lam - 1‖ * Real.sqrt (∑ i, ∑ j, ‖coefficient μ ρ f i j‖ ^ 2) := by
    have hsum : (∑ p : Fin d × Fin d, ‖∫ h in B, gfun p h ∂μ‖ ^ 2) =
        (μ.real B * ‖lam - 1‖) ^ 2 * ∑ i, ∑ j, ‖coefficient μ ρ f i j‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hint_g (i, j), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hmpos)]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (le_of_lt hmpos) (norm_nonneg _))]
  have hRHS_pt : ∀ h ∈ B,
      Real.sqrt (d : ℝ) * Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2) ≤ H * δ ^ α := by
    intro h hh
    have hbn : Real.sqrt (d : ℝ) * Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2) =
        blockNorm μ ρ (fun u => f (h * u) - f u) := by
      unfold blockNorm
      rw [← Real.sqrt_mul (Nat.cast_nonneg d), Fintype.sum_prod_type]
    rw [hbn]
    have hcont_diff : Continuous (fun u => f (h * u) - f u) :=
      (hf.comp (continuous_const_mul h)).sub hf
    have hbessel := blockNorm_le_L2 μ hd ρ hirr hunit hsmooth _ hcont_diff
    have hpt_u : ∀ u : G, ‖f (h * u) - f u‖ ^ 2 ≤ (H * δ ^ α) ^ 2 := by
      intro u
      have hd1 : dist (h * u) u = dist h 1 := by
        simpa using (hdist h 1 u).2
      have hdist_le : dist h 1 ≤ δ := le_of_lt (Metric.mem_ball.mp hh)
      have h1 : ‖f (h * u) - f u‖ ≤ H * δ ^ α := by
        calc
          ‖f (h * u) - f u‖ ≤ H * (dist (h * u) u) ^ α := hhold (h * u) u
          _ = H * (dist h 1) ^ α := by rw [hd1]
          _ ≤ H * δ ^ α := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg hdist_le (le_of_lt hα)) hH
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hL2 : ∫ u, ‖f (h * u) - f u‖ ^ 2 ∂μ ≤ (H * δ ^ α) ^ 2 := by
      calc
        ∫ u, ‖f (h * u) - f u‖ ^ 2 ∂μ ≤ ∫ _u : G, (H * δ ^ α) ^ 2 ∂μ :=
          integral_mono
            ((hcont_diff.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _) hpt_u
        _ = (H * δ ^ α) ^ 2 := by simp
    calc
      blockNorm μ ρ (fun u => f (h * u) - f u)
          ≤ Real.sqrt (∫ u, ‖f (h * u) - f u‖ ^ 2 ∂μ) := hbessel
      _ ≤ Real.sqrt ((H * δ ^ α) ^ 2) := Real.sqrt_le_sqrt hL2
      _ = H * δ ^ α := Real.sqrt_sq (mul_nonneg hH (Real.rpow_nonneg (le_of_lt hδ) _))
  have hmul : μ.real B * (‖lam - 1‖ * blockNorm μ ρ f) ≤ μ.real B * (H * δ ^ α) := by
    have hbn : blockNorm μ ρ f =
        Real.sqrt (d : ℝ) * Real.sqrt (∑ i, ∑ j, ‖coefficient μ ρ f i j‖ ^ 2) := by
      unfold blockNorm
      rw [Real.sqrt_mul (Nat.cast_nonneg d)]
    calc
      μ.real B * (‖lam - 1‖ * blockNorm μ ρ f)
          = Real.sqrt (d : ℝ) *
              (μ.real B * ‖lam - 1‖ * Real.sqrt (∑ i, ∑ j, ‖coefficient μ ρ f i j‖ ^ 2)) := by
            rw [hbn]; ring
      _ = Real.sqrt (d : ℝ) *
            Real.sqrt (∑ p : Fin d × Fin d, ‖∫ h in B, gfun p h ∂μ‖ ^ 2) := by rw [hLHS]
      _ ≤ Real.sqrt (d : ℝ) *
            ∫ h in B, Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2) ∂μ :=
          mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
      _ = ∫ h in B, Real.sqrt (d : ℝ) * Real.sqrt (∑ p : Fin d × Fin d, ‖gfun p h‖ ^ 2) ∂μ :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ _h in B, H * δ ^ α ∂μ :=
          setIntegral_mono_on (hnorm_int.const_mul _) integrableOn_const measurableSet_ball hRHS_pt
      _ = μ.real B * (H * δ ^ α) := by rw [setIntegral_const, smul_eq_mul]
  exact le_of_mul_le_mul_left hmul hmpos

/-! ### Unitary eigenvector extraction via subspace induction -/

private def cip {d : ℕ} (x y : Fin d → ℂ) : ℂ :=
  ∑ i, star (x i) * y i

private lemma cip_self {d : ℕ} (x : Fin d → ℂ) :
    cip x x = ((vecNorm x ^ 2 : ℝ) : ℂ) := by
  rw [vecNorm_sq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast star_mul_self_eq (x i)

private lemma cip_conj_symm {d : ℕ} (x y : Fin d → ℂ) :
    cip y x = star (cip x y) := by
  simp only [cip, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma cip_add_left {d : ℕ} (x y z : Fin d → ℂ) :
    cip (x + y) z = cip x z + cip y z := by
  simp only [cip, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private lemma cip_add_right {d : ℕ} (x y z : Fin d → ℂ) :
    cip x (y + z) = cip x y + cip x z := by
  simp only [cip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma cip_sub_right {d : ℕ} (x y z : Fin d → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  simp only [cip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma cip_smul_left {d : ℕ} (c : ℂ) (x y : Fin d → ℂ) :
    cip (c • x) y = star c * cip x y := by
  simp only [cip, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

private lemma cip_smul_right {d : ℕ} (c : ℂ) (x y : Fin d → ℂ) :
    cip x (c • y) = c * cip x y := by
  simp only [cip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma cip_mulVec_unitary {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1) (x y : Fin d → ℂ) :
    cip (A.mulVec x) (A.mulVec y) = cip x y := by
  calc
    cip (A.mulVec x) (A.mulVec y)
        = ∑ i : Fin d, (∑ j : Fin d, star (A i j) * star (x j)) * (∑ k : Fin d, A i k * y k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    _ = ∑ j : Fin d, ∑ k : Fin d, star (x j) * ((Aᴴ * A) j k) * y k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.conjTranspose_apply]
          ring
    _ = ∑ j : Fin d, star (x j) * y j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp [hA]
          · intro k _ hkj
            simp [hA, Matrix.one_apply_ne (Ne.symm hkj)]
          · intro hj
            exact absurd (Finset.mem_univ j) hj

private lemma vecNorm_pythag {d : ℕ} {u w : Fin d → ℂ} (c : ℂ)
    (hu : vecNorm u = 1) (horth : cip u w = 0) :
    vecNorm (c • u + w) ^ 2 = ‖c‖ ^ 2 + vecNorm w ^ 2 := by
  apply Complex.ofReal_injective
  rw [← cip_self]
  have hwu : cip w u = 0 := by rw [cip_conj_symm, horth, star_zero]
  have huu : cip u u = 1 := by rw [cip_self, hu]; norm_num
  rw [cip_add_left, cip_add_right, cip_add_right, cip_smul_left, cip_smul_right,
    cip_smul_left, cip_smul_right, huu, horth, hwu, cip_self]
  rw [mul_one, mul_zero, mul_zero, add_zero, zero_add, star_mul_self_eq]
  push_cast
  rfl

lemma exists_unit_eigenvector_ge {d : ℕ} {A : Mat d} (hA : Aᴴ * A = 1)
    (W : Submodule ℂ (Fin d → ℂ)) (hW : ∀ w ∈ W, A.mulVec w ∈ W)
    {M : ℝ} (hM : 0 ≤ M) {v : Fin d → ℂ} (hvW : v ∈ W)
    (hv : M * vecNorm v < vecNorm (A.mulVec v - v)) :
    ∃ (u : Fin d → ℂ) (ζ : ℂ),
      u ∈ W ∧ vecNorm u = 1 ∧ A.mulVec u = ζ • u ∧ ‖ζ‖ = 1 ∧ M < ‖ζ - 1‖ := by
  induction hk : Module.finrank ℂ W using Nat.strong_induction_on generalizing W v with
  | h k ih =>
    have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      simp only [Matrix.mulVec_zero, sub_zero] at hv
      have hz : vecNorm (0 : Fin d → ℂ) = 0 := by unfold vecNorm; simp
      rw [hz, mul_zero] at hv
      exact lt_irrefl 0 hv
    have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    let T : Module.End ℂ W := A.mulVecLin.restrict (fun x hx => hW x hx)
    obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hζ
    rw [Module.End.mem_eigenspace_iff] at hw0_mem
    let u0 : Fin d → ℂ := w0.1
    have hu0_ne : u0 ≠ 0 := fun h => hw0_ne (Subtype.ext h)
    have hu0_eig : A.mulVec u0 = ζ • u0 := congrArg Subtype.val hw0_mem
    have hu0_pos : 0 < vecNorm u0 := by
      have hex : ∃ i, u0 i ≠ 0 := Function.ne_iff.mp hu0_ne
      obtain ⟨i, hi⟩ := hex
      unfold vecNorm
      refine Real.sqrt_pos.mpr ?_
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    let u : Fin d → ℂ := ((vecNorm u0 : ℂ)⁻¹) • u0
    have huW : u ∈ W := W.smul_mem _ w0.2
    have hu1 : vecNorm u = 1 := by
      rw [vecNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0_pos),
        inv_mul_cancel₀ (ne_of_gt hu0_pos)]
    have hu_eig : A.mulVec u = ζ • u := by
      change A.mulVec (((vecNorm u0 : ℂ)⁻¹) • u0) = ζ • (((vecNorm u0 : ℂ)⁻¹) • u0)
      rw [Matrix.mulVec_smul, hu0_eig, smul_comm]
    have hζ_norm : ‖ζ‖ = 1 := by
      have h1 := vecNorm_mulVec_of_unitary hA u
      rw [hu_eig, vecNorm_smul, hu1, mul_one] at h1
      exact h1
    by_cases hgt : M < ‖ζ - 1‖
    · exact ⟨u, ζ, huW, hu1, hu_eig, hζ_norm, hgt⟩
    · push Not at hgt
      let φ : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun y => cip u y
          map_add' := fun x y => cip_add_right u x y
          map_smul' := fun c x => by simpa using cip_smul_right c u x }
      let W' : Submodule ℂ (Fin d → ℂ) := W ⊓ LinearMap.ker φ
      have hW'_le : W' ≤ W := inf_le_left
      have hW'_lt : W' < W := by
        refine lt_of_le_of_ne hW'_le ?_
        intro heq
        have hu_in : u ∈ W' := by rw [heq]; exact huW
        have hzero : cip u u = 0 := hu_in.2
        rw [cip_self, hu1] at hzero
        norm_num at hzero
      have hfin_lt : Module.finrank ℂ W' < k := by
        rw [← hk]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hW'_inv : ∀ y ∈ W', A.mulVec y ∈ W' := by
        intro y hy
        refine ⟨hW y hy.1, ?_⟩
        change cip u (A.mulVec y) = 0
        have h1 : star ζ * cip u (A.mulVec y) = 0 := by
          calc
            star ζ * cip u (A.mulVec y) = cip (ζ • u) (A.mulVec y) := (cip_smul_left ζ u _).symm
            _ = cip (A.mulVec u) (A.mulVec y) := by rw [hu_eig]
            _ = cip u y := cip_mulVec_unitary hA u y
            _ = 0 := hy.2
        have hζ0 : star ζ ≠ 0 := by
          intro h
          have h0 : ζ = 0 := star_eq_zero.mp h
          rw [h0, norm_zero] at hζ_norm
          norm_num at hζ_norm
        exact (mul_eq_zero.mp h1).resolve_left hζ0
      let c : ℂ := cip u v
      let w : Fin d → ℂ := v - c • u
      have hwW : w ∈ W := W.sub_mem hvW (W.smul_mem c huW)
      have horth_w : cip u w = 0 := by
        rw [cip_sub_right, cip_smul_right, cip_self, hu1]
        norm_num [c]
      have hwW' : w ∈ W' := ⟨hwW, horth_w⟩
      have hv_split : v = c • u + w := by simp [w]
      have hv_sq : vecNorm v ^ 2 = ‖c‖ ^ 2 + vecNorm w ^ 2 := by
        conv_lhs => rw [hv_split]
        exact vecNorm_pythag c hu1 horth_w
      have hAv_split : A.mulVec v - v = (c * (ζ - 1)) • u + (A.mulVec w - w) := by
        rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_smul, hu_eig]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have horth_Aw : cip u (A.mulVec w - w) = 0 := by
        have hmem : A.mulVec w - w ∈ W' := W'.sub_mem (hW'_inv w hwW') hwW'
        exact hmem.2
      have hAv_sq : vecNorm (A.mulVec v - v) ^ 2 =
          ‖c‖ ^ 2 * ‖ζ - 1‖ ^ 2 + vecNorm (A.mulVec w - w) ^ 2 := by
        rw [hAv_split, vecNorm_pythag (c * (ζ - 1)) hu1 horth_Aw, norm_mul, mul_pow]
      have hsq_lt : M ^ 2 * vecNorm v ^ 2 < vecNorm (A.mulVec v - v) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hv (mul_nonneg hM (vecNorm_nonneg v)) two_ne_zero
        simpa [mul_pow] using h1
      have hterm_le : ‖c‖ ^ 2 * ‖ζ - 1‖ ^ 2 ≤ ‖c‖ ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgt 2) (sq_nonneg _)
      have hw_sq_lt : M ^ 2 * vecNorm w ^ 2 < vecNorm (A.mulVec w - w) ^ 2 := by
        rw [hv_sq, hAv_sq] at hsq_lt
        linarith
      have hw_lt : M * vecNorm w < vecNorm (A.mulVec w - w) := by
        refine lt_of_pow_lt_pow_left₀ 2 (vecNorm_nonneg _) ?_
        simpa [mul_pow] using hw_sq_lt
      obtain ⟨u', ζ', hu'W', hu'1, hu'_eig, hζ'_norm, hζ'_gt⟩ :=
        ih (Module.finrank ℂ W') hfin_lt W' hW'_inv hwW' hw_lt rfl
      exact ⟨u', ζ', hW'_le hu'W', hu'1, hu'_eig, hζ'_norm, hζ'_gt⟩

/-! ### Frequency power witness -/

private lemma norm_exp_mul_I_sub_one (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h
      linarith
    have hsc2 := Real.sin_sq_add_cos_sq t
    rw [mul_pow, sq_abs]
    nlinarith
  have hL : 0 ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hR : 0 ≤ 2 * |Real.sin (t / 2)| := by positivity
  nlinarith

private lemma dist_pow_le {G : Type} [Group G] [MetricSpace G]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    (a : G) (k : ℕ) :
    dist (a ^ k) 1 ≤ (k : ℝ) * dist a 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    calc
      dist (a * a ^ m) 1 ≤ dist (a * a ^ m) (a * 1) + dist (a * 1) 1 := dist_triangle _ _ _
      _ = dist (a ^ m) 1 + dist a 1 := by rw [(hdist (a ^ m) 1 a).1, mul_one]
      _ ≤ (m : ℝ) * dist a 1 + dist a 1 := by linarith

private lemma rep_pow_mulVec_eig {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Mat d) (a : G) (v : Fin d → ℂ) (ζ : ℂ)
    (heig : (ρ a).mulVec v = ζ • v) (k : ℕ) :
    (ρ (a ^ k)).mulVec v = (ζ ^ k) • v := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
      smul_smul, pow_succ', mul_comm]

lemma exists_power_witness {G : Type} [Group G] [MetricSpace G]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    {d : ℕ} (hd : 0 < d) (ρ : G →* Mat d)
    (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hL : 0 < frequency ρ) :
    ∃ (b : G) (v₀ : Fin d → ℂ),
      vecNorm v₀ = 1 ∧ dist b 1 < 2 * Real.pi / frequency ρ ∧
        1 ≤ vecNorm ((ρ b).mulVec v₀ - v₀) := by
  set L := frequency ρ
  let S : Set ℝ := {K | 0 ≤ K ∧ ∃ v : Fin d → ℂ, vecNorm v = 1 ∧
    ∀ g h : G, vecNorm ((ρ g).mulVec v - (ρ h).mulVec v) ≤ K * dist g h}
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1⟩
  have hnot : L / 2 ∉ S := by
    intro hmem
    have hle : L ≤ L / 2 := csInf_le hbdd hmem
    linarith
  let v₁ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  have hv₁ : vecNorm v₁ = 1 := vecNorm_single ⟨0, hd⟩
  have hex : ∃ g h : G, (L / 2) * dist g h < vecNorm ((ρ g).mulVec v₁ - (ρ h).mulVec v₁) := by
    by_contra hcon
    push Not at hcon
    exact hnot ⟨by linarith, v₁, hv₁, hcon⟩
  obtain ⟨g, h, hgh⟩ := hex
  let a : G := h⁻¹ * g
  have hda : dist a 1 = dist g h := by
    calc
      dist (h⁻¹ * g) 1 = dist (h⁻¹ * g) (h⁻¹ * h) := by simp
      _ = dist g h := (hdist g h h⁻¹).1
  have hna : vecNorm ((ρ a).mulVec v₁ - v₁) = vecNorm ((ρ g).mulVec v₁ - (ρ h).mulVec v₁) := by
    have hmul : (ρ h).mulVec ((ρ a).mulVec v₁ - v₁) = (ρ g).mulVec v₁ - (ρ h).mulVec v₁ := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← map_mul]
      simp [a]
    rw [← hmul, vecNorm_mulVec_of_unitary (hunit h)]
  have hstrict : (L / 2 * dist a 1) * vecNorm v₁ < vecNorm ((ρ a).mulVec v₁ - v₁) := by
    rw [hv₁, mul_one, hda, hna]
    exact hgh
  obtain ⟨v₀, ζ, _, hv₀1, hv₀_eig, hζ_norm, hζ_gt⟩ :=
    exists_unit_eigenvector_ge (hunit a) (⊤ : Submodule ℂ (Fin d → ℂ))
      (fun _ _ => trivial) (mul_nonneg (by linarith) dist_nonneg) trivial hstrict
  let θ : ℝ := Complex.arg ζ
  have hζ_exp : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hζ_le : ‖ζ - 1‖ ≤ |θ| := by
    rw [hζ_exp, norm_exp_mul_I_sub_one]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    linarith
  have hθ_gt : L / 2 * dist a 1 < |θ| := lt_of_lt_of_le hζ_gt hζ_le
  have hθ_pos : 0 < |θ| := lt_of_le_of_lt (mul_nonneg (by linarith) dist_nonneg) hθ_gt
  have hθ_le_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨le_of_lt (Complex.neg_pi_lt_arg ζ), Complex.arg_le_pi ζ⟩
  let k : ℕ := if Real.pi / 2 ≤ |θ| then 1 else Nat.ceil (Real.pi / (2 * |θ|))
  have hk_bounds : Real.pi / 4 ≤ (k : ℝ) * |θ| / 2 ∧ (k : ℝ) * |θ| / 2 ≤ Real.pi / 2 ∧
      (k : ℝ) ≤ Real.pi / |θ| := by
    by_cases hcase : Real.pi / 2 ≤ |θ|
    · simp only [k, hcase, ↓reduceIte, Nat.cast_one, one_mul]
      refine ⟨by linarith, by linarith, ?_⟩
      exact (le_div_iff₀ hθ_pos).mpr (by linarith)
    · push Not at hcase
      simp only [k, not_le.mpr hcase, ↓reduceIte]
      have hceil_ge : Real.pi / (2 * |θ|) ≤ (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) :=
        Nat.le_ceil _
      have hceil_lt : (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) < Real.pi / (2 * |θ|) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hprod_ge : Real.pi / 2 ≤ (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ| := by
        have h1 := mul_le_mul_of_nonneg_right hceil_ge (le_of_lt hθ_pos)
        have h2 : Real.pi / (2 * |θ|) * |θ| = Real.pi / 2 := by field_simp
        linarith
      have hprod_lt : (Nat.ceil (Real.pi / (2 * |θ|)) : ℝ) * |θ| < Real.pi := by
        have h1 := mul_lt_mul_of_pos_right hceil_lt hθ_pos
        have h2 : (Real.pi / (2 * |θ|) + 1) * |θ| = Real.pi / 2 + |θ| := by field_simp
        linarith
      refine ⟨by linarith, by linarith, (le_div_iff₀ hθ_pos).mpr (le_of_lt hprod_lt)⟩
  refine ⟨a ^ k, v₀, hv₀1, ?_, ?_⟩
  · have h1 : dist (a ^ k) 1 ≤ (Real.pi / |θ|) * dist a 1 :=
      le_trans (dist_pow_le hdist a k) (mul_le_mul_of_nonneg_right hk_bounds.2.2 dist_nonneg)
    have h2 : (Real.pi / |θ|) * dist a 1 < 2 * Real.pi / L := by
      rw [lt_div_iff₀ hL]
      have hpi_pos : 0 < 2 * Real.pi / |θ| := by positivity
      have hmul := mul_lt_mul_of_pos_left hθ_gt hpi_pos
      have hLhs : (2 * Real.pi / |θ|) * (L / 2 * dist a 1) = (Real.pi / |θ|) * dist a 1 * L := by
        ring
      have hRhs : (2 * Real.pi / |θ|) * |θ| = 2 * Real.pi := by field_simp
      linarith
    exact lt_of_le_of_lt h1 h2
  · have heig_k : (ρ (a ^ k)).mulVec v₀ - v₀ = (ζ ^ k - 1) • v₀ := by
      rw [rep_pow_mulVec_eig ρ a v₀ ζ hv₀_eig k, sub_smul, one_smul]
    rw [heig_k, vecNorm_smul, hv₀1, mul_one]
    have hpow_exp : ζ ^ k = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hζ_exp, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow_exp, norm_exp_mul_I_sub_one]
    have habs_sin : |Real.sin ((k : ℝ) * θ / 2)| = Real.sin ((k : ℝ) * |θ| / 2) := by
      have hsin_nonneg : 0 ≤ Real.sin ((k : ℝ) * |θ| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rcases le_or_gt 0 θ with hθ0 | hθ0
      · rw [abs_of_nonneg hθ0] at hsin_nonneg ⊢
        exact abs_of_nonneg hsin_nonneg
      · rw [abs_of_neg hθ0] at hsin_nonneg ⊢
        have hneg : (k : ℝ) * θ / 2 = -((k : ℝ) * (-θ) / 2) := by ring
        rw [hneg, Real.sin_neg, abs_neg]
        exact abs_of_nonneg hsin_nonneg
    rw [habs_sin]
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin ((k : ℝ) * |θ| / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hk_bounds.2.1 hk_bounds.1
    rw [Real.sin_pi_div_four] at hsin_ge
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

/-! ### Spectral gap lower bound via translation by b -/

lemma norm_sub_one_ge {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    {d : ℕ} (ρ : G →* Mat d) (hunit : ∀ g, (ρ g)ᴴ * ρ g = 1)
    (hsmooth : ∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j))
    {δ : ℝ} (hδ : 0 < δ) {lam : ℂ} (hlam : avgBall μ ρ δ = lam • (1 : Mat d))
    {b : G} {v₀ : Fin d → ℂ} (hv₀ : vecNorm v₀ = 1)
    (hb_dist : dist b 1 < δ / 2) (hb_move : 1 ≤ vecNorm ((ρ b).mulVec v₀ - v₀)) :
    μ.real (Metric.ball (1 : G) (δ / 2)) / (8 * μ.real (Metric.ball (1 : G) δ)) ≤ ‖lam - 1‖ := by
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  have : MeasurableMul G := ContinuousMul.measurableMul
  have : Measure.IsMulRightInvariant μ := compact_haar_isMulRightInvariant μ
  have hmpos : 0 < μ.real (Metric.ball (1 : G) δ) := ball_measureReal_pos μ hδ
  have hρc : ∀ i j, Continuous (fun g => ρ g i j) := fun i j => (hsmooth i j).continuous
  let B : Set G := Metric.ball (1 : G) δ
  let B2 : Set G := Metric.ball (1 : G) (δ / 2)
  let F : G → ℝ := fun u => vecNorm ((ρ u).mulVec v₀ - v₀) ^ 2
  have hF_cont : Continuous F := by
    have hfun : F = fun u => ∑ i, ‖(∑ j, ρ u i j * v₀ j) - v₀ i‖ ^ 2 := by
      ext u
      simp [F, vecNorm_sq, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_finsetSum _ fun j _ => (hρc i j).mul continuous_const).sub
        continuous_const).norm.pow 2
  have hF_int : Integrable F μ :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_eval : ∫ u in B, F u ∂μ = 2 * μ.real B * (1 - lam).re := by
    have hpt : ∀ u : G, F u = 2 * (∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i)).re :=
      fun u => vecNorm_sub_sq_unitary (hunit u) v₀
    have hmul_cont : ∀ i : Fin d, Continuous (fun u => (ρ u).mulVec v₀ i) := fun i => by
      have hfun : (fun u => (ρ u).mulVec v₀ i) = fun u => ∑ j, ρ u i j * v₀ j := by
        ext u; rfl
      rw [hfun]
      exact continuous_finsetSum _ fun j _ => (hρc i j).mul continuous_const
    have h_inner_cont : Continuous (fun u => ∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i)) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_const.sub (hmul_cont i))
    have h_inner_int : IntegrableOn (fun u => ∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i)) B μ :=
      (h_inner_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have h_inner_c : ∫ u in B, (∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i)) ∂μ =
        (μ.real B : ℂ) * (1 - lam) := by
      rw [integral_finsetSum]
      · have hterm : ∀ i : Fin d,
            ∫ u in B, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i) ∂μ =
              (μ.real B : ℂ) * (1 - lam) * (star (v₀ i) * v₀ i) := by
          intro i
          rw [integral_const_mul, integral_sub]
          · have hvec : ∫ u in B, (ρ u).mulVec v₀ i ∂μ = (μ.real B : ℂ) * (lam * v₀ i) := by
              simp only [Matrix.mulVec, dotProduct]
              rw [integral_finsetSum]
              · have hjk : ∀ j : Fin d,
                    ∫ u in B, ρ u i j * v₀ j ∂μ = (μ.real B : ℂ) * (lam * (1 : Mat d) i j) * v₀ j := by
                  intro j
                  rw [integral_mul_const]
                  have hv := congrArg (fun A : Mat d => A i j) hlam
                  simp only [avgBall, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hv
                  have hm0 : (μ.real B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hmpos)
                  have havg : ∫ u in B, ρ u i j ∂μ = (μ.real B : ℂ) * (lam * (1 : Mat d) i j) := by
                    calc
                      ∫ u in B, ρ u i j ∂μ
                          = (μ.real B : ℂ) * (((μ.real B : ℂ))⁻¹ * ∫ u in B, ρ u i j ∂μ) := by
                            rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
                      _ = (μ.real B : ℂ) * (lam * (1 : Mat d) i j) := by
                            simpa [B] using congrArg ((μ.real B : ℂ) * ·) hv
                  rw [havg]
                simp_rw [hjk]
                rw [Finset.sum_eq_single i]
                · simp; ring
                · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              · intro j _
                exact (((hρc i j).mul continuous_const).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn
            have hconst : ∫ _u in B, v₀ i ∂μ = (μ.real B : ℂ) * v₀ i := by
              rw [setIntegral_const, Complex.real_smul]
            rw [hconst, hvec]
            ring
          · exact integrableOn_const
          · exact ((hmul_cont i).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        have hsum1 : (∑ i, star (v₀ i) * v₀ i) = 1 := by
          change cip v₀ v₀ = 1
          rw [cip_self, hv₀]
          norm_num
        rw [hsum1, mul_one]
      · intro i _
        exact ((continuous_const.mul (continuous_const.sub (hmul_cont i))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
    have hre : ∫ u in B, (∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i)).re ∂μ =
        (∫ u in B, ∑ i, star (v₀ i) * (v₀ i - (ρ u).mulVec v₀ i) ∂μ).re :=
      integral_re h_inner_int
    simp_rw [hpt]
    rw [integral_const_mul, hre, h_inner_c, Complex.mul_re]
    simp [mul_assoc]
  have hpt_half : ∀ h : G, (1 / 2 : ℝ) ≤ F (h * b) + F h := by
    intro h
    have hmove : 1 ≤ vecNorm ((ρ (h * b)).mulVec v₀ - (ρ h).mulVec v₀) := by
      have hm : (ρ h).mulVec ((ρ b).mulVec v₀ - v₀) =
          (ρ (h * b)).mulVec v₀ - (ρ h).mulVec v₀ := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← map_mul]
      rw [← hm, vecNorm_mulVec_of_unitary (hunit h)]
      exact hb_move
    have htri : 1 ≤ vecNorm ((ρ (h * b)).mulVec v₀ - v₀) + vecNorm ((ρ h).mulVec v₀ - v₀) := by
      have hsym : vecNorm (v₀ - (ρ h).mulVec v₀) = vecNorm ((ρ h).mulVec v₀ - v₀) := by
        have hneg : v₀ - (ρ h).mulVec v₀ = (-1 : ℂ) • ((ρ h).mulVec v₀ - v₀) := by
          ext i; simp
        rw [hneg, vecNorm_smul]
        simp
      calc
        1 ≤ vecNorm ((ρ (h * b)).mulVec v₀ - (ρ h).mulVec v₀) := hmove
        _ ≤ vecNorm ((ρ (h * b)).mulVec v₀ - v₀) + vecNorm (v₀ - (ρ h).mulVec v₀) :=
            vecNorm_sub_le _ _ _
        _ = vecNorm ((ρ (h * b)).mulVec v₀ - v₀) + vecNorm ((ρ h).mulVec v₀ - v₀) := by rw [hsym]
    set x := vecNorm ((ρ (h * b)).mulVec v₀ - v₀)
    set y := vecNorm ((ρ h).mulVec v₀ - v₀)
    have hsq : 1 ≤ (x + y) ^ 2 := by nlinarith
    have h2 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
    change (1 / 2 : ℝ) ≤ x ^ 2 + y ^ 2
    linarith
  have hshift_le : ∫ h in B2, F (h * b) ∂μ ≤ ∫ u in B, F u ∂μ := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have h_ind_le : ∀ h : G, B2.indicator (fun x => F (x * b)) h ≤ B.indicator F (h * b) := by
      intro h
      by_cases hh : h ∈ B2
      · have hhb : h * b ∈ B := by
          rw [Metric.mem_ball] at hh ⊢
          calc
            dist (h * b) 1 ≤ dist (h * b) h + dist h 1 := dist_triangle _ _ _
            _ = dist b 1 + dist h 1 := by
                have h1 : dist (h * b) (h * 1) = dist b 1 := (hdist b 1 h).1
                simpa using h1
            _ < δ / 2 + δ / 2 := add_lt_add hb_dist hh
            _ = δ := by ring
        rw [Set.indicator_of_mem hh, Set.indicator_of_mem hhb]
      · rw [Set.indicator_of_notMem hh]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hFb_int_all : Integrable (fun x => F (x * b)) μ :=
      (hF_cont.comp (continuous_mul_const b)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : Integrable (B2.indicator (fun x => F (x * b))) μ :=
      hFb_int_all.indicator measurableSet_ball
    have h2 : Integrable (fun h => B.indicator F (h * b)) μ := by
      have heq : (fun h => B.indicator F (h * b)) =
          ((· * b) ⁻¹' B).indicator (fun x => F (x * b)) := by
        ext h
        by_cases hh : h * b ∈ B
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show h ∈ (· * b) ⁻¹' B from hh)]
        · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (show h ∉ (· * b) ⁻¹' B from hh)]
      rw [heq]
      exact hFb_int_all.indicator (measurableSet_ball.preimage (continuous_mul_const b).measurable)
    calc
      ∫ h, B2.indicator (fun x => F (x * b)) h ∂μ
          ≤ ∫ h, B.indicator F (h * b) ∂μ := integral_mono h1 h2 h_ind_le
      _ = ∫ u, B.indicator F u ∂μ := integral_mul_right_eq_self (B.indicator F) b
  have hsub_le : ∫ h in B2, F h ∂μ ≤ ∫ u in B, F u ∂μ := by
    refine setIntegral_mono_set hF_int.integrableOn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    exact Filter.Eventually.of_forall (Metric.ball_subset_ball (by linarith))
  have hsum_int : (1 / 2 : ℝ) * μ.real B2 ≤ 2 * ∫ u in B, F u ∂μ := by
    have hFb_on : IntegrableOn (fun h => F (h * b)) B2 μ :=
      ((hF_cont.comp (continuous_mul_const b)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have h1 : ∫ _h in B2, (1 / 2 : ℝ) ∂μ ≤ ∫ h in B2, (F (h * b) + F h) ∂μ :=
      setIntegral_mono_on integrableOn_const (hFb_on.add hF_int.integrableOn)
        measurableSet_ball (fun h _ => hpt_half h)
    rw [setIntegral_const, smul_eq_mul, integral_add hFb_on hF_int.integrableOn] at h1
    linarith
  rw [hF_eval] at hsum_int
  have hre_le : (1 - lam).re ≤ ‖lam - 1‖ := by
    calc
      (1 - lam).re ≤ ‖1 - lam‖ := Complex.re_le_norm _
      _ = ‖lam - 1‖ := norm_sub_rev 1 lam
  have hbound : μ.real B2 ≤ (8 * μ.real B) * ‖lam - 1‖ := by
    have h4 : 4 * μ.real B * (1 - lam).re ≤ 4 * μ.real B * ‖lam - 1‖ :=
      mul_le_mul_of_nonneg_left hre_le (by linarith)
    linarith
  exact (div_le_iff₀ (by linarith : 0 < 8 * μ.real B)).mpr (by linarith)

/-! ### Metric ball doubling via maximal Euclidean packing -/

lemma ball_measureReal_doubling {n : ℕ} {G : Type} [Group G] [MetricSpace G] [CompactSpace G]
    [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (hdist : ∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b)
    {r K : ℝ} (hK : 1 ≤ K)
    (hlip : ∀ g ∈ Metric.ball (1 : G) r, ∀ h ∈ Metric.ball (1 : G) r,
      K⁻¹ * dist g h ≤ dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ∧
      dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ≤ K * dist g h)
    {δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    μ.real (Metric.ball (1 : G) δ) ≤ (8 * K ^ 2) ^ n * μ.real (Metric.ball (1 : G) (δ / 2)) := by
  classical
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  let φ : G → Model n := chartAt (Model n) (1 : G)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  by_cases hn : n = 0
  · subst hn
    have hsub : Metric.ball (1 : G) δ ⊆ Metric.ball (1 : G) (δ / 2) := by
      intro g hg
      have hg_r : g ∈ Metric.ball (1 : G) r := Metric.ball_subset_ball (le_of_lt hδr) hg
      have h1_r : (1 : G) ∈ Metric.ball (1 : G) r := Metric.mem_ball_self (lt_trans hδ hδr)
      have h0 : dist (φ g) (φ 1) = 0 := by
        have heq : φ g = φ 1 := Subsingleton.elim _ _
        rw [heq, dist_self]
      have hle := (hlip g hg_r 1 h1_r).1
      rw [h0] at hle
      have hd0 : dist g 1 ≤ 0 := by
        have hpos : 0 < K⁻¹ := inv_pos.mpr hKpos
        nlinarith
      rw [Metric.mem_ball]
      linarith
    have hle := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    simpa [Measure.real] using hle
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hpack : ∀ F : Finset G,
      (∀ g ∈ F, g ∈ Metric.ball (1 : G) δ) →
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ / 2 ≤ dist g h) →
      (F.card : ℝ) ≤ (8 * K ^ 2) ^ n := by
    intro F hFsub hFsep
    let rad : ℝ := δ / (4 * K)
    let Rad : ℝ := 2 * K * δ
    have hrad : 0 < rad := by positivity
    have hRad : 0 < Rad := by positivity
    have hdisj : Set.PairwiseDisjoint (F : Set G) (fun g => Metric.ball (φ g) rad) := by
      intro g hg h hh hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hyg hyh
      rw [Metric.mem_ball] at hyg hyh
      have h1 : dist (φ g) (φ h) < δ / (2 * K) := by
        calc
          dist (φ g) (φ h) ≤ dist (φ g) y + dist y (φ h) := dist_triangle _ _ _
          _ = dist y (φ g) + dist y (φ h) := by rw [dist_comm (φ g) y]
          _ < rad + rad := add_lt_add hyg hyh
          _ = δ / (2 * K) := by simp only [rad]; ring
      have hg_r : g ∈ Metric.ball (1 : G) r := Metric.ball_subset_ball (le_of_lt hδr) (hFsub g hg)
      have hh_r : h ∈ Metric.ball (1 : G) r := Metric.ball_subset_ball (le_of_lt hδr) (hFsub h hh)
      have h2 : δ / (2 * K) ≤ dist (φ g) (φ h) := by
        calc
          δ / (2 * K) = K⁻¹ * (δ / 2) := by ring
          _ ≤ K⁻¹ * dist g h := mul_le_mul_of_nonneg_left (hFsep g hg h hh hne) (inv_nonneg.mpr (le_of_lt hKpos))
          _ ≤ dist (φ g) (φ h) := (hlip g hg_r h hh_r).1
      linarith
    have hsub_big : (⋃ g ∈ F, Metric.ball (φ g) rad) ⊆ Metric.ball (φ 1) Rad := by
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨g, hgF, hyg⟩ := hy
      rw [Metric.mem_ball] at hyg ⊢
      have hg_r : g ∈ Metric.ball (1 : G) r := Metric.ball_subset_ball (le_of_lt hδr) (hFsub g hgF)
      have h1_r : (1 : G) ∈ Metric.ball (1 : G) r := Metric.mem_ball_self (lt_trans hδ hδr)
      have hdg : dist g 1 < δ := Metric.mem_ball.mp (hFsub g hgF)
      have hinv : δ / (4 * K) ≤ K * δ := by
        have h1 : 1 ≤ 4 * K ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity : 0 < 4 * K)]
        nlinarith
      calc
        dist y (φ 1) ≤ dist y (φ g) + dist (φ g) (φ 1) := dist_triangle _ _ _
        _ < rad + K * dist g 1 := add_lt_add_of_lt_of_le hyg (hlip g hg_r 1 h1_r).2
        _ < rad + K * δ := by nlinarith
        _ ≤ Rad := by simp only [rad, Rad]; linarith
    have hvol_sum : ∑ g ∈ F, volume (Metric.ball (φ g) rad) ≤ volume (Metric.ball (φ 1) Rad) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      exact measure_mono hsub_big
    have hfin : Module.finrank ℝ (Model n) = n := finrank_euclideanSpace_fin
    have hball_vol : ∀ (x : Model n) {R : ℝ}, 0 < R →
        volume (Metric.ball x R) = ENNReal.ofReal R ^ n * volume (Metric.ball (0 : Model n) 1) := by
      intro x R hR
      rw [Measure.addHaar_ball volume x (le_of_lt hR), hfin, ENNReal.ofReal_pow (le_of_lt hR)]
    have hV1_pos : volume (Metric.ball (0 : Model n) 1) ≠ 0 :=
      ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩)
    have hV1_top : volume (Metric.ball (0 : Model n) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hV1_real_pos : 0 < (volume (Metric.ball (0 : Model n) 1)).toReal :=
      ENNReal.toReal_pos hV1_pos hV1_top
    simp_rw [hball_vol _ hrad] at hvol_sum
    rw [hball_vol _ hRad, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_sum
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hV1_top) hvol_sum
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (le_of_lt hrad), ENNReal.toReal_ofReal (le_of_lt hRad)] at htr
    have hreal : (F.card : ℝ) * rad ^ n ≤ Rad ^ n := le_of_mul_le_mul_right htr hV1_real_pos
    have hratio : Rad / rad = 8 * K ^ 2 := by
      simp only [Rad, rad]
      field_simp
      ring
    calc
      (F.card : ℝ) ≤ Rad ^ n / rad ^ n := (le_div_iff₀ (pow_pos hrad n)).mpr hreal
      _ = (Rad / rad) ^ n := (div_pow Rad rad n).symm
      _ = (8 * K ^ 2) ^ n := by rw [hratio]
  let S_cards : Set ℕ := {m | ∃ F : Finset G,
    (∀ g ∈ F, g ∈ Metric.ball (1 : G) δ) ∧
    (∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ / 2 ≤ dist g h) ∧
    F.card = m}
  have hS_ne : S_cards.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hS_bdd : BddAbove S_cards := by
    refine ⟨Nat.floor ((8 * K ^ 2) ^ n), ?_⟩
    rintro m ⟨F, hsub, hsep, rfl⟩
    exact Nat.le_floor (hpack F hsub hsep)
  obtain ⟨F, hFsub, hFsep, hFcard⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hcover : Metric.ball (1 : G) δ ⊆ ⋃ g ∈ F, Metric.ball g (δ / 2) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, Metric.mem_ball, not_lt] at hnot
    have hxF : x ∉ F := by
      intro hxmem
      have h0 := hnot x hxmem
      rw [dist_self] at h0
      linarith
    let F' : Finset G := insert x F
    have hF'sub : ∀ g ∈ F', g ∈ Metric.ball (1 : G) δ := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgF
      · exact hx
      · exact hFsub g hgF
    have hF'sep : ∀ g ∈ F', ∀ h ∈ F', g ≠ h → δ / 2 ≤ dist g h := by
      intro g hg h hh hne
      rcases Finset.mem_insert.mp hg with rfl | hgF <;>
        rcases Finset.mem_insert.mp hh with rfl | hhF
      · exact absurd rfl hne
      · exact hnot h hhF
      · rw [dist_comm]; exact hnot g hgF
      · exact hFsep g hgF h hhF hne
    have hmem' : F.card + 1 ∈ S_cards :=
      ⟨F', hF'sub, hF'sep, Finset.card_insert_of_notMem hxF⟩
    have hle' : F.card + 1 ≤ sSup S_cards := le_csSup hS_bdd hmem'
    omega
  have hball_eq : ∀ g : G, μ (Metric.ball g (δ / 2)) = μ (Metric.ball (1 : G) (δ / 2)) := by
    intro g
    have hpre : Metric.ball g (δ / 2) = (g⁻¹ * ·) ⁻¹' Metric.ball (1 : G) (δ / 2) := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball]
      have hd : dist (g⁻¹ * x) 1 = dist x g := by
        calc
          dist (g⁻¹ * x) 1 = dist (g⁻¹ * x) (g⁻¹ * g) := by simp
          _ = dist x g := (hdist x g g⁻¹).1
      rw [hd]
    rw [hpre, ← Measure.map_apply (continuous_const_mul g⁻¹).measurable measurableSet_ball,
      map_mul_left_eq_self μ g⁻¹]
  have hmeas_le : μ (Metric.ball (1 : G) δ) ≤ (F.card : ENNReal) * μ (Metric.ball (1 : G) (δ / 2)) := by
    calc
      μ (Metric.ball (1 : G) δ) ≤ μ (⋃ g ∈ F, Metric.ball g (δ / 2)) := measure_mono hcover
      _ ≤ ∑ g ∈ F, μ (Metric.ball g (δ / 2)) := measure_biUnion_finset_le F _
      _ = ∑ _g ∈ F, μ (Metric.ball (1 : G) (δ / 2)) := Finset.sum_congr rfl fun g _ => hball_eq g
      _ = (F.card : ENNReal) * μ (Metric.ball (1 : G) (δ / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hreal_le : μ.real (Metric.ball (1 : G) δ) ≤
      (F.card : ℝ) * μ.real (Metric.ball (1 : G) (δ / 2)) := by
    have hne : (F.card : ENNReal) * μ (Metric.ball (1 : G) (δ / 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _)
    have htr := ENNReal.toReal_mono hne hmeas_le
    simpa [Measure.real, ENNReal.toReal_mul] using htr
  exact le_trans hreal_le
    (mul_le_mul_of_nonneg_right (hpack F hFsub hFsep) ENNReal.toReal_nonneg)

lemma frequency_nonneg {G : Type} [Group G] [MetricSpace G] {d : ℕ} (ρ : G →* Mat d) :
    0 ≤ frequency ρ :=
  Real.sInf_nonneg fun _ hx => hx.1

theorem main_proof :
    ∀ (n : ℕ) (G : Type) [Group G] [MetricSpace G] [CompactSpace G]
      [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ],
      (∀ a b g : G, dist (g * a) (g * b) = dist a b ∧ dist (a * g) (b * g) = dist a b) →
      (∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ Metric.ball (1 : G) r ⊆ (chartAt (Model n) (1 : G)).source ∧
        ∀ g ∈ Metric.ball (1 : G) r, ∀ h ∈ Metric.ball (1 : G) r,
          K⁻¹ * dist g h ≤ dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ∧
          dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ≤ K * dist g h) →
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ) (ρ : G →* Mat d) (f : G → ℂ) (H : ℝ),
          0 < d → irreducible ρ → (∀ g, (ρ g)ᴴ * ρ g = 1) →
          (∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j)) →
          Continuous f → 0 ≤ H →
          (∀ g h, ‖f g - f h‖ ≤ H * (dist g h) ^ α) →
          blockNorm μ ρ f ≤ C * (Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) + H) /
            (1 + frequency ρ) ^ α := by
  intro n G _ _ _ _ _ _ _ μ _ _ hdist hchart α hα0 _hα1
  have : IsTopologicalGroup G := lieGroup_isTopologicalGroup n G
  obtain ⟨r, K, hr, hK, _hsrc, hlip⟩ := hchart
  let C₁ : ℝ := (1 + 8 * Real.pi / r) ^ α
  let C₂ : ℝ := 8 * (8 * K ^ 2) ^ n * (4 * Real.pi + r / 2) ^ α
  let C : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) α
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  refine ⟨C, hC_pos, ?_⟩
  intro d ρ f H hd hirr hunit hsmooth hf hH hhold
  set L := frequency ρ
  have hL_nonneg : 0 ≤ L := frequency_nonneg ρ
  have h1L_pos : 0 < 1 + L := by linarith
  have hdenom_pos : 0 < (1 + L) ^ α := Real.rpow_pos_of_pos h1L_pos α
  by_cases hlow : L ≤ 8 * Real.pi / r
  · have hpow_le : (1 + L) ^ α ≤ C := by
      calc
        (1 + L) ^ α ≤ (1 + 8 * Real.pi / r) ^ α :=
          Real.rpow_le_rpow (le_of_lt h1L_pos) (by linarith) (le_of_lt hα0)
        _ ≤ C := le_max_left C₁ C₂
    have hbessel : blockNorm μ ρ f ≤ Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) :=
      blockNorm_le_L2 μ hd ρ hirr hunit hsmooth f hf
    have hL2_nonneg : 0 ≤ Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) := Real.sqrt_nonneg _
    rw [le_div_iff₀ hdenom_pos]
    calc
      blockNorm μ ρ f * (1 + L) ^ α
          ≤ Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) * C :=
            mul_le_mul hbessel hpow_le (le_of_lt hdenom_pos) hL2_nonneg
      _ = C * Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) := mul_comm _ _
      _ ≤ C * (Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) + H) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
  · push Not at hlow
    have hL_pos : 0 < L := lt_trans (by positivity) hlow
    let δ : ℝ := 4 * Real.pi / L
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_half : δ < r / 2 := by
      have h1 : 4 * Real.pi < (r / 2) * L := by
        have h2 := mul_lt_mul_of_pos_left hlow (by positivity : 0 < r / 2)
        have h3 : (r / 2) * (8 * Real.pi / r) = 4 * Real.pi := by field_simp; ring
        linarith
      exact (div_lt_iff₀ hL_pos).mpr (by linarith)
    have hδ_lt_r : δ < r := by linarith
    obtain ⟨lam, hlam⟩ := exists_ball_eigenvalue μ hdist hd ρ hirr hunit hsmooth (δ := δ)
    obtain ⟨b, v₀, hv₀, hb_dist, hb_move⟩ := exists_power_witness hdist hd ρ hunit hL_pos
    have hb_dist' : dist b 1 < δ / 2 := by
      have hhalf : δ / 2 = 2 * Real.pi / L := by simp only [δ]; ring
      rwa [hhalf]
    have hgap := norm_sub_one_ge μ hdist ρ hunit hsmooth hδ_pos hlam hv₀ hb_dist' hb_move
    have hdoub := ball_measureReal_doubling μ hdist hK hlip hδ_pos hδ_lt_r
    have hm_pos : 0 < μ.real (Metric.ball (1 : G) δ) := ball_measureReal_pos μ hδ_pos
    have hm2_pos : 0 < μ.real (Metric.ball (1 : G) (δ / 2)) := ball_measureReal_pos μ (by positivity)
    have hKpow_pos : 0 < (8 * K ^ 2) ^ n := by positivity
    have hgap_const : (8 * (8 * K ^ 2) ^ n)⁻¹ ≤ ‖lam - 1‖ := by
      have hratio : (8 * (8 * K ^ 2) ^ n)⁻¹ ≤
          μ.real (Metric.ball (1 : G) (δ / 2)) / (8 * μ.real (Metric.ball (1 : G) δ)) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact le_trans hratio hgap
    have hhold_bd := spectral_gap_holder_bound μ hdist hd ρ hirr hunit hsmooth f hf
      hH hα0 hδ_pos hhold hlam
    have hbn_le : blockNorm μ ρ f ≤ 8 * (8 * K ^ 2) ^ n * (H * δ ^ α) := by
      have h1 : (8 * (8 * K ^ 2) ^ n)⁻¹ * blockNorm μ ρ f ≤ H * δ ^ α :=
        le_trans (mul_le_mul_of_nonneg_right hgap_const (Real.sqrt_nonneg _)) hhold_bd
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * (8 * K ^ 2) ^ n)
      have hcancel : 8 * (8 * K ^ 2) ^ n * ((8 * (8 * K ^ 2) ^ n)⁻¹ * blockNorm μ ρ f) =
          blockNorm μ ρ f := by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    have hδ_mul : δ * (1 + L) ≤ 4 * Real.pi + r / 2 := by
      have h1 : δ * (1 + L) = δ + 4 * Real.pi := by
        simp only [δ]
        field_simp
      linarith
    have hδ_le : δ ≤ (4 * Real.pi + r / 2) / (1 + L) :=
      (le_div_iff₀ h1L_pos).mpr hδ_mul
    have hδ_pow : δ ^ α ≤ (4 * Real.pi + r / 2) ^ α / (1 + L) ^ α := by
      calc
        δ ^ α ≤ ((4 * Real.pi + r / 2) / (1 + L)) ^ α :=
          Real.rpow_le_rpow (le_of_lt hδ_pos) hδ_le (le_of_lt hα0)
        _ = (4 * Real.pi + r / 2) ^ α / (1 + L) ^ α :=
          Real.div_rpow (by positivity) (le_of_lt h1L_pos) α
    have hC₂_le : C₂ ≤ C := le_max_right C₁ C₂
    have hL2_nonneg : 0 ≤ Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) := Real.sqrt_nonneg _
    calc
      blockNorm μ ρ f ≤ 8 * (8 * K ^ 2) ^ n * (H * δ ^ α) := hbn_le
      _ ≤ 8 * (8 * K ^ 2) ^ n * (H * ((4 * Real.pi + r / 2) ^ α / (1 + L) ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_pow hH) (by positivity)
      _ = C₂ * H / (1 + L) ^ α := by simp only [C₂]; ring
      _ ≤ C * H / (1 + L) ^ α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂_le hH) (le_of_lt hdenom_pos)
      _ ≤ C * (Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂μ) + H) / (1 + L) ^ α :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)) (le_of_lt hdenom_pos)

end MO303381

theorem OMA.solution : type_of% @OMA.S_mo_303381.main :=
  MO303381.main_proof
