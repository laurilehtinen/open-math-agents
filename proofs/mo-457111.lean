import OMAStatements.S_mo_457111

namespace MO457111

open scoped Matrix.Norms.L2Operator BigOperators Pointwise
open OMA.S_mo_457111

lemma l2_opNorm_le_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ x : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ≤ C * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  rw [ContinuousLinearMap.opNorm_le_iff hC]
  constructor <;> intro h x
  · simpa [LinearEquiv.trans_apply, Matrix.toLpLin_apply] using h x
  · simpa [LinearEquiv.trans_apply, Matrix.toLpLin_apply] using h x

lemma norm_sq_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

lemma mulVec_eq_sum_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (A.mulVec x.ofLp) =
      ∑ i : Fin n, (hA.eigenvalues i * (hA.eigenvectorBasis.repr x).ofLp i) •
        hA.eigenvectorBasis i := by
  have hx : x = ∑ i : Fin n, (hA.eigenvectorBasis.repr x).ofLp i • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr x).symm
  have hlin : WithLp.toLp 2 (A.mulVec x.ofLp) = (Matrix.toLpLin 2 2 A) x := by
    simp [Matrix.toLpLin_apply]
  rw [hlin]
  conv_lhs => rw [hx]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
  ext k
  simp [mul_assoc, mul_comm, mul_left_comm]

lemma l2_opNorm_sub_scalar_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i : Fin n, |hA.eigenvalues i - c| ≤ C) :
    ‖A - Matrix.diagonal (fun _ => c)‖ ≤ C := by
  rw [l2_opNorm_le_iff _ hC]
  intro x
  have hx : x = ∑ i : Fin n, (hA.eigenvectorBasis.repr x).ofLp i • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr x).symm
  have hact : WithLp.toLp 2 ((A - Matrix.diagonal (fun _ => c)).mulVec x.ofLp) =
      ∑ i : Fin n, ((hA.eigenvalues i - c) * (hA.eigenvectorBasis.repr x).ofLp i) •
        hA.eigenvectorBasis i := by
    have h1 : WithLp.toLp 2 ((A - Matrix.diagonal (fun _ => c)).mulVec x.ofLp) =
        WithLp.toLp 2 (A.mulVec x.ofLp) - c • x := by
      ext k
      simp [Matrix.sub_mulVec]
    rw [h1, mulVec_eq_sum_eigenvector hA x]
    conv_lhs => rhs; rw [hx]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  have hnorm_sq : ‖WithLp.toLp 2 ((A - Matrix.diagonal (fun _ => c)).mulVec x.ofLp)‖ ^ 2 =
      ∑ i : Fin n, ((hA.eigenvalues i - c) * (hA.eigenvectorBasis.repr x).ofLp i) ^ 2 := by
    rw [hact, ← hA.eigenvectorBasis.repr.norm_map, norm_sq_euclidean]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    simp [map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
  have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, ((hA.eigenvectorBasis.repr x).ofLp i) ^ 2 := by
    rw [← hA.eigenvectorBasis.repr.norm_map, norm_sq_euclidean]
  have hle_sq : ‖WithLp.toLp 2 ((A - Matrix.diagonal (fun _ => c)).mulVec x.ofLp)‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hx_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (hA.eigenvalues i - c) ^ 2 ≤ C ^ 2 := by
      have := h i
      nlinarith [abs_nonneg (hA.eigenvalues i - c), sq_abs (hA.eigenvalues i - c)]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hnonneg : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((A - Matrix.diagonal (fun _ => c)).mulVec x.ofLp))]

lemma l2_opNorm_sub_scalar_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (c : ℝ) (i : Fin n) :
    |hA.eigenvalues i - c| ≤ ‖A - Matrix.diagonal (fun _ => c)‖ := by
  let v := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hmv : (A - Matrix.diagonal (fun _ => c)).mulVec v.ofLp =
      (hA.eigenvalues i - c) • v.ofLp := by
    ext k
    have h1 := congrFun (hA.mulVec_eigenvectorBasis i) k
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at h1 ⊢
    rw [h1]
    ring
  have hbd := Matrix.l2_opNorm_mulVec (A - Matrix.diagonal (fun _ => c)) v
  have hvec : (EuclideanSpace.equiv (Fin n) ℝ).symm
      ((A - Matrix.diagonal (fun _ => c)).mulVec v.ofLp) =
      (hA.eigenvalues i - c) • v := by
    ext k
    simp [hmv]
  rw [hvec, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at hbd
  exact hbd

def permConj {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A (σ i) (σ j)

lemma l2_opNorm_permConj_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖permConj σ A‖ ≤ ‖A‖ := by
  rw [l2_opNorm_le_iff _ (norm_nonneg A)]
  intro x
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => x.ofLp (σ.symm j))
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_euclidean, norm_sq_euclidean]
      exact Equiv.sum_comp σ.symm (fun k => (x.ofLp k) ^ 2)
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hact_norm : ‖WithLp.toLp 2 ((permConj σ A).mulVec x.ofLp)‖ =
      ‖WithLp.toLp 2 (A.mulVec y.ofLp)‖ := by
    have hsq : ‖WithLp.toLp 2 ((permConj σ A).mulVec x.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (A.mulVec y.ofLp)‖ ^ 2 := by
      rw [norm_sq_euclidean, norm_sq_euclidean]
      have hentry : ∀ i : Fin n,
          ((permConj σ A).mulVec x.ofLp) i = (A.mulVec y.ofLp) (σ i) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, permConj, Matrix.of_apply, y]
        calc
          ∑ j : Fin n, A (σ i) (σ j) * x.ofLp j
              = ∑ j : Fin n, A (σ i) (σ j) * x.ofLp (σ.symm (σ j)) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  simp
          _ = ∑ j : Fin n, A (σ i) j * x.ofLp (σ.symm j) :=
                  Equiv.sum_comp σ (fun j => A (σ i) j * x.ofLp (σ.symm j))
      calc
        ∑ i : Fin n, (((permConj σ A).mulVec x.ofLp) i) ^ 2
            = ∑ i : Fin n, ((A.mulVec y.ofLp) (σ i)) ^ 2 := by
                apply Finset.sum_congr rfl; intro i _; rw [hentry]
        _ = ∑ j : Fin n, ((A.mulVec y.ofLp) j) ^ 2 :=
                Equiv.sum_comp σ (fun j => ((A.mulVec y.ofLp) j) ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 ((permConj σ A).mulVec x.ofLp)),
      norm_nonneg (WithLp.toLp 2 (A.mulVec y.ofLp))]
  rw [hact_norm, ← hy_norm]
  simpa using Matrix.l2_opNorm_mulVec A y

lemma l2_opNorm_permConj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖permConj σ A‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_permConj_le σ A)
  have hinv : permConj σ.symm (permConj σ A) = A := by
    ext i j
    simp [permConj]
  simpa [hinv] using l2_opNorm_permConj_le σ.symm (permConj σ A)

lemma diagonalDistance_bddBelow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (Set.range fun d : Fin n → ℝ => ‖A - Matrix.diagonal d‖) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact norm_nonneg _

lemma diagonalDistance_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    diagonalDistance A ≤ ‖A - Matrix.diagonal d‖ :=
  csInf_le (diagonalDistance_bddBelow A) ⟨d, rfl⟩

lemma exists_eq_sSup_eigenvalues {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) :
    ∃ i : Fin n, h.eigenvalues i = sSup (Set.range h.eigenvalues) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ h.eigenvalues huniv
  have hne : (Set.range h.eigenvalues).Nonempty := ⟨h.eigenvalues i, i, rfl⟩
  refine ⟨i, le_antisymm (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩) ?_⟩
  apply csSup_le hne
  rintro _ ⟨j, rfl⟩
  exact hi j (Finset.mem_univ j)

lemma exists_eq_sInf_eigenvalues {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) :
    ∃ i : Fin n, h.eigenvalues i = sInf (Set.range h.eigenvalues) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues huniv
  have hne : (Set.range h.eigenvalues).Nonempty := ⟨h.eigenvalues i, i, rfl⟩
  refine ⟨i, le_antisymm ?_ (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)⟩
  apply le_csInf hne
  rintro _ ⟨j, rfl⟩
  exact hi j (Finset.mem_univ j)

theorem diagonalDistance_of_transitiveSymmetry {n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    (hT : TransitiveSymmetry A) :
    diagonalDistance A = spectralDiameter h / 2 := by
  classical
  have hn0 : 0 < n := by omega
  have hbdd_above : BddAbove (Set.range h.eigenvalues) := (Set.finite_range _).bddAbove
  have hbdd_below : BddBelow (Set.range h.eigenvalues) := (Set.finite_range _).bddBelow
  obtain ⟨imax, himax⟩ := exists_eq_sSup_eigenvalues hn0 h
  obtain ⟨imin, himin⟩ := exists_eq_sInf_eigenvalues hn0 h
  have hle_max : ∀ i, h.eigenvalues i ≤ sSup (Set.range h.eigenvalues) :=
    fun i => le_csSup hbdd_above ⟨i, rfl⟩
  have hmin_le : ∀ i, sInf (Set.range h.eigenvalues) ≤ h.eigenvalues i :=
    fun i => csInf_le hbdd_below ⟨i, rfl⟩
  have hdiam_nonneg : 0 ≤ spectralDiameter h := by
    unfold spectralDiameter
    have := hmin_le imax
    linarith
  apply le_antisymm
  · let c : ℝ := (sSup (Set.range h.eigenvalues) + sInf (Set.range h.eigenvalues)) / 2
    refine (diagonalDistance_le A (fun _ => c)).trans ?_
    apply l2_opNorm_sub_scalar_le h c (spectralDiameter h / 2) (by linarith)
    intro i
    have h1 := hle_max i
    have h2 := hmin_le i
    rw [abs_le]
    unfold spectralDiameter
    dsimp only [c]
    constructor <;> linarith
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨d, rfl⟩
    let G : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun σ => ∀ u v : Fin n, A (σ u) (σ v) = A u v
    have hone : (1 : Equiv.Perm (Fin n)) ∈ G := by
      simp [G]
    have hGpos : 0 < G.card := Finset.card_pos.mpr ⟨1, hone⟩
    have hGposR : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hGpos
    let i0 : Fin n := ⟨0, hn0⟩
    let c : ℝ := (G.card : ℝ)⁻¹ * ∑ σ ∈ G, d (σ i0)
    have hsum_eq : ∀ i : Fin n, (∑ σ ∈ G, d (σ i)) = ∑ σ ∈ G, d (σ i0) := by
      intro i
      obtain ⟨τ, hτ0, hτA⟩ := hT i0 i
      refine Finset.sum_bij (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro u v
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [hσ, hτA]
      · intro σ₁ _ σ₂ _ heq
        exact mul_right_cancel heq
      · intro σ hσ
        refine ⟨σ * τ⁻¹, ?_, by simp⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro u v
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hτinv : ∀ a b : Fin n, A (τ.symm a) (τ.symm b) = A a b := by
          intro a b
          have := hτA (τ.symm a) (τ.symm b)
          simpa using this.symm
        rw [hσ]
        exact hτinv u v
      · intro σ _
        simp [hτ0]
    have havg : A - Matrix.diagonal (fun _ => c) =
        ((G.card : ℝ)⁻¹) • ∑ σ ∈ G, (A - Matrix.diagonal (fun i => d (σ i))) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hGposR.ne']
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, c]
        rw [← hsum_eq i]
      · simp [hij]
    have hnorm_le : ‖A - Matrix.diagonal (fun _ => c)‖ ≤ ‖A - Matrix.diagonal d‖ := by
      rw [havg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hGposR)]
      calc
        (G.card : ℝ)⁻¹ * ‖∑ σ ∈ G, (A - Matrix.diagonal (fun i => d (σ i)))‖
            ≤ (G.card : ℝ)⁻¹ * ∑ σ ∈ G, ‖A - Matrix.diagonal (fun i => d (σ i))‖ := by
                gcongr
                exact norm_sum_le G _
        _ = (G.card : ℝ)⁻¹ * ∑ _σ ∈ G, ‖A - Matrix.diagonal d‖ := by
                congr 1
                apply Finset.sum_congr rfl
                intro σ hσ
                simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
                have hconj : A - Matrix.diagonal (fun i => d (σ i)) =
                    permConj σ (A - Matrix.diagonal d) := by
                  ext u v
                  simp only [Matrix.sub_apply, Matrix.diagonal_apply, permConj, Matrix.of_apply,
                    hσ u v]
                  by_cases huv : u = v
                  · subst huv; simp
                  · have hσuv : σ u ≠ σ v := fun he => huv (σ.injective he)
                    simp [huv, hσuv]
                rw [hconj, l2_opNorm_permConj]
        _ = ‖A - Matrix.diagonal d‖ := by
                rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hGposR.ne']
    have h1 := l2_opNorm_sub_scalar_ge h c imax
    have h2 := l2_opNorm_sub_scalar_ge h c imin
    rw [himax] at h1
    rw [himin] at h2
    have h3 : (sSup (Set.range h.eigenvalues) - sInf (Set.range h.eigenvalues)) / 2 ≤
        ‖A - Matrix.diagonal (fun _ => c)‖ := by
      have h1' := le_trans (le_abs_self _) h1
      have h2' := le_trans (neg_le_abs _) h2
      linarith
    exact h3.trans hnorm_le

theorem diagonalDistance_completeGraph {n : ℕ} (hn : 1 < n) :
    diagonalDistance (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = (n : ℝ) / 2 := by
  let J0 : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1
  have hJ0 : J0.IsHermitian := by
    ext i j
    show star (J0 j i) = J0 i j
    simp [J0, eq_comm]
  have hT : TransitiveSymmetry J0 := by
    intro i j
    refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, ?_⟩
    intro u v
    simp only [J0]
    by_cases huv : u = v
    · subst huv; simp
    · have hswap : Equiv.swap i j u ≠ Equiv.swap i j v :=
        fun he => huv ((Equiv.swap i j).injective he)
      simp [huv, hswap]
  have hdist := diagonalDistance_of_transitiveSymmetry hn J0 hJ0 hT
  have heig_mem : ∀ i : Fin n, hJ0.eigenvalues i = -1 ∨ hJ0.eigenvalues i = (n : ℝ) - 1 := by
    intro i
    let v := hJ0.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have := hJ0.eigenvectorBasis.orthonormal.1 i
      simp [v, h0] at this
    have hcoord : ∀ k : Fin n, (hJ0.eigenvalues i + 1) * v.ofLp k = ∑ j : Fin n, v.ofLp j := by
      intro k
      have hk := congrFun (hJ0.mulVec_eigenvectorBasis i) k
      simp only [Matrix.mulVec, dotProduct, J0, Pi.smul_apply, smul_eq_mul] at hk
      have hsum : (∑ j : Fin n, (if k = j then (0 : ℝ) else 1) * v.ofLp j) =
          (∑ j : Fin n, v.ofLp j) - v.ofLp k := by
        have hsplit : (∑ j : Fin n, (if k = j then (0 : ℝ) else 1) * v.ofLp j) + v.ofLp k =
            ∑ j : Fin n, v.ofLp j := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          rw [← Finset.sum_erase_add Finset.univ (fun j => v.ofLp j) (Finset.mem_univ k)]
          simp only [↓reduceIte, zero_mul, add_zero]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hkj : k ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
          simp [hkj]
        linarith
      rw [hsum] at hk
      linarith
    by_cases hs : (∑ j : Fin n, v.ofLp j) = 0
    · left
      have hex : ∃ k : Fin n, v.ofLp k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv_ne
        ext k
        exact hall k
      obtain ⟨k, hk⟩ := hex
      have h0 : (hJ0.eigenvalues i + 1) * v.ofLp k = 0 := by rw [hcoord k, hs]
      rcases mul_eq_zero.mp h0 with hlam | hvk
      · linarith
      · exact False.elim (hk hvk)
    · right
      have htot : (hJ0.eigenvalues i + 1) * (∑ k : Fin n, v.ofLp k) =
          (n : ℝ) * (∑ j : Fin n, v.ofLp j) := by
        calc
          (hJ0.eigenvalues i + 1) * (∑ k : Fin n, v.ofLp k)
              = ∑ k : Fin n, (hJ0.eigenvalues i + 1) * v.ofLp k := by rw [Finset.mul_sum]
          _ = ∑ _k : Fin n, (∑ j : Fin n, v.ofLp j) := by
                apply Finset.sum_congr rfl; intro k _; exact hcoord k
          _ = (n : ℝ) * (∑ j : Fin n, v.ofLp j) := by simp
      have h1 : hJ0.eigenvalues i + 1 = (n : ℝ) := mul_right_cancel₀ hs htot
      linarith
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hex_max : ∃ i : Fin n, hJ0.eigenvalues i = (n : ℝ) - 1 := by
    by_contra hall
    push Not at hall
    have hall_neg : ∀ i, |hJ0.eigenvalues i - (-1)| ≤ 0 := by
      intro i
      rcases heig_mem i with h1 | h2
      · simp [h1]
      · exact False.elim (hall i h2)
    have hnorm0 : ‖J0 - Matrix.diagonal (fun _ => (-1 : ℝ))‖ ≤ 0 :=
      l2_opNorm_sub_scalar_le hJ0 (-1) 0 le_rfl hall_neg
    have hJeq : J0 = Matrix.diagonal (fun _ => (-1 : ℝ)) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
    have h01 := congrFun (congrFun hJeq ⟨0, by omega⟩) ⟨1, hn⟩
    simp [J0, Fin.ext_iff] at h01
  have hex_min : ∃ i : Fin n, hJ0.eigenvalues i = -1 := by
    by_contra hall
    push Not at hall
    have hall_pos : ∀ i, |hJ0.eigenvalues i - ((n : ℝ) - 1)| ≤ 0 := by
      intro i
      rcases heig_mem i with h1 | h2
      · exact False.elim (hall i h1)
      · simp [h2]
    have hnorm0 : ‖J0 - Matrix.diagonal (fun _ => ((n : ℝ) - 1))‖ ≤ 0 :=
      l2_opNorm_sub_scalar_le hJ0 ((n : ℝ) - 1) 0 le_rfl hall_pos
    have hJeq : J0 = Matrix.diagonal (fun _ => ((n : ℝ) - 1)) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
    have h00 := congrFun (congrFun hJeq ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [J0] at h00
    linarith
  have hne_range : (Set.range hJ0.eigenvalues).Nonempty := ⟨hJ0.eigenvalues ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩
  have hsup : sSup (Set.range hJ0.eigenvalues) = (n : ℝ) - 1 := by
    apply le_antisymm
    · apply csSup_le hne_range
      rintro _ ⟨i, rfl⟩
      rcases heig_mem i with h1 | h2 <;> linarith
    · obtain ⟨i, hi⟩ := hex_max
      rw [← hi]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hinf : sInf (Set.range hJ0.eigenvalues) = -1 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hex_min
      rw [← hi]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    · apply le_csInf hne_range
      rintro _ ⟨i, rfl⟩
      rcases heig_mem i with h1 | h2 <;> linarith
  change diagonalDistance J0 = (n : ℝ) / 2
  rw [hdist]
  unfold spectralDiameter
  rw [hsup, hinf]
  ring

lemma abs_sub_le_sub_mul_div {d a b : ℝ} (hd : 0 < d) (ha : |a| ≤ d) (hb : |b| ≤ d) :
    |a - b| ≤ d - a * b / d := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h1 : 0 ≤ (d + b) * (d - a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (d + a) * (d - b) := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · have h : a - b ≤ d - a * b / d := by
      rw [le_sub_iff_add_le]
      have hd0 : d ≠ 0 := hd.ne'
      have hmul : (a - b) * d + a * b ≤ d * d := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul hd.le
      have hL : ((a - b) * d + a * b) / d = (a - b) + a * b / d := by field_simp
      have hR : (d * d) / d = d := by field_simp
      linarith
    have h' : b - a ≤ d - a * b / d := by
      rw [le_sub_iff_add_le]
      have hd0 : d ≠ 0 := hd.ne'
      have hmul : (b - a) * d + a * b ≤ d * d := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul hd.le
      have hL : ((b - a) * d + a * b) / d = (b - a) + a * b / d := by field_simp
      have hR : (d * d) / d = d := by field_simp
      linarith
    linarith
  · have h : a - b ≤ d - a * b / d := by
      rw [le_sub_iff_add_le]
      have hd0 : d ≠ 0 := hd.ne'
      have hmul : (a - b) * d + a * b ≤ d * d := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul hd.le
      have hL : ((a - b) * d + a * b) / d = (a - b) + a * b / d := by field_simp
      have hR : (d * d) / d = d := by field_simp
      linarith
    exact h

lemma eigenvectorBasis_dot_eq_ite {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (k l : Fin n) :
    ∑ i : Fin n, (hX.eigenvectorBasis k).ofLp i * (hX.eigenvectorBasis l).ofLp i =
      if k = l then 1 else 0 := by
  have hinner : inner ℝ (hX.eigenvectorBasis k) (hX.eigenvectorBasis l) =
      ∑ i : Fin n, (hX.eigenvectorBasis k).ofLp i * (hX.eigenvectorBasis l).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [← hinner]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, real_inner_self_eq_norm_sq, hX.eigenvectorBasis.orthonormal.1 k]
    norm_num
  · rw [if_neg hkl]
    exact hX.eigenvectorBasis.orthonormal.2 hkl

lemma hermitian_entry_eq_sum_eigenvector {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (i j : Fin n) :
    X i j = ∑ k : Fin n,
      hX.eigenvalues k * (hX.eigenvectorBasis k).ofLp i * (hX.eigenvectorBasis k).ofLp j := by
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hmv := mulVec_eq_sum_eigenvector hX ej
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) hmv
  have hlhs : (WithLp.toLp 2 (X.mulVec ej.ofLp)).ofLp i = X i j := by
    simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrepr : ∀ k : Fin n, (hX.eigenvectorBasis.repr ej).ofLp k =
      (hX.eigenvectorBasis k).ofLp j := by
    intro k
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ej, dotProduct, Pi.single_apply]
  rw [hlhs] at hcoord
  rw [hcoord]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hrepr k]
  ring

lemma sum_abs_le_half_mul_traceNorm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (hdiag : ∀ i : Fin n, X i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤
      ((n : ℝ) / 2) * ∑ k : Fin n, |hX.eigenvalues k| := by
  let b := hX.eigenvectorBasis
  let μ := hX.eigenvalues
  let μp : Fin n → ℝ := fun k => max (μ k) 0
  let μm : Fin n → ℝ := fun k => max (-μ k) 0
  have hμp_nn : ∀ k, 0 ≤ μp k := fun k => le_max_right _ _
  have hμm_nn : ∀ k, 0 ≤ μm k := fun k => le_max_right _ _
  have hμ_sub : ∀ k, μ k = μp k - μm k := by
    intro k; dsimp only [μp, μm]
    by_cases h : 0 ≤ μ k
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hμ_abs : ∀ k, |μ k| = μp k + μm k := by
    intro k; dsimp only [μp, μm]
    by_cases h : 0 ≤ μ k
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp h), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  let P : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, μp k * (b k).ofLp i * (b k).ofLp j
  let Q : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, μm k * (b k).ofLp i * (b k).ofLp j
  have hX_eq : ∀ i j, X i j = P i j - Q i j := by
    intro i j
    rw [hermitian_entry_eq_sum_eigenvector hX i j]
    dsimp only [P, Q, b, μ]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have := hμ_sub k
    dsimp only [μ] at this
    rw [this]
    ring
  let d : Fin n → ℝ := fun i => P i i
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i
    apply Finset.sum_nonneg
    intro k _
    have : μp k * (b k).ofLp i * (b k).ofLp i = μp k * ((b k).ofLp i) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (hμp_nn k) (sq_nonneg _)
  have hQ_diag : ∀ i, Q i i = d i := by
    intro i
    have h0 := hdiag i
    rw [hX_eq i i] at h0
    dsimp only [d]
    linarith
  have hP_bd : ∀ i j, |P i j| ≤ Real.sqrt (d i * d j) := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k => Real.sqrt (μp k) * (b k).ofLp i)
      (fun k => Real.sqrt (μp k) * (b k).ofLp j)
    have hL : (∑ k : Fin n, (Real.sqrt (μp k) * (b k).ofLp i) *
        (Real.sqrt (μp k) * (b k).ofLp j)) = P i j := by
      apply Finset.sum_congr rfl
      intro k _
      have hsq : Real.sqrt (μp k) * Real.sqrt (μp k) = μp k := Real.mul_self_sqrt (hμp_nn k)
      calc
        (Real.sqrt (μp k) * (b k).ofLp i) * (Real.sqrt (μp k) * (b k).ofLp j)
            = (Real.sqrt (μp k) * Real.sqrt (μp k)) * (b k).ofLp i * (b k).ofLp j := by ring
        _ = μp k * (b k).ofLp i * (b k).ofLp j := by rw [hsq]
    have hR1 : (∑ k : Fin n, (Real.sqrt (μp k) * (b k).ofLp i) ^ 2) = d i := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, Real.sq_sqrt (hμp_nn k)]
      ring
    have hR2 : (∑ k : Fin n, (Real.sqrt (μp k) * (b k).ofLp j) ^ 2) = d j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, Real.sq_sqrt (hμp_nn k)]
      ring
    rw [hL, hR1, hR2] at hcs
    have hsq : |P i j| ^ 2 ≤ (Real.sqrt (d i * d j)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_nonneg (hd_nn i) (hd_nn j))]
      exact hcs
    nlinarith [abs_nonneg (P i j), Real.sqrt_nonneg (d i * d j)]
  have hQ_bd : ∀ i j, |Q i j| ≤ Real.sqrt (d i * d j) := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k => Real.sqrt (μm k) * (b k).ofLp i)
      (fun k => Real.sqrt (μm k) * (b k).ofLp j)
    have hL : (∑ k : Fin n, (Real.sqrt (μm k) * (b k).ofLp i) *
        (Real.sqrt (μm k) * (b k).ofLp j)) = Q i j := by
      apply Finset.sum_congr rfl
      intro k _
      have hsq : Real.sqrt (μm k) * Real.sqrt (μm k) = μm k := Real.mul_self_sqrt (hμm_nn k)
      calc
        (Real.sqrt (μm k) * (b k).ofLp i) * (Real.sqrt (μm k) * (b k).ofLp j)
            = (Real.sqrt (μm k) * Real.sqrt (μm k)) * (b k).ofLp i * (b k).ofLp j := by ring
        _ = μm k * (b k).ofLp i * (b k).ofLp j := by rw [hsq]
    have hR1 : (∑ k : Fin n, (Real.sqrt (μm k) * (b k).ofLp i) ^ 2) = d i := by
      rw [← hQ_diag i]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, Real.sq_sqrt (hμm_nn k)]
      ring
    have hR2 : (∑ k : Fin n, (Real.sqrt (μm k) * (b k).ofLp j) ^ 2) = d j := by
      rw [← hQ_diag j]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, Real.sq_sqrt (hμm_nn k)]
      ring
    rw [hL, hR1, hR2] at hcs
    have hsq : |Q i j| ^ 2 ≤ (Real.sqrt (d i * d j)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_nonneg (hd_nn i) (hd_nn j))]
      exact hcs
    nlinarith [abs_nonneg (Q i j), Real.sqrt_nonneg (d i * d j)]
  let e : Fin n → ℝ := fun i => if d i = 0 then 0 else (Real.sqrt (d i))⁻¹
  have hpoint : ∀ i j : Fin n,
      |X i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) - e i * e j * (P i j * Q i j) := by
    intro i j
    rw [hX_eq i j]
    by_cases hdi : d i = 0
    · have hP0 : P i j = 0 := by
        have h := hP_bd i j
        rw [hdi, zero_mul, Real.sqrt_zero] at h
        exact abs_le.mp h |> fun ⟨h1, h2⟩ => by linarith
      have hQ0 : Q i j = 0 := by
        have h := hQ_bd i j
        rw [hdi, zero_mul, Real.sqrt_zero] at h
        exact abs_le.mp h |> fun ⟨h1, h2⟩ => by linarith
      simp [hdi, hP0, hQ0, e]
    · by_cases hdj : d j = 0
      · have hP0 : P i j = 0 := by
          have h := hP_bd i j
          rw [hdj, mul_zero, Real.sqrt_zero] at h
          exact abs_le.mp h |> fun ⟨h1, h2⟩ => by linarith
        have hQ0 : Q i j = 0 := by
          have h := hQ_bd i j
          rw [hdj, mul_zero, Real.sqrt_zero] at h
          exact abs_le.mp h |> fun ⟨h1, h2⟩ => by linarith
        simp [hdj, hP0, hQ0, e]
      · have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nn i) (Ne.symm hdi)
        have hdj_pos : 0 < d j := lt_of_le_of_ne (hd_nn j) (Ne.symm hdj)
        have hsq_eq : Real.sqrt (d i * d j) = Real.sqrt (d i) * Real.sqrt (d j) :=
          Real.sqrt_mul (hd_nn i) (d j)
        have hsq_pos : 0 < Real.sqrt (d i) * Real.sqrt (d j) :=
          mul_pos (Real.sqrt_pos.mpr hdi_pos) (Real.sqrt_pos.mpr hdj_pos)
        have hP' : |P i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) := by
          rw [← hsq_eq]; exact hP_bd i j
        have hQ' : |Q i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) := by
          rw [← hsq_eq]; exact hQ_bd i j
        have hlem := abs_sub_le_sub_mul_div hsq_pos hP' hQ'
        have he_eq : e i * e j * (P i j * Q i j) =
            P i j * Q i j / (Real.sqrt (d i) * Real.sqrt (d j)) := by
          simp only [e, hdi, hdj, ↓reduceIte]
          rw [div_eq_mul_inv, mul_inv]
          ring
        rw [he_eq]
        exact hlem
  have hschur : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, e i * e j * (P i j * Q i j) := by
    have heq : (∑ i : Fin n, ∑ j : Fin n, e i * e j * (P i j * Q i j)) =
        ∑ k : Fin n, ∑ l : Fin n,
          μp k * μm l * (∑ i : Fin n, e i * (b k).ofLp i * (b l).ofLp i) ^ 2 := by
      have hexp : ∀ i j : Fin n, e i * e j * (P i j * Q i j) =
          ∑ k : Fin n, ∑ l : Fin n,
            μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
              (e j * (b k).ofLp j * (b l).ofLp j) := by
        intro i j
        dsimp only [P, Q]
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      calc
        ∑ i : Fin n, ∑ j : Fin n, e i * e j * (P i j * Q i j)
            = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
                  (e j * (b k).ofLp j * (b l).ofLp j) := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                exact hexp i j
        _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
                  (e j * (b k).ofLp j * (b l).ofLp j) := by
                trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                  μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
                    (e j * (b k).ofLp j * (b l).ofLp j))
                · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
                trans (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                  μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
                    (e j * (b k).ofLp j * (b l).ofLp j))
                · exact Finset.sum_comm
                apply Finset.sum_congr rfl; intro k _
                trans (∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
                  μp k * μm l * (e i * (b k).ofLp i * (b l).ofLp i) *
                    (e j * (b k).ofLp j * (b l).ofLp j))
                · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
                exact Finset.sum_comm
        _ = ∑ k : Fin n, ∑ l : Fin n,
                μp k * μm l * (∑ i : Fin n, e i * (b k).ofLp i * (b l).ofLp i) ^ 2 := by
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro l _
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                ring
    rw [heq]
    apply Finset.sum_nonneg; intro k _
    apply Finset.sum_nonneg; intro l _
    exact mul_nonneg (mul_nonneg (hμp_nn k) (hμm_nn l)) (sq_nonneg _)
  have hsum_bd : ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤ (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤
        ∑ i : Fin n, ∑ j : Fin n,
          (Real.sqrt (d i) * Real.sqrt (d j) - e i * e j * (P i j * Q i j)) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact hpoint i j
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
          (Real.sqrt (d i) * Real.sqrt (d j) - e i * e j * (P i j * Q i j))) =
        (∑ i : Fin n, Real.sqrt (d i)) ^ 2 -
          ∑ i : Fin n, ∑ j : Fin n, e i * e j * (P i j * Q i j) := by
      simp only [Finset.sum_sub_distrib]
      congr 1
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    linarith
  have hcs_n : (∑ i : Fin n, Real.sqrt (d i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, d i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (d i))
    have hL : (∑ i : Fin n, (1 : ℝ) * Real.sqrt (d i)) = ∑ i : Fin n, Real.sqrt (d i) := by
      simp
    have hR1 : (∑ _i : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
    have hR2 : (∑ i : Fin n, (Real.sqrt (d i)) ^ 2) = ∑ i : Fin n, d i := by
      apply Finset.sum_congr rfl; intro i _
      exact Real.sq_sqrt (hd_nn i)
    rw [hL, hR1, hR2] at hcs
    exact hcs
  have htr_p : ∑ i : Fin n, d i = ∑ k : Fin n, μp k := by
    dsimp only [d, P]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    have h1 : (∑ i : Fin n, μp k * (b k).ofLp i * (b k).ofLp i) =
        μp k * ∑ i : Fin n, (b k).ofLp i * (b k).ofLp i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, eigenvectorBasis_dot_eq_ite hX k k, if_pos rfl, mul_one]
  have htr_m : ∑ i : Fin n, d i = ∑ k : Fin n, μm k := by
    have : ∑ i : Fin n, d i = ∑ i : Fin n, Q i i := by
      apply Finset.sum_congr rfl; intro i _; exact (hQ_diag i).symm
    rw [this]
    dsimp only [Q]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    have h1 : (∑ i : Fin n, μm k * (b k).ofLp i * (b k).ofLp i) =
        μm k * ∑ i : Fin n, (b k).ofLp i * (b k).ofLp i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, eigenvectorBasis_dot_eq_ite hX k k, if_pos rfl, mul_one]
  have htr_tot : 2 * ∑ i : Fin n, d i = ∑ k : Fin n, |μ k| := by
    have : ∑ k : Fin n, |μ k| = ∑ k : Fin n, (μp k + μm k) := by
      apply Finset.sum_congr rfl; intro k _; exact hμ_abs k
    rw [this, Finset.sum_add_distrib, ← htr_p, ← htr_m]
    ring
  have hfinal : (n : ℝ) * ∑ i : Fin n, d i = ((n : ℝ) / 2) * ∑ k : Fin n, |μ k| := by
    rw [← htr_tot]; ring
  linarith

lemma signMatrix_norm_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    let s : Fin n → ℝ := fun k => r * if 0 ≤ hX.eigenvalues k then 1 else -1
    let Y : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => ∑ k : Fin n,
        s k * (hX.eigenvectorBasis k).ofLp i * (hX.eigenvectorBasis k).ofLp j
    ‖Y‖ ≤ r := by
  intro s Y
  rw [l2_opNorm_le_iff _ hr]
  intro x
  let b := hX.eigenvectorBasis
  have hact : WithLp.toLp 2 (Y.mulVec x.ofLp) =
      ∑ k : Fin n, (s k * (b.repr x).ofLp k) • b k := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Y, Matrix.of_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ j : Fin n, (∑ k : Fin n, s k * (b k).ofLp i * (b k).ofLp j) * x.ofLp j) =
        ∑ k : Fin n, s k * (b k).ofLp i * (∑ j : Fin n, (b k).ofLp j * x.ofLp j) := by
      trans (∑ j : Fin n, ∑ k : Fin n, s k * (b k).ofLp i * ((b k).ofLp j * x.ofLp j))
      · apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.mul_sum]
    rw [h1]
    apply Finset.sum_congr rfl; intro k _
    have hrepr : (b.repr x).ofLp k = ∑ j : Fin n, (b k).ofLp j * x.ofLp j := by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hrepr]
    ring
  have hnorm_sq : ‖WithLp.toLp 2 (Y.mulVec x.ofLp)‖ ^ 2 =
      ∑ k : Fin n, (s k * (b.repr x).ofLp k) ^ 2 := by
    rw [hact, ← b.repr.norm_map, norm_sq_euclidean]
    apply Finset.sum_congr rfl; intro k _
    rw [map_sum]
    simp [map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
  have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin n, ((b.repr x).ofLp k) ^ 2 := by
    rw [← b.repr.norm_map, norm_sq_euclidean]
  have hle_sq : ‖WithLp.toLp 2 (Y.mulVec x.ofLp)‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hx_sq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hs_sq : (s k) ^ 2 = r ^ 2 := by
      dsimp only [s]
      by_cases h : 0 ≤ hX.eigenvalues k <;> simp [h]
    rw [mul_pow, hs_sq]
  have hnn : 0 ≤ r * ‖x‖ := mul_nonneg hr (norm_nonneg x)
  nlinarith [norm_nonneg (WithLp.toLp 2 (Y.mulVec x.ofLp))]

lemma maxOffDiagonal_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxOffDiagonal A := by
  unfold maxOffDiagonal
  have hfin : (Set.insert (0 : ℝ) {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}).Finite := by
    apply Set.Finite.insert
    have hsub : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|} ⊆
        Set.range (fun p : Fin n × Fin n => |A p.1 p.2|) := by
      rintro r ⟨i, j, _, rfl⟩
      exact ⟨(i, j), rfl⟩
    exact (Set.finite_range _).subset hsub
  exact le_csSup hfin.bddAbove (Set.mem_insert 0 _)

lemma abs_entry_le_maxOffDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    |A i j| ≤ maxOffDiagonal A := by
  unfold maxOffDiagonal
  have hfin : (Set.insert (0 : ℝ) {r : ℝ | ∃ u v : Fin n, u ≠ v ∧ r = |A u v|}).Finite := by
    apply Set.Finite.insert
    have hsub : {r : ℝ | ∃ u v : Fin n, u ≠ v ∧ r = |A u v|} ⊆
        Set.range (fun p : Fin n × Fin n => |A p.1 p.2|) := by
      rintro r ⟨u, v, _, rfl⟩
      exact ⟨(u, v), rfl⟩
    exact (Set.finite_range _).subset hsub
  exact le_csSup hfin.bddAbove (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)

theorem diagonalDistance_le_half_mul_maxOffDiagonal {n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    diagonalDistance A ≤ (n : ℝ) / 2 * maxOffDiagonal A := by
  let M : ℝ := maxOffDiagonal A
  have hM : 0 ≤ M := maxOffDiagonal_nonneg A
  let r : ℝ := (n : ℝ) / 2 * M
  have hr : 0 ≤ r := mul_nonneg (by positivity) hM
  let Dsub : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := {
    carrier := {D | ∀ i j : Fin n, i ≠ j → D i j = 0}
    add_mem' := fun ha hb i j hij => by simp [ha i j hij, hb i j hij]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c _ ha i j hij => by simp [ha i j hij]
  }
  let Dset : Set (Matrix (Fin n) (Fin n) ℝ) := (Dsub : Set _)
  let Bset : Set (Matrix (Fin n) (Fin n) ℝ) := Metric.closedBall 0 r
  let K : Set (Matrix (Fin n) (Fin n) ℝ) := Dset + Bset
  suffices hmem : A ∈ K by
    rcases Set.mem_add.mp hmem with ⟨D, hD, B, hB, hDB⟩
    have hD_diag : D = Matrix.diagonal (fun i => D i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij, hD i j hij]
    have hsub : A - Matrix.diagonal (fun i => D i i) = B := by
      rw [← hDB, ← hD_diag]
      abel
    refine (diagonalDistance_le A (fun i => D i i)).trans ?_
    rw [hsub]
    simpa [Bset, Metric.mem_closedBall, dist_zero_right] using hB
  by_contra hnotmem
  have hK_conv : Convex ℝ K := Dsub.convex.add (convex_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) r)
  have hD_closed : IsClosed Dset := Submodule.closed_of_finiteDimensional Dsub
  have hB_compact : IsCompact Bset := isCompact_closedBall 0 r
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose d hd b hb hdb using fun m => Set.mem_add.mp (hu m)
    obtain ⟨b0, hb0, φ, hφ, hblim⟩ := hB_compact.isSeqCompact hb
    have hulim : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds y) := hlim.comp hφ.tendsto_atTop
    have hdlim : Filter.Tendsto (d ∘ φ) Filter.atTop (nhds (y - b0)) := by
      have heq : d ∘ φ = fun m => u (φ m) - b (φ m) := by
        funext m; exact eq_sub_of_add_eq (hdb (φ m))
      rw [heq]
      exact hulim.sub hblim
    have hd0 : y - b0 ∈ Dset := hD_closed.isSeqClosed (fun m => hd (φ m)) hdlim
    exact Set.mem_add.mpr ⟨y - b0, hd0, b0, hb0, sub_add_cancel y b0⟩
  obtain ⟨f, t, hft, htA⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnotmem
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f (Matrix.single i j (1 : ℝ))
  have hf_eq : ∀ Z : Matrix (Fin n) (Fin n) ℝ, f Z = ∑ i : Fin n, ∑ j : Fin n, W i j * Z i j := by
    intro Z
    have hZ : Z = ∑ i : Fin n, ∑ j : Fin n, Z i j • Matrix.single i j (1 : ℝ) := by
      ext u v
      simp [Matrix.single, Matrix.sum_apply, ite_and]
    conv_lhs => rw [hZ]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (W i j + W j i) / 2
  have hX : X.IsHermitian := by
    ext i j
    show star (X j i) = X i j
    simp [X, add_comm]
  have hf_symm : ∀ Z : Matrix (Fin n) (Fin n) ℝ, Z.IsHermitian →
      f Z = ∑ i : Fin n, ∑ j : Fin n, X i j * Z i j := by
    intro Z hZ
    have hZsym : ∀ i j, Z j i = Z i j := by
      intro i j
      have := congrFun (congrFun hZ i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hf_eq Z]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, W j i * Z i j) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * Z i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hZsym j i]
    have h2 : 2 * (∑ i : Fin n, ∑ j : Fin n, X i j * Z i j) =
        (∑ i : Fin n, ∑ j : Fin n, W i j * Z i j) +
          ∑ i : Fin n, ∑ j : Fin n, W j i * Z i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      simp only [X, Matrix.of_apply]
      ring
    linarith
  have hD_zero : ∀ D ∈ Dset, f D = 0 := by
    intro D hD
    by_contra hne
    let c : ℝ := (t + 1) / f D
    have hcD : c • D ∈ K := by
      refine Set.mem_add.mpr ⟨c • D, Dsub.smul_mem c hD, 0, ?_, by simp⟩
      simp [Bset, Metric.mem_closedBall, hr]
    have hlt := hft (c • D) hcD
    rw [map_smul, smul_eq_mul] at hlt
    have hval : c * f D = t + 1 := div_mul_cancel₀ (t + 1) hne
    linarith
  have hX_diag : ∀ i : Fin n, X i i = 0 := by
    intro i
    have hsi : Matrix.single i i (1 : ℝ) ∈ Dset := by
      intro u v huv
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs with h
      · exact False.elim (huv (h.1.symm.trans h.2))
      · rfl
    have h0 := hD_zero _ hsi
    have hW0 : W i i = 0 := h0
    simp [X, hW0]
  let s : Fin n → ℝ := fun k => r * if 0 ≤ hX.eigenvalues k then 1 else -1
  let Y : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k : Fin n,
      s k * (hX.eigenvectorBasis k).ofLp i * (hX.eigenvectorBasis k).ofLp j
  have hY_herm : Y.IsHermitian := by
    ext i j
    show star (Y j i) = Y i j
    simp only [star_trivial, Y, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro k _; ring
  have hY_norm : ‖Y‖ ≤ r := signMatrix_norm_le hX hr
  have hY_mem : Y ∈ K := by
    refine Set.mem_add.mpr ⟨0, Dsub.zero_mem, Y, ?_, by simp⟩
    simpa [Bset, Metric.mem_closedBall, dist_zero_right] using hY_norm
  have hfY_lt : f Y < t := hft Y hY_mem
  have hfY_val : f Y = r * ∑ k : Fin n, |hX.eigenvalues k| := by
    rw [hf_symm Y hY_herm]
    let b := hX.eigenvectorBasis
    let μ := hX.eigenvalues
    have hexp : ∀ i j : Fin n, X i j * Y i j =
        ∑ k : Fin n, ∑ l : Fin n,
          μ k * s l * ((b k).ofLp i * (b l).ofLp i) * ((b k).ofLp j * (b l).ofLp j) := by
      intro i j
      rw [hermitian_entry_eq_sum_eigenvector hX i j]
      simp only [Y, Matrix.of_apply]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      dsimp only [b, μ]
      ring
    calc
      ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              μ k * s l * ((b k).ofLp i * (b l).ofLp i) * ((b k).ofLp j * (b l).ofLp j) := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              exact hexp i j
      _ = ∑ k : Fin n, ∑ l : Fin n,
              μ k * s l * (∑ i : Fin n, (b k).ofLp i * (b l).ofLp i) *
                (∑ j : Fin n, (b k).ofLp j * (b l).ofLp j) := by
              trans (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                μ k * s l * ((b k).ofLp i * (b l).ofLp i) * ((b k).ofLp j * (b l).ofLp j))
              · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
              trans (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
                μ k * s l * ((b k).ofLp i * (b l).ofLp i) * ((b k).ofLp j * (b l).ofLp j))
              · exact Finset.sum_comm
              apply Finset.sum_congr rfl; intro k _
              trans (∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
                μ k * s l * ((b k).ofLp i * (b l).ofLp i) * ((b k).ofLp j * (b l).ofLp j))
              · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro l _
              have hfac : ∀ (c : ℝ) (g : Fin n → ℝ),
                  ∑ i : Fin n, ∑ j : Fin n, c * g i * g j =
                    c * (∑ i : Fin n, g i) * (∑ j : Fin n, g j) := by
                intro c g
                calc
                  ∑ i : Fin n, ∑ j : Fin n, c * g i * g j
                      = ∑ i : Fin n, (c * g i) * ∑ j : Fin n, g j := by
                          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
                  _ = (∑ i : Fin n, c * g i) * ∑ j : Fin n, g j := (Finset.sum_mul _ _ _).symm
                  _ = c * (∑ i : Fin n, g i) * ∑ j : Fin n, g j := by rw [← Finset.mul_sum]
              exact hfac (μ k * s l) (fun i => (b k).ofLp i * (b l).ofLp i)
      _ = ∑ k : Fin n, μ k * s k := by
              apply Finset.sum_congr rfl; intro k _
              have hinner : ∀ l : Fin n,
                  μ k * s l * (∑ i : Fin n, (b k).ofLp i * (b l).ofLp i) *
                    (∑ j : Fin n, (b k).ofLp j * (b l).ofLp j) =
                  if k = l then μ k * s l else 0 := by
                intro l
                rw [eigenvectorBasis_dot_eq_ite hX k l]
                by_cases hkl : k = l <;> simp [hkl]
              simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = r * ∑ k : Fin n, |μ k| := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              dsimp only [s, μ]
              by_cases h : 0 ≤ hX.eigenvalues k
              · rw [if_pos h, abs_of_nonneg h]; ring
              · rw [if_neg h, abs_of_neg (not_le.mp h)]; ring
  have hfA_le : f A ≤ M * ∑ i : Fin n, ∑ j : Fin n, |X i j| := by
    rw [hf_symm A hA, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases hij : i = j
    · subst hij; simp [hX_diag i]
    · calc
        X i j * A i j ≤ |X i j * A i j| := le_abs_self _
        _ = |X i j| * |A i j| := abs_mul _ _
        _ ≤ |X i j| * M := mul_le_mul_of_nonneg_left (abs_entry_le_maxOffDiagonal A hij) (abs_nonneg _)
        _ = M * |X i j| := mul_comm _ _
  have htrace := sum_abs_le_half_mul_traceNorm hX hX_diag
  have hchain : f A ≤ r * ∑ k : Fin n, |hX.eigenvalues k| := by
    have hmul := mul_le_mul_of_nonneg_left htrace hM
    have hring : M * (((n : ℝ) / 2) * ∑ k : Fin n, |hX.eigenvalues k|) =
        r * ∑ k : Fin n, |hX.eigenvalues k| := by
      dsimp only [r]; ring
    linarith
  linarith

end MO457111

theorem OMA.solution : type_of% @OMA.S_mo_457111.main := by
  intro n hn
  exact ⟨fun A hA => MO457111.diagonalDistance_le_half_mul_maxOffDiagonal hn A hA,
    MO457111.diagonalDistance_completeGraph hn,
    fun A hA hT => MO457111.diagonalDistance_of_transitiveSymmetry hn A hA hT⟩
