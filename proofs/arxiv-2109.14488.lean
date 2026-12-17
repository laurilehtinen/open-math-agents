import OMAStatements.S_arxiv_2109_14488

namespace ARX2109

open Matrix Polynomial

/-!
# Universal Spectral Engine over `ℂ`

Provides:
1. `exists_eig_multiset`: for any `M : Matrix (Fin n) (Fin n) ℂ`, a multiset `R : Multiset ℂ`
   of cardinality `n` such that for every `P : ℂ[X]`:
   - `(aeval M P).charpoly = (R.map (fun μ => X - C (P.eval μ))).prod`
   - `(aeval M P).trace = (R.map (fun μ => P.eval μ)).sum`
2. `charpoly_const_col_sub_one`: `charpoly` of `(fun _ j => c j) - 1` when `∑ j, c j ≠ 0`.
3. `charpoly_J_sub_eq`: relates `(X + 1) * charpoly (J - M)` to `(X - C (n - 1)) * charpoly (-M)`
   whenever `M` has all row and column sums equal to `1`.
-/

private lemma fromBlocks_pow_upper {α β R : Type*} [CommRing R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α R) (B : Matrix α β R) (D : Matrix β β R) :
    ∀ k : ℕ, ∃ B' : Matrix α β R,
      (Matrix.fromBlocks A B 0 D) ^ k = Matrix.fromBlocks (A ^ k) B' 0 (D ^ k)
  | 0 => ⟨0, by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.fromBlocks]⟩
  | k + 1 => by
      obtain ⟨B', hB'⟩ := fromBlocks_pow_upper A B D k
      refine ⟨A ^ k * B + B' * D, ?_⟩
      rw [pow_succ, hB', Matrix.fromBlocks_multiply]
      simp [pow_succ]

private lemma aeval_fromBlocks_upper {α β R : Type*} [CommRing R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α R) (B : Matrix α β R) (D : Matrix β β R) (P : R[X]) :
    ∃ B' : Matrix α β R,
      Polynomial.aeval (Matrix.fromBlocks A B 0 D) P =
        Matrix.fromBlocks (Polynomial.aeval A P) B' 0 (Polynomial.aeval D P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨Bp, hBp⟩ := hp
      obtain ⟨Bq, hBq⟩ := hq
      refine ⟨Bp + Bq, ?_⟩
      rw [map_add, map_add, map_add, hBp, hBq, Matrix.fromBlocks_add, add_zero]
  | monomial k c =>
      obtain ⟨Bk, hBk⟩ := fromBlocks_pow_upper A B D k
      refine ⟨c • Bk, ?_⟩
      simp only [Polynomial.aeval_monomial]
      rw [hBk]
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Algebra.algebraMap_eq_smul_one]

private lemma trace_fromBlocks_eq {α β R : Type*} [CommRing R] [Fintype α] [Fintype β]
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.fromBlocks]

private lemma charpoly_of_unit (c : ℂ) :
    (Matrix.of (fun (_ _ : Unit) => c)).charpoly = X - Polynomial.C c := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  rw [Matrix.det_unique]
  simp [Matrix.diagonal]

private lemma aeval_of_unit (c : ℂ) (P : ℂ[X]) :
    Polynomial.aeval (Matrix.of (fun (_ _ : Unit) => c)) P =
      Matrix.of (fun (_ _ : Unit) => P.eval c) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, hp, hq]
      ext ⟨⟩ ⟨⟩; simp
  | monomial k a =>
      have hpow : ∀ m : ℕ,
          (Matrix.of (fun (_ _ : Unit) => c)) ^ m = Matrix.of (fun (_ _ : Unit) => c ^ m) := by
        intro m
        induction m with
        | zero => ext ⟨⟩ ⟨⟩; simp
        | succ m ih =>
            rw [pow_succ, ih]
            ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, pow_succ]
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, hpow]
      ext ⟨⟩ ⟨⟩
      simp [Algebra.algebraMap_eq_smul_one]

private lemma toMatrix_piBasis_toLin' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (Matrix.toLin' M) = M := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Matrix.toLin'_apply]

lemma charpoly_toLin'_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.toLin' M).charpoly = M.charpoly := by
  rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun ℂ (Fin n)),
    toMatrix_piBasis_toLin']

lemma trace_toLin'_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ (Fin n → ℂ) (Matrix.toLin' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), toMatrix_piBasis_toLin']

private lemma toLin'_aeval {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (P : ℂ[X]) :
    Matrix.toLin' (Polynomial.aeval M P) = Polynomial.aeval (Matrix.toLin' M) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
  | monomial k a =>
      have hpow : ∀ m : ℕ, Matrix.toLin' (M ^ m) = (Matrix.toLin' M) ^ m := by
        intro m
        induction m with
        | zero => simp [Matrix.toLin'_one]; rfl
        | succ m ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, map_smul, hpow]

private noncomputable def spanSingletonBasis {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) :
    Module.Basis Unit ℂ (Submodule.span ℂ ({v} : Set (Fin n → ℂ))) :=
  (Module.Basis.singleton Unit ℂ).map
    (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton ℂ (Submodule.span ℂ ({v} : Set (Fin n → ℂ)))
        ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩)
      ⟨fun _ _ hab => smul_left_injective ℂ hv (congrArg Subtype.val hab),
       fun ⟨_, hw⟩ =>
         let ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
         ⟨a, Subtype.ext ha⟩⟩)

private lemma spanSingletonBasis_val {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) (u : Unit) :
    ((spanSingletonBasis v hv u) : Fin n → ℂ) = v := by
  simp only [spanSingletonBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (1 : ℂ) • v = v
  exact one_smul ℂ v

private lemma exists_eig_multiset_aux :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ R : Multiset ℂ,
        R.card = n ∧
        (∀ P : ℂ[X],
          (Polynomial.aeval M P).charpoly = (R.map (fun μ => X - Polynomial.C (P.eval μ))).prod ∧
          (Polynomial.aeval M P).trace = (R.map (fun μ => P.eval μ)).sum)
  | 0, M => by
      refine ⟨0, rfl, fun P => ⟨?_, ?_⟩⟩
      · rw [Matrix.charpoly, Matrix.det_isEmpty]
        simp
      · simp [Matrix.trace]
  | n + 1, M => by
      let f : Module.End ℂ (Fin (n + 1) → ℂ) := Matrix.toLin' M
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
      have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
      let L : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ {v}
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
      have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
      have hW_dim : Module.finrank ℂ W = n := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hW
        rw [hL_dim, Module.finrank_fin_fun] at hsum
        omega
      let bL : Module.Basis Unit ℂ L := spanSingletonBasis v hv_ne
      let bW : Module.Basis (Fin n) ℂ W := Module.finBasisOfFinrankEq ℂ W hW_dim
      let b : Module.Basis (Unit ⊕ Fin n) ℂ (Fin (n + 1) → ℂ) :=
        (bL.prod bW).map (Submodule.prodEquivOfIsCompl L W hW)
      have hb_inl : b (Sum.inl ()) = v := by
        simp [b, bL]; exact spanSingletonBasis_val v hv_ne ()
      let T : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ := LinearMap.toMatrix b b f
      have hT_col0 : ∀ x, T x (Sum.inl ()) = if x = Sum.inl () then μ else 0 := by
        intro x
        dsimp only [T]
        rw [LinearMap.toMatrix_apply, hb_inl, hfv, map_smul, Finsupp.smul_apply,
          ← hb_inl, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hx : x = Sum.inl ()
        · subst hx; simp
        · simp [hx, eq_comm]
      let A11 : Matrix Unit Unit ℂ := Matrix.of (fun _ _ => μ)
      let B12 : Matrix Unit (Fin n) ℂ := Matrix.of (fun i j => T (Sum.inl i) (Sum.inr j))
      let D22 : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => T (Sum.inr i) (Sum.inr j))
      have hT_eq : T = Matrix.fromBlocks A11 B12 0 D22 := by
        ext (i | i) (j | j)
        · cases i; cases j; simpa [A11, Matrix.fromBlocks] using hT_col0 (Sum.inl ())
        · simp [B12, Matrix.fromBlocks]
        · cases j; simpa [Matrix.fromBlocks] using hT_col0 (Sum.inr i)
        · simp [D22, Matrix.fromBlocks]
      obtain ⟨R', hR'_card, hR'_spec⟩ := exists_eig_multiset_aux n D22
      refine ⟨μ ::ₘ R', by simp [hR'_card], fun P => ?_⟩
      have htoMat_aeval : LinearMap.toMatrix b b (Polynomial.aeval f P) = Polynomial.aeval T P := by
        have h := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom f P
        exact h.symm
      have htoLin_aeval : Matrix.toLin' (Polynomial.aeval M P) = Polynomial.aeval f P :=
        toLin'_aeval M P
      have hchar_eq : (Polynomial.aeval M P).charpoly = (Polynomial.aeval T P).charpoly := by
        rw [← charpoly_toLin'_eq, htoLin_aeval, ← htoMat_aeval, LinearMap.charpoly_toMatrix]
      have htr_eq : (Polynomial.aeval M P).trace = (Polynomial.aeval T P).trace := by
        rw [← trace_toLin'_eq, htoLin_aeval, ← htoMat_aeval,
          ← LinearMap.trace_eq_matrix_trace ℂ b]
      obtain ⟨B', hB'⟩ := aeval_fromBlocks_upper A11 B12 D22 P
      rw [hT_eq] at hchar_eq htr_eq
      rw [hB'] at hchar_eq htr_eq
      obtain ⟨hD_char, hD_tr⟩ := hR'_spec P
      constructor
      · rw [hchar_eq, Matrix.charpoly_fromBlocks_zero₂₁, aeval_of_unit, charpoly_of_unit, hD_char]
        simp
      · rw [htr_eq, trace_fromBlocks_eq, aeval_of_unit, hD_tr]
        simp [Matrix.trace, Matrix.diag]

theorem exists_eig_multiset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ R : Multiset ℂ,
      R.card = n ∧
      (∀ P : ℂ[X],
        (Polynomial.aeval M P).charpoly = (R.map (fun μ => X - Polynomial.C (P.eval μ))).prod ∧
        (Polynomial.aeval M P).trace = (R.map (fun μ => P.eval μ)).sum) :=
  exists_eig_multiset_aux n M

lemma eig_multiset_charpoly {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {R : Multiset ℂ}
    (hR : ∀ P : ℂ[X],
      (Polynomial.aeval M P).charpoly = (R.map (fun μ => X - Polynomial.C (P.eval μ))).prod ∧
      (Polynomial.aeval M P).trace = (R.map (fun μ => P.eval μ)).sum) :
    M.charpoly = (R.map (fun μ => X - Polynomial.C μ)).prod := by
  have h := (hR X).1
  simpa using h

lemma eig_multiset_trace_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {R : Multiset ℂ}
    (hR : ∀ P : ℂ[X],
      (Polynomial.aeval M P).charpoly = (R.map (fun μ => X - Polynomial.C (P.eval μ))).prod ∧
      (Polynomial.aeval M P).trace = (R.map (fun μ => P.eval μ)).sum)
    (r : ℕ) :
    (M ^ r).trace = (R.map (fun μ => μ ^ r)).sum := by
  have h := (hR (X ^ r)).2
  simpa using h

lemma eig_multiset_roots_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {R : Multiset ℂ}
    (hR : ∀ P : ℂ[X],
      (Polynomial.aeval M P).charpoly = (R.map (fun μ => X - Polynomial.C (P.eval μ))).prod ∧
      (Polynomial.aeval M P).trace = (R.map (fun μ => P.eval μ)).sum)
    (P : ℂ[X]) :
    (Polynomial.aeval M P).charpoly.roots = R.map (fun μ => P.eval μ) := by
  rw [(hR P).1]
  have hne : (0 : ℂ[X]) ∉ R.map (fun μ => X - Polynomial.C (P.eval μ)) := by
    intro h0
    rcases Multiset.mem_map.mp h0 with ⟨μ, _, hμ⟩
    exact Polynomial.X_sub_C_ne_zero (P.eval μ) hμ
  rw [Polynomial.roots_multiset_prod _ hne]
  rw [Multiset.bind_map]
  simp [Polynomial.roots_X_sub_C]

/-- Characteristic polynomial of `B - 1` where `B i j = c j` and `∑ j, c j ≠ 0`. -/
theorem charpoly_const_col_sub_one {w : ℕ} (hw : 1 ≤ w) (c : Fin w → ℂ)
    (hS : ∑ j : Fin w, c j ≠ 0) :
    (Matrix.of (fun (_ j : Fin w) => c j) - (1 : Matrix (Fin w) (Fin w) ℂ)).charpoly =
      (X - Polynomial.C ((∑ j : Fin w, c j) - 1)) * (X + 1) ^ (w - 1) := by
  let S : ℂ := ∑ j : Fin w, c j
  let v : Fin w → ℂ := fun _ => 1
  have hv_ne : v ≠ 0 := by
    intro h
    have : v ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
    simp [v] at this
  let φ : (Fin w → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ j : Fin w, c j * x j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
  let L : Submodule ℂ (Fin w → ℂ) := Submodule.span ℂ {v}
  let W : Submodule ℂ (Fin w → ℂ) := LinearMap.ker φ
  have hφv : φ v = S := by simp [φ, v, S]
  have hcompl : IsCompl L W := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x ⟨hxL, hxW⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      have h0 : φ (a • v) = 0 := LinearMap.mem_ker.mp hxW
      rw [map_smul, smul_eq_mul, hφv] at h0
      simp [(mul_eq_zero.mp h0).resolve_right hS]
    · rw [Submodule.eq_top_iff']
      intro x
      let a : ℂ := φ x / S
      have h1 : a • v ∈ L := Submodule.smul_mem L a (Submodule.subset_span rfl)
      have h2 : x - a • v ∈ W := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφv, div_mul_cancel₀ _ hS, sub_self]
      have hx : x = a • v + (x - a • v) := by abel
      rw [hx]
      exact Submodule.add_mem_sup h1 h2
  have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
  have hW_dim : Module.finrank ℂ W = w - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hL_dim, Module.finrank_fin_fun] at hsum
    omega
  let bL : Module.Basis Unit ℂ L := spanSingletonBasis v hv_ne
  let bW : Module.Basis (Fin (w - 1)) ℂ W := Module.finBasisOfFinrankEq ℂ W hW_dim
  let b : Module.Basis (Unit ⊕ Fin (w - 1)) ℂ (Fin w → ℂ) :=
    (bL.prod bW).map (Submodule.prodEquivOfIsCompl L W hcompl)
  have hbi : b (Sum.inl ()) = v := by simp [b, bL]; exact spanSingletonBasis_val v hv_ne ()
  let M : Matrix (Fin w) (Fin w) ℂ := Matrix.of (fun _ j => c j) - 1
  let f : Module.End ℂ (Fin w → ℂ) := Matrix.toLin' M
  have hfv : f v = (S - 1) • v := by
    ext i
    simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v, S]
  have hfW : ∀ y ∈ W, f y = (-1 : ℂ) • y := by
    intro y hy
    have hφy : ∑ j : Fin w, c j * y j = 0 := LinearMap.mem_ker.mp hy
    ext i
    simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hφy]
  have hT_eq : LinearMap.toMatrix b b f =
      Matrix.fromBlocks (Matrix.of (fun (_ _ : Unit) => S - 1)) 0 0
        (-(1 : Matrix (Fin (w - 1)) (Fin (w - 1)) ℂ)) := by
    ext (i | i) (j | j)
    · cases i; cases j
      rw [LinearMap.toMatrix_apply, hbi, hfv, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · have hbj : b (Sum.inr j) ∈ W := by simp [b]
      rw [LinearMap.toMatrix_apply, hfW _ hbj, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · cases j
      rw [LinearMap.toMatrix_apply, hbi, hfv, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · have hbj : b (Sum.inr j) ∈ W := by simp [b]
      rw [LinearMap.toMatrix_apply, hfW _ hbj, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp [Matrix.fromBlocks]
      · simp [Matrix.fromBlocks, hij, eq_comm]
  have hchar : M.charpoly = (LinearMap.toMatrix b b f).charpoly := by
    rw [LinearMap.charpoly_toMatrix, charpoly_toLin'_eq]
  rw [hchar, hT_eq, Matrix.charpoly_fromBlocks_zero₂₁, charpoly_of_unit]
  congr 1
  rw [Matrix.charpoly, Matrix.charmatrix]
  have hdiag : (Matrix.scalar (Fin (w - 1))) X -
      Polynomial.C.mapMatrix (-(1 : Matrix (Fin (w - 1)) (Fin (w - 1)) ℂ)) =
      Matrix.diagonal (fun _ => X + 1) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.scalar, Matrix.diagonal]
    · simp [Matrix.scalar, Matrix.diagonal, h]
  rw [hdiag, Matrix.det_diagonal]
  simp

/-- For any `M : Matrix (Fin n) (Fin n) ℂ` (`1 ≤ n`) with all row and column sums equal to `1`,
`(X + 1) * (J - M).charpoly = (X - C (n - 1)) * (-M).charpoly`. -/
theorem charpoly_J_sub_eq {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hrow : ∀ i, ∑ j, M i j = 1) (hcol : ∀ j, ∑ i, M i j = 1) :
    (X + 1) * (Matrix.of (fun (_ _ : Fin n) => (1 : ℂ)) - M).charpoly =
      (X - Polynomial.C ((n : ℂ) - 1)) * (-M).charpoly := by
  let v : Fin n → ℂ := fun _ => 1
  have hv_ne : v ≠ 0 := by
    intro h
    have : v ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
    simp [v] at this
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ j : Fin n, x j
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum] }
  let L : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {v}
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.ker φ
  have hφv : φ v = (n : ℂ) := by simp [φ, v]
  have hcompl : IsCompl L W := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x ⟨hxL, hxW⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      have h0 : φ (a • v) = 0 := LinearMap.mem_ker.mp hxW
      rw [map_smul, smul_eq_mul, hφv] at h0
      simp [(mul_eq_zero.mp h0).resolve_right hnC]
    · rw [Submodule.eq_top_iff']
      intro x
      let a : ℂ := φ x / (n : ℂ)
      have h1 : a • v ∈ L := Submodule.smul_mem L a (Submodule.subset_span rfl)
      have h2 : x - a • v ∈ W := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hφv, div_mul_cancel₀ _ hnC, sub_self]
      have hx : x = a • v + (x - a • v) := by abel
      rw [hx]
      exact Submodule.add_mem_sup h1 h2
  have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
  have hW_dim : Module.finrank ℂ W = n - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hL_dim, Module.finrank_fin_fun] at hsum
    omega
  let bL : Module.Basis Unit ℂ L := spanSingletonBasis v hv_ne
  let bW : Module.Basis (Fin (n - 1)) ℂ W := Module.finBasisOfFinrankEq ℂ W hW_dim
  let b : Module.Basis (Unit ⊕ Fin (n - 1)) ℂ (Fin n → ℂ) :=
    (bL.prod bW).map (Submodule.prodEquivOfIsCompl L W hcompl)
  have hbi : b (Sum.inl ()) = v := by simp [b, bL]; exact spanSingletonBasis_val v hv_ne ()
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun _ _ => (1 : ℂ))
  let f1 : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (J - M)
  let f2 : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (-M)
  have hf1v : f1 v = ((n : ℂ) - 1) • v := by
    ext i
    simp [f1, J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v, hrow i]
  have hf2v : f2 v = (-1 : ℂ) • v := by
    ext i
    simp [f2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v, hrow i]
  have hMW : ∀ y ∈ W, f2 y ∈ W := by
    intro y hy
    have hsum : ∑ j : Fin n, y j = 0 := LinearMap.mem_ker.mp hy
    rw [LinearMap.mem_ker]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, f2, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have : ∀ j : Fin n, ∑ i : Fin n, M i j * y j = y j := fun j => by
      rw [← Finset.sum_mul, hcol j, one_mul]
    simp [this, hsum]
  have hf12W : ∀ y ∈ W, f1 y = f2 y := by
    intro y hy
    have hsum : ∑ j : Fin n, y j = 0 := LinearMap.mem_ker.mp hy
    ext i
    simp [f1, f2, J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hsum]
  have hW_coord : ∀ y ∈ W, (b.repr y) (Sum.inl ()) = 0 := by
    intro y hy
    have hrepr := b.sum_repr y
    have hφ0 : φ y = 0 := LinearMap.mem_ker.mp hy
    rw [← hrepr, map_sum, Fintype.sum_sum_type, Fintype.sum_unique] at hφ0
    have hW0 : ∑ k : Fin (n - 1), φ ((b.repr y) (Sum.inr k) • b (Sum.inr k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [map_smul, smul_eq_mul]
      have hkW : b (Sum.inr k) ∈ W := by simp [b]
      rw [LinearMap.mem_ker.mp hkW, mul_zero]
    rw [hW0, add_zero, map_smul, smul_eq_mul, hbi, hφv] at hφ0
    exact (mul_eq_zero.mp hφ0).resolve_right hnC
  let D : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
    Matrix.of (fun i j => (LinearMap.toMatrix b b f2) (Sum.inr i) (Sum.inr j))
  have hT1 : LinearMap.toMatrix b b f1 =
      Matrix.fromBlocks (Matrix.of (fun (_ _ : Unit) => (n : ℂ) - 1)) 0 0 D := by
    ext (i | i) (j | j)
    · cases i; cases j
      rw [LinearMap.toMatrix_apply, hbi, hf1v, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · cases i
      have hbj : b (Sum.inr j) ∈ W := by simp [b]
      have hmem : f1 (b (Sum.inr j)) ∈ W := by rw [hf12W _ hbj]; exact hMW _ hbj
      simpa [LinearMap.toMatrix_apply, Matrix.fromBlocks] using hW_coord _ hmem
    · cases j
      rw [LinearMap.toMatrix_apply, hbi, hf1v, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · have hbj : b (Sum.inr j) ∈ W := by simp [b]
      simp [D, Matrix.fromBlocks, LinearMap.toMatrix_apply, hf12W _ hbj]
  have hT2 : LinearMap.toMatrix b b f2 =
      Matrix.fromBlocks (Matrix.of (fun (_ _ : Unit) => (-1 : ℂ))) 0 0 D := by
    ext (i | i) (j | j)
    · cases i; cases j
      rw [LinearMap.toMatrix_apply, hbi, hf2v, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · cases i
      have hbj : b (Sum.inr j) ∈ W := by simp [b]
      simpa [LinearMap.toMatrix_apply, Matrix.fromBlocks] using hW_coord _ (hMW _ hbj)
    · cases j
      rw [LinearMap.toMatrix_apply, hbi, hf2v, map_smul, Finsupp.smul_apply, ← hbi,
        Module.Basis.repr_self]
      simp [Matrix.fromBlocks]
    · simp [D, Matrix.fromBlocks]
  have hch1 : (J - M).charpoly = (LinearMap.toMatrix b b f1).charpoly := by
    rw [LinearMap.charpoly_toMatrix, charpoly_toLin'_eq]
  have hch2 : (-M).charpoly = (LinearMap.toMatrix b b f2).charpoly := by
    rw [LinearMap.charpoly_toMatrix, charpoly_toLin'_eq]
  rw [hch1, hch2, hT1, hT2, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁,
    charpoly_of_unit, charpoly_of_unit]
  simp only [map_neg, map_one, sub_neg_eq_add]
  ring

end ARX2109

namespace ARX2109

open Matrix Polynomial OMA.S_arxiv_2109_14488

/-- A `(d, k; +1)`-digraph (excess-one `k`-geodetic digraph of minimum out-degree `d`). -/
structure ExcessOne (d k : ℕ) where
  hd : 2 ≤ d
  hk : 2 ≤ k
  A : Matrix (Fin (moore d k + 1)) (Fin (moore d k + 1)) ℕ
  hdeg : ∀ u, d ≤ ∑ v, A u v
  hgeo : IsGeodetic A k

namespace ExcessOne

abbrev V (d k : ℕ) := Fin (moore d k + 1)

lemma moore_ge_seven {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) : 7 ≤ moore d k := by
  have hsub : Finset.range 3 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
  have hle : ∑ i ∈ Finset.range 3, d ^ i ≤ moore d k :=
    Finset.sum_le_sum_of_subset hsub
  simp [Finset.sum_range_succ] at hle
  nlinarith

lemma card_V_ge_eight {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) : 8 ≤ moore d k + 1 := by
  have := moore_ge_seven hd hk
  omega

variable {d k : ℕ} (G : ExcessOne d k)

lemma pow_le_one {l : ℕ} (hl : l ≤ k) (u v : V d k) : (G.A ^ l) u v ≤ 1 := by
  have hmem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  calc (G.A ^ l) u v
      ≤ ∑ j ∈ Finset.range (k + 1), (G.A ^ j) u v :=
        Finset.single_le_sum (f := fun j => (G.A ^ j) u v) (fun _ _ => Nat.zero_le _) hmem
    _ ≤ 1 := G.hgeo u v

lemma entry_le_one (u v : V d k) : G.A u v ≤ 1 := by
  have h := G.pow_le_one (l := 1) (by have := G.hk; omega) u v
  simpa using h

lemma diag_pow_zero {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (u : V d k) :
    (G.A ^ l) u u = 0 := by
  have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hlmem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ l := by omega
  have hsum : (G.A ^ 0) u u + (G.A ^ l) u u ≤ ∑ j ∈ Finset.range (k + 1), (G.A ^ j) u u := by
    have hsub : ({0, l} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc (G.A ^ 0) u u + (G.A ^ l) u u
        = ∑ j ∈ ({0, l} : Finset ℕ), (G.A ^ j) u u :=
            (Finset.sum_pair (f := fun j => (G.A ^ j) u u) hne).symm
      _ ≤ ∑ j ∈ Finset.range (k + 1), (G.A ^ j) u u :=
            Finset.sum_le_sum_of_subset hsub
  have hle1 := G.hgeo u u
  have h0eq : (G.A ^ 0) u u = 1 := by simp
  omega

lemma diag_zero (u : V d k) : G.A u u = 0 := by
  have h := G.diag_pow_zero (l := 1) le_rfl (by have := G.hk; omega) u
  simpa using h

lemma row_sum_pow_ge (l : ℕ) (u : V d k) : d ^ l ≤ ∑ v, (G.A ^ l) u v := by
  induction l with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
      calc d ^ (l + 1)
          = d ^ l * d := by rw [pow_succ]
        _ ≤ (∑ x, (G.A ^ l) u x) * d := Nat.mul_le_mul_right d ih
        _ = ∑ x, (G.A ^ l) u x * d := by rw [Finset.sum_mul]
        _ ≤ ∑ x, (G.A ^ l) u x * (∑ v, G.A x v) :=
            Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (G.hdeg x)
        _ = ∑ x, ∑ v, (G.A ^ l) u x * G.A x v := by
            congr 1; ext x; rw [Finset.mul_sum]
        _ = ∑ v, ∑ x, (G.A ^ l) u x * G.A x v := Finset.sum_comm
        _ = ∑ v, (G.A ^ (l + 1)) u v := by
            apply Finset.sum_congr rfl; intro v _; rw [pow_succ, Matrix.mul_apply]

lemma outDeg_eq (u : V d k) : ∑ v, G.A u v = d := by
  by_contra hne
  have hgt : d + 1 ≤ ∑ v, G.A u v := by
    have := G.hdeg u; omega
  have h2 : (d + 1) * d ≤ ∑ v, (G.A ^ 2) u v := by
    calc (d + 1) * d
        ≤ (∑ x, G.A u x) * d := Nat.mul_le_mul_right d hgt
      _ = ∑ x, G.A u x * d := by rw [Finset.sum_mul]
      _ ≤ ∑ x, G.A u x * (∑ v, G.A x v) :=
          Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (G.hdeg x)
      _ = ∑ x, ∑ v, G.A u x * G.A x v := by congr 1; ext x; rw [Finset.mul_sum]
      _ = ∑ v, ∑ x, G.A u x * G.A x v := Finset.sum_comm
      _ = ∑ v, (G.A ^ 2) u v := by congr 1; ext v; rw [sq, Matrix.mul_apply]
  have hsum_ub : ∑ v, ∑ l ∈ Finset.range (k + 1), (G.A ^ l) u v ≤ moore d k + 1 := by
    calc ∑ v, ∑ l ∈ Finset.range (k + 1), (G.A ^ l) u v
        ≤ ∑ _v : V d k, 1 := Finset.sum_le_sum fun v _ => G.hgeo u v
      _ = moore d k + 1 := by simp
  have hsum_lb : moore d k + 1 + d ≤ ∑ l ∈ Finset.range (k + 1), ∑ v, (G.A ^ l) u v := by
    have hsplit : ∑ l ∈ Finset.range (k + 1), ∑ v, (G.A ^ l) u v ≥
        ∑ l ∈ Finset.range (k + 1), (d ^ l + (if l = 1 then 1 else 0) + (if l = 2 then d else 0)) := by
      apply Finset.sum_le_sum
      intro l _
      by_cases h1 : l = 1
      · subst h1; simpa using hgt
      · by_cases h2' : l = 2
        · subst h2'; simp only [h1, ↓reduceIte, add_zero]; linarith [h2]
        · simp only [h1, h2', ↓reduceIte, add_zero]; exact G.row_sum_pow_ge l u
    have h1m : (1 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by have := G.hk; omega)
    have h2m : (2 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by have := G.hk; omega)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h1m, h2m, ↓reduceIte] at hsplit
    exact hsplit
  rw [Finset.sum_comm] at hsum_ub
  have hd := G.hd
  omega

lemma row_sum_pow (l : ℕ) (u : V d k) : ∑ v, (G.A ^ l) u v = d ^ l := by
  induction l with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
      calc ∑ v, (G.A ^ (l + 1)) u v
          = ∑ v, ∑ x, (G.A ^ l) u x * G.A x v := by
              apply Finset.sum_congr rfl; intro v _; rw [pow_succ, Matrix.mul_apply]
        _ = ∑ x, ∑ v, (G.A ^ l) u x * G.A x v := Finset.sum_comm
        _ = ∑ x, (G.A ^ l) u x * (∑ v, G.A x v) := by
              congr 1; ext x; rw [Finset.mul_sum]
        _ = ∑ x, (G.A ^ l) u x * d := by
              congr 1; ext x; rw [G.outDeg_eq x]
        _ = (∑ x, (G.A ^ l) u x) * d := by rw [← Finset.sum_mul]
        _ = d ^ (l + 1) := by rw [ih, pow_succ]

/-- Sum of walk counts of length `≤ k` from `u` to `v`. -/
def walkSum (u v : V d k) : ℕ :=
  ∑ l ∈ Finset.range (k + 1), (G.A ^ l) u v

lemma walkSum_le_one (u v : V d k) : G.walkSum u v ≤ 1 := G.hgeo u v

lemma row_sum_walkSum (u : V d k) : ∑ v, G.walkSum u v = moore d k := by
  unfold walkSum moore
  rw [Finset.sum_comm]
  congr 1; ext l
  exact G.row_sum_pow l u

lemma existsUnique_outlier (u : V d k) : ∃! v : V d k, G.walkSum u v = 0 := by
  let Z := Finset.univ.filter (fun v : V d k => G.walkSum u v = 0)
  have hones : ∀ v : V d k, G.walkSum u v = if v ∈ Z then 0 else 1 := by
    intro v
    have hle := G.walkSum_le_one u v
    by_cases h0 : G.walkSum u v = 0
    · simp [Z, h0]
    · simp [Z, h0]; omega
  have hsum := G.row_sum_walkSum u
  have hcard : Z.card = 1 := by
    have h1 : ∑ v : V d k, G.walkSum u v + Z.card = moore d k + 1 := by
      have hZ : Z.card = ∑ v : V d k, if v ∈ Z then 1 else 0 := by
        simp
      rw [hZ, ← Finset.sum_add_distrib]
      calc ∑ v : V d k, (G.walkSum u v + if v ∈ Z then 1 else 0)
          = ∑ _v : V d k, 1 := by
              congr 1; ext v; rw [hones v]; split_ifs <;> omega
        _ = moore d k + 1 := by simp
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨v₀, ?_, ?_⟩
  · have : v₀ ∈ Z := by rw [hv₀]; exact Finset.mem_singleton_self v₀
    exact (Finset.mem_filter.mp this).2
  · intro y hy
    have : y ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hv₀, Finset.mem_singleton] at this
    exact this

/-- The outlier function `o(u)`, the unique vertex at distance `> k` from `u`. -/
noncomputable def o (u : V d k) : V d k :=
  Classical.choose (G.existsUnique_outlier u)

lemma walkSum_o (u : V d k) : G.walkSum u (G.o u) = 0 :=
  (Classical.choose_spec (G.existsUnique_outlier u)).1

lemma eq_o_of_walkSum_zero {u v : V d k} (h : G.walkSum u v = 0) : v = G.o u :=
  (Classical.choose_spec (G.existsUnique_outlier u)).2 v h

lemma walkSum_eq_ite (u v : V d k) : G.walkSum u v = if v = G.o u then 0 else 1 := by
  by_cases h : v = G.o u
  · subst h; simp [G.walkSum_o]
  · simp only [h, ↓reduceIte]
    have hle := G.walkSum_le_one u v
    have hne : G.walkSum u v ≠ 0 := fun h0 => h (G.eq_o_of_walkSum_zero h0)
    omega

lemma o_ne_self (u : V d k) : G.o u ≠ u := by
  intro h
  have h0 : G.walkSum u u = 0 := by
    have := G.walkSum_o u
    rwa [h] at this
  have h1 : 1 ≤ G.walkSum u u := by
    have hmem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    calc 1 = (G.A ^ 0) u u := by simp
      _ ≤ G.walkSum u u :=
          Finset.single_le_sum (f := fun l => (G.A ^ l) u u) (fun _ _ => Nat.zero_le _) hmem
  omega

/-- In-degree of a vertex `v`. -/
def inDeg (v : V d k) : ℕ := ∑ u, G.A u v

lemma sum_inDeg : ∑ v, G.inDeg v = d * (moore d k + 1) := by
  unfold inDeg
  rw [Finset.sum_comm]
  simp [G.outDeg_eq, mul_comm]

/-- Adjacency matrix cast to `ℤ`. -/
def A_int : Matrix (V d k) (V d k) ℤ := G.A.map (Nat.cast : ℕ → ℤ)

/-- Adjacency matrix cast to `ℂ`. -/
def A_C : Matrix (V d k) (V d k) ℂ := G.A.map (Nat.cast : ℕ → ℂ)

/-- All-ones matrix over `ℤ`. -/
def J_int (d k : ℕ) : Matrix (V d k) (V d k) ℤ := Matrix.of fun _ _ => 1

/-- Outlier indicator matrix over `ℤ`: `P u v = 1` iff `v = o u`. -/
noncomputable def P_int : Matrix (V d k) (V d k) ℤ :=
  Matrix.of fun u v => if v = G.o u then 1 else 0

lemma A_int_pow (l : ℕ) : G.A_int ^ l = (G.A ^ l).map (Nat.cast : ℕ → ℤ) := by
  induction l with
  | zero =>
      ext u v
      by_cases h : u = v <;> simp [h]
  | succ l ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp [A_int, Matrix.mul_apply]

lemma A_C_pow (l : ℕ) : G.A_C ^ l = (G.A ^ l).map (Nat.cast : ℕ → ℂ) := by
  induction l with
  | zero =>
      ext u v
      by_cases h : u = v <;> simp [h]
  | succ l ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp [A_C, Matrix.mul_apply]

lemma sum_A_int_pow :
    ∑ l ∈ Finset.range (k + 1), G.A_int ^ l = J_int d k - G.P_int := by
  ext u v
  simp only [Matrix.sum_apply, G.A_int_pow, Matrix.map_apply, Matrix.sub_apply,
    J_int, P_int, Matrix.of_apply]
  rw [← Nat.cast_sum]
  change (G.walkSum u v : ℤ) = 1 - if v = G.o u then 1 else 0
  rw [G.walkSum_eq_ite]
  split_ifs <;> norm_num

lemma A_int_mul_J : G.A_int * J_int d k = (d : ℤ) • J_int d k := by
  ext u v
  simp only [Matrix.mul_apply, A_int, J_int, Matrix.map_apply, Matrix.of_apply, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Nat.cast_sum, G.outDeg_eq u]

lemma J_mul_A_int (u v : V d k) : (J_int d k * G.A_int) u v = (G.inDeg v : ℤ) := by
  simp only [Matrix.mul_apply, J_int, A_int, Matrix.of_apply, Matrix.map_apply, one_mul, inDeg]
  rw [← Nat.cast_sum]

lemma AP_sub_PA_eq (u v : V d k) :
    ((G.A_int * G.P_int) u v : ℤ) - (G.P_int * G.A_int) u v = (d : ℤ) - (G.inDeg v : ℤ) := by
  have hcomm : G.A_int * (∑ l ∈ Finset.range (k + 1), G.A_int ^ l) =
      (∑ l ∈ Finset.range (k + 1), G.A_int ^ l) * G.A_int := by
    rw [Finset.mul_sum, Finset.sum_mul]
    congr 1; ext l
    rw [← pow_succ', ← pow_succ]
  rw [G.sum_A_int_pow, mul_sub, sub_mul, G.A_int_mul_J] at hcomm
  have hent := congrFun (congrFun hcomm u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hent
  rw [G.J_mul_A_int u v] at hent
  simp only [J_int, Matrix.of_apply, mul_one] at hent
  linarith

lemma PA_entry (u v : V d k) : (G.P_int * G.A_int) u v = (G.A (G.o u) v : ℤ) := by
  simp [Matrix.mul_apply, P_int, A_int]

lemma AP_entry (u v : V d k) :
    (G.A_int * G.P_int) u v =
      ((Finset.univ.filter fun x : V d k => G.A u x = 1 ∧ G.o x = v).card : ℤ) := by
  simp only [Matrix.mul_apply, A_int, P_int, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.card_filter]
  push_cast
  congr 1; ext x
  have hle := G.entry_le_one u x
  by_cases hx : G.o x = v
  · subst hx
    by_cases hA : G.A u x = 1
    · simp [hA]
    · have h0 : G.A u x = 0 := by omega
      simp [h0]
  · have : v ≠ G.o x := Ne.symm hx
    simp [hx, this]

lemma inDeg_le_succ (v : V d k) : G.inDeg v ≤ d + 1 := by
  have h := G.AP_sub_PA_eq v v
  rw [G.PA_entry, G.AP_entry] at h
  have hle1 : (G.A (G.o v) v : ℤ) ≤ 1 := by exact_mod_cast G.entry_le_one (G.o v) v
  have hge0 : (0 : ℤ) ≤ ((Finset.univ.filter fun x : V d k => G.A v x = 1 ∧ G.o x = v).card : ℤ) :=
    Nat.cast_nonneg _
  omega

lemma inDeg_eq_succ_imp {v : V d k} (hv : G.inDeg v = d + 1) :
    (∀ u : V d k, G.A (G.o u) v = 1) ∧ (∀ u : V d k, G.o u ≠ v) := by
  have h1 : ∀ u : V d k, G.A (G.o u) v = 1 := by
    intro u
    have h := G.AP_sub_PA_eq u v
    rw [G.PA_entry, G.AP_entry, hv] at h
    have hle1 : G.A (G.o u) v ≤ 1 := G.entry_le_one (G.o u) v
    omega
  refine ⟨h1, fun u hu => ?_⟩
  have hloop := h1 u
  rw [hu, G.diag_zero] at hloop
  omega

lemma inDeg_lt_imp_mem_range_o {w : V d k} (hw : G.inDeg w < d) :
    ∃ u : V d k, G.o u = w := by
  have h := G.AP_sub_PA_eq w w
  rw [G.PA_entry, G.AP_entry] at h
  have hpos : 0 < (Finset.univ.filter fun x : V d k => G.A w x = 1 ∧ G.o x = w).card := by
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_filter.mp hx).2.2⟩

/-- Kill the `t = d` non-diregular configuration via the rank-2 spectrum of `J - P`. -/
private lemma no_two_range_o (w₁ w₂ : V d k) (hne : w₁ ≠ w₂)
    (hrange : ∀ u : V d k, G.o u = w₁ ∨ G.o u = w₂)
    (h12 : G.o w₁ = w₂) (h21 : G.o w₂ = w₁)
    (hsum_o_arc : ∑ u : V d k, G.A (G.o u) u = d) : False := by
  let N := moore d k + 1
  let U₁ : Finset (V d k) := Finset.univ.filter fun u => G.o u = w₁
  let U₂ : Finset (V d k) := Finset.univ.filter fun u => G.o u = w₂
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2; exact hne (h1.symm.trans h2)
  have hunion : U₁ ∪ U₂ = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U₁, U₂]
    exact hrange u
  have hcard_sum : U₁.card + U₂.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hN_ge8 : 8 ≤ N := card_V_ge_eight G.hd G.hk
  -- Work over `ℂ`: compute `(J_C - P_C).charpoly = (X - (N - 1)) * (X - 1) * X^(N - 2)`!
  let J_C : Matrix (V d k) (V d k) ℂ := Matrix.of fun _ _ => 1
  let P_C : Matrix (V d k) (V d k) ℂ := Matrix.of fun u v => if v = G.o u then 1 else 0
  let M : Matrix (V d k) (V d k) ℂ := J_C - P_C
  have hM_mulVec : ∀ (x : V d k → ℂ) (u : V d k),
      (M.mulVec x) u = (∑ j, x j) - x (G.o u) := by
    intro x u
    simp [M, J_C, P_C, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  -- Two eigenvectors of `M`: `v₁ = 1` (eig `N - 1`), `v₂` (eig `1`)
  let v₁ : V d k → ℂ := fun _ => 1
  let n₁ : ℂ := U₁.card
  let n₂ : ℂ := U₂.card
  let v₂ : V d k → ℂ := fun u => if G.o u = w₁ then n₂ - 1 else -(n₁ - 1)
  have hsumC : n₁ + n₂ = (N : ℂ) := by
    dsimp only [n₁, n₂]
    exact_mod_cast hcard_sum
  have hMv1 : M.mulVec v₁ = ((N : ℂ) - 1) • v₁ := by
    ext u
    rw [hM_mulVec]
    simp [v₁, N]
  have hsum_v2 : ∑ j : V d k, v₂ j = n₂ - n₁ := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ j ∈ U₁, v₂ j = n₁ * (n₂ - 1) := by
      have : ∀ j ∈ U₁, v₂ j = n₂ - 1 := fun j hj => by
        simp [v₂, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ j ∈ U₂, v₂ j = n₂ * (-(n₁ - 1)) := by
      have : ∀ j ∈ U₂, v₂ j = -(n₁ - 1) := fun j hj => by
        have h2 : G.o j = w₂ := (Finset.mem_filter.mp hj).2
        have h1 : G.o j ≠ w₁ := by rw [h2]; exact hne.symm
        simp [v₂, h1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2]; ring
  have hv2_w1 : v₂ w₁ = -(n₁ - 1) := by
    have : G.o w₁ ≠ w₁ := by rw [h12]; exact hne.symm
    simp [v₂, this]
  have hv2_w2 : v₂ w₂ = n₂ - 1 := by simp [v₂, h21]
  have hMv2 : M.mulVec v₂ = (1 : ℂ) • v₂ := by
    ext u
    rw [hM_mulVec, hsum_v2, one_smul]
    rcases hrange u with hu | hu
    · rw [hu, hv2_w1]; simp only [v₂, hu, ↓reduceIte]; ring
    · have hu1 : G.o u ≠ w₁ := by rw [hu]; exact hne.symm
      rw [hu, hv2_w2]; simp only [v₂, hu1, ↓reduceIte]; ring
  -- Kernel of `M`
  let fM : Module.End ℂ (V d k → ℂ) := Matrix.toLin' M
  let K : Submodule ℂ (V d k → ℂ) := LinearMap.ker fM
  have hv1_ne : v₁ ≠ 0 := by
    intro h; have := congrFun h w₁; simp [v₁] at this
  have hv2_ne : v₂ ≠ 0 := by
    intro h
    have h1 : -(n₁ - 1) = 0 := by rw [← hv2_w1]; exact congrFun h w₁
    have h2 : n₂ - 1 = 0 := by rw [← hv2_w2]; exact congrFun h w₂
    have hN2 : (N : ℂ) = 2 := by linear_combination -hsumC - h1 + h2
    have : N = 2 := by exact_mod_cast hN2
    omega
  have hN1_ne0 : ((N : ℂ) - 1) ≠ 0 := by
    intro h
    have : (N : ℂ) = 1 := sub_eq_zero.mp h
    have : N = 1 := by exact_mod_cast this
    omega
  have hN1_ne1 : ((N : ℂ) - 1) ≠ 1 := by
    intro h
    have : (N : ℂ) = 2 := by linear_combination h
    have : N = 2 := by exact_mod_cast this
    omega
  let L2 : Submodule ℂ (V d k → ℂ) := Submodule.span ℂ ({v₁, v₂} : Set (V d k → ℂ))
  have hlinind : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : fM (∑ i : Fin 2, c i • ![v₁, v₂] i) = 0 := by rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul] at hc h1
    change c 0 • M.mulVec v₁ + c 1 • M.mulVec v₂ = 0 at h1
    rw [hMv1, hMv2, smul_smul, smul_smul, mul_one] at h1
    have hc0 : (c 0 * ((N : ℂ) - 1 - 1)) • v₁ = 0 := by
      have : (c 0 * ((N : ℂ) - 1) - c 0) • v₁ = 0 := by
        calc (c 0 * ((N : ℂ) - 1) - c 0) • v₁
            = (c 0 * ((N : ℂ) - 1)) • v₁ + c 1 • v₂ - (c 0 • v₁ + c 1 • v₂) := by
                rw [sub_smul]; abel
          _ = 0 - 0 := by rw [h1, hc]
          _ = 0 := sub_self 0
      simpa [mul_sub, mul_one] using this
    have h0eq : c 0 = 0 := by
      have hprod : c 0 * ((N : ℂ) - 1 - 1) = 0 :=
        (smul_eq_zero.mp hc0).resolve_right hv1_ne
      exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hN1_ne1)
    have h1eq : c 1 = 0 := by
      rw [h0eq, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv2_ne
    intro i; fin_cases i <;> assumption
  have hcompl : IsCompl L2 K := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x ⟨hxL, hxK⟩
      have hxL' : x ∈ Submodule.span ℂ ({v₁, v₂} : Set (V d k → ℂ)) := hxL
      rw [Submodule.mem_span_pair] at hxL'
      obtain ⟨a, b, rfl⟩ := hxL'
      have h0 : fM (a • v₁ + b • v₂) = 0 := LinearMap.mem_ker.mp hxK
      have h0' : (a * ((N : ℂ) - 1)) • v₁ + b • v₂ = 0 := by
        rw [map_add, map_smul, map_smul] at h0
        change a • M.mulVec v₁ + b • M.mulVec v₂ = 0 at h0
        rw [hMv1, hMv2, smul_smul, smul_smul, mul_one] at h0
        exact h0
      have hcomb := Fintype.linearIndependent_iff.mp hlinind ![a * ((N : ℂ) - 1), b]
        (by simpa [Fin.sum_univ_two] using h0')
      have ha : a = 0 := (mul_eq_zero.mp (hcomb 0)).resolve_right hN1_ne0
      have hb : b = 0 := hcomb 1
      simp [ha, hb]
    · rw [Submodule.eq_top_iff']
      intro x
      let r1 : ℂ := (∑ j, x j) - x w₁
      let r2 : ℂ := (∑ j, x j) - x w₂
      have hsum_n : (n₁ - 1) + (n₂ - 1) = (N : ℂ) - 2 := by
        linear_combination hsumC
      have hN2_ne0 : (N : ℂ) - 2 ≠ 0 := by
        intro h
        have : (N : ℂ) = 2 := sub_eq_zero.mp h
        have : N = 2 := by exact_mod_cast this
        omega
      let b : ℂ := (r1 - r2) / ((N : ℂ) - 2)
      let a : ℂ := (r1 - b * (n₂ - 1)) / ((N : ℂ) - 1)
      have hab1 : a * ((N : ℂ) - 1) + b * (n₂ - 1) = r1 := by
        dsimp only [a]; rw [div_mul_cancel₀ _ hN1_ne0]; ring
      have hab2 : a * ((N : ℂ) - 1) - b * (n₁ - 1) = r2 := by
        have hdiff : b * ((n₂ - 1) + (n₁ - 1)) = r1 - r2 := by
          dsimp only [b]
          rw [add_comm, hsum_n, div_mul_cancel₀ _ hN2_ne0]
        linear_combination hab1 - hdiff
      have hLmem : a • v₁ + b • v₂ ∈ L2 := by
        show a • v₁ + b • v₂ ∈ Submodule.span ℂ ({v₁, v₂} : Set (V d k → ℂ))
        rw [Submodule.mem_span_pair]; exact ⟨a, b, rfl⟩
      have hKmem : x - (a • v₁ + b • v₂) ∈ K := by
        rw [LinearMap.mem_ker, map_sub, map_add, map_smul, map_smul]
        ext u
        simp only [fM, Matrix.toLin'_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hMv1, hMv2, hM_mulVec, Pi.zero_apply]
        rcases hrange u with hu | hu
        · rw [hu]
          simp only [v₁, v₂, hu, ↓reduceIte]
          linear_combination -hab1
        · have hu1 : G.o u ≠ w₁ := by rw [hu]; exact hne.symm
          rw [hu]
          simp only [v₁, v₂, hu1, ↓reduceIte]
          linear_combination -hab2
      have hx : x = (a • v₁ + b • v₂) + (x - (a • v₁ + b • v₂)) := by abel
      rw [hx]
      exact Submodule.add_mem_sup hLmem hKmem
  have hrange_pair : Set.range ![v₁, v₂] = ({v₁, v₂} : Set (V d k → ℂ)) := by
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hL2_dim : Module.finrank ℂ L2 = 2 := by
    have hspan_eq : Submodule.span ℂ (Set.range ![v₁, v₂]) = L2 := by
      dsimp only [L2]; rw [hrange_pair]
    rw [← hspan_eq, finrank_span_eq_card hlinind, Fintype.card_fin]
  have hK_dim : Module.finrank ℂ K = N - 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hL2_dim, Module.finrank_fin_fun] at hsum
    omega
  let bL2 : Module.Basis (Fin 2) ℂ L2 :=
    (Module.Basis.span hlinind).map
      (LinearEquiv.ofEq _ _ (by dsimp only [L2]; rw [hrange_pair]))
  let bK : Module.Basis (Fin (N - 2)) ℂ K := Module.finBasisOfFinrankEq ℂ K hK_dim
  let b : Module.Basis (Fin 2 ⊕ Fin (N - 2)) ℂ (V d k → ℂ) :=
    (bL2.prod bK).map (Submodule.prodEquivOfIsCompl L2 K hcompl)
  have hb0 : b (Sum.inl 0) = v₁ := by
    simp [b, bL2, Module.Basis.span_apply]
  have hb1 : b (Sum.inl 1) = v₂ := by
    simp [b, bL2, Module.Basis.span_apply]
  let D2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((N : ℂ) - 1), 1]
  have hTM : LinearMap.toMatrix b b fM =
      Matrix.fromBlocks D2 0 0 (0 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ) := by
    have hfv1 : fM (b (Sum.inl 0)) = ((N : ℂ) - 1) • b (Sum.inl 0) := by
      rw [hb0]; exact hMv1
    have hfv2 : fM (b (Sum.inl 1)) = (1 : ℂ) • b (Sum.inl 1) := by
      rw [hb1]; exact hMv2
    ext (i | i) (j | j)
    · fin_cases j
      · change (LinearMap.toMatrix b b fM) (Sum.inl i) (Sum.inl 0) = D2 i 0
        rw [LinearMap.toMatrix_apply, hfv1, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        fin_cases i <;> simp [D2]
      · change (LinearMap.toMatrix b b fM) (Sum.inl i) (Sum.inl 1) = D2 i 1
        rw [LinearMap.toMatrix_apply, hfv2, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        fin_cases i <;> simp [D2]
    · have hbj : b (Sum.inr j) ∈ K := by simp [b]
      rw [LinearMap.toMatrix_apply, LinearMap.mem_ker.mp hbj, map_zero]
      simp [Matrix.fromBlocks]
    · fin_cases j
      · change (LinearMap.toMatrix b b fM) (Sum.inr i) (Sum.inl 0) = 0
        rw [LinearMap.toMatrix_apply, hfv1, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self]
        simp
      · change (LinearMap.toMatrix b b fM) (Sum.inr i) (Sum.inl 1) = 0
        rw [LinearMap.toMatrix_apply, hfv2, map_smul, Finsupp.smul_apply,
          Module.Basis.repr_self]
        simp
    · have hbj : b (Sum.inr j) ∈ K := by simp [b]
      rw [LinearMap.toMatrix_apply, LinearMap.mem_ker.mp hbj, map_zero]
      simp [Matrix.fromBlocks]
  have hcharM : M.charpoly = (X - Polynomial.C ((N : ℂ) - 1)) * (X - 1) * X ^ (N - 2) := by
    have hch : M.charpoly = (LinearMap.toMatrix b b fM).charpoly := by
      rw [LinearMap.charpoly_toMatrix, charpoly_toLin'_eq]
    rw [hch, hTM, Matrix.charpoly_fromBlocks_zero₂₁]
    have hD2 : D2.charpoly = (X - Polynomial.C ((N : ℂ) - 1)) * (X - 1) := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      have hdiag : (Matrix.scalar (Fin 2)) X - Polynomial.C.mapMatrix D2 =
          Matrix.diagonal ![X - Polynomial.C ((N : ℂ) - 1), X - 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D2, Matrix.scalar, Matrix.diagonal]
      rw [hdiag, Matrix.det_diagonal]
      simp [Fin.prod_univ_two]
    have hZ : (0 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ).charpoly = X ^ (N - 2) := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      have hdiag : (Matrix.scalar (Fin (N - 2))) X -
          Polynomial.C.mapMatrix (0 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ) =
          Matrix.diagonal (fun _ => X) := by
        ext i j
        by_cases h : i = j
        · subst h; simp [Matrix.scalar, Matrix.diagonal]
        · simp [Matrix.scalar, Matrix.diagonal, h]
      rw [hdiag, Matrix.det_diagonal]
      simp
    rw [hD2, hZ]
  -- Relate `A_C` eigenvalues `R` to `M = aeval A_C sk`!
  obtain ⟨R, _, hR_spec⟩ := exists_eig_multiset G.A_C
  let sk : ℂ[X] := ∑ l ∈ Finset.range (k + 1), X ^ l
  have haeval_sk : Polynomial.aeval G.A_C sk = M := by
    simp only [sk, map_sum, map_pow, Polynomial.aeval_X]
    ext u v
    have hZ := congrFun (congrFun G.sum_A_int_pow u) v
    have hC := congrArg (Int.cast : ℤ → ℂ) hZ
    simp only [Matrix.sum_apply, G.A_int_pow, G.A_C_pow, Matrix.map_apply, Matrix.sub_apply,
      J_int, P_int, M, J_C, P_C, Matrix.of_apply, Int.cast_sum, Int.cast_natCast,
      Int.cast_sub, Int.cast_one, Int.cast_ite, Int.cast_zero] at hC ⊢
    exact hC
  have hroots_M : R.map (fun μ => sk.eval μ) =
      ((N : ℂ) - 1) ::ₘ (1 : ℂ) ::ₘ Multiset.replicate (N - 2) 0 := by
    have h1 := eig_multiset_roots_eq hR_spec sk
    rw [haeval_sk, hcharM] at h1
    have hne1 : X - Polynomial.C ((N : ℂ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : (X - 1 : ℂ[X]) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
    have hne3 : (X : ℂ[X]) ^ (N - 2) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_X_sub_C,
      show (X - 1 : ℂ[X]).roots = {1} by simpa using Polynomial.roots_X_sub_C (1 : ℂ),
      Polynomial.roots_pow, Polynomial.roots_X] at h1
    simpa [Multiset.singleton_add, Multiset.nsmul_singleton] using h1.symm
  -- `d` is an eigenvalue of `A_C` (since `A_C *ᵥ 1 = d • 1`)
  have hd_mem_R : (d : ℂ) ∈ R := by
    have hAd : G.A_C.mulVec v₁ = (d : ℂ) • v₁ := by
      ext u
      simp only [A_C, Matrix.mulVec, dotProduct, Matrix.map_apply, v₁, mul_one,
        Pi.smul_apply, smul_eq_mul]
      rw [← Nat.cast_sum, G.outDeg_eq u]
    have hdet0 : ((Matrix.scalar (V d k)) (d : ℂ) - G.A_C).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨v₁, hv1_ne, ?_⟩
      have hsc : ((Matrix.scalar (V d k)) (d : ℂ)).mulVec v₁ = (d : ℂ) • v₁ := by
        ext x; simp [Matrix.scalar]
      rw [Matrix.sub_mulVec, hsc, hAd, sub_self]
    have heval0 : G.A_C.charpoly.eval (d : ℂ) = 0 := by
      rw [Matrix.eval_charpoly]
      exact hdet0
    rw [eig_multiset_charpoly hR_spec, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at heval0
    rcases Multiset.mem_map.mp heval0 with ⟨p, hp, hp0⟩
    rcases Multiset.mem_map.mp hp with ⟨μ, hμR, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
    rwa [hp0]
  have hsk_d : sk.eval (d : ℂ) = (N : ℂ) - 1 := by
    simp only [sk, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, N, moore]
    push_cast
    ring
  obtain ⟨R1, hR1⟩ := Multiset.exists_cons_of_mem hd_mem_R
  have hroots_R1 : R1.map (fun μ => sk.eval μ) = (1 : ℂ) ::ₘ Multiset.replicate (N - 2) 0 := by
    rw [hR1, Multiset.map_cons, hsk_d] at hroots_M
    exact (Multiset.cons_inj_right _).mp hroots_M
  have h1_mem : (1 : ℂ) ∈ R1.map (fun μ => sk.eval μ) := by
    rw [hroots_R1]; exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_map.mp h1_mem with ⟨μ₁, hμ₁_mem, hsk_μ₁⟩
  obtain ⟨R₀, hR₀⟩ := Multiset.exists_cons_of_mem hμ₁_mem
  have hroots_R₀ : R₀.map (fun μ => sk.eval μ) = Multiset.replicate (N - 2) 0 := by
    rw [hR₀, Multiset.map_cons, hsk_μ₁] at hroots_R1
    exact (Multiset.cons_inj_right _).mp hroots_R1
  have hR₀_card : R₀.card = N - 2 := by
    have := congrArg Multiset.card hroots_R₀
    simp at this
    exact this
  have hR₀_zero : ∀ μ ∈ R₀, sk.eval μ = 0 := by
    intro μ hμ
    have : sk.eval μ ∈ Multiset.replicate (N - 2) (0 : ℂ) := by
      rw [← hroots_R₀]; exact Multiset.mem_map_of_mem _ hμ
    exact Multiset.eq_of_mem_replicate this
  have hR₀_pow : ∀ μ ∈ R₀, μ ^ (k + 1) = 1 := by
    intro μ hμ
    have h0 : ∑ l ∈ Finset.range (k + 1), μ ^ l = 0 := by
      simpa [sk, Polynomial.eval_finsetSum] using hR₀_zero μ hμ
    have hmul := mul_geom_sum μ (k + 1)
    rw [h0, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  -- Compute `Tr(A^{k+1})` two ways to force `μ₁ = 0`!
  have htr_kp1_comb : (G.A_C ^ (k + 1)).trace = (d : ℂ) ^ (k + 1) + ((N - 2 : ℕ) : ℂ) := by
    have hmat_int : G.A_int ^ (k + 1) - 1 =
        J_int d k * G.A_int - J_int d k + G.P_int - G.P_int * G.A_int := by
      have h1 := G.sum_A_int_pow
      have hmul : (∑ l ∈ Finset.range (k + 1), G.A_int ^ l) * G.A_int =
          (J_int d k - G.P_int) * G.A_int := congrArg (· * G.A_int) h1
      have hlhs : (∑ l ∈ Finset.range (k + 1), G.A_int ^ l) * G.A_int -
          ∑ l ∈ Finset.range (k + 1), G.A_int ^ l = G.A_int ^ (k + 1) - 1 := by
        rw [Finset.sum_mul]
        have hshift : ∑ l ∈ Finset.range (k + 1), G.A_int ^ l * G.A_int =
            ∑ l ∈ Finset.range (k + 1), G.A_int ^ (l + 1) :=
          Finset.sum_congr rfl fun l _ => (pow_succ G.A_int l).symm
        rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero]
        abel
      rw [← hlhs, hmul, h1, sub_mul]
      abel
    have htr_int : (G.A_int ^ (k + 1)).trace = (d : ℤ) * (N : ℤ) - (d : ℤ) := by
      have hdiag : ∀ u : V d k, (G.A_int ^ (k + 1)) u u = (G.inDeg u : ℤ) - (G.A (G.o u) u : ℤ) := by
        intro u
        have he := congrFun (congrFun hmat_int u) u
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at he
        rw [G.J_mul_A_int, G.PA_entry] at he
        simp only [J_int, P_int, Matrix.of_apply] at he
        have hone : u ≠ G.o u := (G.o_ne_self u).symm
        simp only [hone, ↓reduceIte] at he
        linarith
      simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_sub_distrib]
      rw [← Nat.cast_sum, ← Nat.cast_sum, G.sum_inDeg, hsum_o_arc]
      dsimp only [N]
      push_cast; ring
    have htr_C : (G.A_C ^ (k + 1)).trace = ((G.A_int ^ (k + 1)).trace : ℂ) := by
      simp [Matrix.trace, Matrix.diag, G.A_C_pow, G.A_int_pow]
    rw [htr_C, htr_int]
    have hdN : (d : ℂ) * (N : ℂ) - (d : ℂ) = (d : ℂ) ^ (k + 1) + ((N : ℂ) - 2) := by
      have hgeom : (d : ℂ) * (∑ l ∈ Finset.range (k + 1), (d : ℂ) ^ l) =
          (∑ l ∈ Finset.range (k + 1), (d : ℂ) ^ l) - 1 + (d : ℂ) ^ (k + 1) := by
        rw [Finset.mul_sum]
        have hs : ∑ l ∈ Finset.range (k + 1), (d : ℂ) * (d : ℂ) ^ l =
            ∑ l ∈ Finset.range (k + 1), (d : ℂ) ^ (l + 1) := by
          congr 1; ext l; rw [pow_succ']
        rw [hs, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero]
        ring
      have hN' : (N : ℂ) = (∑ l ∈ Finset.range (k + 1), (d : ℂ) ^ l) + 1 := by
        simp [N, moore]
      rw [hN']
      linear_combination hgeom
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hdN,
      Nat.cast_sub (by omega : 2 ≤ N)]
    norm_num
  have htr_kp1_eig : (G.A_C ^ (k + 1)).trace =
      (d : ℂ) ^ (k + 1) + μ₁ ^ (k + 1) + ((N - 2 : ℕ) : ℂ) := by
    rw [eig_multiset_trace_pow hR_spec (k + 1), hR1, hR₀]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hsum1 : (R₀.map (fun μ => μ ^ (k + 1))).sum = ((N - 2 : ℕ) : ℂ) := by
      have hmap : R₀.map (fun μ => μ ^ (k + 1)) = R₀.map (fun _ => (1 : ℂ)) :=
        Multiset.map_congr rfl fun μ hμ => hR₀_pow μ hμ
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hR₀_card]
    rw [hsum1]; ring
  have hμ1_zero : μ₁ = 0 := by
    have hpow0 : μ₁ ^ (k + 1) = 0 := by
      linear_combination htr_kp1_eig.symm.trans htr_kp1_comb
    exact eq_zero_of_pow_eq_zero hpow0
  -- `Tr(A^r) = 0` for `1 ≤ r ≤ k` gives `∑_{μ ∈ R₀} μ^r = -d^r`
  have hR₀_sum_pow : ∀ r : ℕ, 1 ≤ r → r ≤ k → (R₀.map (fun μ => μ ^ r)).sum = -((d : ℂ) ^ r) := by
    intro r hr1 hrk
    have htr0 : (G.A_C ^ r).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, G.A_C_pow, Matrix.map_apply]
      apply Finset.sum_eq_zero
      intro u _
      simp [G.diag_pow_zero hr1 hrk u]
    rw [eig_multiset_trace_pow hR_spec r, hR1, hR₀, hμ1_zero] at htr0
    simp only [Multiset.map_cons, Multiset.sum_cons, zero_pow (by omega : r ≠ 0), zero_add] at htr0
    linear_combination htr0
  -- Invert DFT at `ζ = exp(2π i / (k + 1))` and take imaginary parts!
  let θ : ℝ := 2 * Real.pi / ((k + 1 : ℕ) : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_pow : ζ ^ (k + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      field_simp [hk1]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζinv_pow : ζ⁻¹ ^ (k + 1) = 1 := by
    rw [inv_pow, hζ_pow, inv_one]
  let S_dft : ℂ := ∑ r ∈ Finset.range (k + 1), (R₀.map (fun μ => μ ^ r)).sum * (ζ⁻¹) ^ r
  have hS_im_zero : S_dft.im = 0 := by
    have hswap : S_dft = (R₀.map (fun μ => ∑ r ∈ Finset.range (k + 1), (μ * ζ⁻¹) ^ r)).sum := by
      dsimp only [S_dft]
      have hstep : ∀ r ∈ Finset.range (k + 1),
          (R₀.map (fun μ => μ ^ r)).sum * ζ⁻¹ ^ r = (R₀.map (fun μ => (μ * ζ⁻¹) ^ r)).sum := by
        intro r _
        rw [← Multiset.sum_map_mul_right]
        congr 1
        exact Multiset.map_congr rfl fun μ _ => by rw [mul_pow]
      rw [Finset.sum_congr rfl hstep]
      clear hstep hR₀_card hR₀_zero hR₀_pow hroots_R₀ hR₀_sum_pow hR₀
      induction R₀ using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
    have hterm : ∀ μ ∈ R₀, (∑ r ∈ Finset.range (k + 1), (μ * ζ⁻¹) ^ r).im = 0 := by
      intro μ hμ
      by_cases hμζ : μ * ζ⁻¹ = 1
      · rw [hμζ]; simp
      · have hmul := mul_geom_sum (μ * ζ⁻¹) (k + 1)
        have hp1 : (μ * ζ⁻¹) ^ (k + 1) = 1 := by
          rw [mul_pow, hR₀_pow μ hμ, hζinv_pow, one_mul]
        rw [hp1, sub_self] at hmul
        have h0 : ∑ r ∈ Finset.range (k + 1), (μ * ζ⁻¹) ^ r = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hμζ)
        rw [h0]; simp
    rw [hswap]
    have hmap_im : ∀ s : Multiset ℂ, (∀ z ∈ s, z.im = 0) → s.sum.im = 0 := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
          rw [Multiset.sum_cons, Complex.add_im, hs a (Multiset.mem_cons_self _ _),
            ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)), add_zero]
    apply hmap_im
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨μ, hμ, rfl⟩
    exact hterm μ hμ
  have hS_rhs : S_dft = ((N - 2 : ℕ) : ℂ) - ∑ r ∈ Finset.range k, ((d : ℂ) * ζ⁻¹) ^ (r + 1) := by
    dsimp only [S_dft]
    rw [Finset.sum_range_succ']
    have h0 : (R₀.map (fun μ => μ ^ 0)).sum * ζ⁻¹ ^ 0 = ((N - 2 : ℕ) : ℂ) := by
      simp [hR₀_card]
    rw [h0, add_comm]
    have hrest : ∑ r ∈ Finset.range k, (R₀.map (fun μ => μ ^ (r + 1))).sum * ζ⁻¹ ^ (r + 1) =
        - ∑ r ∈ Finset.range k, ((d : ℂ) * ζ⁻¹) ^ (r + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : r + 1 ≤ k := by have := Finset.mem_range.mp hr; omega
      rw [hR₀_sum_pow (r + 1) (by omega) hrk, neg_mul, mul_pow]
    rw [hrest]; ring
  let Gsum : ℂ := ∑ r ∈ Finset.range k, ((d : ℂ) * ζ⁻¹) ^ (r + 1)
  have hGsum_im : Gsum.im = 0 := by
    have h := congrArg Complex.im hS_rhs
    rw [hS_im_zero] at h
    simp only [Complex.sub_im, Complex.natCast_im, zero_sub] at h
    linarith
  have hgeom_eq : (1 - (d : ℂ) * ζ⁻¹) * Gsum = (d : ℂ) * ζ⁻¹ - (d : ℂ) ^ (k + 1) := by
    have h := geom_sum_mul ((d : ℂ) * ζ⁻¹) (k + 1)
    rw [Finset.sum_range_succ', pow_zero, mul_pow, hζinv_pow, mul_one] at h
    have h' : (Gsum + 1) * ((d : ℂ) * ζ⁻¹ - 1) = (d : ℂ) ^ (k + 1) - 1 := h
    linear_combination -h'
  have hζ_conj : starRingEnd ℂ ζ = ζ⁻¹ := by
    dsimp only [ζ]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  have hprod_real : ((1 - (d : ℂ) * ζ) * (1 - (d : ℂ) * ζ⁻¹)).im = 0 := by
    have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne0
    have hrew : (1 - (d : ℂ) * ζ) * (1 - (d : ℂ) * ζ⁻¹) =
        1 + (d : ℂ) ^ 2 - (d : ℂ) * (ζ + ζ⁻¹) := by
      linear_combination (d : ℂ) ^ 2 * h1
    rw [hrew]
    have hadd_im : (ζ + ζ⁻¹).im = 0 := by
      rw [← hζ_conj, Complex.add_im, Complex.conj_im]; ring
    have hd2_im : ((d : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, hadd_im, hd2_im]
  have hprod_eq := congrArg ((1 - (d : ℂ) * ζ) * ·) hgeom_eq
  have hlhs_im : ((1 - (d : ℂ) * ζ) * ((1 - (d : ℂ) * ζ⁻¹) * Gsum)).im = 0 := by
    rw [← mul_assoc, Complex.mul_im, hprod_real, hGsum_im]; ring
  have hrhs_expand : (1 - (d : ℂ) * ζ) * ((d : ℂ) * ζ⁻¹ - (d : ℂ) ^ (k + 1)) =
      (d : ℂ) * ζ⁻¹ - (d : ℂ) ^ 2 - (d : ℂ) ^ (k + 1) + (d : ℂ) ^ (k + 2) * ζ := by
    have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne0
    linear_combination -(d : ℂ) ^ 2 * h1
  rw [hrhs_expand] at hprod_eq
  have hrhs_im : ((d : ℂ) * ζ⁻¹ - (d : ℂ) ^ 2 - (d : ℂ) ^ (k + 1) + (d : ℂ) ^ (k + 2) * ζ).im =
      (((d : ℝ) ^ (k + 2) - (d : ℝ)) * Real.sin θ) := by
    have hζ_im : ζ.im = Real.sin θ := by
      simp [ζ, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    have hζinv_im : (ζ⁻¹).im = -Real.sin θ := by
      rw [← hζ_conj, Complex.conj_im, hζ_im]
    have hd_im : ((d : ℂ) ^ (k + 2)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hd_re : ((d : ℂ) ^ (k + 2)).re = (d : ℝ) ^ (k + 2) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hd2_im : ((d : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hdk1_im : ((d : ℂ) ^ (k + 1)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, hd_im, hd_re, hd2_im, hdk1_im, hζ_im, hζinv_im]
    ring
  have him0 : (((d : ℝ) ^ (k + 2) - (d : ℝ)) * Real.sin θ) = 0 := by
    rw [← hrhs_im, ← hprod_eq, hlhs_im]
  have hsin_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp only [θ]; positivity
    · dsimp only [θ]
      have hk_ge2 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := G.hk; omega : 3 ≤ k + 1)
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
  have hd_pow_pos : (0 : ℝ) < (d : ℝ) ^ (k + 2) - (d : ℝ) := by
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast G.hd
    have hk2 : 4 ≤ k + 2 := by have := G.hk; omega
    have hpow : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  nlinarith

/-- Every excess-one digraph is diregular: `inDeg v = d` for all `v`. -/
theorem diregular : ∀ v : V d k, G.inDeg v = d := by
  by_contra hnot
  push Not at hnot
  have hex : ∃ v₀ : V d k, G.inDeg v₀ = d + 1 := by
    by_contra hno
    push Not at hno
    have hle : ∀ v : V d k, G.inDeg v ≤ d := fun v => by
      have h1 := G.inDeg_le_succ v
      have h2 := hno v
      omega
    obtain ⟨w, hw⟩ := hnot
    have hlt : G.inDeg w < d := by have := hle w; omega
    have hsum_lt : ∑ v : V d k, G.inDeg v < ∑ _v : V d k, d :=
      Finset.sum_lt_sum (fun v _ => hle v) ⟨w, Finset.mem_univ w, hlt⟩
    rw [G.sum_inDeg] at hsum_lt
    simp [mul_comm] at hsum_lt
  obtain ⟨v₀, hv₀⟩ := hex
  let Vp : Finset (V d k) := Finset.univ.filter fun v => G.inDeg v = d + 1
  let Vm : Finset (V d k) := Finset.univ.filter fun v => G.inDeg v < d
  have hv0_Vp : v₀ ∈ Vp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
  have ho_to_Vp : ∀ u : V d k, ∀ v ∈ Vp, G.A (G.o u) v = 1 := fun u v hv =>
    (G.inDeg_eq_succ_imp (Finset.mem_filter.mp hv).2).1 u
  have ho_ne_Vp : ∀ u : V d k, ∀ v ∈ Vp, G.o u ≠ v := fun u v hv =>
    (G.inDeg_eq_succ_imp (Finset.mem_filter.mp hv).2).2 u
  have ht_le_d : Vp.card ≤ d := by
    calc Vp.card
        = ∑ v ∈ Vp, G.A (G.o v₀) v := by
            rw [Finset.sum_congr rfl (fun v hv => ho_to_Vp v₀ v hv)]; simp
      _ ≤ ∑ v : V d k, G.A (G.o v₀) v :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Vp)
      _ = d := G.outDeg_eq (G.o v₀)
  have hdeficit : ∑ w ∈ Vm, (d - G.inDeg w) = Vp.card := by
    have hsumZ : ∑ v : V d k, ((G.inDeg v : ℤ) - (d : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, G.sum_inDeg]
      simp [mul_comm]
    have hsplit : ∑ v : V d k, ((G.inDeg v : ℤ) - (d : ℤ)) =
        (∑ v ∈ Vp, (1 : ℤ)) - (∑ w ∈ Vm, ((d - G.inDeg w : ℕ) : ℤ)) := by
      have h1 : ∀ v : V d k, ((G.inDeg v : ℤ) - (d : ℤ)) =
          (if v ∈ Vp then (1 : ℤ) else 0) - (if v ∈ Vm then ((d - G.inDeg v : ℕ) : ℤ) else 0) := by
        intro v
        have hle := G.inDeg_le_succ v
        by_cases hp : G.inDeg v = d + 1
        · simp [Vp, Vm, hp]
        · by_cases hm : G.inDeg v < d
          · simp only [Vp, Vm, Finset.mem_filter, Finset.mem_univ, true_and, hp, hm, ↓reduceIte,
              zero_sub]
            omega
          · have heq : G.inDeg v = d := by omega
            simp [Vp, Vm, heq]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit] at hsumZ
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hsumZ
    omega
  -- Backward layers from `v₀`
  let L : ℕ → Finset (V d k) := fun j => Finset.univ.filter fun x => (G.A ^ j) x v₀ = 1
  have hL_disj : ∀ i j, i ≤ k → j ≤ k → i ≠ j → Disjoint (L i) (L j) := by
    intro i j hi hj hij
    rw [Finset.disjoint_filter]
    intro x _ hxi hxj
    have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum : 2 ≤ G.walkSum x v₀ := by
      calc 2 = (G.A ^ i) x v₀ + (G.A ^ j) x v₀ := by rw [hxi, hxj]
        _ = ∑ m ∈ ({i, j} : Finset ℕ), (G.A ^ m) x v₀ :=
            (Finset.sum_pair (f := fun m => (G.A ^ m) x v₀) hij).symm
        _ ≤ G.walkSum x v₀ := Finset.sum_le_sum_of_subset hsub
    have := G.walkSum_le_one x v₀
    omega
  have hL_cover : Finset.biUnion (Finset.range (k + 1)) L = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, L]
    have hw1 : G.walkSum x v₀ = 1 := by
      rw [G.walkSum_eq_ite]
      have hne : v₀ ≠ G.o x := (ho_ne_Vp x v₀ hv0_Vp).symm
      simp [hne]
    by_contra hnone
    push Not at hnone
    have hzero : G.walkSum x v₀ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hle := G.pow_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x v₀
      have hne1 := hnone j (Finset.mem_range.mp hj)
      omega
    omega
  have hN_eq_sum_L : ∑ j ∈ Finset.range (k + 1), (L j).card = moore d k + 1 := by
    have h1 := Finset.card_biUnion (s := Finset.range (k + 1)) (t := L)
      (fun i hi j hj hij => hL_disj i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij)
    rw [hL_cover, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hL0 : (L 0).card = 1 := by
    have : L 0 = {v₀} := by
      ext x; simp [L, Matrix.one_apply]
    rw [this, Finset.card_singleton]
  have hL1 : (L 1).card = d + 1 := by
    have hsum : ∑ x : V d k, G.A x v₀ = (L 1).card := by
      rw [Finset.card_filter]
      congr 1; ext x
      have hle := G.entry_le_one x v₀
      simp only [pow_one]
      by_cases h1 : G.A x v₀ = 1
      · simp [h1]
      · simp [h1]; omega
    rw [← hsum]; exact hv₀
  have hL_step : ∀ j, j < k → (L (j + 1)).card = ∑ y ∈ L j, G.inDeg y := by
    intro j hj
    have h1 : (L (j + 1)).card = ∑ x : V d k, (G.A ^ (j + 1)) x v₀ := by
      rw [Finset.card_filter]
      congr 1; ext x
      have hle := G.pow_le_one (l := j + 1) (by omega) x v₀
      by_cases h : (G.A ^ (j + 1)) x v₀ = 1
      · simp [h]
      · simp [h]; omega
    rw [h1]
    have hpow : ∀ x : V d k, (G.A ^ (j + 1)) x v₀ = ∑ y : V d k, G.A x y * (G.A ^ j) y v₀ := by
      intro x; rw [pow_succ', Matrix.mul_apply]
    simp_rw [hpow]
    rw [Finset.sum_comm]
    calc ∑ y : V d k, ∑ x : V d k, G.A x y * (G.A ^ j) y v₀
        = ∑ y : V d k, (∑ x : V d k, G.A x y) * (G.A ^ j) y v₀ := by
            congr 1; ext y; rw [Finset.sum_mul]
      _ = ∑ y : V d k, if y ∈ L j then G.inDeg y else 0 := by
            congr 1; ext y
            have hle := G.pow_le_one (l := j) (by omega) y v₀
            by_cases hy : (G.A ^ j) y v₀ = 1
            · simp [L, inDeg, hy]
            · have h0 : (G.A ^ j) y v₀ = 0 := by omega
              simp [L, h0]
      _ = ∑ y ∈ L j, G.inDeg y := by simp
  have hVm_sub_L1 : Vm ⊆ L 1 := by
    intro w hw
    obtain ⟨u, rfl⟩ := G.inDeg_lt_imp_mem_range_o (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ho_to_Vp u v₀ hv0_Vp⟩
  have hL2_lb : d ^ 2 + d - Vp.card ≤ (L 2).card := by
    rw [hL_step 1 (by have := G.hk; omega)]
    have hsumZ : (d : ℤ) * ((L 1).card : ℤ) - (∑ y ∈ L 1, (G.inDeg y : ℤ)) ≤ (Vp.card : ℤ) := by
      rw [← hdeficit]
      calc (d : ℤ) * ((L 1).card : ℤ) - (∑ y ∈ L 1, (G.inDeg y : ℤ))
          = ∑ y ∈ L 1, ((d : ℤ) - (G.inDeg y : ℤ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ L 1, (if y ∈ Vm then ((d - G.inDeg y : ℕ) : ℤ) else 0) := by
              apply Finset.sum_le_sum
              intro y _
              by_cases hy : G.inDeg y < d
              · simp only [Vm, Finset.mem_filter, Finset.mem_univ, true_and, hy, ↓reduceIte]; omega
              · simp only [Vm, Finset.mem_filter, Finset.mem_univ, true_and, hy, ↓reduceIte]; omega
        _ = ∑ w ∈ Vm, ((d - G.inDeg w : ℕ) : ℤ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hVm_sub_L1]
        _ = ((∑ w ∈ Vm, (d - G.inDeg w) : ℕ) : ℤ) := by push_cast; rfl
    rw [hL1] at hsumZ
    have hsumN : ∑ y ∈ L 1, (G.inDeg y : ℤ) = ((∑ y ∈ L 1, G.inDeg y : ℕ) : ℤ) := by push_cast; rfl
    rw [hsumN] at hsumZ
    have hdd : (d : ℤ) * ((d + 1 : ℕ) : ℤ) = ((d ^ 2 + d : ℕ) : ℤ) := by push_cast; ring
    rw [hdd] at hsumZ
    have hZ2 : ((d ^ 2 + d - Vp.card : ℕ) : ℤ) ≤ ((∑ y ∈ L 1, G.inDeg y : ℕ) : ℤ) := by
      have hle2 : Vp.card ≤ d ^ 2 + d := le_trans ht_le_d (Nat.le_add_left d (d ^ 2))
      rw [Nat.cast_sub hle2]
      linarith
    exact_mod_cast hZ2
  have hL_ge_mul : ∀ j, 2 ≤ j → j < k → d * (L j).card ≤ (L (j + 1)).card := by
    intro j hj2 hjk
    rw [hL_step j hjk]
    calc d * (L j).card = ∑ _y ∈ L j, d := by simp [mul_comm]
      _ ≤ ∑ y ∈ L j, G.inDeg y := by
          apply Finset.sum_le_sum
          intro y hy
          have hnotL1 : y ∉ L 1 := by
            have hd1 := hL_disj 1 j (by have := G.hk; omega) (by omega) (by omega)
            exact Finset.disjoint_right.mp hd1 hy
          have hnotVm : y ∉ Vm := fun h => hnotL1 (hVm_sub_L1 h)
          simp only [Vm, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotVm
          exact hnotVm
  have hL_pow_lb : ∀ m, m ≤ k - 2 → d ^ m * (d ^ 2 + d - Vp.card) ≤ (L (m + 2)).card := by
    intro m
    induction m with
    | zero => intro _; simpa using hL2_lb
    | succ m ih =>
        intro hm
        have hstep := hL_ge_mul (m + 2) (by omega) (by omega)
        calc d ^ (m + 1) * (d ^ 2 + d - Vp.card)
            = d * (d ^ m * (d ^ 2 + d - Vp.card)) := by rw [pow_succ', mul_assoc]
          _ ≤ d * (L (m + 2)).card := Nat.mul_le_mul_left d (ih (by omega))
          _ ≤ (L (m + 3)).card := hstep
  have ht_eq_d : Vp.card = d := by
    by_contra hne
    have hlt : Vp.card < d := by omega
    have hbase : d ^ 2 + 1 ≤ d ^ 2 + d - Vp.card := by omega
    have hsum_ge : moore d k + 2 ≤ ∑ j ∈ Finset.range (k + 1), (L j).card := by
      have hk := G.hk
      have hsplit : ∑ j ∈ Finset.range (k + 1), (L j).card =
          (L 0).card + (L 1).card + ∑ m ∈ Finset.range (k - 1), (L (m + 2)).card := by
        have h1 : k + 1 = (k - 1) + 2 := by omega
        rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
        ring
      have hmoore_split : moore d k = 1 + d + ∑ m ∈ Finset.range (k - 1), d ^ (m + 2) := by
        unfold moore
        have h1 : k + 1 = (k - 1) + 2 := by omega
        rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero]
        ring
      have htail : ∑ m ∈ Finset.range (k - 1), d ^ (m + 2) + 1 ≤
          ∑ m ∈ Finset.range (k - 1), (L (m + 2)).card := by
        have hge : ∀ m ∈ Finset.range (k - 1),
            d ^ (m + 2) + (if m = 0 then 1 else 0) ≤ (L (m + 2)).card := by
          intro m hm
          have hmle : m ≤ k - 2 := by have := Finset.mem_range.mp hm; omega
          have hlb := hL_pow_lb m hmle
          have hmul : d ^ m * (d ^ 2 + 1) ≤ (L (m + 2)).card :=
            le_trans (Nat.mul_le_mul_left _ hbase) hlb
          have hexp : d ^ m * (d ^ 2 + 1) = d ^ (m + 2) + d ^ m := by
            rw [mul_add, mul_one, ← pow_add]
          rw [hexp] at hmul
          split_ifs with h0
          · subst h0; simpa using hmul
          · omega
        have hsum1 := Finset.sum_le_sum hge
        have h0m : (0 : ℕ) ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h0m, ↓reduceIte] at hsum1
        exact hsum1
      rw [hsplit, hL0, hL1, hmoore_split]
      omega
    omega
  have hNplus_o : ∀ u x : V d k, G.A (G.o u) x = 1 ↔ x ∈ Vp := by
    intro u x
    constructor
    · intro hAx
      by_contra hxnot
      have hsum_gt : d + 1 ≤ ∑ v : V d k, G.A (G.o u) v := by
        have hsub : insert x Vp ⊆ Finset.univ := Finset.subset_univ _
        calc d + 1 = Vp.card + 1 := by rw [ht_eq_d]
          _ = (insert x Vp).card := (Finset.card_insert_of_notMem hxnot).symm
          _ = ∑ v ∈ insert x Vp, G.A (G.o u) v := by
                rw [Finset.sum_insert hxnot, hAx]
                have hVp : ∑ v ∈ Vp, G.A (G.o u) v = Vp.card := by
                  rw [Finset.sum_congr rfl (fun v hv => ho_to_Vp u v hv)]; simp
                rw [hVp, Finset.card_insert_of_notMem hxnot]; ring
          _ ≤ ∑ v : V d k, G.A (G.o u) v := Finset.sum_le_sum_of_subset hsub
      rw [G.outDeg_eq] at hsum_gt
      omega
    · exact ho_to_Vp u x
  have hA_row_eq : ∀ u₁ u₂ x : V d k, G.A (G.o u₁) x = G.A (G.o u₂) x := by
    intro u₁ u₂ x
    have hle1 := G.entry_le_one (G.o u₁) x
    have hle2 := G.entry_le_one (G.o u₂) x
    have hiff : G.A (G.o u₁) x = 1 ↔ G.A (G.o u₂) x = 1 :=
      (hNplus_o u₁ x).trans (hNplus_o u₂ x).symm
    omega
  have hApow_row_eq : ∀ l : ℕ, 1 ≤ l → ∀ u₁ u₂ x : V d k,
      (G.A ^ l) (G.o u₁) x = (G.A ^ l) (G.o u₂) x := by
    intro l hl u₁ u₂ x
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    congr 1; ext y
    rw [hA_row_eq u₁ u₂ y]
  have ho_swap : ∀ u₁ u₂ : V d k, G.o u₁ ≠ G.o u₂ → G.o (G.o u₂) = G.o u₁ := by
    intro u₁ u₂ hne
    symm
    apply G.eq_o_of_walkSum_zero
    unfold walkSum
    rw [Finset.sum_range_succ']
    have h0 : (G.A ^ 0) (G.o u₂) (G.o u₁) = 0 := by simp [hne.symm]
    rw [h0, add_zero]
    apply Finset.sum_eq_zero
    intro l hl
    rw [hApow_row_eq (l + 1) (by omega) u₂ u₁ (G.o u₁)]
    have hlk : l + 1 ≤ k := by have := Finset.mem_range.mp hl; omega
    exact G.diag_pow_zero (by omega) hlk (G.o u₁)
  let w₁ : V d k := G.o v₀
  let w₂ : V d k := G.o w₁
  have hw12 : w₁ ≠ w₂ := (G.o_ne_self w₁).symm
  have ho_w2 : G.o w₂ = w₁ := ho_swap v₀ w₁ hw12
  have hrange : ∀ u : V d k, G.o u = w₁ ∨ G.o u = w₂ := by
    intro u
    by_cases h1 : G.o u = w₁
    · exact Or.inl h1
    · right
      have hswap1 : G.o (G.o u) = w₁ := ho_swap v₀ u (Ne.symm h1)
      by_contra h2
      have hswap2 : G.o (G.o u) = w₂ := ho_swap w₁ u (Ne.symm h2)
      exact hw12 (hswap1.symm.trans hswap2)
  have hsum_o_arc : ∑ u : V d k, G.A (G.o u) u = d := by
    have h1 : ∀ u : V d k, G.A (G.o u) u = if u ∈ Vp then 1 else 0 := by
      intro u
      have hle := G.entry_le_one (G.o u) u
      by_cases hu : u ∈ Vp
      · simp [hu, (hNplus_o u u).mpr hu]
      · have hne1 : G.A (G.o u) u ≠ 1 := fun h => hu ((hNplus_o u u).mp h)
        simp [hu]; omega
    simp_rw [h1]
    simp [ht_eq_d]
  exact G.no_two_range_o w₁ w₂ hw12 hrange rfl ho_w2 hsum_o_arc

/-- `o` is a bijection (permutation of `V d k`). -/
lemma o_bijective : Function.Bijective G.o := by
  have hcol_pow : ∀ l v, ∑ u, (G.A ^ l) u v = d ^ l := by
    intro l
    induction l with
    | zero => intro v; simp [Matrix.one_apply]
    | succ l ih =>
        intro v
        calc ∑ u, (G.A ^ (l + 1)) u v
            = ∑ u, ∑ x, G.A u x * (G.A ^ l) x v := by
                congr 1; ext u; rw [pow_succ', Matrix.mul_apply]
          _ = ∑ x, ∑ u, G.A u x * (G.A ^ l) x v := Finset.sum_comm
          _ = ∑ x, (∑ u, G.A u x) * (G.A ^ l) x v := by
                congr 1; ext x; rw [Finset.sum_mul]
          _ = ∑ x, d * (G.A ^ l) x v := by
                congr 1; ext x; exact congrArg (· * _) (G.diregular x)
          _ = d * ∑ x, (G.A ^ l) x v := by rw [← Finset.mul_sum]
          _ = d ^ (l + 1) := by rw [ih v, pow_succ']
  have hsurj : Function.Surjective G.o := by
    intro v
    by_contra hnot
    push Not at hnot
    have hsum1 : ∑ u : V d k, G.walkSum u v = moore d k + 1 := by
      have h1 : ∀ u : V d k, G.walkSum u v = 1 := fun u => by
        rw [G.walkSum_eq_ite]
        have : v ≠ G.o u := (hnot u).symm
        simp [this]
      simp [h1]
    have hsum2 : ∑ u : V d k, G.walkSum u v = moore d k := by
      unfold walkSum moore
      rw [Finset.sum_comm]
      congr 1; ext l
      exact hcol_pow l v
    omega
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The outlier automorphism as a permutation `Equiv.Perm (V d k)`. -/
noncomputable def oPerm : Equiv.Perm (V d k) :=
  Equiv.ofBijective G.o G.o_bijective

lemma oPerm_apply (u : V d k) : G.oPerm u = G.o u := rfl

lemma oPerm_ne_self (u : V d k) : G.oPerm u ≠ u := G.o_ne_self u

/-- `o` is a digraph automorphism: `A (o u) (o v) = A u v`. -/
theorem A_o_o (u v : V d k) : G.A (G.o u) (G.o v) = G.A u v := by
  have h := G.AP_sub_PA_eq u (G.o v)
  rw [G.diregular (G.o v), sub_self, G.PA_entry, G.AP_entry] at h
  have hfilt : (Finset.univ.filter fun x : V d k => G.A u x = 1 ∧ G.o x = G.o v) =
      if G.A u v = 1 then {v} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hA : G.A u v = 1
    · simp only [hA, ↓reduceIte, Finset.mem_singleton]
      constructor
      · intro ⟨_, hx⟩; exact G.o_bijective.1 hx
      · rintro rfl; exact ⟨hA, rfl⟩
    · simp only [hA, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      intro hAx hox
      exact hA (G.o_bijective.1 hox ▸ hAx)
  rw [hfilt] at h
  have hle1 := G.entry_le_one u v
  by_cases hA : G.A u v = 1
  · simp only [hA, ↓reduceIte, Finset.card_singleton, Nat.cast_one] at h
    omega
  · have h0 : G.A u v = 0 := by omega
    simp only [hA, ↓reduceIte, Finset.card_empty, Nat.cast_zero] at h
    omega

lemma A_oPerm_iff (u v : V d k) : G.A (G.oPerm u) (G.oPerm v) = G.A u v :=
  G.A_o_o u v

lemma A_oPerm_symm (u v : V d k) : G.A (G.oPerm.symm u) (G.oPerm.symm v) = G.A u v := by
  have h := G.A_oPerm_iff (G.oPerm.symm u) (G.oPerm.symm v)
  simpa using h.symm

lemma A_oPerm_pow (m : ℕ) (u v : V d k) : G.A ((G.oPerm ^ m) u) ((G.oPerm ^ m) v) = G.A u v := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, G.A_oPerm_iff, ih]

lemma A_pow_oPerm_pow (l m : ℕ) (u v : V d k) :
    (G.A ^ l) ((G.oPerm ^ m) u) ((G.oPerm ^ m) v) = (G.A ^ l) u v := by
  induction l generalizing u v with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      have hiff : (G.oPerm ^ m) u = (G.oPerm ^ m) v ↔ u = v := (G.oPerm ^ m).injective.eq_iff
      simp [hiff]
  | succ l ih =>
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp (G.oPerm ^ m)]
      congr 1; ext x
      rw [G.A_oPerm_pow, ih]

end ExcessOne

end ARX2109

namespace ARX2109

open Matrix Polynomial OMA.S_arxiv_2109_14488

/-!
# Quotient-Orbit Spectrum & Walk-Concatenation Bounds

Establishes:
1. General Newton power-sum polynomial identities for any finite multiset of complex roots.
2. Irreducibility of `f_k(x) = 2 + x + ... + x^k` over `ℤ` and `ℚ`, and power sums `p_ℓ(f_k) = -1`
   for `1 ≤ ℓ ≤ k - 1`.
3. Orbit partition under `oPerm` and quotient adjacency matrix `A_tilde` (`w × w`).
4. `charpoly A_tilde = (X - d) * f_k ^ a`, `w = 1 + a * k`, `1 ≤ a ≤ d`, and
   `Tr(A_tilde ^ ℓ) + a = d ^ ℓ` for `1 ≤ ℓ ≤ k - 1`.
5. Walk-concatenation bound `(A_tilde ^ j) i i ≤ 1` and `d ^ j ≤ 1 + a * (k + 1)` for `1 ≤ j ≤ k / 2`.
6. Elimination of the unique `k ≥ 4` survivor `(d = 2, k = 7)`.
-/

section NewtonPowerSums

/-- Reciprocal linear-factor product `∏_{r ∈ S} (1 - r X)`. -/
noncomputable def revProd (S : Multiset ℂ) : ℂ[X] :=
  (S.map (fun r => 1 - Polynomial.C r * X)).prod

/-- Truncated power-sum generating polynomial `∑_{m < N} (∑_{r ∈ S} r^{m+1}) X^m`. -/
noncomputable def powSumPoly (S : Multiset ℂ) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range N, Polynomial.C ((S.map (fun r => r ^ (m + 1))).sum) * X ^ m

private lemma coeff_mul_lt_zero {p q : ℂ[X]} {N : ℕ} (hq : ∀ j < N, q.coeff j = 0) :
    ∀ j < N, (p * q).coeff j = 0 := by
  intro j hj
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
  apply Finset.sum_eq_zero
  intro i _
  rw [hq (j - i) (by omega), mul_zero]

lemma revProd_mul_powSumPoly_add_deriv (S : Multiset ℂ) (N : ℕ) :
    ∀ j < N, (revProd S * powSumPoly S N + (revProd S).derivative).coeff j = 0 := by
  induction S using Multiset.induction_on with
  | empty =>
      intro j _
      simp [revProd, powSumPoly]
  | cons a T ih =>
      intro j hj
      let lin : ℂ[X] := 1 - Polynomial.C a * X
      let Qa : ℂ[X] := ∑ m ∈ Finset.range N, Polynomial.C (a ^ (m + 1)) * X ^ m
      have hrev : revProd (a ::ₘ T) = lin * revProd T := by
        simp [revProd, lin]
      have hpow : powSumPoly (a ::ₘ T) N = Qa + powSumPoly T N := by
        simp only [powSumPoly, Qa, Multiset.map_cons, Multiset.sum_cons, map_add, add_mul,
          Finset.sum_add_distrib]
      have hderiv : (revProd (a ::ₘ T)).derivative =
          (-Polynomial.C a) * revProd T + lin * (revProd T).derivative := by
        rw [hrev, Polynomial.derivative_mul]
        have hlin : lin.derivative = -Polynomial.C a := by
          simp [lin]
        rw [hlin]
      have hident : revProd (a ::ₘ T) * powSumPoly (a ::ₘ T) N + (revProd (a ::ₘ T)).derivative =
          lin * (revProd T * powSumPoly T N + (revProd T).derivative) +
          revProd T * (lin * Qa - Polynomial.C a) := by
        rw [hderiv, hrev, hpow]
        ring
      have htele : lin * Qa - Polynomial.C a = -Polynomial.C (a ^ (N + 1)) * X ^ N := by
        have h1 : lin * Qa = Qa - Polynomial.C a * X * Qa := by
          dsimp only [lin]; ring
        rw [h1]
        have h2 : Polynomial.C a * X * Qa =
            ∑ m ∈ Finset.range N, Polynomial.C (a ^ (m + 2)) * X ^ (m + 1) := by
          dsimp only [Qa]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [map_pow, map_pow]
          ring
        rw [h2]
        dsimp only [Qa]
        have hshift :
            (∑ m ∈ Finset.range N, Polynomial.C (a ^ (m + 1)) * X ^ m) +
              Polynomial.C (a ^ (N + 1)) * X ^ N =
            Polynomial.C a + ∑ m ∈ Finset.range N, Polynomial.C (a ^ (m + 2)) * X ^ (m + 1) := by
          rw [← Finset.sum_range_succ (fun m => Polynomial.C (a ^ (m + 1)) * X ^ m),
            Finset.sum_range_succ' (fun m => Polynomial.C (a ^ (m + 1)) * X ^ m)]
          simp only [zero_add, pow_one, pow_zero, mul_one, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          congr 2
          ring
        linear_combination hshift
      rw [hident, Polynomial.coeff_add]
      have hterm1 : (lin * (revProd T * powSumPoly T N + (revProd T).derivative)).coeff j = 0 :=
        coeff_mul_lt_zero ih j hj
      have hterm2 : (revProd T * (lin * Qa - Polynomial.C a)).coeff j = 0 := by
        apply coeff_mul_lt_zero (N := N)
        · intro m hm
          rw [htele, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul_X_pow]
          have : m ≠ N := by omega
          simp [this]
        · exact hj
      rw [hterm1, hterm2, add_zero]

lemma coeff_zero_of_mul_zero_lt {p q : ℂ[X]} {N : ℕ}
    (hp0 : p.coeff 0 = 1) (hmul : ∀ j < N, (p * q).coeff j = 0) :
    ∀ j < N, q.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      have h0 := hmul j hj
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)] at h0
      rw [Finset.sum_range_succ', Nat.sub_zero, hp0, one_mul] at h0
      have hrest : ∑ k ∈ Finset.range j, p.coeff (k + 1) * q.coeff (j - (k + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkj : j - (k + 1) < j := by
          have := Finset.mem_range.mp hk
          omega
        rw [ih (j - (k + 1)) hkj (by omega), mul_zero]
      rw [hrest, zero_add] at h0
      exact h0

lemma revProd_eval_eq_pow_eval_inv (S : Multiset ℂ) {t : ℂ} (ht : t ≠ 0) :
    (revProd S).eval t = t ^ S.card * ((S.map (fun r => X - Polynomial.C r)).prod).eval t⁻¹ := by
  induction S using Multiset.induction_on with
  | empty => simp [revProd]
  | cons a T ih =>
      simp only [revProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X] at ih ⊢
      rw [ih, pow_succ]
      have hmul : 1 - a * t = t * (t⁻¹ - a) := by
        field_simp [ht]
      rw [hmul]
      ring

lemma eq_of_eval_ne_zero {p q : ℂ[X]} (h : ∀ t : ℂ, t ≠ 0 → p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite {t : ℂ | (p - q).IsRoot t} := by
    apply Set.Infinite.mono (s := (Set.univ : Set ℂ) \ {0})
    · intro t ht
      have ht0 : t ≠ 0 := by simpa using ht
      change (p - q).eval t = 0
      rw [Polynomial.eval_sub, h t ht0, sub_self]
    · exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
  have hfin : {t : ℂ | (p - q).IsRoot t}.Finite := by
    have hsub2 : {t : ℂ | (p - q).IsRoot t} ⊆ ((p - q).roots.toFinset : Set ℂ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub]
      exact ht
    exact ((p - q).roots.toFinset.finite_toSet).subset hsub2
  exact hinf hfin

lemma revProd_eq_of_monic_splits {P Q : ℂ[X]} (hP : P.Monic)
    (hQ : ∀ t : ℂ, t ≠ 0 → Q.eval t = t ^ P.natDegree * P.eval t⁻¹) :
    revProd P.roots = Q := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
  have hprod : (P.roots.map (fun r => X - Polynomial.C r)).prod = P :=
    (hsp.eq_prod_roots_of_monic hP).symm
  apply eq_of_eval_ne_zero
  intro t ht
  rw [revProd_eval_eq_pow_eval_inv P.roots ht, hcard, hprod, hQ t ht]

end NewtonPowerSums

section FkPolynomial

/-- The characteristic-factor polynomial `f_k(x) = 2 + x + x^2 + ... + x^k` over `ℤ`. -/
noncomputable def fk_int (k : ℕ) : ℤ[X] :=
  1 + ∑ l ∈ Finset.range (k + 1), X ^ l

/-- `f_k(x)` cast to `ℚ[X]`. -/
noncomputable def fk_Q (k : ℕ) : ℚ[X] :=
  (fk_int k).map (Int.castRingHom ℚ)

/-- `f_k(x)` cast to `ℂ[X]`. -/
noncomputable def fk_C (k : ℕ) : ℂ[X] :=
  (fk_int k).map (Int.castRingHom ℂ)

private lemma fk_int_tail_degree_lt {k : ℕ} (hk : 1 ≤ k) :
    (1 + ∑ x ∈ Finset.range k, (X : ℤ[X]) ^ x).degree < ((X : ℤ[X]) ^ k).degree := by
  rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  have hm0 : m ≠ 0 := by omega
  rw [if_neg hm0, zero_add]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Polynomial.coeff_X_pow]
  have hxm : x ≠ m := by have := Finset.mem_range.mp hx; omega
  simp [hxm.symm]

lemma fk_int_monic {k : ℕ} (hk : 1 ≤ k) : (fk_int k).Monic := by
  unfold fk_int
  rw [Finset.sum_range_succ]
  have hrew : (1 : ℤ[X]) + ((∑ x ∈ Finset.range k, X ^ x) + X ^ k) =
      X ^ k + (1 + ∑ x ∈ Finset.range k, X ^ x) := by ring
  rw [hrew]
  exact (Polynomial.monic_X_pow k).add_of_left (fk_int_tail_degree_lt hk)

lemma fk_int_natDegree {k : ℕ} (hk : 1 ≤ k) : (fk_int k).natDegree = k := by
  unfold fk_int
  rw [Finset.sum_range_succ]
  have hrew : (1 : ℤ[X]) + ((∑ x ∈ Finset.range k, X ^ x) + X ^ k) =
      X ^ k + (1 + ∑ x ∈ Finset.range k, X ^ x) := by ring
  rw [hrew]
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt (fk_int_tail_degree_lt hk)
  rw [Polynomial.degree_X_pow] at hdeg
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma fk_Q_monic {k : ℕ} (hk : 1 ≤ k) : (fk_Q k).Monic :=
  (fk_int_monic hk).map _

lemma fk_C_monic {k : ℕ} (hk : 1 ≤ k) : (fk_C k).Monic :=
  (fk_int_monic hk).map _

lemma fk_Q_natDegree {k : ℕ} (hk : 1 ≤ k) : (fk_Q k).natDegree = k := by
  rw [fk_Q, (fk_int_monic hk).natDegree_map, fk_int_natDegree hk]

lemma fk_C_natDegree {k : ℕ} (hk : 1 ≤ k) : (fk_C k).natDegree = k := by
  rw [fk_C, (fk_int_monic hk).natDegree_map, fk_int_natDegree hk]

lemma fk_Q_map_C (k : ℕ) : (fk_Q k).map (algebraMap ℚ ℂ) = fk_C k := by
  rw [fk_Q, fk_C, Polynomial.map_map]
  congr 1

lemma fk_int_eval_zero {k : ℕ} : (fk_int k).eval 0 = 2 := by
  unfold fk_int
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  simp

lemma fk_C_eval_eq (k : ℕ) (z : ℂ) :
    (fk_C k).eval z = 1 + ∑ l ∈ Finset.range (k + 1), z ^ l := by
  unfold fk_C fk_int
  simp [Polynomial.map_add, Polynomial.map_sum, Polynomial.eval_finsetSum]

lemma fk_C_root_norm_gt_one {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : (fk_C k).eval z = 0) :
    1 < ‖z‖ := by
  by_contra hle
  push Not at hle
  have hsum : 1 + ∑ l ∈ Finset.range (k + 1), z ^ l = 0 := by
    rwa [← fk_C_eval_eq]
  have hmul : (z - 1) * ∑ l ∈ Finset.range (k + 1), z ^ l = z ^ (k + 1) - 1 :=
    mul_geom_sum z (k + 1)
  have hval : ∑ l ∈ Finset.range (k + 1), z ^ l = -1 := by
    linear_combination hsum
  rw [hval] at hmul
  have h2 : z + z ^ (k + 1) = 2 := by
    linear_combination -hmul
  have hre : z.re + (z ^ (k + 1)).re = 2 := by
    have := congrArg Complex.re h2
    simpa using this
  have hre1 : z.re ≤ 1 := (Complex.re_le_norm z).trans hle
  have hnorm_pow : ‖z ^ (k + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hle
  have hre2 : (z ^ (k + 1)).re ≤ 1 := (Complex.re_le_norm _).trans hnorm_pow
  have hzre : z.re = 1 := by linarith
  have hznorm : ‖z‖ = 1 := by
    have := Complex.re_le_norm z
    linarith
  have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hzim : z.im = 0 := by
    rw [hznorm, hzre] at hsq
    nlinarith
  have hz1 : z = 1 := Complex.ext (by simp [hzre]) (by simp [hzim])
  rw [hz1] at hsum
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hpos : (0 : ℝ) < (1 + ((k + 1 : ℕ) : ℝ)) := by positivity
  have hre0 := congrArg Complex.re hsum
  simp at hre0
  linarith

private lemma multiset_prod_gt_one {s : Multiset ℝ} (hne : s ≠ 0) (hgt : ∀ x ∈ s, 1 < x) :
    1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
      rw [Multiset.prod_cons]
      have ha : 1 < a := hgt a (Multiset.mem_cons_self _ _)
      by_cases ht : t = 0
      · subst ht; simpa using ha
      · have ht1 : 1 < t.prod := ih ht (fun x hx => hgt x (Multiset.mem_cons_of_mem hx))
        nlinarith

theorem fk_int_irreducible {k : ℕ} (hk : 1 ≤ k) : Irreducible (fk_int k) := by
  constructor
  · intro hu
    have hd0 : (fk_int k).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [fk_int_natDegree hk] at hd0
    omega
  · intro p q hpq
    have hmon := fk_int_monic hk
    have hp0 : p ≠ 0 := by intro h; rw [h, zero_mul] at hpq; exact hmon.ne_zero hpq
    have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hpq; exact hmon.ne_zero hpq
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hpq
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hev0 : p.eval 0 * q.eval 0 = 2 := by
      have := congrArg (Polynomial.eval 0) hpq
      rw [fk_int_eval_zero, Polynomial.eval_mul] at this
      exact this.symm
    have hunit_of_ev : ∀ r : ℤ[X], r ∣ fk_int k → IsUnit r.leadingCoeff →
        r.eval 0 = 1 ∨ r.eval 0 = -1 → IsUnit r := by
      intro r hr hrlc hrev0
      by_cases hdeg : r.natDegree = 0
      · have hreq : r = Polynomial.C r.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hdeg]
          exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
        rw [hreq]
        exact hrlc.map Polynomial.C
      · exfalso
        let rC : ℂ[X] := r.map (Int.castRingHom ℂ)
        have hr0 : r ≠ 0 := by
          intro h; rw [h] at hdeg; exact hdeg rfl
        have hlc_ne : (r.leadingCoeff : ℂ) ≠ 0 := by
          rcases Int.isUnit_iff.mp hrlc with h1 | h1 <;> simp [h1]
        have hrC_deg : rC.natDegree = r.natDegree :=
          Polynomial.natDegree_map_eq_of_injective Int.cast_injective r
        have hrC_lc : rC.leadingCoeff = (r.leadingCoeff : ℂ) :=
          Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ) hlc_ne
        have hrC_sp : rC.Splits := IsAlgClosed.splits rC
        have hcard : rC.roots.card = r.natDegree := by
          rw [← hrC_deg, hrC_sp.natDegree_eq_card_roots]
        have hfac : rC = Polynomial.C rC.leadingCoeff *
            (rC.roots.map (fun z => X - Polynomial.C z)).prod :=
          hrC_sp.eq_prod_roots
        have hevC : rC.eval 0 = ((r.eval 0 : ℤ) : ℂ) := by
          simp [rC, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
        have hnorm_ev : ‖rC.eval 0‖ = 1 := by
          rw [hevC]
          rcases hrev0 with h1 | h1 <;> simp [h1]
        have hnorm_lc : ‖rC.leadingCoeff‖ = 1 := by
          rw [hrC_lc]
          rcases Int.isUnit_iff.mp hrlc with h1 | h1 <;> simp [h1]
        have hev_prod : rC.eval 0 = rC.leadingCoeff * (rC.roots.map (fun z => -z)).prod := by
          have h := congrArg (Polynomial.eval 0) hfac
          simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
            Multiset.map_map] using h
        have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih => simp [ih]
        have hnorm_prod : (rC.roots.map (fun z => ‖z‖)).prod = 1 := by
          have h1 := congrArg norm hev_prod
          rw [hnorm_ev, norm_mul, hnorm_lc, one_mul] at h1
          have h2 : ‖(rC.roots.map (fun z => -z)).prod‖ = (rC.roots.map (fun z => ‖z‖)).prod := by
            rw [hnorm_mprod, Multiset.map_map]
            congr 1
            exact Multiset.map_congr rfl fun z _ => by simp
          rw [h2] at h1
          exact h1.symm
        have hroots_ne : rC.roots.map (fun z => ‖z‖) ≠ 0 := by
          intro h
          have hc := congrArg Multiset.card h
          simp [hcard] at hc
          exact hdeg hc
        have hroots_gt : ∀ x ∈ rC.roots.map (fun z => ‖z‖), 1 < x := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
          have hrC0 : rC ≠ 0 := by
            intro h
            rw [h, Polynomial.natDegree_zero] at hrC_deg
            exact hdeg hrC_deg.symm
          have hz_r : rC.eval z = 0 := (Polynomial.mem_roots hrC0).mp hz
          rcases hr with ⟨s, hs⟩
          have hfkz : (fk_C k).eval z = 0 := by
            have hm : fk_C k = rC * s.map (Int.castRingHom ℂ) := by
              rw [fk_C, hs, Polynomial.map_mul]
            rw [hm, Polynomial.eval_mul, hz_r, zero_mul]
          exact fk_C_root_norm_gt_one hk hfkz
        have hgt := multiset_prod_gt_one hroots_ne hroots_gt
        linarith
    have hplc : IsUnit p.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlc⟩
    have hqlc : IsUnit q.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff, by rw [mul_comm, hlc]⟩
    have hcases : (p.eval 0 = 1 ∨ p.eval 0 = -1) ∨ (q.eval 0 = 1 ∨ q.eval 0 = -1) := by
      have habs : p.eval 0 * q.eval 0 = 2 := hev0
      have hle : (p.eval 0).natAbs * (q.eval 0).natAbs = 2 := by
        have := congrArg Int.natAbs habs
        rwa [Int.natAbs_mul] at this
      have hp_cases : (p.eval 0).natAbs = 1 ∨ (q.eval 0).natAbs = 1 := by
        have hp_le : (p.eval 0).natAbs ≤ 2 := Nat.le_of_dvd (by omega) ⟨_, hle.symm⟩
        have hq_le : (q.eval 0).natAbs ≤ 2 :=
          Nat.le_of_dvd (by omega) ⟨(p.eval 0).natAbs, by rw [mul_comm]; exact hle.symm⟩
        interval_cases (p.eval 0).natAbs <;> interval_cases (q.eval 0).natAbs <;> omega
      rcases hp_cases with hp1 | hq1
      · left; exact Int.natAbs_eq_iff.mp hp1
      · right; exact Int.natAbs_eq_iff.mp hq1
    rcases hcases with hp1 | hq1
    · exact Or.inl (hunit_of_ev p ⟨q, hpq⟩ hplc hp1)
    · exact Or.inr (hunit_of_ev q ⟨p, by rw [mul_comm, hpq]⟩ hqlc hq1)

theorem fk_Q_irreducible {k : ℕ} (hk : 1 ≤ k) : Irreducible (fk_Q k) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (fk_int_monic hk).isPrimitive).mp (fk_int_irreducible hk)

lemma fk_C_power_sum {k : ℕ} (hk : 2 ≤ k) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k - 1) :
    ((fk_C k).roots.map (fun r => r ^ ℓ)).sum = -1 := by
  let Q : ℂ[X] := (∑ j ∈ Finset.range k, X ^ j) + Polynomial.C 2 * X ^ k
  have hrev : revProd (fk_C k).roots = Q := by
    apply revProd_eq_of_monic_splits (fk_C_monic (by omega))
    intro t ht
    rw [fk_C_natDegree (by omega), fk_C_eval_eq]
    have hsum : t ^ k * ∑ l ∈ Finset.range (k + 1), (t⁻¹) ^ l =
        ∑ j ∈ Finset.range (k + 1), t ^ j := by
      rw [Finset.mul_sum]
      have h1 : ∑ l ∈ Finset.range (k + 1), t ^ k * (t⁻¹) ^ l =
          ∑ l ∈ Finset.range (k + 1), t ^ (k - l) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
        rw [inv_pow, ← pow_sub_mul_pow t hlk, mul_assoc, mul_inv_cancel₀ (pow_ne_zero l ht), mul_one]
      rw [h1]
      exact Finset.sum_range_reflect (fun j => t ^ j) (k + 1)
    have hQ : Q.eval t = (∑ j ∈ Finset.range k, t ^ j) + 2 * t ^ k := by
      simp [Q, Polynomial.eval_finsetSum]
    rw [hQ, mul_add, mul_one, hsum, Finset.sum_range_succ]
    ring
  have hQ0 : Q.coeff 0 = 1 := by
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    simp only [Q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    have hk0 : (0 : ℕ) ≠ k := by omega
    simp [hk0, h0]
  have hQ_coeff : ∀ j < k, Q.coeff j = 1 := by
    intro j hj
    have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr hj
    have hjk : j ≠ k := by omega
    simp only [Q, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, hjk, ↓reduceIte, add_zero]
    rw [Finset.sum_ite_eq (Finset.range k) j (fun _ => (1 : ℂ))]
    simp [hj_mem]
  let Qconst : ℂ[X] := ∑ m ∈ Finset.range (k - 1), Polynomial.C (-1 : ℂ) * X ^ m
  have hQconst_coeff : ∀ m < k - 1, Qconst.coeff m = -1 := by
    intro m hm
    have hm_mem : m ∈ Finset.range (k - 1) := Finset.mem_range.mpr hm
    simp only [Qconst, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (k - 1)) m (fun _ => (-1 : ℂ))]
    simp [hm_mem]
  have hderiv_id : ∀ j < k - 1, (Q * Qconst + Q.derivative).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * Qconst.coeff b),
      Polynomial.coeff_derivative]
    have hsum1 : ∑ i ∈ Finset.range (j + 1), Q.coeff i * Qconst.coeff (j - i) = -((j + 1 : ℕ) : ℂ) := by
      have hterm : ∀ i ∈ Finset.range (j + 1), Q.coeff i * Qconst.coeff (j - i) = -1 := by
        intro i hi
        have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
        rw [hQ_coeff i (by omega), hQconst_coeff (j - i) (by omega), one_mul]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hsum1, hQ_coeff (j + 1) (by omega), one_mul]
    push_cast
    ring
  have hmul0 : ∀ j < k - 1, (Q * (powSumPoly (fk_C k).roots (k - 1) - Qconst)).coeff j = 0 := by
    intro j hj
    have h1 := revProd_mul_powSumPoly_add_deriv (fk_C k).roots (k - 1) j hj
    rw [hrev] at h1
    have h2 := hderiv_id j hj
    have hrew : Q * (powSumPoly (fk_C k).roots (k - 1) - Qconst) =
        (Q * powSumPoly (fk_C k).roots (k - 1) + Q.derivative) - (Q * Qconst + Q.derivative) := by
      ring
    rw [hrew, Polynomial.coeff_sub, h1, h2, sub_self]
  have hdiff0 := coeff_zero_of_mul_zero_lt hQ0 hmul0 (ℓ - 1) (by omega)
  rw [Polynomial.coeff_sub, hQconst_coeff (ℓ - 1) (by omega)] at hdiff0
  have hps : (powSumPoly (fk_C k).roots (k - 1)).coeff (ℓ - 1) =
      ((fk_C k).roots.map (fun r => r ^ ℓ)).sum := by
    have hmem : ℓ - 1 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    simp only [powSumPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (k - 1)) (ℓ - 1)
      (fun m => ((fk_C k).roots.map (fun r => r ^ (m + 1))).sum)]
    simp only [hmem, ↓reduceIte, Nat.sub_add_cancel h1]
  rw [hps] at hdiff0
  linear_combination hdiff0

end FkPolynomial

namespace ExcessOne

variable {d k : ℕ} (G : ExcessOne d k)

section OrbitsAndQuotient

lemma A_oPerm_zpow (m : ℤ) (u v : V d k) :
    G.A ((G.oPerm ^ m) u) ((G.oPerm ^ m) v) = G.A u v := by
  induction m using Int.induction_on generalizing u v with
  | zero => simp
  | succ m ih =>
      rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, G.A_oPerm_iff]
  | pred m ih =>
      rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      exact G.A_oPerm_symm u v

lemma A_pow_oPerm_zpow (l : ℕ) (m : ℤ) (u v : V d k) :
    (G.A ^ l) ((G.oPerm ^ m) u) ((G.oPerm ^ m) v) = (G.A ^ l) u v := by
  induction l generalizing u v with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      have hiff : (G.oPerm ^ m) u = (G.oPerm ^ m) v ↔ u = v := (G.oPerm ^ m).injective.eq_iff
      simp [hiff]
  | succ l ih =>
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp (G.oPerm ^ m)]
      congr 1; ext x
      rw [G.A_oPerm_zpow, ih]

/-- Orbit equivalence relation under `oPerm`. -/
def oSetoid : Setoid (V d k) where
  r u v := ∃ m : ℤ, (G.oPerm ^ m) u = v
  iseqv :=
    { refl := fun u => ⟨0, by simp⟩
      symm := fun ⟨m, hm⟩ => ⟨-m, by rw [← hm, ← Equiv.Perm.mul_apply, ← _root_.zpow_add]; simp⟩
      trans := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ =>
        ⟨m₂ + m₁, by rw [_root_.zpow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩ }

noncomputable instance instFintypeQuotientOSetoid : Fintype (Quotient G.oSetoid) := by
  classical
  exact Quotient.fintype G.oSetoid

/-- Number of `oPerm`-orbits `w`. -/
noncomputable def numOrbits : ℕ := Fintype.card (Quotient G.oSetoid)

/-- Equivalence between `oPerm`-orbits and `Fin G.numOrbits`. -/
noncomputable def orbitEquiv : Quotient G.oSetoid ≃ Fin G.numOrbits :=
  Fintype.equivFin (Quotient G.oSetoid)

/-- Orbit index of a vertex `u`. -/
noncomputable def orbOf (u : V d k) : Fin G.numOrbits :=
  G.orbitEquiv (Quotient.mk G.oSetoid u)

/-- Chosen representative of orbit `i`. -/
noncomputable def orbRep (i : Fin G.numOrbits) : V d k :=
  Quotient.out (G.orbitEquiv.symm i)

lemma orbOf_orbRep (i : Fin G.numOrbits) : G.orbOf (G.orbRep i) = i := by
  unfold orbOf orbRep
  rw [Quotient.out_eq, Equiv.apply_symm_apply]

lemma orbOf_eq_iff (u v : V d k) : G.orbOf u = G.orbOf v ↔ ∃ m : ℤ, (G.oPerm ^ m) u = v := by
  unfold orbOf
  rw [G.orbitEquiv.injective.eq_iff, Quotient.eq]
  rfl

lemma orbOf_oPerm_zpow (m : ℤ) (u : V d k) : G.orbOf ((G.oPerm ^ m) u) = G.orbOf u :=
  (G.orbOf_eq_iff _ _).mpr ⟨-m, by rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add]; simp⟩

lemma orbOf_oPerm_pow (m : ℕ) (u : V d k) : G.orbOf ((G.oPerm ^ m) u) = G.orbOf u := by
  simpa using G.orbOf_oPerm_zpow (m : ℤ) u

lemma orbOf_o (u : V d k) : G.orbOf (G.o u) = G.orbOf u := by
  simpa [oPerm_apply] using G.orbOf_oPerm_pow 1 u

lemma exists_nat_pow_of_orbOf_eq {u v : V d k} (h : G.orbOf u = G.orbOf v) :
    ∃ m : ℕ, (G.oPerm ^ m) u = v := by
  rcases (G.orbOf_eq_iff u v).mp h with ⟨z, hz⟩
  have hfin : IsOfFinOrder G.oPerm := isOfFinOrder_of_finite G.oPerm
  have hord : 0 < orderOf G.oPerm := hfin.orderOf_pos
  have hpow_ord : G.oPerm ^ orderOf G.oPerm = 1 := pow_orderOf_eq_one G.oPerm
  let N0 : ℤ := (orderOf G.oPerm : ℤ)
  have hN0_pos : (0 : ℤ) < N0 := Int.natCast_pos.mpr hord
  let r : ℤ := z % N0
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hN0_pos)
  refine ⟨r.toNat, ?_⟩
  have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hdiv : z = N0 * (z / N0) + r := (Int.mul_ediv_add_emod z N0).symm
  have hord_z : G.oPerm ^ N0 = 1 := by
    dsimp only [N0]
    rw [zpow_natCast, hpow_ord]
  have hzp : G.oPerm ^ z = G.oPerm ^ r := by
    rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hord_z, _root_.one_zpow, one_mul]
  calc (G.oPerm ^ r.toNat) u
      = (G.oPerm ^ ((r.toNat : ℕ) : ℤ)) u := by rw [zpow_natCast]
    _ = (G.oPerm ^ r) u := by rw [hcast]
    _ = (G.oPerm ^ z) u := by rw [hzp]
    _ = v := hz

/-- The finset of vertices in orbit `i`. -/
noncomputable def orbSet (i : Fin G.numOrbits) : Finset (V d k) := by
  classical
  exact Finset.univ.filter fun u => G.orbOf u = i

lemma mem_orbSet_iff (i : Fin G.numOrbits) (u : V d k) : u ∈ G.orbSet i ↔ G.orbOf u = i := by
  classical
  simp [orbSet]

lemma orbRep_mem_orbSet (i : Fin G.numOrbits) : G.orbRep i ∈ G.orbSet i :=
  (G.mem_orbSet_iff i _).mpr (G.orbOf_orbRep i)

/-- Size `|O_i|` of orbit `i`. -/
noncomputable def orbSize (i : Fin G.numOrbits) : ℕ := (G.orbSet i).card

lemma orbSize_ge_two (i : Fin G.numOrbits) : 2 ≤ G.orbSize i := by
  unfold orbSize
  let u := G.orbRep i
  have hu : u ∈ G.orbSet i := G.orbRep_mem_orbSet i
  have ho : G.o u ∈ G.orbSet i := by
    rw [G.mem_orbSet_iff, G.orbOf_o, G.orbOf_orbRep]
  have hne : u ≠ G.o u := (G.o_ne_self u).symm
  have hsub : ({u, G.o u} : Finset (V d k)) ⊆ G.orbSet i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({u, G.o u} : Finset (V d k)).card := (Finset.card_pair hne).symm
    _ ≤ (G.orbSet i).card := Finset.card_le_card hsub

lemma sum_orbSize : ∑ i : Fin G.numOrbits, G.orbSize i = moore d k + 1 := by
  classical
  unfold orbSize orbSet
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin G.numOrbits =>
        Finset.univ.filter fun u : V d k => G.orbOf u = i) = Finset.univ := by
      ext u
      simp
    rw [huniv]
    simp
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.symm.trans huj)

lemma numOrbits_pos : 1 ≤ G.numOrbits := by
  by_contra h
  have h0 : G.numOrbits = 0 := by omega
  have hsum := G.sum_orbSize
  have hzero : ∑ i : Fin G.numOrbits, G.orbSize i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact absurd i.isLt (by omega)
  omega

/-- Quotient adjacency matrix `A_tilde` over `ℕ`. -/
noncomputable def A_tilde : Matrix (Fin G.numOrbits) (Fin G.numOrbits) ℕ :=
  Matrix.of fun i j => ∑ y ∈ G.orbSet j, G.A (G.orbRep i) y

/-- Quotient adjacency matrix cast to `ℚ`. -/
noncomputable def A_tilde_Q : Matrix (Fin G.numOrbits) (Fin G.numOrbits) ℚ :=
  G.A_tilde.map (Nat.cast : ℕ → ℚ)

/-- Quotient adjacency matrix cast to `ℂ`. -/
noncomputable def A_tilde_C : Matrix (Fin G.numOrbits) (Fin G.numOrbits) ℂ :=
  G.A_tilde.map (Nat.cast : ℕ → ℂ)

lemma A_tilde_Q_pow (l : ℕ) : G.A_tilde_Q ^ l = (G.A_tilde ^ l).map (Nat.cast : ℕ → ℚ) := by
  induction l with
  | zero =>
      ext i j
      by_cases h : i = j <;> simp [h]
  | succ l ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [A_tilde_Q, Matrix.mul_apply]

lemma A_tilde_C_pow (l : ℕ) : G.A_tilde_C ^ l = (G.A_tilde ^ l).map (Nat.cast : ℕ → ℂ) := by
  induction l with
  | zero =>
      ext i j
      by_cases h : i = j <;> simp [h]
  | succ l ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [A_tilde_C, Matrix.mul_apply]

lemma A_tilde_C_eq_map_Q : G.A_tilde_C = G.A_tilde_Q.map (algebraMap ℚ ℂ) := by
  ext i j
  simp [A_tilde_C, A_tilde_Q]

lemma sum_orbSet_A_eq {i j : Fin G.numOrbits} {u : V d k} (hu : G.orbOf u = i) :
    ∑ y ∈ G.orbSet j, G.A u y = G.A_tilde i j := by
  have heq : G.orbOf (G.orbRep i) = G.orbOf u := by rw [G.orbOf_orbRep, hu]
  rcases (G.orbOf_eq_iff _ _).mp heq with ⟨m, hm⟩
  simp only [A_tilde, Matrix.of_apply]
  rw [← hm]
  symm
  refine Finset.sum_bij (fun y _ => (G.oPerm ^ m) y) ?_ ?_ ?_ ?_
  · intro y hy
    rw [G.mem_orbSet_iff] at hy ⊢
    rwa [G.orbOf_oPerm_zpow]
  · intro y₁ _ y₂ _ h
    exact (G.oPerm ^ m).injective h
  · intro y hy
    refine ⟨(G.oPerm ^ (-m)) y, ?_, ?_⟩
    · rw [G.mem_orbSet_iff] at hy ⊢
      rwa [G.orbOf_oPerm_zpow]
    · rw [← Equiv.Perm.mul_apply, ← _root_.zpow_add]; simp
  · intro y _
    exact (G.A_oPerm_zpow m (G.orbRep i) y).symm

lemma A_tilde_pow_eq (l : ℕ) {i j : Fin G.numOrbits} {u : V d k} (hu : G.orbOf u = i) :
    (G.A_tilde ^ l) i j = ∑ y ∈ G.orbSet j, (G.A ^ l) u y := by
  induction l generalizing j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have humem : u ∈ G.orbSet i := (G.mem_orbSet_iff i u).mpr hu
        rw [if_pos rfl]
        rw [Finset.sum_eq_single u]
        · simp
        · intro y _ hyu; simp [hyu.symm]
        · intro hnot; exact absurd humem hnot
      · rw [if_neg hij]
        symm
        apply Finset.sum_eq_zero
        intro y hy
        have hyne : u ≠ y := by
          intro h; subst h
          exact hij (hu.symm.trans ((G.mem_orbSet_iff j u).mp hy))
        simp [hyne]
  | succ l ih =>
      rw [pow_succ, Matrix.mul_apply]
      have h1 : ∑ r : Fin G.numOrbits, (G.A_tilde ^ l) i r * G.A_tilde r j =
          ∑ r : Fin G.numOrbits, ∑ x ∈ G.orbSet r, (G.A ^ l) u x * ∑ y ∈ G.orbSet j, G.A x y := by
        apply Finset.sum_congr rfl
        intro r _
        rw [ih (j := r), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [G.sum_orbSet_A_eq ((G.mem_orbSet_iff r x).mp hx)]
      rw [h1]
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin G.numOrbits)) : Set (Fin G.numOrbits)) G.orbSet := by
        intro r _ s _ hrs
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxr hxs
        exact hrs (((G.mem_orbSet_iff r x).mp hxr).symm.trans ((G.mem_orbSet_iff s x).mp hxs))
      rw [← Finset.sum_biUnion hdisj]
      have huniv : Finset.univ.biUnion G.orbSet = Finset.univ := by
        ext x
        simp [G.mem_orbSet_iff]
      rw [huniv]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [pow_succ, Matrix.mul_apply]

lemma A_tilde_row_sum (i : Fin G.numOrbits) : ∑ j : Fin G.numOrbits, G.A_tilde i j = d := by
  have h1 : ∑ j : Fin G.numOrbits, G.A_tilde i j = ∑ y : V d k, G.A (G.orbRep i) y := by
    simp only [A_tilde, Matrix.of_apply]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin G.numOrbits)) : Set (Fin G.numOrbits)) G.orbSet := by
      intro r _ s _ hrs
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxr hxs
      exact hrs (((G.mem_orbSet_iff r x).mp hxr).symm.trans ((G.mem_orbSet_iff s x).mp hxs))
    rw [← Finset.sum_biUnion hdisj]
    have huniv : Finset.univ.biUnion G.orbSet = Finset.univ := by
      ext x; simp [G.mem_orbSet_iff]
    rw [huniv]
  rw [h1, G.outDeg_eq]

lemma sum_A_tilde_pow_C :
    ∑ l ∈ Finset.range (k + 1), G.A_tilde_C ^ l =
      Matrix.of (fun (_ j : Fin G.numOrbits) => (G.orbSize j : ℂ)) - 1 := by
  ext i j
  simp only [Matrix.sum_apply, G.A_tilde_C_pow, Matrix.map_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [← Nat.cast_sum]
  have hsum : ∑ l ∈ Finset.range (k + 1), (G.A_tilde ^ l) i j =
      ∑ y ∈ G.orbSet j, G.walkSum (G.orbRep i) y := by
    have hstep : ∀ l ∈ Finset.range (k + 1),
        (G.A_tilde ^ l) i j = ∑ y ∈ G.orbSet j, (G.A ^ l) (G.orbRep i) y := fun l _ =>
      G.A_tilde_pow_eq l (G.orbOf_orbRep i)
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    rfl
  rw [hsum]
  have hwalk : ∑ y ∈ G.orbSet j, G.walkSum (G.orbRep i) y =
      ∑ y ∈ G.orbSet j, if y = G.o (G.orbRep i) then 0 else 1 := by
    apply Finset.sum_congr rfl
    intro y _
    exact G.walkSum_eq_ite (G.orbRep i) y
  rw [hwalk]
  have ho_orb : G.orbOf (G.o (G.orbRep i)) = i := by
    rw [G.orbOf_o, G.orbOf_orbRep]
  by_cases hij : i = j
  · subst hij
    have hom : G.o (G.orbRep i) ∈ G.orbSet i := (G.mem_orbSet_iff i _).mpr ho_orb
    have hcard : ∑ y ∈ G.orbSet i, (if y = G.o (G.orbRep i) then (0 : ℕ) else 1) =
        G.orbSize i - 1 := by
      have hadd : (∑ y ∈ G.orbSet i, if y = G.o (G.orbRep i) then (0 : ℕ) else 1) + 1 =
          G.orbSize i := by
        rw [← Finset.sum_erase_add _ _ hom]
        simp only [↓reduceIte, add_zero]
        have h1 : ∑ y ∈ (G.orbSet i).erase (G.o (G.orbRep i)),
            (if y = G.o (G.orbRep i) then (0 : ℕ) else 1) =
            ((G.orbSet i).erase (G.o (G.orbRep i))).card := by
          rw [Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl
          intro y hy
          have hne := (Finset.mem_erase.mp hy).1
          simp [hne]
        rw [h1, Finset.card_erase_add_one hom]
        rfl
      omega
    rw [hcard, if_pos rfl, Nat.cast_sub (by have := G.orbSize_ge_two i; omega)]
    simp
  · have hnot : G.o (G.orbRep i) ∉ G.orbSet j := by
      intro hmem
      exact hij (ho_orb.symm.trans ((G.mem_orbSet_iff j _).mp hmem))
    have hcard : ∑ y ∈ G.orbSet j, (if y = G.o (G.orbRep i) then (0 : ℕ) else 1) =
        G.orbSize j := by
      unfold orbSize
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro y hy
      have hne : y ≠ G.o (G.orbRep i) := fun h => hnot (h ▸ hy)
      simp [hne]
    rw [hcard, if_neg hij, sub_zero]

end OrbitsAndQuotient

section QuotientSpectrum

private lemma poly_eq_pow_of_irred_roots {f Q : ℚ[X]}
    (hf_mon : f.Monic) (hf_irr : Irreducible f) (hQ_mon : Q.Monic)
    (hroots : ∀ z : ℂ, (Q.map (algebraMap ℚ ℂ)).eval z = 0 →
      (f.map (algebraMap ℚ ℂ)).eval z = 0) :
    ∃ a : ℕ, Q = f ^ a := by
  suffices ∀ n : ℕ, ∀ P : ℚ[X], P.natDegree = n → P.Monic →
      (∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).eval z = 0 →
        (f.map (algebraMap ℚ ℂ)).eval z = 0) →
      ∃ a : ℕ, P = f ^ a from this Q.natDegree Q rfl hQ_mon hroots
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro P hdeg hP_mon hPr
      by_cases hn0 : n = 0
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        have hPdeg0 : P.natDegree = 0 := by omega
        have hP1 : P = Polynomial.C P.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hPdeg0]
          exact Polynomial.eq_C_of_natDegree_eq_zero hPdeg0
        rw [hP1, hP_mon.leadingCoeff, map_one]
      · let PC : ℂ[X] := P.map (algebraMap ℚ ℂ)
        have hPC_mon : PC.Monic := hP_mon.map _
        have hPC_deg : PC.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hPC_mon.ne_zero, hP_mon.natDegree_map, hdeg]
          exact_mod_cast hn0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC hPC_deg
        have hza : Polynomial.aeval z P = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact hz
        have hfza : Polynomial.aeval z f = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          exact hPr z hz
        have hint : IsIntegral ℚ z := ⟨P, hP_mon, hza⟩
        have hdvdP : minpoly ℚ z ∣ P := minpoly.dvd ℚ z hza
        have hdvdf : minpoly ℚ z ∣ f := minpoly.dvd ℚ z hfza
        have hmin_mon : (minpoly ℚ z).Monic := minpoly.monic hint
        have hmin_irr : Irreducible (minpoly ℚ z) := minpoly.irreducible hint
        rcases hdvdf with ⟨g, hg⟩
        have hgu : IsUnit g := (hf_irr.isUnit_or_isUnit hg).resolve_left hmin_irr.not_isUnit
        have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
        have hg_lc : g.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hg
          rw [hf_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul] at this
          exact this.symm
        have hg1 : g = 1 := by
          have hgC : g = Polynomial.C g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hg_deg]
            exact Polynomial.eq_C_of_natDegree_eq_zero hg_deg
          rw [hgC, hg_lc, map_one]
        have hfeq : minpoly ℚ z = f := by rw [hg, hg1, mul_one]
        rw [hfeq] at hdvdP
        rcases hdvdP with ⟨P', hP'⟩
        have hP'_mon : P'.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hP'
          rw [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hf_mon.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hf_deg_pos : 1 ≤ f.natDegree := by
          by_contra h0
          have hf0 : f.natDegree = 0 := by omega
          have hf1 : f = 1 := by
            have hfC : f = Polynomial.C f.leadingCoeff := by
              rw [Polynomial.leadingCoeff, hf0]
              exact Polynomial.eq_C_of_natDegree_eq_zero hf0
            rw [hfC, hf_mon.leadingCoeff, map_one]
          exact hf_irr.not_isUnit (hf1 ▸ isUnit_one)
        have hP'_deg : P'.natDegree < n := by
          have hd := congrArg Polynomial.natDegree hP'
          rw [Polynomial.natDegree_mul hf_mon.ne_zero hP'_mon.ne_zero, hdeg] at hd
          omega
        have hP'_roots : ∀ w : ℂ, (P'.map (algebraMap ℚ ℂ)).eval w = 0 →
            (f.map (algebraMap ℚ ℂ)).eval w = 0 := by
          intro w hw
          apply hPr w
          rw [hP', Polynomial.map_mul, Polynomial.eval_mul, hw, mul_zero]
        obtain ⟨a', ha'⟩ := ih P'.natDegree hP'_deg P' rfl hP'_mon hP'_roots
        refine ⟨a' + 1, ?_⟩
        rw [hP', ha', pow_succ']

/-- The quotient multiplicity parameter `a` such that `charpoly A_tilde = (X - d) * f_k ^ a`. -/
theorem exists_A_tilde_charpoly :
    ∃ a : ℕ,
      G.A_tilde_Q.charpoly = (X - Polynomial.C (d : ℚ)) * (fk_Q k) ^ a ∧
      G.numOrbits = 1 + a * k ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 → (G.A_tilde ^ ℓ).trace + a = d ^ ℓ) := by
  let w : ℕ := G.numOrbits
  have hw1 : 1 ≤ w := G.numOrbits_pos
  let N : ℕ := moore d k + 1
  obtain ⟨R, hR_card, hR_spec⟩ := exists_eig_multiset G.A_tilde_C
  let sk : ℂ[X] := ∑ l ∈ Finset.range (k + 1), X ^ l
  have haeval_sk : Polynomial.aeval G.A_tilde_C sk =
      Matrix.of (fun (_ j : Fin w) => (G.orbSize j : ℂ)) - 1 := by
    simp only [sk, map_sum, map_pow, Polynomial.aeval_X]
    exact G.sum_A_tilde_pow_C
  have hsum_c : ∑ j : Fin w, (G.orbSize j : ℂ) = (N : ℂ) := by
    rw [← Nat.cast_sum, G.sum_orbSize]
  have hsum_ne0 : ∑ j : Fin w, (G.orbSize j : ℂ) ≠ 0 := by
    rw [hsum_c]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hcharB : (Polynomial.aeval G.A_tilde_C sk).charpoly =
      (X - Polynomial.C ((N : ℂ) - 1)) * (X + 1) ^ (w - 1) := by
    rw [haeval_sk, charpoly_const_col_sub_one hw1 (fun j => (G.orbSize j : ℂ)) hsum_ne0, hsum_c]
  have hroots_B : R.map (fun μ => sk.eval μ) =
      ((N : ℂ) - 1) ::ₘ Multiset.replicate (w - 1) (-1 : ℂ) := by
    have h1 := eig_multiset_roots_eq hR_spec sk
    rw [hcharB] at h1
    have hne1 : X - Polynomial.C ((N : ℂ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : (X + 1 : ℂ[X]) ^ (w - 1) ≠ 0 :=
      pow_ne_zero _ (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℂ))
    have hroots_xp1 : (X + 1 : ℂ[X]).roots = {-1} := by
      simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℂ)
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, hroots_xp1] at h1
    simpa [Multiset.singleton_add, Multiset.nsmul_singleton] using h1.symm
  -- `d` is an eigenvalue of `A_tilde_Q` (and `A_tilde_C`)
  let v1Q : Fin w → ℚ := fun _ => 1
  have hv1Q_ne : v1Q ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [v1Q] at this
  have hAQ_d : G.A_tilde_Q.mulVec v1Q = (d : ℚ) • v1Q := by
    ext i
    simp only [A_tilde_Q, Matrix.mulVec, dotProduct, Matrix.map_apply, v1Q, mul_one,
      Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_sum, G.A_tilde_row_sum i]
  have hd_root_Q : G.A_tilde_Q.charpoly.eval (d : ℚ) = 0 := by
    rw [Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v1Q, hv1Q_ne, ?_⟩
    have hsc : ((Matrix.scalar (Fin w)) (d : ℚ)).mulVec v1Q = (d : ℚ) • v1Q := by
      ext i; simp [Matrix.scalar]
    rw [Matrix.sub_mulVec, hsc, hAQ_d, sub_self]
  have hdvd_Q : (X - Polynomial.C (d : ℚ)) ∣ G.A_tilde_Q.charpoly :=
    Polynomial.dvd_iff_isRoot.mpr hd_root_Q
  rcases hdvd_Q with ⟨Q_rem, hQ_rem⟩
  have hQ_rem_mon : Q_rem.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ_rem
    rw [G.A_tilde_Q.charpoly_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C (d : ℚ)).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hAC_char_map : G.A_tilde_C.charpoly = G.A_tilde_Q.charpoly.map (algebraMap ℚ ℂ) := by
    rw [G.A_tilde_C_eq_map_Q, Matrix.charpoly_map]
  have hAC_char_eq : (R.map (fun μ => X - Polynomial.C μ)).prod =
      (X - Polynomial.C (d : ℂ)) * Q_rem.map (algebraMap ℚ ℂ) := by
    rw [← eig_multiset_charpoly hR_spec, hAC_char_map, hQ_rem, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hd_mem_R : (d : ℂ) ∈ R := by
    have h0 := congrArg (Polynomial.eval (d : ℂ)) hAC_char_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at h0
    rcases Multiset.mem_map.mp h0 with ⟨p, hp, hp0⟩
    rcases Multiset.mem_map.mp hp with ⟨μ, hμ, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
    rwa [hp0]
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hd_mem_R
  have hQremC_prod : Q_rem.map (algebraMap ℚ ℂ) = (R'.map (fun μ => X - Polynomial.C μ)).prod := by
    rw [hR', Multiset.map_cons, Multiset.prod_cons] at hAC_char_eq
    exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (d : ℂ)) hAC_char_eq).symm
  have hsk_d : sk.eval (d : ℂ) = (N : ℂ) - 1 := by
    simp only [sk, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, N, moore]
    push_cast
    ring
  have hroots_R' : R'.map (fun μ => sk.eval μ) = Multiset.replicate (w - 1) (-1 : ℂ) := by
    rw [hR', Multiset.map_cons, hsk_d] at hroots_B
    exact (Multiset.cons_inj_right _).mp hroots_B
  have hQrem_roots : ∀ z : ℂ, (Q_rem.map (algebraMap ℚ ℂ)).eval z = 0 →
      ((fk_Q k).map (algebraMap ℚ ℂ)).eval z = 0 := by
    intro z hz
    rw [hQremC_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
    rcases Multiset.mem_map.mp hz with ⟨p, hp, hp0⟩
    rcases Multiset.mem_map.mp hp with ⟨μ, hμ, rfl⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
    subst hp0
    have hmem : sk.eval z ∈ Multiset.replicate (w - 1) (-1 : ℂ) := by
      rw [← hroots_R']; exact Multiset.mem_map_of_mem _ hμ
    have hsk_eq : sk.eval z = -1 := Multiset.eq_of_mem_replicate hmem
    rw [fk_Q_map_C, fk_C_eval_eq]
    simp only [sk, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] at hsk_eq
    linear_combination hsk_eq
  have hk1 : 1 ≤ k := by have := G.hk; omega
  obtain ⟨a, ha⟩ := poly_eq_pow_of_irred_roots (fk_Q_monic hk1) (fk_Q_irreducible hk1)
    hQ_rem_mon hQrem_roots
  have hcharQ : G.A_tilde_Q.charpoly = (X - Polynomial.C (d : ℚ)) * (fk_Q k) ^ a := by
    rw [hQ_rem, ha]
  have hw_eq : w = 1 + a * k := by
    have hd := congrArg Polynomial.natDegree hcharQ
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ (fk_Q_monic hk1).ne_zero),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_pow, fk_Q_natDegree hk1] at hd
    exact hd
  refine ⟨a, hcharQ, hw_eq, ?_⟩
  intro ℓ hℓ1 hℓk
  have hR'_eq : R' = a • (fk_C k).roots := by
    have h1 : (Q_rem.map (algebraMap ℚ ℂ)).roots = R' := by
      rw [hQremC_prod]
      have hne0 : (0 : ℂ[X]) ∉ R'.map (fun μ => X - Polynomial.C μ) := by
        intro h0
        rcases Multiset.mem_map.mp h0 with ⟨μ, _, hμ⟩
        exact Polynomial.X_sub_C_ne_zero μ hμ
      rw [Polynomial.roots_multiset_prod _ hne0, Multiset.bind_map]
      simp only [Polynomial.roots_X_sub_C]
      have hbind : ∀ s : Multiset ℂ, (s.bind fun a => ({a} : Multiset ℂ)) = s := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x t ih => simp [ih]
      exact hbind R'
    rw [← h1, ha, Polynomial.map_pow, fk_Q_map_C, Polynomial.roots_pow]
  have htr_C : ((G.A_tilde ^ ℓ).trace : ℂ) = (d : ℂ) ^ ℓ - (a : ℂ) := by
    have hcast : ((G.A_tilde ^ ℓ).trace : ℂ) = (G.A_tilde_C ^ ℓ).trace := by
      simp [Matrix.trace, Matrix.diag, G.A_tilde_C_pow]
    rw [hcast, eig_multiset_trace_pow hR_spec ℓ, hR', hR'_eq, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_nsmul, Multiset.sum_nsmul, fk_C_power_sum G.hk hℓ1 hℓk]
    simp [sub_eq_add_neg]
  have htr_eq : ((G.A_tilde ^ ℓ).trace : ℂ) + (a : ℂ) = (d : ℂ) ^ ℓ := by
    linear_combination htr_C
  have hnat : (((G.A_tilde ^ ℓ).trace + a : ℕ) : ℂ) = ((d ^ ℓ : ℕ) : ℂ) := by
    push_cast
    exact htr_eq
  exact Nat.cast_injective hnat

/-- The quotient multiplicity parameter `a` of `G`. -/
noncomputable def aParam : ℕ :=
  Classical.choose G.exists_A_tilde_charpoly

lemma A_tilde_Q_charpoly :
    G.A_tilde_Q.charpoly = (X - Polynomial.C (d : ℚ)) * (fk_Q k) ^ G.aParam :=
  (Classical.choose_spec G.exists_A_tilde_charpoly).1

lemma numOrbits_eq : G.numOrbits = 1 + G.aParam * k :=
  (Classical.choose_spec G.exists_A_tilde_charpoly).2.1

lemma A_tilde_pow_trace_add_aParam {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k - 1) :
    (G.A_tilde ^ ℓ).trace + G.aParam = d ^ ℓ :=
  (Classical.choose_spec G.exists_A_tilde_charpoly).2.2 ℓ h1 h2

lemma aParam_le_d : G.aParam ≤ d := by
  have h := G.A_tilde_pow_trace_add_aParam (ℓ := 1) le_rfl (by have := G.hk; omega)
  simp only [pow_one] at h
  omega

end QuotientSpectrum

section WalkConcatenation

/-- Walk-concatenation bound: `(A_tilde ^ j) i i ≤ 1` for every `1 ≤ j` with `2 * j ≤ k`. -/
lemma A_tilde_pow_diag_le_one {j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ k) (i : Fin G.numOrbits) :
    (G.A_tilde ^ j) i i ≤ 1 := by
  by_contra hgt
  push Not at hgt
  let u : V d k := G.orbRep i
  have hsum : ∑ y ∈ G.orbSet i, (G.A ^ j) u y = (G.A_tilde ^ j) i i :=
    (G.A_tilde_pow_eq j (G.orbOf_orbRep i)).symm
  let S : Finset (V d k) := (G.orbSet i).filter (fun y => (G.A ^ j) u y = 1)
  have hScard : S.card = (G.A_tilde ^ j) i i := by
    rw [← hsum]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro y _
    have hle := G.pow_le_one (l := j) (by omega) u y
    by_cases h1 : (G.A ^ j) u y = 1
    · simp [h1]
    · simp [h1]; omega
  have hcard_ge2 : 1 < S.card := by omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hcard_ge2
  have hy₁_orb : y₁ ∈ G.orbSet i := (Finset.mem_filter.mp hy₁).1
  have hy₁_walk : (G.A ^ j) u y₁ = 1 := (Finset.mem_filter.mp hy₁).2
  have hy₂_orb : y₂ ∈ G.orbSet i := (Finset.mem_filter.mp hy₂).1
  have hy₂_walk : (G.A ^ j) u y₂ = 1 := (Finset.mem_filter.mp hy₂).2
  obtain ⟨m₁, hm₁⟩ := G.exists_nat_pow_of_orbOf_eq
    ((G.orbOf_orbRep i).trans ((G.mem_orbSet_iff i y₁).mp hy₁_orb).symm)
  obtain ⟨m₂, hm₂⟩ := G.exists_nat_pow_of_orbOf_eq
    ((G.orbOf_orbRep i).trans ((G.mem_orbSet_iff i y₂).mp hy₂_orb).symm)
  let z : V d k := (G.oPerm ^ (m₁ + m₂)) u
  have h2j : (G.A ^ (2 * j)) u z = ∑ x : V d k, (G.A ^ j) u x * (G.A ^ j) x z := by
    have : 2 * j = j + j := by omega
    rw [this, pow_add, Matrix.mul_apply]
  have hy1z : (G.A ^ j) y₁ z = 1 := by
    have hz1 : z = (G.oPerm ^ m₁) y₂ := by
      dsimp only [z]
      rw [← hm₂, ← Equiv.Perm.mul_apply, ← pow_add]
    rw [← hm₁, hz1, G.A_pow_oPerm_pow, hy₂_walk]
  have hy2z : (G.A ^ j) y₂ z = 1 := by
    have hz2 : z = (G.oPerm ^ m₂) y₁ := by
      dsimp only [z]
      rw [← hm₁, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
    rw [← hm₂, hz2, G.A_pow_oPerm_pow, hy₁_walk]
  have hge2 : 2 ≤ (G.A ^ (2 * j)) u z := by
    rw [h2j]
    have hsub : ({y₁, y₂} : Finset (V d k)) ⊆ Finset.univ := Finset.subset_univ _
    calc 2 = (G.A ^ j) u y₁ * (G.A ^ j) y₁ z + (G.A ^ j) u y₂ * (G.A ^ j) y₂ z := by
            rw [hy₁_walk, hy1z, hy₂_walk, hy2z]
      _ = ∑ x ∈ ({y₁, y₂} : Finset (V d k)), (G.A ^ j) u x * (G.A ^ j) x z :=
            (Finset.sum_pair (f := fun x => (G.A ^ j) u x * (G.A ^ j) x z) hne).symm
      _ ≤ ∑ x : V d k, (G.A ^ j) u x * (G.A ^ j) x z :=
            Finset.sum_le_sum_of_subset hsub
  have hle1 := G.pow_le_one (l := 2 * j) hj2 u z
  omega

/-- Key spectral-combinatorial inequality: `d ^ j ≤ 1 + a * (k + 1)` for all `1 ≤ j ≤ k / 2`. -/
theorem d_pow_le_quotient_bound {j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ k) :
    d ^ j ≤ 1 + G.aParam * (k + 1) := by
  have htr_le : (G.A_tilde ^ j).trace ≤ G.numOrbits := by
    calc (G.A_tilde ^ j).trace
        = ∑ i : Fin G.numOrbits, (G.A_tilde ^ j) i i := rfl
      _ ≤ ∑ _i : Fin G.numOrbits, 1 := Finset.sum_le_sum fun i _ => G.A_tilde_pow_diag_le_one hj1 hj2 i
      _ = G.numOrbits := by simp
  have htr_eq := G.A_tilde_pow_trace_add_aParam hj1 (by omega)
  have hw := G.numOrbits_eq
  nlinarith

lemma aParam_pos : 1 ≤ G.aParam := by
  have h := G.d_pow_le_quotient_bound (j := 1) le_rfl (by have := G.hk; omega)
  simp only [pow_one] at h
  have hd := G.hd
  by_contra h0
  have ha0 : G.aParam = 0 := by omega
  rw [ha0] at h
  omega

/-- Elimination of `(d = 2, k = 7, a = 1)` via pigeonhole + length-5 walk commutation. -/
theorem no_d2_k7_a1 (hd2 : d = 2) (hk7 : k = 7) (ha1 : G.aParam = 1) : False := by
  have hw8 : G.numOrbits = 8 := by
    rw [G.numOrbits_eq, ha1, hk7]
  have htr1 : G.A_tilde.trace = 1 := by
    have h := G.A_tilde_pow_trace_add_aParam (ℓ := 1) le_rfl (by omega)
    simp only [pow_one] at h; omega
  have htr2 : (G.A_tilde ^ 2).trace = 3 := by
    have h := G.A_tilde_pow_trace_add_aParam (ℓ := 2) (by omega) (by omega)
    have hdsq : d ^ 2 = 4 := by rw [hd2]; norm_num
    omega
  have htr3 : (G.A_tilde ^ 3).trace = 7 := by
    have h := G.A_tilde_pow_trace_add_aParam (ℓ := 3) (by omega) (by omega)
    have hdcu : d ^ 3 = 8 := by rw [hd2]; norm_num
    omega
  have hcard_diag : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ k →
      (Finset.univ.filter fun i : Fin G.numOrbits => (G.A_tilde ^ j) i i = 1).card =
        (G.A_tilde ^ j).trace := by
    intro j hj1 hj2
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hle := G.A_tilde_pow_diag_le_one hj1 hj2 i
    by_cases h1 : (G.A_tilde ^ j) i i = 1
    · simp [h1]
    · simp [h1]; omega
  let S₁ := Finset.univ.filter fun i : Fin G.numOrbits => (G.A_tilde ^ 1) i i = 1
  let S₂ := Finset.univ.filter fun i : Fin G.numOrbits => (G.A_tilde ^ 2) i i = 1
  let S₃ := Finset.univ.filter fun i : Fin G.numOrbits => (G.A_tilde ^ 3) i i = 1
  have hS1 : S₁.card = 1 := by simpa [S₁, htr1] using hcard_diag 1 le_rfl (by omega)
  have hS2 : S₂.card = 3 := by simpa [S₂, htr2] using hcard_diag 2 (by omega) (by omega)
  have hS3 : S₃.card = 7 := by simpa [S₃, htr3] using hcard_diag 3 (by omega) (by omega)
  have hinter : 2 ≤ (S₂ ∩ S₃).card := by
    have hu := Finset.card_union_add_card_inter S₂ S₃
    have hle : (S₂ ∪ S₃).card ≤ G.numOrbits := by
      calc (S₂ ∪ S₃).card ≤ (Finset.univ : Finset (Fin G.numOrbits)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = G.numOrbits := by simp
    omega
  have hsdiff : 1 ≤ ((S₂ ∩ S₃) \ S₁).card := by
    have h := Finset.le_card_sdiff S₁ (S₂ ∩ S₃)
    omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < ((S₂ ∩ S₃) \ S₁).card)
  have hi₁_23 : i₁ ∈ S₂ ∩ S₃ := (Finset.mem_sdiff.mp hi₁).1
  have hi₁_not1 : i₁ ∉ S₁ := (Finset.mem_sdiff.mp hi₁).2
  have hA1_zero : G.A_tilde i₁ i₁ = 0 := by
    have hle := G.A_tilde_pow_diag_le_one (j := 1) le_rfl (by omega) i₁
    simp only [pow_one] at hle
    have hne : G.A_tilde i₁ i₁ ≠ 1 := by
      intro h1
      exact hi₁_not1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h1⟩)
    omega
  have hA2_one : (G.A_tilde ^ 2) i₁ i₁ = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁_23).1).2
  have hA3_one : (G.A_tilde ^ 3) i₁ i₁ = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁_23).2).2
  let u : V d k := G.orbRep i₁
  have hex_mem : ∀ j : ℕ, j ≤ k → (G.A_tilde ^ j) i₁ i₁ = 1 →
      ∃ y ∈ G.orbSet i₁, (G.A ^ j) u y = 1 := by
    intro j hj h1
    have hsum : ∑ y ∈ G.orbSet i₁, (G.A ^ j) u y = 1 := by
      rw [← G.A_tilde_pow_eq j (G.orbOf_orbRep i₁), h1]
    by_contra hnone
    push Not at hnone
    have hzero : ∑ y ∈ G.orbSet i₁, (G.A ^ j) u y = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hle := G.pow_le_one hj u y
      have hne := hnone y hy
      omega
    omega
  obtain ⟨y₂, hy₂_orb, hy₂_walk⟩ := hex_mem 2 (by omega) hA2_one
  obtain ⟨y₃, hy₃_orb, hy₃_walk⟩ := hex_mem 3 (by omega) hA3_one
  obtain ⟨m₂, hm₂⟩ := G.exists_nat_pow_of_orbOf_eq
    ((G.orbOf_orbRep i₁).trans ((G.mem_orbSet_iff i₁ y₂).mp hy₂_orb).symm)
  obtain ⟨m₃, hm₃⟩ := G.exists_nat_pow_of_orbOf_eq
    ((G.orbOf_orbRep i₁).trans ((G.mem_orbSet_iff i₁ y₃).mp hy₃_orb).symm)
  -- Split length-3 walk `u → y₃` at step 2: `∃ x₃, (A^2) u x₃ = 1 ∧ A x₃ y₃ = 1`
  have hex_x3 : ∃ x₃ : V d k, 1 ≤ (G.A ^ 2) u x₃ ∧ 1 ≤ G.A x₃ y₃ := by
    have hmul : ∑ x : V d k, (G.A ^ 2) u x * G.A x y₃ = 1 := by
      simpa [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply] using hy₃_walk
    by_contra hnone
    push Not at hnone
    have hzero : ∑ x : V d k, (G.A ^ 2) u x * G.A x y₃ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases h2 : 1 ≤ (G.A ^ 2) u x
      · have h0 : G.A x y₃ = 0 := by have := hnone x h2; omega
        rw [h0, mul_zero]
      · have h0 : (G.A ^ 2) u x = 0 := by omega
        rw [h0, zero_mul]
    omega
  obtain ⟨x₃, hx3_walk, hx3_arc⟩ := hex_x3
  let z : V d k := (G.oPerm ^ (m₂ + m₃)) u
  have hy2z : (G.A ^ 3) y₂ z = 1 := by
    have hz1 : z = (G.oPerm ^ m₂) y₃ := by
      dsimp only [z]; rw [← hm₃, ← Equiv.Perm.mul_apply, ← pow_add]
    rw [← hm₂, hz1, G.A_pow_oPerm_pow, hy₃_walk]
  have hy3z : (G.A ^ 2) y₃ z = 1 := by
    have hz2 : z = (G.oPerm ^ m₃) y₂ := by
      dsimp only [z]; rw [← hm₂, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
    rw [← hm₃, hz2, G.A_pow_oPerm_pow, hy₂_walk]
  have hx3z : 1 ≤ (G.A ^ 3) x₃ z := by
    have hmul : (G.A ^ 3) x₃ z = ∑ y : V d k, G.A x₃ y * (G.A ^ 2) y z := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Matrix.mul_apply]
    rw [hmul]
    calc 1 ≤ G.A x₃ y₃ * (G.A ^ 2) y₃ z := by rw [hy3z, mul_one]; exact hx3_arc
      _ ≤ ∑ y : V d k, G.A x₃ y * (G.A ^ 2) y z :=
          Finset.single_le_sum (f := fun y => G.A x₃ y * (G.A ^ 2) y z)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y₃)
  have hx3_eq_y2 : x₃ = y₂ := by
    by_contra hne
    have h5 : (G.A ^ 5) u z = ∑ x : V d k, (G.A ^ 2) u x * (G.A ^ 3) x z := by
      rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, Matrix.mul_apply]
    have hge2 : 2 ≤ (G.A ^ 5) u z := by
      rw [h5]
      calc 2 ≤ (G.A ^ 2) u y₂ * (G.A ^ 3) y₂ z + (G.A ^ 2) u x₃ * (G.A ^ 3) x₃ z := by
              have h1 : 1 ≤ (G.A ^ 2) u x₃ * (G.A ^ 3) x₃ z := Nat.mul_le_mul hx3_walk hx3z
              rw [hy₂_walk, hy2z]; omega
        _ = ∑ x ∈ ({y₂, x₃} : Finset (V d k)), (G.A ^ 2) u x * (G.A ^ 3) x z :=
              (Finset.sum_pair (f := fun x => (G.A ^ 2) u x * (G.A ^ 3) x z) (Ne.symm hne)).symm
        _ ≤ ∑ x : V d k, (G.A ^ 2) u x * (G.A ^ 3) x z :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hle1 := G.pow_le_one (l := 5) (by omega) u z
    omega
  rw [hx3_eq_y2] at hx3_arc
  have hloop : 1 ≤ G.A_tilde i₁ i₁ := by
    rw [← G.sum_orbSet_A_eq ((G.mem_orbSet_iff i₁ y₂).mp hy₂_orb)]
    exact le_trans hx3_arc
      (Finset.single_le_sum (f := fun y => G.A y₂ y) (fun _ _ => Nat.zero_le _) hy₃_orb)
  omega

end WalkConcatenation

end ExcessOne

end ARX2109

namespace ARX2109

open Matrix OMA.S_arxiv_2109_14488

/-!
# Minimal-`d` Automorphism Classification & Complete Elimination of `k ≥ 4`

Establishes:
1. Automorphism fixed-point subdigraph `FIX(φ)`: diregularity of degree `d'`, `|Fix(φ)| = M(d', k) + 1`,
   single-orbit structure for `d' = 0` (`|Fix| = 2`) and `d' = 1` (`|Fix| = k + 2`), and
   `ExcessOne d' k` subdigraph for `2 ≤ d'`.
2. Exact orbit-period characterization `G.orbSize i ∣ m ↔ ∀ u ∈ G.orbSet i, (G.oPerm ^ m) u = u`.
3. Minimal-`d` four-case orbit classification (Outlier-Regular, Type A, Type B1, Type B2).
4. Complete proof of `no_excessOne_ge_four`: no `(d, k; +1)`-digraph exists for any `d ≥ 2, k ≥ 4`.
-/

namespace ExcessOne

section Automorphisms

variable {d k : ℕ}

/-- A permutation `φ` of `V d k` is an automorphism of `G`. -/
def IsAut (G : ExcessOne d k) (φ : Equiv.Perm (V d k)) : Prop :=
  ∀ u v : V d k, G.A (φ u) (φ v) = G.A u v

lemma isAut_oPerm (G : ExcessOne d k) : G.IsAut G.oPerm := G.A_oPerm_iff

lemma isAut_oPerm_pow (G : ExcessOne d k) (m : ℕ) : G.IsAut (G.oPerm ^ m) := G.A_oPerm_pow m

lemma IsAut.mul {G : ExcessOne d k} {φ ψ : Equiv.Perm (V d k)} (hφ : G.IsAut φ) (hψ : G.IsAut ψ) :
    G.IsAut (φ * ψ) := fun u v => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hφ, hψ]

lemma IsAut.pow {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ) (m : ℕ) :
    G.IsAut (φ ^ m) := by
  induction m with
  | zero => intro u v; simp
  | succ m ih => rw [pow_succ']; exact hφ.mul ih

lemma IsAut.A_pow {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    (l : ℕ) (u v : V d k) :
    (G.A ^ l) (φ u) (φ v) = (G.A ^ l) u v := by
  induction l generalizing u v with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      have hiff : φ u = φ v ↔ u = v := φ.injective.eq_iff
      simp [hiff]
  | succ l ih =>
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp φ]
      congr 1; ext x
      rw [hφ, ih]

lemma IsAut.walkSum_eq {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    (u v : V d k) :
    G.walkSum (φ u) (φ v) = G.walkSum u v := by
  unfold walkSum
  apply Finset.sum_congr rfl
  intro l _
  exact hφ.A_pow l u v

lemma IsAut.comm_o {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ) (u : V d k) :
    φ (G.o u) = G.o (φ u) := by
  apply G.eq_o_of_walkSum_zero
  rw [hφ.walkSum_eq, G.walkSum_o]

lemma IsAut.comm_oPerm_symm {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    (u : V d k) :
    φ (G.oPerm.symm u) = G.oPerm.symm (φ u) := by
  apply G.oPerm.injective
  rw [Equiv.apply_symm_apply]
  change G.o (φ (G.oPerm.symm u)) = φ u
  rw [← hφ.comm_o, ← oPerm_apply, Equiv.apply_symm_apply]

/-- Fixed-point set of a permutation `φ`. -/
def fixSet (_G : ExcessOne d k) (φ : Equiv.Perm (V d k)) : Finset (V d k) :=
  Finset.univ.filter fun u => φ u = u

lemma mem_fixSet_iff (G : ExcessOne d k) (φ : Equiv.Perm (V d k)) (u : V d k) :
    u ∈ G.fixSet φ ↔ φ u = u := by
  simp [fixSet]

lemma IsAut.o_mem_fixSet {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    {u : V d k} (hu : u ∈ G.fixSet φ) : G.o u ∈ G.fixSet φ := by
  rw [G.mem_fixSet_iff] at hu ⊢
  rw [hφ.comm_o, hu]

lemma IsAut.oPerm_symm_mem_fixSet {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    {u : V d k} (hu : u ∈ G.fixSet φ) : G.oPerm.symm u ∈ G.fixSet φ := by
  rw [G.mem_fixSet_iff] at hu ⊢
  rw [hφ.comm_oPerm_symm, hu]

/-- Out-neighborhood of `u`. -/
def outN (G : ExcessOne d k) (u : V d k) : Finset (V d k) :=
  Finset.univ.filter fun x => G.A u x = 1

/-- In-neighborhood of `v`. -/
def inN (G : ExcessOne d k) (v : V d k) : Finset (V d k) :=
  Finset.univ.filter fun y => G.A y v = 1

lemma mem_outN_iff (G : ExcessOne d k) (u x : V d k) : x ∈ G.outN u ↔ G.A u x = 1 := by simp [outN]

lemma mem_inN_iff (G : ExcessOne d k) (v y : V d k) : y ∈ G.inN v ↔ G.A y v = 1 := by simp [inN]

lemma card_outN (G : ExcessOne d k) (u : V d k) : (G.outN u).card = d := by
  rw [outN, Finset.card_filter]
  trans (∑ x : V d k, G.A u x)
  · apply Finset.sum_congr rfl
    intro x _
    have hle := G.entry_le_one u x
    by_cases h1 : G.A u x = 1
    · simp [h1]
    · simp [h1]; omega
  · exact G.outDeg_eq u

lemma card_inN (G : ExcessOne d k) (v : V d k) : (G.inN v).card = d := by
  rw [inN, Finset.card_filter]
  trans (∑ x : V d k, G.A x v)
  · apply Finset.sum_congr rfl
    intro x _
    have hle := G.entry_le_one x v
    by_cases h1 : G.A x v = 1
    · simp [h1]
    · simp [h1]; omega
  · exact G.diregular v

/-- Adjacency matrix restricted to `G.fixSet φ`. -/
def A_fix (G : ExcessOne d k) (φ : Equiv.Perm (V d k)) :
    Matrix {u : V d k // u ∈ G.fixSet φ} {u : V d k // u ∈ G.fixSet φ} ℕ :=
  Matrix.of fun u v => G.A u.1 v.1

lemma A_fix_pow_le (G : ExcessOne d k) (φ : Equiv.Perm (V d k)) (l : ℕ)
    (u v : {x : V d k // x ∈ G.fixSet φ}) :
    (G.A_fix φ ^ l) u v ≤ (G.A ^ l) u.1 v.1 := by
  induction l generalizing u v with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases h : u = v
      · subst h; simp
      · have h' : u.1 ≠ v.1 := fun heq => h (Subtype.ext heq)
        simp [h, h']
  | succ l ih =>
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ x : {x : V d k // x ∈ G.fixSet φ}, G.A u.1 x.1 * (G.A_fix φ ^ l) x v
          ≤ ∑ x : {x : V d k // x ∈ G.fixSet φ}, G.A u.1 x.1 * (G.A ^ l) x.1 v.1 :=
              Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (ih x v)
        _ = ∑ x ∈ G.fixSet φ, G.A u.1 x * (G.A ^ l) x v.1 := by
              rw [Finset.sum_coe_sort (G.fixSet φ) (fun x => G.A u.1 x * (G.A ^ l) x v.1)]
        _ ≤ ∑ x : V d k, G.A u.1 x * (G.A ^ l) x v.1 :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma IsAut.A_fix_pow_eq {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    {l : ℕ} (hl : l ≤ k) (u v : {x : V d k // x ∈ G.fixSet φ}) :
    (G.A_fix φ ^ l) u v = (G.A ^ l) u.1 v.1 := by
  induction l generalizing u v with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      by_cases h : u = v
      · subst h; simp
      · have h' : u.1 ≠ v.1 := fun heq => h (Subtype.ext heq)
        simp [h, h']
  | succ l ih =>
      have hle := G.A_fix_pow_le φ (l + 1) u v
      have hpow_le := G.pow_le_one hl u.1 v.1
      by_cases h0 : (G.A ^ (l + 1)) u.1 v.1 = 0
      · omega
      · have h1 : (G.A ^ (l + 1)) u.1 v.1 = 1 := by omega
        have hmul : ∑ x : V d k, G.A u.1 x * (G.A ^ l) x v.1 = 1 := by
          simpa [pow_succ', Matrix.mul_apply] using h1
        have hex : ∃ x : V d k, G.A u.1 x = 1 ∧ (G.A ^ l) x v.1 = 1 := by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ x : V d k, G.A u.1 x * (G.A ^ l) x v.1 = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            have ha := G.entry_le_one u.1 x
            have hb := G.pow_le_one (l := l) (by omega) x v.1
            by_cases hax : G.A u.1 x = 1
            · have hbx : (G.A ^ l) x v.1 ≠ 1 := hnone x hax
              have hbx0 : (G.A ^ l) x v.1 = 0 := by omega
              rw [hbx0, mul_zero]
            · have hax0 : G.A u.1 x = 0 := by omega
              rw [hax0, zero_mul]
          omega
        obtain ⟨x, hux, hxv⟩ := hex
        have hx_fix : x ∈ G.fixSet φ := by
          rw [G.mem_fixSet_iff]
          by_contra hne
          have hu_fix : φ u.1 = u.1 := (G.mem_fixSet_iff φ u.1).mp u.2
          have hv_fix : φ v.1 = v.1 := (G.mem_fixSet_iff φ v.1).mp v.2
          have hux' : G.A u.1 (φ x) = 1 := by rw [← hu_fix, hφ, hux]
          have hxv' : (G.A ^ l) (φ x) v.1 = 1 := by rw [← hv_fix, hφ.A_pow l, hxv]
          have hge2 : 2 ≤ ∑ y : V d k, G.A u.1 y * (G.A ^ l) y v.1 := by
            calc 2 = G.A u.1 x * (G.A ^ l) x v.1 + G.A u.1 (φ x) * (G.A ^ l) (φ x) v.1 := by
                    rw [hux, hxv, hux', hxv']
              _ = ∑ y ∈ ({x, φ x} : Finset (V d k)), G.A u.1 y * (G.A ^ l) y v.1 :=
                    (Finset.sum_pair (f := fun y => G.A u.1 y * (G.A ^ l) y v.1) (Ne.symm hne)).symm
              _ ≤ ∑ y : V d k, G.A u.1 y * (G.A ^ l) y v.1 :=
                    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
        have hge1 : 1 ≤ (G.A_fix φ ^ (l + 1)) u v := by
          rw [pow_succ', Matrix.mul_apply]
          have hterm : G.A_fix φ u ⟨x, hx_fix⟩ * (G.A_fix φ ^ l) ⟨x, hx_fix⟩ v = 1 := by
            rw [ih (by omega) ⟨x, hx_fix⟩ v]
            change G.A u.1 x * (G.A ^ l) x v.1 = 1
            rw [hux, hxv, mul_one]
          calc 1 = G.A_fix φ u ⟨x, hx_fix⟩ * (G.A_fix φ ^ l) ⟨x, hx_fix⟩ v := hterm.symm
            _ ≤ ∑ y : {y : V d k // y ∈ G.fixSet φ}, G.A_fix φ u y * (G.A_fix φ ^ l) y v :=
                Finset.single_le_sum (f := fun y => G.A_fix φ u y * (G.A_fix φ ^ l) y v)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega

/-- Unique penultimate vertex on the `≤ k`-walk from `x` to `v` when `x ≠ v` and `x ≠ o⁻¹ v`. -/
private lemma existsUnique_penult (G : ExcessOne d k) {x v : V d k}
    (hne1 : x ≠ v) (hne2 : x ≠ G.oPerm.symm v) :
    ∃! y : V d k, ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ (G.A ^ (l - 1)) x y = 1 ∧ G.A y v = 1 := by
  have hvo : v ≠ G.o x := by
    intro h
    apply hne2
    apply G.oPerm.injective
    rw [Equiv.apply_symm_apply, oPerm_apply, h]
  have hws : G.walkSum x v = 1 := by
    rw [G.walkSum_eq_ite, if_neg hvo]
  have hex_l : ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ (G.A ^ l) x v = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : G.walkSum x v = 0 := by
      unfold walkSum
      apply Finset.sum_eq_zero
      intro l hl
      have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
      by_cases hl0 : l = 0
      · subst hl0; simp [hne1]
      · have hle := G.pow_le_one hlk x v
        have hne := hnone l (by omega) hlk
        omega
    omega
  obtain ⟨l₀, hl₀1, hl₀k, hwalk⟩ := hex_l
  have hmul : ∑ y : V d k, (G.A ^ (l₀ - 1)) x y * G.A y v = 1 := by
    have hsplit : l₀ = (l₀ - 1) + 1 := by omega
    conv_lhs at hwalk => rw [hsplit, pow_succ, Matrix.mul_apply]
    exact hwalk
  have hex_y : ∃ y : V d k, (G.A ^ (l₀ - 1)) x y = 1 ∧ G.A y v = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ y : V d k, (G.A ^ (l₀ - 1)) x y * G.A y v = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      have ha := G.pow_le_one (l := l₀ - 1) (by omega) x y
      have hb := G.entry_le_one y v
      by_cases h1 : (G.A ^ (l₀ - 1)) x y = 1
      · have h2 : G.A y v = 0 := by have := hnone y h1; omega
        rw [h2, mul_zero]
      · have h0 : (G.A ^ (l₀ - 1)) x y = 0 := by omega
        rw [h0, zero_mul]
    omega
  obtain ⟨y₀, hy₀a, hy₀b⟩ := hex_y
  refine ⟨y₀, ⟨l₀, hl₀1, hl₀k, hy₀a, hy₀b⟩, ?_⟩
  intro y ⟨l, hl1, hlk, hya, hyb⟩
  have hll : l = l₀ := by
    by_contra hne_l
    have hge1 : 1 ≤ (G.A ^ l) x v := by
      have hsplit : l = (l - 1) + 1 := by omega
      rw [hsplit, pow_succ, Matrix.mul_apply]
      calc 1 = (G.A ^ (l - 1)) x y * G.A y v := by rw [hya, hyb, mul_one]
        _ ≤ ∑ z : V d k, (G.A ^ (l - 1)) x z * G.A z v :=
            Finset.single_le_sum (f := fun z => (G.A ^ (l - 1)) x z * G.A z v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    have hsub : ({l, l₀} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hge2 : 2 ≤ G.walkSum x v := by
      unfold walkSum
      calc 2 ≤ (G.A ^ l) x v + (G.A ^ l₀) x v := by omega
        _ = ∑ m ∈ ({l, l₀} : Finset ℕ), (G.A ^ m) x v :=
              (Finset.sum_pair (f := fun m => (G.A ^ m) x v) hne_l).symm
        _ ≤ ∑ m ∈ Finset.range (k + 1), (G.A ^ m) x v :=
              Finset.sum_le_sum_of_subset hsub
    omega
  subst hll
  by_contra hne_y
  have hge2 : 2 ≤ ∑ z : V d k, (G.A ^ (l - 1)) x z * G.A z v := by
    calc 2 = (G.A ^ (l - 1)) x y * G.A y v + (G.A ^ (l - 1)) x y₀ * G.A y₀ v := by
            rw [hya, hyb, hy₀a, hy₀b]
      _ = ∑ z ∈ ({y, y₀} : Finset (V d k)), (G.A ^ (l - 1)) x z * G.A z v :=
            (Finset.sum_pair (f := fun z => (G.A ^ (l - 1)) x z * G.A z v) hne_y).symm
      _ ≤ ∑ z : V d k, (G.A ^ (l - 1)) x z * G.A z v :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Explicit injection `N^+(u) ∩ Fix(φ) → N^-(v) ∩ Fix(φ)` for any `u, v ∈ Fix(φ)`. -/
lemma IsAut.card_outN_inter_fixSet_le {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    {u v : V d k} (hu : u ∈ G.fixSet φ) (hv : v ∈ G.fixSet φ) :
    (G.outN u ∩ G.fixSet φ).card ≤ (G.inN v ∩ G.fixSet φ).card := by
  classical
  let f : V d k → V d k := fun x =>
    if h1 : x = v then u
    else if h2 : x = G.oPerm.symm v then G.o u
    else Classical.choose (G.existsUnique_penult h1 h2)
  have hf_spec : ∀ x, ∀ (h1 : x ≠ v) (h2 : x ≠ G.oPerm.symm v),
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ (G.A ^ (l - 1)) x (f x) = 1 ∧ G.A (f x) v = 1 := by
    intro x h1 h2
    have hfeq : f x = Classical.choose (G.existsUnique_penult h1 h2) := by
      simp [f, h1, h2]
    rw [hfeq]
    exact (Classical.choose_spec (G.existsUnique_penult h1 h2)).1
  have hmaps : Set.MapsTo f (G.outN u ∩ G.fixSet φ : Finset (V d k))
      (G.inN v ∩ G.fixSet φ : Finset (V d k)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_inter, G.mem_outN_iff] at hx
    rcases hx with ⟨hux, hxf⟩
    rw [Finset.mem_coe, Finset.mem_inter, G.mem_inN_iff]
    by_cases h1 : x = v
    · subst h1
      simp only [f, ↓reduceDIte]
      exact ⟨hux, hu⟩
    · by_cases h2 : x = G.oPerm.symm v
      · subst h2
        simp only [f, h1, ↓reduceDIte]
        refine ⟨?_, hφ.o_mem_fixSet hu⟩
        have hAv := G.A_o_o u (G.oPerm.symm v)
        have ho_inv : G.o (G.oPerm.symm v) = v := G.oPerm.apply_symm_apply v
        rw [ho_inv] at hAv
        rwa [hAv]
      · obtain ⟨l, hl1, hlk, hxy, hyv⟩ := hf_spec x h1 h2
        refine ⟨hyv, ?_⟩
        rw [G.mem_fixSet_iff]
        have hx_eq : φ x = x := (G.mem_fixSet_iff φ x).mp hxf
        have hv_eq : φ v = v := (G.mem_fixSet_iff φ v).mp hv
        have huniq := (Classical.choose_spec (G.existsUnique_penult h1 h2)).2
        set y₀ := Classical.choose (G.existsUnique_penult h1 h2) with hy₀_def
        have hfeq : f x = y₀ := by simp [f, h1, h2, hy₀_def]
        rw [hfeq] at hxy hyv ⊢
        apply huniq (φ y₀)
        refine ⟨l, hl1, hlk, ?_, ?_⟩
        · calc (G.A ^ (l - 1)) x (φ y₀)
              = (G.A ^ (l - 1)) (φ x) (φ y₀) := by rw [hx_eq]
            _ = (G.A ^ (l - 1)) x y₀ := hφ.A_pow (l - 1) x y₀
            _ = 1 := hxy
        · calc G.A (φ y₀) v
              = G.A (φ y₀) (φ v) := by rw [hv_eq]
            _ = G.A y₀ v := hφ y₀ v
            _ = 1 := hyv
  have hinj : Set.InjOn f (G.outN u ∩ G.fixSet φ : Finset (V d k)) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    rw [Finset.mem_coe, Finset.mem_inter, G.mem_outN_iff] at hx₁ hx₂
    rcases hx₁ with ⟨hux₁, _⟩
    rcases hx₂ with ⟨hux₂, _⟩
    have hcase3_ne_u : ∀ x, G.A u x = 1 → ∀ (h1 : x ≠ v) (h2 : x ≠ G.oPerm.symm v), f x ≠ u := by
      intro x hux h1 h2 heq
      obtain ⟨l, hl1, hlk, hxy, _⟩ := hf_spec x h1 h2
      rw [heq] at hxy
      have hge1 : 1 ≤ (G.A ^ l) u u := by
        have hsplit : l = 1 + (l - 1) := by omega
        rw [hsplit, pow_add, pow_one, Matrix.mul_apply]
        calc 1 = G.A u x * (G.A ^ (l - 1)) x u := by rw [hux, hxy, mul_one]
          _ ≤ ∑ z : V d k, G.A u z * (G.A ^ (l - 1)) z u :=
              Finset.single_le_sum (f := fun z => G.A u z * (G.A ^ (l - 1)) z u)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      have h0 := G.diag_pow_zero hl1 hlk u
      omega
    have hcase3_ne_ou : ∀ x, G.A u x = 1 → ∀ (h1 : x ≠ v) (h2 : x ≠ G.oPerm.symm v), f x ≠ G.o u := by
      intro x hux h1 h2 heq
      obtain ⟨l, hl1, hlk, hxy, _⟩ := hf_spec x h1 h2
      rw [heq] at hxy
      have hge1 : 1 ≤ (G.A ^ l) u (G.o u) := by
        have hsplit : l = 1 + (l - 1) := by omega
        rw [hsplit, pow_add, pow_one, Matrix.mul_apply]
        calc 1 = G.A u x * (G.A ^ (l - 1)) x (G.o u) := by rw [hux, hxy, mul_one]
          _ ≤ ∑ z : V d k, G.A u z * (G.A ^ (l - 1)) z (G.o u) :=
              Finset.single_le_sum (f := fun z => G.A u z * (G.A ^ (l - 1)) z (G.o u))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      have hws0 := G.walkSum_o u
      have hle : (G.A ^ l) u (G.o u) ≤ G.walkSum u (G.o u) :=
        Finset.single_le_sum (f := fun m => (G.A ^ m) u (G.o u))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      omega
    have hne_ov : G.oPerm.symm v ≠ v := fun h =>
      G.oPerm_ne_self v (by have := congrArg G.oPerm h; simpa using this.symm)
    by_cases h11 : x₁ = v
    · have hf1 : f x₁ = u := by simp [f, h11]
      rw [hf1] at hfeq
      by_cases h21 : x₂ = v
      · exact h11.trans h21.symm
      · by_cases h22 : x₂ = G.oPerm.symm v
        · have hf2 : f x₂ = G.o u := by simp [f, h22, hne_ov]
          rw [hf2] at hfeq
          exact absurd hfeq.symm (G.o_ne_self u)
        · exact absurd hfeq.symm (hcase3_ne_u x₂ hux₂ h21 h22)
    · by_cases h12 : x₁ = G.oPerm.symm v
      · have hf1 : f x₁ = G.o u := by simp [f, h12, hne_ov]
        rw [hf1] at hfeq
        by_cases h21 : x₂ = v
        · have hf2 : f x₂ = u := by simp [f, h21]
          rw [hf2] at hfeq
          exact absurd hfeq (G.o_ne_self u)
        · by_cases h22 : x₂ = G.oPerm.symm v
          · exact h12.trans h22.symm
          · exact absurd hfeq.symm (hcase3_ne_ou x₂ hux₂ h21 h22)
      · by_cases h21 : x₂ = v
        · have hf2 : f x₂ = u := by simp [f, h21]
          rw [hf2] at hfeq
          exact absurd hfeq (hcase3_ne_u x₁ hux₁ h11 h12)
        · by_cases h22 : x₂ = G.oPerm.symm v
          · have hf2 : f x₂ = G.o u := by simp [f, h22, hne_ov]
            rw [hf2] at hfeq
            exact absurd hfeq (hcase3_ne_ou x₁ hux₁ h11 h12)
          · by_contra hne
            obtain ⟨l₁, hl₁1, hl₁k, hxy₁, _⟩ := hf_spec x₁ h11 h12
            obtain ⟨l₂, hl₂1, hl₂k, hxy₂, _⟩ := hf_spec x₂ h21 h22
            rw [← hfeq] at hxy₂
            let y : V d k := f x₁
            by_cases hll : l₁ = l₂
            · subst hll
              have hsplit : l₁ = 1 + (l₁ - 1) := by omega
              have hge2 : 2 ≤ (G.A ^ l₁) u y := by
                rw [hsplit, pow_add, pow_one, Matrix.mul_apply]
                calc 2 = G.A u x₁ * (G.A ^ (l₁ - 1)) x₁ y + G.A u x₂ * (G.A ^ (l₁ - 1)) x₂ y := by
                        rw [hux₁, hxy₁, hux₂, hxy₂]
                  _ = ∑ z ∈ ({x₁, x₂} : Finset (V d k)), G.A u z * (G.A ^ (l₁ - 1)) z y :=
                        (Finset.sum_pair (f := fun z => G.A u z * (G.A ^ (l₁ - 1)) z y) hne).symm
                  _ ≤ ∑ z : V d k, G.A u z * (G.A ^ (l₁ - 1)) z y :=
                        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              have hle1 := G.pow_le_one hl₁k u y
              omega
            · have h1_ge : 1 ≤ (G.A ^ l₁) u y := by
                have hsplit : l₁ = 1 + (l₁ - 1) := by omega
                rw [hsplit, pow_add, pow_one, Matrix.mul_apply]
                calc 1 = G.A u x₁ * (G.A ^ (l₁ - 1)) x₁ y := by rw [hux₁, hxy₁, mul_one]
                  _ ≤ ∑ z : V d k, G.A u z * (G.A ^ (l₁ - 1)) z y :=
                      Finset.single_le_sum (f := fun z => G.A u z * (G.A ^ (l₁ - 1)) z y)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₁)
              have h2_ge : 1 ≤ (G.A ^ l₂) u y := by
                have hsplit : l₂ = 1 + (l₂ - 1) := by omega
                rw [hsplit, pow_add, pow_one, Matrix.mul_apply]
                calc 1 = G.A u x₂ * (G.A ^ (l₂ - 1)) x₂ y := by rw [hux₂, hxy₂, mul_one]
                  _ ≤ ∑ z : V d k, G.A u z * (G.A ^ (l₂ - 1)) z y :=
                      Finset.single_le_sum (f := fun z => G.A u z * (G.A ^ (l₂ - 1)) z y)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₂)
              have hsub : ({l₁, l₂} : Finset ℕ) ⊆ Finset.range (k + 1) := by
                intro m hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
              have hge2 : 2 ≤ G.walkSum u y := by
                unfold walkSum
                calc 2 ≤ (G.A ^ l₁) u y + (G.A ^ l₂) u y := by omega
                  _ = ∑ m ∈ ({l₁, l₂} : Finset ℕ), (G.A ^ m) u y :=
                        (Finset.sum_pair (f := fun m => (G.A ^ m) u y) hll).symm
                  _ ≤ ∑ m ∈ Finset.range (k + 1), (G.A ^ m) u y :=
                        Finset.sum_le_sum_of_subset hsub
              have hle1 := G.walkSum_le_one u y
              omega
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- Every nonempty automorphism fixed-point set `FIX(φ)` is `d'`-diregular of size `M(d', k) + 1`. -/
theorem IsAut.fixSet_structure {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    (hne : (G.fixSet φ).Nonempty) :
    ∃ d' : ℕ,
      d' ≤ d ∧
      (∀ u ∈ G.fixSet φ, (G.outN u ∩ G.fixSet φ).card = d') ∧
      (∀ v ∈ G.fixSet φ, (G.inN v ∩ G.fixSet φ).card = d') ∧
      (G.fixSet φ).card = moore d' k + 1 := by
  let F := G.fixSet φ
  have hmax_ex : ∃ u₀ ∈ F, ∀ u ∈ F, (G.outN u ∩ F).card ≤ (G.outN u₀ ∩ F).card :=
    Finset.exists_max_image F (fun u => (G.outN u ∩ F).card) hne
  obtain ⟨u₀, hu₀, hmax⟩ := hmax_ex
  let d' : ℕ := (G.outN u₀ ∩ F).card
  have hd'_le_d : d' ≤ d := by
    calc d' = (G.outN u₀ ∩ F).card := rfl
      _ ≤ (G.outN u₀).card := Finset.card_le_card Finset.inter_subset_left
      _ = d := G.card_outN u₀
  have hin_ge : ∀ v ∈ F, d' ≤ (G.inN v ∩ F).card := fun v hv =>
    hφ.card_outN_inter_fixSet_le hu₀ hv
  have hsum_eq : ∑ u ∈ F, (G.outN u ∩ F).card = ∑ v ∈ F, (G.inN v ∩ F).card := by
    have h1 : ∀ u ∈ F, (G.outN u ∩ F).card = ∑ v ∈ F, G.A u v := by
      intro u _
      have hfilt : G.outN u ∩ F = F.filter (fun v => G.A u v = 1) := by
        ext v; simp [G.mem_outN_iff, and_comm]
      rw [hfilt, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro v _
      have hle := G.entry_le_one u v
      by_cases h : G.A u v = 1
      · simp [h]
      · simp [h]; omega
    have h2 : ∀ v ∈ F, (G.inN v ∩ F).card = ∑ u ∈ F, G.A u v := by
      intro v _
      have hfilt : G.inN v ∩ F = F.filter (fun u => G.A u v = 1) := by
        ext u; simp [G.mem_inN_iff, and_comm]
      rw [hfilt, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro u _
      have hle := G.entry_le_one u v
      by_cases h : G.A u v = 1
      · simp [h]
      · simp [h]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hout_eq : ∀ u ∈ F, (G.outN u ∩ F).card = d' := by
    intro u hu
    have hle_sum : ∑ x ∈ F, (G.outN x ∩ F).card ≤ ∑ _x ∈ F, d' :=
      Finset.sum_le_sum fun x hx => hmax x hx
    have hge_sum : ∑ _v ∈ F, d' ≤ ∑ v ∈ F, (G.inN v ∩ F).card :=
      Finset.sum_le_sum fun v hv => hin_ge v hv
    have heq_sum : ∑ x ∈ F, (G.outN x ∩ F).card = ∑ _x ∈ F, d' := by omega
    by_contra hne_u
    have hlt : (G.outN u ∩ F).card < d' := lt_of_le_of_ne (hmax u hu) hne_u
    have hstrict : ∑ x ∈ F, (G.outN x ∩ F).card < ∑ _x ∈ F, d' :=
      Finset.sum_lt_sum (fun x hx => hmax x hx) ⟨u, hu, hlt⟩
    omega
  have hin_eq : ∀ v ∈ F, (G.inN v ∩ F).card = d' := by
    intro v hv
    have hle_sum : ∑ x ∈ F, (G.outN x ∩ F).card = ∑ _x ∈ F, d' := by
      rw [Finset.sum_congr rfl fun x hx => hout_eq x hx]
    have hge_sum : ∑ _y ∈ F, d' ≤ ∑ y ∈ F, (G.inN y ∩ F).card :=
      Finset.sum_le_sum fun y hy => hin_ge y hy
    by_contra hne_v
    have hlt : d' < (G.inN v ∩ F).card := lt_of_le_of_ne (hin_ge v hv) (Ne.symm hne_v)
    have hstrict : ∑ _y ∈ F, d' < ∑ y ∈ F, (G.inN y ∩ F).card :=
      Finset.sum_lt_sum (fun y hy => hin_ge y hy) ⟨v, hv, hlt⟩
    omega
  -- Compute `F.card = moore d' k + 1` via row sums of `G.A_fix φ ^ l`
  have hrow_fix : ∀ l : ℕ, ∀ u : {x : V d k // x ∈ F},
      ∑ v : {x : V d k // x ∈ F}, (G.A_fix φ ^ l) u v = d' ^ l := by
    intro l
    induction l with
    | zero => intro u; simp [Matrix.one_apply]
    | succ l ih =>
        intro u
        have h1 : ∑ v : {x : V d k // x ∈ F}, G.A_fix φ u v = d' := by
          rw [← hout_eq u.1 u.2]
          have hfilt : G.outN u.1 ∩ F = F.filter (fun v => G.A u.1 v = 1) := by
            ext v; simp [G.mem_outN_iff, and_comm]
          rw [hfilt, Finset.card_filter, ← Finset.sum_coe_sort F (fun v => if G.A u.1 v = 1 then 1 else 0)]
          apply Finset.sum_congr rfl
          intro v _
          change G.A u.1 v.1 = if G.A u.1 v.1 = 1 then 1 else 0
          have hle := G.entry_le_one u.1 v.1
          by_cases h : G.A u.1 v.1 = 1
          · simp [h]
          · simp [h]; omega
        calc ∑ v, (G.A_fix φ ^ (l + 1)) u v
            = ∑ v, ∑ x, G.A_fix φ u x * (G.A_fix φ ^ l) x v := by
                apply Finset.sum_congr rfl; intro v _; rw [pow_succ', Matrix.mul_apply]
          _ = ∑ x, ∑ v, G.A_fix φ u x * (G.A_fix φ ^ l) x v := Finset.sum_comm
          _ = ∑ x, G.A_fix φ u x * ∑ v, (G.A_fix φ ^ l) x v := by
                apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = ∑ x, G.A_fix φ u x * d' ^ l := by
                apply Finset.sum_congr rfl; intro x _; rw [ih x]
          _ = (∑ x, G.A_fix φ u x) * d' ^ l := by rw [← Finset.sum_mul]
          _ = d' ^ (l + 1) := by rw [h1, pow_succ']
  have hcard_F : F.card = moore d' k + 1 := by
    let u₁ : {x : V d k // x ∈ F} := ⟨u₀, hu₀⟩
    have hsum1 : ∑ v : {x : V d k // x ∈ F}, ∑ l ∈ Finset.range (k + 1), (G.A_fix φ ^ l) u₁ v =
        moore d' k := by
      rw [Finset.sum_comm]
      unfold moore
      apply Finset.sum_congr rfl
      intro l _
      exact hrow_fix l u₁
    have hsum2 : ∑ v : {x : V d k // x ∈ F}, ∑ l ∈ Finset.range (k + 1), (G.A_fix φ ^ l) u₁ v =
        F.card - 1 := by
      have hterm : ∀ v : {x : V d k // x ∈ F},
          ∑ l ∈ Finset.range (k + 1), (G.A_fix φ ^ l) u₁ v = if v.1 = G.o u₀ then 0 else 1 := by
        intro v
        have heq : ∑ l ∈ Finset.range (k + 1), (G.A_fix φ ^ l) u₁ v = G.walkSum u₀ v.1 := by
          unfold walkSum
          apply Finset.sum_congr rfl
          intro l hl
          exact hφ.A_fix_pow_eq (by have := Finset.mem_range.mp hl; omega) u₁ v
        rw [heq, G.walkSum_eq_ite]
      rw [Finset.sum_congr rfl fun v _ => hterm v]
      rw [Finset.sum_coe_sort F (fun v => if v = G.o u₀ then 0 else 1)]
      have hou : G.o u₀ ∈ F := hφ.o_mem_fixSet hu₀
      have hadd : (∑ v ∈ F, if v = G.o u₀ then 0 else 1) + 1 = F.card := by
        rw [← Finset.sum_erase_add _ _ hou]
        simp only [↓reduceIte, add_zero]
        have h1 : ∑ v ∈ F.erase (G.o u₀), (if v = G.o u₀ then 0 else 1) = (F.erase (G.o u₀)).card := by
          rw [Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl
          intro v hv
          have hne_v := (Finset.mem_erase.mp hv).1
          simp [hne_v]
        rw [h1, Finset.card_erase_add_one hou]
      omega
    have hFpos : 1 ≤ F.card := Finset.card_pos.mpr hne
    omega
  exact ⟨d', hd'_le_d, hout_eq, hin_eq, hcard_F⟩

/-- If `d' ≥ 2` in `FIX(φ)`, then `FIX(φ)` yields an `ExcessOne d' k`. -/
lemma IsAut.excessOne_of_fixSet {G : ExcessOne d k} {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ)
    {d' : ℕ}
    (hd'2 : 2 ≤ d')
    (hout : ∀ u ∈ G.fixSet φ, (G.outN u ∩ G.fixSet φ).card = d')
    (hcard : (G.fixSet φ).card = moore d' k + 1) :
    Nonempty (ExcessOne d' k) := by
  let F := G.fixSet φ
  let e : {x : V d k // x ∈ F} ≃ Fin (moore d' k + 1) :=
    Fintype.equivFinOfCardEq (by simp [F, hcard])
  let B : Matrix (Fin (moore d' k + 1)) (Fin (moore d' k + 1)) ℕ :=
    Matrix.of fun i j => G.A_fix φ (e.symm i) (e.symm j)
  have hBpow : ∀ l : ℕ, ∀ i j, (B ^ l) i j = (G.A_fix φ ^ l) (e.symm i) (e.symm j) := by
    intro l
    induction l with
    | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply]
        have hiff : e.symm i = e.symm j ↔ i = j := e.symm.injective.eq_iff
        simp [hiff]
    | succ l ih =>
        intro i j
        rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
        rw [← Equiv.sum_comp e.symm]
        apply Finset.sum_congr rfl
        intro x _
        rw [ih]
        rfl
  refine ⟨⟨hd'2, G.hk, B, ?_, ?_⟩⟩
  · intro i
    have hsum : ∑ j : Fin (moore d' k + 1), B i j = d' := by
      rw [← Equiv.sum_comp e]
      have h1 : ∑ x : {x : V d k // x ∈ F}, G.A_fix φ (e.symm i) x = (G.outN (e.symm i).1 ∩ F).card := by
        have hfilt : G.outN (e.symm i).1 ∩ F = F.filter (fun v => G.A (e.symm i).1 v = 1) := by
          ext v; simp [G.mem_outN_iff, and_comm]
        rw [hfilt, Finset.card_filter,
          ← Finset.sum_coe_sort F (fun v => if G.A (e.symm i).1 v = 1 then 1 else 0)]
        apply Finset.sum_congr rfl
        intro x _
        change G.A (e.symm i).1 x.1 = if G.A (e.symm i).1 x.1 = 1 then 1 else 0
        have hle := G.entry_le_one (e.symm i).1 x.1
        by_cases h : G.A (e.symm i).1 x.1 = 1
        · simp [h]
        · simp [h]; omega
      rw [show (∑ x, B i (e x)) = ∑ x, G.A_fix φ (e.symm i) x by
        apply Finset.sum_congr rfl; intro x _; simp [B]]
      rw [h1, hout (e.symm i).1 (e.symm i).2]
    omega
  · intro i j
    have hsum : ∑ l ∈ Finset.range (k + 1), (B ^ l) i j = G.walkSum (e.symm i).1 (e.symm j).1 := by
      unfold walkSum
      apply Finset.sum_congr rfl
      intro l hl
      rw [hBpow l i j, hφ.A_fix_pow_eq (by have := Finset.mem_range.mp hl; omega)]
    rw [hsum]
    exact G.walkSum_le_one _ _

/-- When `d' = 0` (`|Fix(φ)| = 2`), `Fix(φ)` is a single `oPerm`-orbit of size `2`. -/
lemma IsAut.fixSet_eq_orbSet_of_d'_zero {G : ExcessOne d k} {φ : Equiv.Perm (V d k)}
    (hφ : G.IsAut φ)
    (hne : (G.fixSet φ).Nonempty) (hcard : (G.fixSet φ).card = 2) :
    ∃ i : Fin G.numOrbits, G.fixSet φ = G.orbSet i ∧ G.orbSize i = 2 := by
  obtain ⟨u, hu⟩ := hne
  let i := G.orbOf u
  have hou : G.o u ∈ G.fixSet φ := hφ.o_mem_fixSet hu
  have hne_ou : u ≠ G.o u := (G.o_ne_self u).symm
  have hpair_sub : ({u, G.o u} : Finset (V d k)) ⊆ G.fixSet φ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hF_eq_pair : G.fixSet φ = {u, G.o u} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hcard, Finset.card_pair hne_ou])).symm
  have hsub_orb : G.fixSet φ ⊆ G.orbSet i := by
    intro x hx
    rw [hF_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_orbSet_iff]
    rcases hx with rfl | rfl
    · rfl
    · exact G.orbOf_o u
  -- Also `G.o (G.o u) ∈ G.fixSet φ`, so `G.o (G.o u) = u`, hence `G.orbSet i ⊆ G.fixSet φ`!
  have hoo_mem : G.o (G.o u) ∈ G.fixSet φ := hφ.o_mem_fixSet hou
  rw [hF_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hoo_mem
  have hoo : G.o (G.o u) = u := hoo_mem.resolve_right (G.o_ne_self (G.o u))
  have horb_sub : G.orbSet i ⊆ G.fixSet φ := by
    intro x hx
    have hox : G.orbOf u = G.orbOf x := ((G.mem_orbSet_iff i x).mp hx).symm
    obtain ⟨m, hm⟩ := G.exists_nat_pow_of_orbOf_eq hox
    have hpow_mem : ∀ n : ℕ, (G.oPerm ^ n) u ∈ G.fixSet φ := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, oPerm_apply]
          exact hφ.o_mem_fixSet ih
    rw [← hm]
    exact hpow_mem m
  have heq : G.fixSet φ = G.orbSet i := Finset.Subset.antisymm hsub_orb horb_sub
  exact ⟨i, heq, by unfold orbSize; rw [← heq, hcard]⟩

/-- When `d' = 1` (`|Fix(φ)| = k + 2`), `Fix(φ)` is a single `oPerm`-orbit of size `k + 2`. -/
lemma IsAut.fixSet_eq_orbSet_of_d'_one {G : ExcessOne d k} {φ : Equiv.Perm (V d k)}
    (hφ : G.IsAut φ)
    (hne : (G.fixSet φ).Nonempty)
    (hout : ∀ u ∈ G.fixSet φ, (G.outN u ∩ G.fixSet φ).card = 1)
    (hin : ∀ v ∈ G.fixSet φ, (G.inN v ∩ G.fixSet φ).card = 1)
    (hcard : (G.fixSet φ).card = k + 2) :
    ∃ i : Fin G.numOrbits, G.fixSet φ = G.orbSet i ∧ G.orbSize i = k + 2 := by
  classical
  let F := G.fixSet φ
  -- Every `u ∈ F` has a unique out-neighbor `σ u ∈ F`
  have hex_σ : ∀ u : {x : V d k // x ∈ F}, ∃! v : {x : V d k // x ∈ F}, G.A u.1 v.1 = 1 := by
    intro u
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hout u.1 u.2)
    have hw_mem : w ∈ G.outN u.1 ∩ F := by rw [hw]; exact Finset.mem_singleton_self w
    rw [Finset.mem_inter, G.mem_outN_iff] at hw_mem
    refine ⟨⟨w, hw_mem.2⟩, hw_mem.1, ?_⟩
    intro y hy
    have hy_mem : y.1 ∈ G.outN u.1 ∩ F := Finset.mem_inter.mpr ⟨(G.mem_outN_iff _ _).mpr hy, y.2⟩
    rw [hw, Finset.mem_singleton] at hy_mem
    exact Subtype.ext hy_mem
  let σfun : {x : V d k // x ∈ F} → {x : V d k // x ∈ F} := fun u => Classical.choose (hex_σ u)
  have hσ_arc : ∀ u, G.A u.1 (σfun u).1 = 1 := fun u => (Classical.choose_spec (hex_σ u)).1
  have hσ_uniq : ∀ u v, G.A u.1 v.1 = 1 → v = σfun u := fun u v h =>
    (Classical.choose_spec (hex_σ u)).2 v h
  have hσ_inj : Function.Injective σfun := by
    intro u₁ u₂ h
    let v := σfun u₁
    have h1 : u₁.1 ∈ G.inN v.1 ∩ F := Finset.mem_inter.mpr ⟨(G.mem_inN_iff _ _).mpr (hσ_arc u₁), u₁.2⟩
    have h2 : u₂.1 ∈ G.inN v.1 ∩ F := by
      refine Finset.mem_inter.mpr ⟨(G.mem_inN_iff _ _).mpr ?_, u₂.2⟩
      change G.A u₂.1 (σfun u₁).1 = 1
      rw [h]
      exact hσ_arc u₂
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hin v.1 v.2)
    rw [hw, Finset.mem_singleton] at h1 h2
    exact Subtype.ext (h1.trans h2.symm)
  let σ : Equiv.Perm {x : V d k // x ∈ F} :=
    Equiv.ofBijective σfun ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
  have hσ_pow : ∀ l : ℕ, ∀ u v : {x : V d k // x ∈ F},
      (G.A_fix φ ^ l) u v = if (σ ^ l) u = v then 1 else 0 := by
    intro l
    induction l with
    | zero => intro u v; simp [Matrix.one_apply]
    | succ l ih =>
        intro u v
        rw [pow_succ', Matrix.mul_apply]
        have hstep : ∀ x : {x : V d k // x ∈ F},
            G.A_fix φ u x * (G.A_fix φ ^ l) x v =
              if x = σ u then (G.A_fix φ ^ l) (σ u) v else 0 := by
          intro x
          by_cases hx : x = σ u
          · subst hx
            have ha : G.A_fix φ u (σ u) = 1 := hσ_arc u
            simp [ha]
          · have ha0 : G.A_fix φ u x = 0 := by
              have hle := G.entry_le_one u.1 x.1
              have hne1 : G.A u.1 x.1 ≠ 1 := fun h1 => hx (hσ_uniq u x h1)
              change G.A u.1 x.1 = 0
              omega
            simp [hx, ha0]
        rw [Finset.sum_congr rfl fun x _ => hstep x]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih]
        rw [pow_succ, Equiv.Perm.mul_apply]
  -- For any `u ∈ F`, `G.o u = (σ ^ (k + 1)) u` and `σ (G.o u) = u`!
  have hσ_o : ∀ u : {x : V d k // x ∈ F}, σ ⟨G.o u.1, hφ.o_mem_fixSet u.2⟩ = u := by
    intro u
    -- First show `G.o u` is NOT in `{ (σ^l) u | l ≤ k }`
    have hnot_reach : ∀ l ≤ k, (σ ^ l) u ≠ ⟨G.o u.1, hφ.o_mem_fixSet u.2⟩ := by
      intro l hl heq
      have h1 : (G.A ^ l) u.1 (G.o u.1) = 1 := by
        rw [← hφ.A_fix_pow_eq hl u ⟨G.o u.1, hφ.o_mem_fixSet u.2⟩, hσ_pow l, if_pos heq]
      have hle : (G.A ^ l) u.1 (G.o u.1) ≤ G.walkSum u.1 (G.o u.1) :=
        Finset.single_le_sum (f := fun m => (G.A ^ m) u.1 (G.o u.1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have h0 := G.walkSum_o u.1
      omega
    -- Conversely every `v ∈ F` with `v ≠ o u` IS `(σ^l) u` for some `l ≤ k`
    have hreach : ∀ v : {x : V d k // x ∈ F}, v.1 ≠ G.o u.1 → ∃ l ≤ k, (σ ^ l) u = v := by
      intro v hv
      have hws : G.walkSum u.1 v.1 = 1 := by rw [G.walkSum_eq_ite, if_neg hv]
      by_contra hnone
      push Not at hnone
      have hzero : G.walkSum u.1 v.1 = 0 := by
        unfold walkSum
        apply Finset.sum_eq_zero
        intro l hl
        have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
        rw [← hφ.A_fix_pow_eq hlk u v, hσ_pow l, if_neg (hnone l hlk)]
      omega
    -- Look at `w := σ ⟨G.o u.1, _⟩`: if `w ≠ u`, then `w = (σ^l) u` for some `1 ≤ l ≤ k`!
    let ou : {x : V d k // x ∈ F} := ⟨G.o u.1, hφ.o_mem_fixSet u.2⟩
    by_contra hne_u
    have hw_ne_ou : (σ ou).1 ≠ G.o u.1 := by
      intro heq
      have hloop : G.A (G.o u.1) (G.o u.1) = 1 := by
        have h1 := hσ_arc ou
        change G.A (G.o u.1) (σ ou).1 = 1 at h1
        rwa [heq] at h1
      have h0 := G.diag_zero (G.o u.1)
      omega
    obtain ⟨l, hlk, hl_eq⟩ := hreach (σ ou) hw_ne_ou
    have hl1 : 1 ≤ l := by
      by_contra hl0
      have : l = 0 := by omega
      subst this
      simp at hl_eq
      exact hne_u hl_eq.symm
    have hsplit : l = (l - 1) + 1 := by omega
    rw [hsplit, pow_succ', Equiv.Perm.mul_apply] at hl_eq
    have heq2 : (σ ^ (l - 1)) u = ou := σ.injective hl_eq
    exact hnot_reach (l - 1) (by omega) heq2
  -- Therefore `oPerm` on `F` is `σ⁻¹`, so `F` is a single `oPerm`-orbit!
  obtain ⟨u₀, hu₀⟩ := hne
  let u₀' : {x : V d k // x ∈ F} := ⟨u₀, hu₀⟩
  let i := G.orbOf u₀
  have hF_sub : F ⊆ G.orbSet i := by
    intro x hx
    rw [G.mem_orbSet_iff]
    let x' : {y : V d k // y ∈ F} := ⟨x, hx⟩
    by_cases hxo : x = G.o u₀
    · subst hxo; exact G.orbOf_o u₀
    · -- `x' = (σ^l) u₀'` for some `l ≤ k`, and `o (σ y) = y`, so `o^l x = u₀`!
      have hws : G.walkSum u₀ x = 1 := by rw [G.walkSum_eq_ite, if_neg hxo]
      have hex_l : ∃ l ≤ k, (σ ^ l) u₀' = x' := by
        by_contra hnone
        push Not at hnone
        have hzero : G.walkSum u₀ x = 0 := by
          unfold walkSum
          apply Finset.sum_eq_zero
          intro l hl
          have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
          rw [← hφ.A_fix_pow_eq hlk u₀' x', hσ_pow l, if_neg (hnone l hlk)]
        omega
      obtain ⟨l, _, hl_eq⟩ := hex_l
      have ho_σ : ∀ y : {y : V d k // y ∈ F}, G.orbOf (σ y).1 = G.orbOf y.1 := by
        intro y
        have hy := hσ_o y
        have h1 : G.o (σ y).1 = (G.oPerm (σ y).1) := rfl
        -- Wait: `σ (o y) = y`, so applying `σ_o` to `σ y`? Better: `G.orbOf y.1 = G.orbOf (σ ⟨G.o y.1, _⟩).1`!
        -- Wait: we want `G.oPerm ((σ y).1) = y.1`? Check: `σ (o y) = y`, so `o (σ y)` is `o` of `σ y`:
        -- `σ ⟨G.o (σ y).1, _⟩ = σ y` ⇒ `⟨G.o (σ y).1, _⟩ = y` by `σ.injective`!
        have h2 : (⟨G.o (σ y).1, hφ.o_mem_fixSet (σ y).2⟩ : {z : V d k // z ∈ F}) = y :=
          σ.injective (hσ_o (σ y))
        have h3 : G.o (σ y).1 = y.1 := congrArg Subtype.val h2
        rw [← h3, G.orbOf_o]
      have horb_pow : ∀ m : ℕ, G.orbOf ((σ ^ m) u₀').1 = G.orbOf u₀ := by
        intro m
        induction m with
        | zero => simp [u₀']
        | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ho_σ, ih]
      have hx_eq : x = ((σ ^ l) u₀').1 := (congrArg Subtype.val hl_eq).symm
      rw [hx_eq, horb_pow l]
  have horb_sub : G.orbSet i ⊆ F := by
    intro x hx
    have hox : G.orbOf u₀ = G.orbOf x := ((G.mem_orbSet_iff i x).mp hx).symm
    obtain ⟨m, hm⟩ := G.exists_nat_pow_of_orbOf_eq hox
    have hpow_mem : ∀ n : ℕ, (G.oPerm ^ n) u₀ ∈ F := by
      intro n
      induction n with
      | zero => simpa using hu₀
      | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, oPerm_apply]
          exact hφ.o_mem_fixSet ih
    rw [← hm]
    exact hpow_mem m
  have heq : F = G.orbSet i := Finset.Subset.antisymm hF_sub horb_sub
  exact ⟨i, heq, by unfold orbSize; rw [← heq, hcard]⟩

end Automorphisms

section OrbitPeriods

variable {d k : ℕ} (G : ExcessOne d k)

/-- Exact period criterion: `G.orbSize i ∣ m ↔ ∀ u ∈ G.orbSet i, (G.oPerm ^ m) u = u`. -/
lemma orbSize_dvd_iff (i : Fin G.numOrbits) (m : ℕ) :
    G.orbSize i ∣ m ↔ ∀ u ∈ G.orbSet i, (G.oPerm ^ m) u = u := by
  let u₀ := G.orbRep i
  have hex_pos : ∃ p : ℕ, 0 < p ∧ (G.oPerm ^ p) u₀ = u₀ := by
    have hfin : IsOfFinOrder G.oPerm := isOfFinOrder_of_finite G.oPerm
    exact ⟨orderOf G.oPerm, hfin.orderOf_pos, by rw [pow_orderOf_eq_one]; rfl⟩
  classical
  let p : ℕ := Nat.find hex_pos
  have hp_pos : 0 < p := (Nat.find_spec hex_pos).1
  have hp_fix : (G.oPerm ^ p) u₀ = u₀ := (Nat.find_spec hex_pos).2
  have hp_min : ∀ r : ℕ, 0 < r → r < p → (G.oPerm ^ r) u₀ ≠ u₀ := fun r hr1 hr2 hfix =>
    Nat.find_min hex_pos hr2 ⟨hr1, hfix⟩
  have hpow_mod : ∀ n : ℕ, (G.oPerm ^ n) u₀ = (G.oPerm ^ (n % p)) u₀ := by
    intro n
    have hmul_p : ∀ q : ℕ, (G.oPerm ^ (p * q)) u₀ = u₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, Equiv.Perm.mul_apply]
    have hcomm : (G.oPerm ^ (p * (n / p))) ((G.oPerm ^ (n % p)) u₀) =
        (G.oPerm ^ (n % p)) ((G.oPerm ^ (p * (n / p))) u₀) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [hcomm, hmul_p]
  have hp_eq_size : p = G.orbSize i := by
    unfold orbSize
    let g : Fin p → {x : V d k // x ∈ G.orbSet i} := fun r =>
      ⟨(G.oPerm ^ r.1) u₀, (G.mem_orbSet_iff i _).mpr (by rw [G.orbOf_oPerm_pow, G.orbOf_orbRep])⟩
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ h
      have hv : (G.oPerm ^ r₁.1) u₀ = (G.oPerm ^ r₂.1) u₀ := congrArg Subtype.val h
      by_contra hne
      have hne_val : r₁.1 ≠ r₂.1 := fun hval => hne (Fin.ext hval)
      have hdiff : ∀ a b : ℕ, a < b → b < p → (G.oPerm ^ a) u₀ = (G.oPerm ^ b) u₀ → False := by
        intro a b hab hbp heq
        have hba : (G.oPerm ^ (b - a)) u₀ = u₀ := by
          apply (G.oPerm ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab), ← heq]
        exact hp_min (b - a) (by omega) (by omega) hba
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hdiff r₁.1 r₂.1 hlt r₂.2 hv
      · exact hdiff r₂.1 r₁.1 hgt r₁.2 hv.symm
    have hg_surj : Function.Surjective g := by
      intro ⟨v, hv⟩
      have hox : G.orbOf u₀ = G.orbOf v := by
        rw [G.orbOf_orbRep, (G.mem_orbSet_iff i v).mp hv]
      obtain ⟨n, hn⟩ := G.exists_nat_pow_of_orbOf_eq hox
      refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, Subtype.ext ?_⟩
      change (G.oPerm ^ (n % p)) u₀ = v
      rw [← hpow_mod n, hn]
    have hcard := Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩
    simpa using hcard
  rw [← hp_eq_size]
  constructor
  · rintro ⟨q, rfl⟩ u hu
    have hox : G.orbOf u₀ = G.orbOf u := by
      rw [G.orbOf_orbRep, (G.mem_orbSet_iff i u).mp hu]
    obtain ⟨n, rfl⟩ := G.exists_nat_pow_of_orbOf_eq hox
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
    have hmul_p : ∀ r : ℕ, (G.oPerm ^ (p * r)) u₀ = u₀ := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
    rw [hmul_p]
  · intro hall
    have hu₀ : (G.oPerm ^ m) u₀ = u₀ := hall u₀ (G.orbRep_mem_orbSet i)
    rw [hpow_mod m] at hu₀
    have hmod0 : m % p = 0 := by
      by_contra hne0
      exact hp_min (m % p) (by omega) (Nat.mod_lt m hp_pos) hu₀
    exact Nat.dvd_of_mod_eq_zero hmod0

lemma orbSize_dvd_iff_rep (i : Fin G.numOrbits) (m : ℕ) :
    G.orbSize i ∣ m ↔ (G.oPerm ^ m) (G.orbRep i) = G.orbRep i := by
  rw [G.orbSize_dvd_iff i m]
  constructor
  · intro h; exact h _ (G.orbRep_mem_orbSet i)
  · intro hrep u hu
    have hox : G.orbOf (G.orbRep i) = G.orbOf u := by
      rw [G.orbOf_orbRep, (G.mem_orbSet_iff i u).mp hu]
    obtain ⟨n, rfl⟩ := G.exists_nat_pow_of_orbOf_eq hox
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hrep]

lemma oPerm_pow_eq_one_iff (m : ℕ) :
    G.oPerm ^ m = 1 ↔ ∀ i : Fin G.numOrbits, G.orbSize i ∣ m := by
  constructor
  · intro h i
    rw [G.orbSize_dvd_iff_rep, h]; rfl
  · intro h
    refine Equiv.ext fun u => ?_
    have hu : u ∈ G.orbSet (G.orbOf u) := (G.mem_orbSet_iff _ _).mpr rfl
    exact (G.orbSize_dvd_iff (G.orbOf u) m).mp (h (G.orbOf u)) u hu

/-- Uniform cycle-length lemma for a permutation `φ` acting fixed-point-freely on an invariant set `S`. -/
private lemma uniform_cycle_of_fix_trivial {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) (S : Finset α) (hS_ne : S.Nonempty)
    (hS_inv : ∀ x ∈ S, φ x ∈ S)
    (hS_fpf : ∀ x ∈ S, φ x ≠ x)
    (hfix_triv : ∀ t : ℕ, 0 < t → (∃ x ∈ S, (φ ^ t) x = x) → φ ^ t = 1) :
    ∃ t : ℕ, 2 ≤ t ∧ t ∣ S.card ∧ φ ^ t = 1 ∧ (∀ m : ℕ, φ ^ m = 1 → t ∣ m) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hex_pos : ∃ t : ℕ, 0 < t ∧ (φ ^ t) x₀ = x₀ := by
    have hfin : IsOfFinOrder φ := isOfFinOrder_of_finite φ
    exact ⟨orderOf φ, hfin.orderOf_pos, by rw [pow_orderOf_eq_one]; rfl⟩
  let t : ℕ := Nat.find hex_pos
  have ht_pos : 0 < t := (Nat.find_spec hex_pos).1
  have ht_fix : (φ ^ t) x₀ = x₀ := (Nat.find_spec hex_pos).2
  have ht_min : ∀ r : ℕ, 0 < r → r < t → (φ ^ r) x₀ ≠ x₀ := fun r hr1 hr2 h =>
    Nat.find_min hex_pos hr2 ⟨hr1, h⟩
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    rw [ht1, pow_one] at ht_fix
    exact hS_fpf x₀ hx₀ ht_fix
  have hφt : φ ^ t = 1 := hfix_triv t ht_pos ⟨x₀, hx₀, ht_fix⟩
  have hdvd_all : ∀ m : ℕ, φ ^ m = 1 → t ∣ m := by
    intro m hm
    have hmod : (φ ^ (m % t)) x₀ = x₀ := by
      have h1 : (φ ^ m) x₀ = x₀ := by rw [hm]; rfl
      conv_lhs at h1 => rw [← Nat.div_add_mod m t, pow_add, pow_mul, hφt, one_pow, one_mul]
      exact h1
    have hm0 : m % t = 0 := by
      by_contra hne
      exact ht_min (m % t) (by omega) (Nat.mod_lt m ht_pos) hmod
    exact Nat.dvd_of_mod_eq_zero hm0
  -- Partition `S` into `φ`-orbits; every orbit has size `t`!
  have hS_pow_mem : ∀ n : ℕ, ∀ x ∈ S, (φ ^ n) x ∈ S := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]; exact hS_inv _ (ih x hx)
  let orb : α → Finset α := fun x => (Finset.range t).image (fun r => (φ ^ r) x)
  have horb_card : ∀ x ∈ S, (orb x).card = t := by
    intro x hx
    rw [Finset.card_image_of_injOn]
    · simp
    · intro r₁ hr₁ r₂ hr₂ heq
      have hr₁' : r₁ < t := Finset.mem_range.mp hr₁
      have hr₂' : r₂ < t := Finset.mem_range.mp hr₂
      by_contra hne
      have hdiff : ∀ a b : ℕ, a < b → b < t → (φ ^ a) x = (φ ^ b) x → False := by
        intro a b hab hbt h
        have hba : (φ ^ (b - a)) x = x := by
          apply (φ ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab), ← h]
        have htriv := hfix_triv (b - a) (by omega) ⟨x, hx, hba⟩
        have hdvd := hdvd_all (b - a) htriv
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdiff r₁ r₂ hlt hr₂' heq
      · exact hdiff r₂ r₁ hgt hr₁' heq.symm
  have horb_sub : ∀ x ∈ S, orb x ⊆ S := by
    intro x hx y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact hS_pow_mem r x hx
  have horb_mem_self : ∀ x ∈ S, x ∈ orb x := fun x _ =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ht_pos, by simp⟩
  have horb_eq_of_mem : ∀ x ∈ S, ∀ y ∈ orb x, orb y = orb x := by
    intro x _ y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨s, _, rfl⟩
      refine ⟨(s + r) % t, Nat.mod_lt _ ht_pos, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (s + r) t, pow_add, pow_mul, hφt, one_pow, one_mul]
    · rintro ⟨s, _, rfl⟩
      refine ⟨(s + (t - r % t)) % t, Nat.mod_lt _ ht_pos, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hcongr : ((s + (t - r % t)) % t + r) % t = s % t := by
        have hrlt : r % t < t := Nat.mod_lt r ht_pos
        have h1 : (s + (t - r % t) + r) % t = (s + (t - r % t) + r % t) % t := by
          rw [Nat.add_mod, Nat.add_mod (s + (t - r % t)) (r % t), Nat.mod_mod]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
        have h2 : s + (t - r % t) + r % t = s + t := by omega
        rw [h2, Nat.add_mod_right]
      have hpow_eq : ∀ n : ℕ, φ ^ n = φ ^ (n % t) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n t, pow_add, pow_mul, hφt, one_pow, one_mul]
      rw [hpow_eq, hcongr, ← hpow_eq]
  let Oset : Finset (Finset α) := S.image orb
  have hbiUnion : Oset.biUnion id = S := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, Oset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact horb_sub x hx hy
    · intro hy
      exact ⟨orb y, ⟨y, hy, rfl⟩, horb_mem_self y hy⟩
  have hdisj : Set.PairwiseDisjoint (Oset : Set (Finset α)) id := by
    intro A hA B hB hAB
    show Disjoint A B
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    have h1 := horb_eq_of_mem x hx z hzA
    have h2 := horb_eq_of_mem y hy z hzB
    exact hAB (h1.symm.trans h2)
  have hdvd_card : t ∣ S.card := by
    refine ⟨Oset.card, ?_⟩
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    have hconst : ∀ A ∈ Oset, (id A).card = t := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
      exact horb_card x hx
    rw [Finset.sum_congr rfl hconst]
    simp [mul_comm]
  exact ⟨t, ht_ge2, hdvd_card, hφt, hdvd_all⟩

end OrbitPeriods

section MinimalClassification

variable {d k : ℕ} (G : ExcessOne d k)

/-- For a minimal-`d` `ExcessOne d k`, any non-identity automorphism has `Fix(φ)` empty,
a single size-2 orbit, or a single size-`(k+2)` orbit with internal out-degree 1. -/
lemma minimal_fixSet_cases
    (hmin : ∀ d' : ℕ, 2 ≤ d' → d' < d → IsEmpty (ExcessOne d' k))
    {φ : Equiv.Perm (V d k)} (hφ : G.IsAut φ) (hne1 : φ ≠ 1) :
    G.fixSet φ = ∅ ∨
    (∃ i : Fin G.numOrbits, G.fixSet φ = G.orbSet i ∧ G.orbSize i = 2) ∨
    (∃ i : Fin G.numOrbits, G.fixSet φ = G.orbSet i ∧ G.orbSize i = k + 2 ∧
      ∀ u ∈ G.orbSet i, (G.outN u ∩ G.orbSet i).card = 1) := by
  by_cases hempty : G.fixSet φ = ∅
  · exact Or.inl hempty
  · right
    have hne : (G.fixSet φ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨d', hd'_le, hout, hin, hcard⟩ := hφ.fixSet_structure hne
    by_cases hd0 : d' = 0
    · subst hd0
      have hm0 : moore 0 k = 1 := by
        unfold moore
        rw [Finset.sum_range_succ']
        simp
      rw [hm0] at hcard
      exact Or.inl (hφ.fixSet_eq_orbSet_of_d'_zero hne hcard)
    · by_cases hd1 : d' = 1
      · subst hd1
        have hm1 : moore 1 k = k + 1 := by
          unfold moore; simp
        rw [hm1] at hcard
        obtain ⟨i, hi_eq, hi_size⟩ := hφ.fixSet_eq_orbSet_of_d'_one hne hout hin hcard
        refine Or.inr ⟨i, hi_eq, hi_size, ?_⟩
        intro u hu
        rw [← hi_eq] at hu ⊢
        exact hout u hu
      · by_cases hdd : d' = d
        · exfalso
          subst hdd
          have huniv : G.fixSet φ = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hcard)
          apply hne1
          refine Equiv.ext fun u => ?_
          have : u ∈ G.fixSet φ := by rw [huniv]; exact Finset.mem_univ u
          exact (G.mem_fixSet_iff φ u).mp this
        · exfalso
          have hne_ex := hφ.excessOne_of_fixSet (by omega : 2 ≤ d') hout hcard
          exact (hmin d' (by omega) (by omega)).false (Classical.choice hne_ex)

/-- Complete four-case orbit classification of any minimal-`d` `ExcessOne d k`. -/
theorem minimal_orbit_classification
    (hmin : ∀ d' : ℕ, 2 ≤ d' → d' < d → IsEmpty (ExcessOne d' k)) :
    (∃ ω : ℕ, 2 ≤ ω ∧ (∀ i : Fin G.numOrbits, G.orbSize i = ω) ∧
        moore d k + 1 = ω * (1 + G.aParam * k)) ∨
    (∃ i₀ : Fin G.numOrbits, ∃ t : ℕ, 2 ≤ t ∧ t ∣ (d - 1) ∧
        G.orbSize i₀ = k + 2 ∧ (∀ i : Fin G.numOrbits, i ≠ i₀ → G.orbSize i = (k + 2) * t) ∧
        moore d k + 1 = (k + 2) + G.aParam * k * ((k + 2) * t)) ∨
    (∃ i₀ : Fin G.numOrbits, ∃ t : ℕ, 2 ≤ t ∧ t ∣ d ∧
        G.orbSize i₀ = 2 ∧ (∀ i : Fin G.numOrbits, i ≠ i₀ → G.orbSize i = 2 * t) ∧
        moore d k + 1 = 2 + G.aParam * k * (2 * t)) ∨
    (k % 2 = 1 ∧ ∃ t : ℕ, (k + 2) ∣ t ∧ t ∣ d ∧
        moore d k + 1 = 2 + (k + 2) + (G.aParam * k - 1) * (2 * t)) := by
  have huniv_ne : (Finset.univ : Finset (Fin G.numOrbits)).Nonempty :=
    ⟨⟨0, G.numOrbits_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ G.orbSize huniv_ne
  let s₁ : ℕ := G.orbSize i₀
  have hs₁_ge2 : 2 ≤ s₁ := G.orbSize_ge_two i₀
  have hs₁_le : ∀ i : Fin G.numOrbits, s₁ ≤ G.orbSize i := fun i => hi₀_min i (Finset.mem_univ i)
  let φ₁ : Equiv.Perm (V d k) := G.oPerm ^ s₁
  have hφ₁_aut : G.IsAut φ₁ := G.isAut_oPerm_pow s₁
  -- Case 1: `φ₁ = 1` → Outlier-Regular!
  by_cases hφ₁_one : φ₁ = 1
  · left
    have hall_eq : ∀ i : Fin G.numOrbits, G.orbSize i = s₁ := by
      intro i
      have hdvd : G.orbSize i ∣ s₁ := (G.oPerm_pow_eq_one_iff s₁).mp hφ₁_one i
      have hle : G.orbSize i ≤ s₁ := Nat.le_of_dvd (by omega) hdvd
      have hge : s₁ ≤ G.orbSize i := hs₁_le i
      omega
    refine ⟨s₁, hs₁_ge2, hall_eq, ?_⟩
    rw [← G.sum_orbSize, Finset.sum_congr rfl fun i _ => hall_eq i]
    simp [G.numOrbits_eq, mul_comm]
  · -- `φ₁ ≠ 1` and `orbSet i₀ ⊆ fixSet φ₁`, so `fixSet φ₁ = orbSet i₀` and `s₁ ∈ {2, k + 2}`!
    have hi₀_sub : G.orbSet i₀ ⊆ G.fixSet φ₁ := by
      intro u hu
      rw [G.mem_fixSet_iff]
      exact (G.orbSize_dvd_iff i₀ s₁).mp dvd_rfl u hu
    have hfix_ne : G.fixSet φ₁ ≠ ∅ := by
      intro h0
      have hu : G.orbRep i₀ ∈ G.fixSet φ₁ := hi₀_sub (G.orbRep_mem_orbSet i₀)
      rw [h0] at hu
      exact Finset.notMem_empty _ hu
    have hcases := G.minimal_fixSet_cases hmin hφ₁_aut hφ₁_one
    rcases hcases with h0 | ⟨i₁, hfix_eq, hi₁_size⟩ | ⟨i₁, hfix_eq, hi₁_size, hi₁_deg⟩
    · exact absurd h0 hfix_ne
    · -- **Type B (`s₁ = 2`, `i₁ = i₀`)**
      have hi₁_eq_i₀ : i₁ = i₀ := by
        have hmem : G.orbRep i₀ ∈ G.orbSet i₁ := by
          rw [← hfix_eq]; exact hi₀_sub (G.orbRep_mem_orbSet i₀)
        exact ((G.mem_orbSet_iff i₁ _).mp hmem).symm.trans (G.orbOf_orbRep i₀)
      subst i₁
      have hs₁_eq2 : s₁ = 2 := hi₁_size
      -- Every orbit `i ≠ i₀` has `orbSize i > 2` (in fact `¬ (orbSize i ∣ 2)`)
      have hne_gt2 : ∀ i : Fin G.numOrbits, i ≠ i₀ → 2 < G.orbSize i := by
        intro i hne
        have hge : 2 ≤ G.orbSize i := G.orbSize_ge_two i
        by_contra hle
        have heq2 : G.orbSize i = 2 := by omega
        have hmem : G.orbRep i ∈ G.fixSet φ₁ := by
          rw [G.mem_fixSet_iff]
          exact (G.orbSize_dvd_iff_rep i s₁).mp (by rw [heq2, hs₁_eq2])
        rw [hfix_eq, G.mem_orbSet_iff, G.orbOf_orbRep] at hmem
        exact hne hmem
      -- `φ₁` acts fixed-point-freely on `S = outN (orbRep i₀)` (size `d`)
      let u₀ : V d k := G.orbRep i₀
      let S : Finset (V d k) := G.outN u₀
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [G.card_outN]; have := G.hd; omega)
      have hu₀_fix : φ₁ u₀ = u₀ := (G.mem_fixSet_iff φ₁ u₀).mp (hi₀_sub (G.orbRep_mem_orbSet i₀))
      have hS_inv : ∀ x ∈ S, φ₁ x ∈ S := by
        intro x hx
        rw [G.mem_outN_iff] at hx ⊢
        rw [← hu₀_fix, hφ₁_aut, hx]
      have hS_fpf : ∀ x ∈ S, φ₁ x ≠ x := by
        intro x hx hfx
        have hx_mem : x ∈ G.orbSet i₀ := by rw [← hfix_eq, G.mem_fixSet_iff]; exact hfx
        have hpair : G.orbSet i₀ = {u₀, G.o u₀} := by
          have hsub : ({u₀, G.o u₀} : Finset (V d k)) ⊆ G.orbSet i₀ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact G.orbRep_mem_orbSet i₀
            · rw [G.mem_orbSet_iff, G.orbOf_o, G.orbOf_orbRep]
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair (G.o_ne_self u₀).symm]; exact le_of_eq hi₁_size)).symm
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rw [G.mem_outN_iff] at hx
        rcases hx_mem with rfl | rfl
        · have := G.diag_zero u₀; omega
        · have hle : G.A u₀ (G.o u₀) ≤ G.walkSum u₀ (G.o u₀) := by
            unfold walkSum
            have h1 := Finset.single_le_sum (f := fun l => (G.A ^ l) u₀ (G.o u₀))
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by have := G.hk; omega : 1 < k + 1))
            simpa using h1
          have := G.walkSum_o u₀
          omega
      have hfix_triv : ∀ t : ℕ, 0 < t → (∃ x ∈ S, (φ₁ ^ t) x = x) → φ₁ ^ t = 1 := by
        intro t _ ⟨x, hxS, hxt⟩
        by_contra hne1
        have hψ_aut : G.IsAut (φ₁ ^ t) := hφ₁_aut.pow t
        have hsub0 : G.orbSet i₀ ⊆ G.fixSet (φ₁ ^ t) := by
          intro z hz
          have hz1 : φ₁ z = z := (G.mem_fixSet_iff φ₁ z).mp (hi₀_sub hz)
          rw [G.mem_fixSet_iff]
          have hpow_fix : ∀ m : ℕ, (φ₁ ^ m) z = z := fun m => by
            induction m with
            | zero => simp
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hz1]
          exact hpow_fix t
        have hx_not_orb : x ∉ G.orbSet i₀ := by
          intro hmem
          exact hS_fpf x hxS ((G.mem_fixSet_iff φ₁ x).mp (hi₀_sub hmem))
        have hx_fix : x ∈ G.fixSet (φ₁ ^ t) := (G.mem_fixSet_iff _ _).mpr hxt
        have hcard_ge3 : 3 ≤ (G.fixSet (φ₁ ^ t)).card := by
          have hsub : insert x (G.orbSet i₀) ⊆ G.fixSet (φ₁ ^ t) :=
            Finset.insert_subset hx_fix hsub0
          calc 3 = (G.orbSet i₀).card + 1 := by unfold orbSize at hi₁_size; omega
            _ = (insert x (G.orbSet i₀)).card := (Finset.card_insert_of_notMem hx_not_orb).symm
            _ ≤ (G.fixSet (φ₁ ^ t)).card := Finset.card_le_card hsub
        rcases G.minimal_fixSet_cases hmin hψ_aut hne1 with h0 | ⟨j, hj_eq, hj_size⟩ | ⟨j, hj_eq, hj_size, _⟩
        · rw [h0] at hcard_ge3; simp at hcard_ge3
        · unfold orbSize at hj_size; rw [hj_eq] at hcard_ge3; omega
        · -- `orbSet i₀ ⊆ orbSet j` forces `i₀ = j`, contradicting `2 = k + 2`!
          have hu_mem : u₀ ∈ G.orbSet j := by
            rw [← hj_eq]; exact hsub0 (G.orbRep_mem_orbSet i₀)
          have hij : i₀ = j := (G.orbOf_orbRep i₀).symm.trans ((G.mem_orbSet_iff j u₀).mp hu_mem)
          subst hij
          have hk := G.hk
          omega
      obtain ⟨t, ht_ge2, ht_dvd_S, hφt_one, ht_min_dvd⟩ :=
        uniform_cycle_of_fix_trivial φ₁ S hS_ne hS_inv hS_fpf hfix_triv
      rw [G.card_outN] at ht_dvd_S
      have ho_2t : G.oPerm ^ (2 * t) = 1 := by
        simpa [φ₁, hs₁_eq2, pow_mul] using hφt_one
      -- Now inspect the remaining orbits `i ≠ i₀`!
      have hrest_ne : (Finset.univ.erase i₀ : Finset (Fin G.numOrbits)).Nonempty := by
        have hw : 2 ≤ G.numOrbits := by
          have := G.numOrbits_eq; have := G.aParam_pos; have := G.hk; nlinarith
        have hcard_er : (Finset.univ.erase i₀ : Finset (Fin G.numOrbits)).card = G.numOrbits - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        exact Finset.card_pos.mp (by omega)
      obtain ⟨i₂, hi₂_mem, hi₂_min⟩ := Finset.exists_min_image (Finset.univ.erase i₀) G.orbSize hrest_ne
      have hi₂_ne : i₂ ≠ i₀ := (Finset.mem_erase.mp hi₂_mem).1
      let s₂ : ℕ := G.orbSize i₂
      have hs₂_gt2 : 2 < s₂ := hne_gt2 i₂ hi₂_ne
      have hs₂_le : ∀ i : Fin G.numOrbits, i ≠ i₀ → s₂ ≤ G.orbSize i := fun i hi =>
        hi₂_min i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      by_cases hφ₂_one : G.oPerm ^ s₂ = 1
      · -- **Type B1**: every orbit `i ≠ i₀` has size `s₂ = 2 * t`!
        right; right; left
        have h2_dvd_s2 : 2 ∣ s₂ := by
          have := (G.oPerm_pow_eq_one_iff s₂).mp hφ₂_one i₀
          rwa [hi₁_size] at this
        have hs2_dvd_2t : s₂ ∣ 2 * t := (G.oPerm_pow_eq_one_iff (2 * t)).mp ho_2t i₂
        have ht_dvd_half : t ∣ s₂ / 2 := by
          apply ht_min_dvd
          dsimp only [φ₁]
          rw [hs₁_eq2, ← pow_mul, Nat.mul_div_cancel' h2_dvd_s2]
          exact hφ₂_one
        have hs2_eq : s₂ = 2 * t := by
          have h1 : 2 * t ∣ s₂ := by
            rcases ht_dvd_half with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hdiv : 2 * (s₂ / 2) = s₂ := Nat.mul_div_cancel' h2_dvd_s2
            calc s₂ = 2 * (s₂ / 2) := hdiv.symm
              _ = 2 * (t * c) := by rw [hc]
              _ = 2 * t * c := by ring
          exact Nat.dvd_antisymm hs2_dvd_2t h1
        have hall_rest : ∀ i : Fin G.numOrbits, i ≠ i₀ → G.orbSize i = 2 * t := by
          intro i hi
          have hdvd : G.orbSize i ∣ s₂ := (G.oPerm_pow_eq_one_iff s₂).mp hφ₂_one i
          have hle : G.orbSize i ≤ s₂ := Nat.le_of_dvd (by omega) hdvd
          have hge : s₂ ≤ G.orbSize i := hs₂_le i hi
          omega
        refine ⟨i₀, t, ht_ge2, ht_dvd_S, hi₁_size, hall_rest, ?_⟩
        rw [← G.sum_orbSize, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₁_size]
        rw [Finset.sum_congr rfl fun i hi => hall_rest i (Finset.mem_erase.mp hi).1]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_fin, G.numOrbits_eq, Nat.add_sub_cancel_left, smul_eq_mul]
      · -- **Type B2**: `G.oPerm ^ s₂ ≠ 1` → `Fix(G.oPerm ^ s₂) = orbSet i₂` of size `k + 2`!
        right; right; right
        have hi₂_sub : G.orbSet i₂ ⊆ G.fixSet (G.oPerm ^ s₂) := fun u hu =>
          (G.mem_fixSet_iff _ _).mpr ((G.orbSize_dvd_iff i₂ s₂).mp dvd_rfl u hu)
        have hfix2_ne : G.fixSet (G.oPerm ^ s₂) ≠ ∅ := by
          intro h0
          have hu := hi₂_sub (G.orbRep_mem_orbSet i₂)
          rw [h0] at hu; exact Finset.notMem_empty _ hu
        rcases G.minimal_fixSet_cases hmin (G.isAut_oPerm_pow s₂) hφ₂_one with
          h0 | ⟨j, hj_eq, hj_size⟩ | ⟨j, hj_eq, hj_size, _⟩
        · exact absurd h0 hfix2_ne
        · exfalso
          have hmem : G.orbRep i₂ ∈ G.orbSet j := by
            rw [← hj_eq]; exact hi₂_sub (G.orbRep_mem_orbSet i₂)
          have hij : i₂ = j := (G.orbOf_orbRep i₂).symm.trans ((G.mem_orbSet_iff j _).mp hmem)
          subst hij
          omega
        · have hij : j = i₂ := by
            have hmem : G.orbRep i₂ ∈ G.orbSet j := by
              rw [← hj_eq]; exact hi₂_sub (G.orbRep_mem_orbSet i₂)
            exact ((G.mem_orbSet_iff j _).mp hmem).symm.trans (G.orbOf_orbRep i₂)
          subst j
          have hs₂_eq : s₂ = k + 2 := hj_size
          -- `i₀ ∉ Fix(oPerm ^ (k + 2))`, so `¬ (2 ∣ k + 2)`, i.e. `k % 2 = 1`!
          have hk_odd : k % 2 = 1 := by
            by_contra hnot
            have h2_dvd : 2 ∣ k + 2 := by omega
            have hmem : G.orbRep i₀ ∈ G.fixSet (G.oPerm ^ s₂) := by
              rw [G.mem_fixSet_iff]
              exact (G.orbSize_dvd_iff_rep i₀ s₂).mp (by rw [hi₁_size, hs₂_eq]; exact h2_dvd)
            rw [hj_eq, G.mem_orbSet_iff, G.orbOf_orbRep] at hmem
            exact hi₂_ne hmem.symm
          -- `(k + 2) ∣ 2 * t` and `k + 2` is odd ⇒ `(k + 2) ∣ t`!
          have hk2_dvd_2t : (k + 2) ∣ 2 * t := by
            rw [← hs₂_eq]
            exact (G.oPerm_pow_eq_one_iff (2 * t)).mp ho_2t i₂
          have hcop : Nat.Coprime (k + 2) 2 := by
            have hmod : (k + 2) % 2 = 1 := by omega
            rw [Nat.coprime_comm]
            exact Nat.Coprime.symm (by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]; simp)
          have hk2_dvd_t : (k + 2) ∣ t := hcop.dvd_of_dvd_mul_left hk2_dvd_2t
          -- Every orbit `i ∉ {i₀, i₂}` has size `> k + 2`, so `G.oPerm ^ (orbSize i) = 1`, hence `= 2 * t`!
          have hall_third : ∀ i : Fin G.numOrbits, i ≠ i₀ → i ≠ i₂ → G.orbSize i = 2 * t := by
            intro i hi0 hi2
            have hge_s2 : k + 2 ≤ G.orbSize i := by rw [← hs₂_eq]; exact hs₂_le i hi0
            have hgt : k + 2 < G.orbSize i := by
              by_contra hle
              have heq : G.orbSize i = k + 2 := by omega
              have hmem : G.orbRep i ∈ G.fixSet (G.oPerm ^ s₂) := by
                rw [G.mem_fixSet_iff]
                exact (G.orbSize_dvd_iff_rep i s₂).mp (by rw [heq, hs₂_eq])
              rw [hj_eq, G.mem_orbSet_iff, G.orbOf_orbRep] at hmem
              exact hi2 hmem
            have hpow_one : G.oPerm ^ (G.orbSize i) = 1 := by
              by_contra hne1
              have hsub : G.orbSet i ⊆ G.fixSet (G.oPerm ^ G.orbSize i) := fun u hu =>
                (G.mem_fixSet_iff _ _).mpr ((G.orbSize_dvd_iff i _).mp dvd_rfl u hu)
              have hcard_ge : k + 3 ≤ (G.fixSet (G.oPerm ^ G.orbSize i)).card := by
                have := Finset.card_le_card hsub
                unfold orbSize at hgt
                omega
              rcases G.minimal_fixSet_cases hmin (G.isAut_oPerm_pow (G.orbSize i)) hne1 with
                h0 | ⟨r, hr_eq, hr_size⟩ | ⟨r, hr_eq, hr_size, _⟩
              · rw [h0] at hcard_ge; simp at hcard_ge
              · unfold orbSize at hr_size; rw [hr_eq] at hcard_ge; have := G.hk; omega
              · unfold orbSize at hr_size; rw [hr_eq] at hcard_ge; omega
            have h2_dvd_i : 2 ∣ G.orbSize i := by
              have := (G.oPerm_pow_eq_one_iff (G.orbSize i)).mp hpow_one i₀
              rwa [hi₁_size] at this
            have hi_dvd_2t : G.orbSize i ∣ 2 * t := (G.oPerm_pow_eq_one_iff (2 * t)).mp ho_2t i
            have ht_dvd_half : t ∣ G.orbSize i / 2 := by
              apply ht_min_dvd
              dsimp only [φ₁]
              rw [hs₁_eq2, ← pow_mul, Nat.mul_div_cancel' h2_dvd_i]
              exact hpow_one
            have h2t_dvd_i : 2 * t ∣ G.orbSize i := by
              rcases ht_dvd_half with ⟨c, hc⟩
              refine ⟨c, ?_⟩
              have hdiv : 2 * (G.orbSize i / 2) = G.orbSize i := Nat.mul_div_cancel' h2_dvd_i
              calc G.orbSize i = 2 * (G.orbSize i / 2) := hdiv.symm
                _ = 2 * (t * c) := by rw [hc]
                _ = 2 * t * c := by ring
            exact Nat.dvd_antisymm hi_dvd_2t h2t_dvd_i
          refine ⟨hk_odd, t, hk2_dvd_t, ht_dvd_S, ?_⟩
          have hmem2 : i₂ ∈ (Finset.univ.erase i₀ : Finset (Fin G.numOrbits)) :=
            Finset.mem_erase.mpr ⟨hi₂_ne, Finset.mem_univ i₂⟩
          rw [← G.sum_orbSize, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ hmem2, hi₁_size, hj_size]
          rw [Finset.sum_congr rfl fun i hi =>
            hall_third i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
          have hcard3 : ((Finset.univ.erase i₀).erase i₂ : Finset (Fin G.numOrbits)).card =
              G.aParam * k - 1 := by
            rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_fin, G.numOrbits_eq]
            omega
          rw [Finset.sum_const, hcard3, smul_eq_mul]
          ring
    · -- **Type A (`s₁ = k + 2`, `i₁ = i₀`)**
      right; left
      have hi₁_eq_i₀ : i₁ = i₀ := by
        have hmem : G.orbRep i₀ ∈ G.orbSet i₁ := by
          rw [← hfix_eq]; exact hi₀_sub (G.orbRep_mem_orbSet i₀)
        exact ((G.mem_orbSet_iff i₁ _).mp hmem).symm.trans (G.orbOf_orbRep i₀)
      subst i₁
      have hs₁_eq : s₁ = k + 2 := hi₁_size
      -- Every other orbit `i ≠ i₀` has `orbSize i > k + 2`, so `oPerm ^ (orbSize i) = 1`!
      have hne_gt : ∀ i : Fin G.numOrbits, i ≠ i₀ → k + 2 < G.orbSize i := by
        intro i hi
        have hge : k + 2 ≤ G.orbSize i := by rw [← hs₁_eq]; exact hs₁_le i
        by_contra hle
        have heq : G.orbSize i = k + 2 := by omega
        have hmem : G.orbRep i ∈ G.fixSet φ₁ := by
          rw [G.mem_fixSet_iff]
          exact (G.orbSize_dvd_iff_rep i s₁).mp (by rw [heq, hs₁_eq])
        rw [hfix_eq, G.mem_orbSet_iff, G.orbOf_orbRep] at hmem
        exact hi hmem
      -- `φ₁` acts fixed-point-freely on `S = outN (orbRep i₀) \ orbSet i₀` (size `d - 1`)
      let u₀ : V d k := G.orbRep i₀
      let S : Finset (V d k) := G.outN u₀ \ G.orbSet i₀
      have hS_card : S.card = d - 1 := by
        have hcard_inter : (G.outN u₀ ∩ G.orbSet i₀).card = 1 :=
          hi₁_deg u₀ (G.orbRep_mem_orbSet i₀)
        have hadd := Finset.card_sdiff_add_card_inter (G.outN u₀) (G.orbSet i₀)
        rw [G.card_outN, hcard_inter] at hadd
        change S.card + 1 = d at hadd
        omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; have := G.hd; omega)
      have hu₀_fix : φ₁ u₀ = u₀ := (G.mem_fixSet_iff φ₁ u₀).mp (hi₀_sub (G.orbRep_mem_orbSet i₀))
      have hS_inv : ∀ x ∈ S, φ₁ x ∈ S := by
        intro x hx
        rw [Finset.mem_sdiff, G.mem_outN_iff] at hx ⊢
        refine ⟨by rw [← hu₀_fix, hφ₁_aut, hx.1], ?_⟩
        intro hmem
        have hx_orb : x ∈ G.orbSet i₀ := by
          have : G.orbOf (φ₁ x) = G.orbOf x := G.orbOf_oPerm_pow s₁ x
          rw [G.mem_orbSet_iff] at hmem ⊢
          rwa [← this]
        exact hx.2 hx_orb
      have hS_fpf : ∀ x ∈ S, φ₁ x ≠ x := by
        intro x hx hfx
        have hx_mem : x ∈ G.orbSet i₀ := by rw [← hfix_eq, G.mem_fixSet_iff]; exact hfx
        exact (Finset.mem_sdiff.mp hx).2 hx_mem
      have hfix_triv : ∀ t : ℕ, 0 < t → (∃ x ∈ S, (φ₁ ^ t) x = x) → φ₁ ^ t = 1 := by
        intro t _ ⟨x, hxS, hxt⟩
        by_contra hne1
        have hψ_aut : G.IsAut (φ₁ ^ t) := hφ₁_aut.pow t
        have hsub0 : G.orbSet i₀ ⊆ G.fixSet (φ₁ ^ t) := by
          intro z hz
          have hz1 : φ₁ z = z := (G.mem_fixSet_iff φ₁ z).mp (hi₀_sub hz)
          rw [G.mem_fixSet_iff]
          have hpow_fix : ∀ m : ℕ, (φ₁ ^ m) z = z := fun m => by
            induction m with
            | zero => simp
            | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hz1]
          exact hpow_fix t
        have hx_not_orb : x ∉ G.orbSet i₀ := (Finset.mem_sdiff.mp hxS).2
        have hx_fix : x ∈ G.fixSet (φ₁ ^ t) := (G.mem_fixSet_iff _ _).mpr hxt
        have hcard_ge : k + 3 ≤ (G.fixSet (φ₁ ^ t)).card := by
          have hsub : insert x (G.orbSet i₀) ⊆ G.fixSet (φ₁ ^ t) :=
            Finset.insert_subset hx_fix hsub0
          calc k + 3 = (G.orbSet i₀).card + 1 := by unfold orbSize at hi₁_size; omega
            _ = (insert x (G.orbSet i₀)).card := (Finset.card_insert_of_notMem hx_not_orb).symm
            _ ≤ (G.fixSet (φ₁ ^ t)).card := Finset.card_le_card hsub
        rcases G.minimal_fixSet_cases hmin hψ_aut hne1 with h0 | ⟨j, hj_eq, hj_size⟩ | ⟨j, hj_eq, hj_size, _⟩
        · rw [h0] at hcard_ge; simp at hcard_ge
        · unfold orbSize at hj_size; rw [hj_eq] at hcard_ge; have := G.hk; omega
        · unfold orbSize at hj_size; rw [hj_eq] at hcard_ge; omega
      obtain ⟨t, ht_ge2, ht_dvd_S, hφt_one, ht_min_dvd⟩ :=
        uniform_cycle_of_fix_trivial φ₁ S hS_ne hS_inv hS_fpf hfix_triv
      rw [hS_card] at ht_dvd_S
      have ho_kt : G.oPerm ^ ((k + 2) * t) = 1 := by
        simpa [φ₁, hs₁_eq, pow_mul] using hφt_one
      have hall_rest : ∀ i : Fin G.numOrbits, i ≠ i₀ → G.orbSize i = (k + 2) * t := by
        intro i hi
        have hgt := hne_gt i hi
        have hpow_one : G.oPerm ^ (G.orbSize i) = 1 := by
          by_contra hne1
          have hsub : G.orbSet i ⊆ G.fixSet (G.oPerm ^ G.orbSize i) := fun u hu =>
            (G.mem_fixSet_iff _ _).mpr ((G.orbSize_dvd_iff i _).mp dvd_rfl u hu)
          have hcard_ge : k + 3 ≤ (G.fixSet (G.oPerm ^ G.orbSize i)).card := by
            have := Finset.card_le_card hsub
            unfold orbSize at hgt
            omega
          rcases G.minimal_fixSet_cases hmin (G.isAut_oPerm_pow (G.orbSize i)) hne1 with
            h0 | ⟨r, hr_eq, hr_size⟩ | ⟨r, hr_eq, hr_size, _⟩
          · rw [h0] at hcard_ge; simp at hcard_ge
          · unfold orbSize at hr_size; rw [hr_eq] at hcard_ge; have := G.hk; omega
          · unfold orbSize at hr_size; rw [hr_eq] at hcard_ge; omega
        have hk2_dvd : (k + 2) ∣ G.orbSize i := by
          have := (G.oPerm_pow_eq_one_iff (G.orbSize i)).mp hpow_one i₀
          rwa [hi₁_size] at this
        have hi_dvd : G.orbSize i ∣ (k + 2) * t := (G.oPerm_pow_eq_one_iff ((k + 2) * t)).mp ho_kt i
        have ht_dvd_q : t ∣ G.orbSize i / (k + 2) := by
          apply ht_min_dvd
          dsimp only [φ₁]
          rw [hs₁_eq, ← pow_mul, Nat.mul_div_cancel' hk2_dvd]
          exact hpow_one
        have hkt_dvd : (k + 2) * t ∣ G.orbSize i := by
          rcases ht_dvd_q with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have hdiv : (k + 2) * (G.orbSize i / (k + 2)) = G.orbSize i := Nat.mul_div_cancel' hk2_dvd
          calc G.orbSize i = (k + 2) * (G.orbSize i / (k + 2)) := hdiv.symm
            _ = (k + 2) * (t * c) := by rw [hc]
            _ = (k + 2) * t * c := by ring
        exact Nat.dvd_antisymm hi_dvd hkt_dvd
      refine ⟨i₀, t, ht_ge2, ht_dvd_S, hi₁_size, hall_rest, ?_⟩
      rw [← G.sum_orbSize, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₁_size]
      rw [Finset.sum_congr rfl fun i hi => hall_rest i (Finset.mem_erase.mp hi).1]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin, G.numOrbits_eq, Nat.add_sub_cancel_left, smul_eq_mul]

end MinimalClassification

section EliminateKGeFour

private lemma pow_gt_linear_of_ge_five {d m : ℕ} (hd : 2 ≤ d) (hm : 5 ≤ m) :
    1 + d * (2 * m + 2) < d ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
      have h5 : d ^ 5 = d * d * d * d * d := by ring
      have h2 : 16 * d ≤ d ^ 5 := by
        have h4 : 16 ≤ d ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ d ^ 4 := Nat.pow_le_pow_left hd 4
        calc 16 * d ≤ d ^ 4 * d := Nat.mul_le_mul_right d h4
          _ = d ^ 5 := by ring
      nlinarith
  | succ m hm ih =>
      have hstep : 2 * d ^ m ≤ d ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right (d ^ m) hd
      nlinarith

/-- Eliminates any minimal-`d` `ExcessOne d k` for `k ≥ 4`. -/
private theorem no_minimal_excessOne_ge_four {d k : ℕ} (hk4 : 4 ≤ k)
    (G : ExcessOne d k)
    (hmin : ∀ d' : ℕ, 2 ≤ d' → d' < d → IsEmpty (ExcessOne d' k)) : False := by
  have hd2 : 2 ≤ d := G.hd
  have ha1 : 1 ≤ G.aParam := G.aParam_pos
  have ha_le : G.aParam ≤ d := G.aParam_le_d
  have hqb : d ^ (k / 2) ≤ 1 + G.aParam * (k + 1) :=
    G.d_pow_le_quotient_bound (j := k / 2) (by omega) (by omega)
  have hqb_d : d ^ (k / 2) ≤ 1 + d * (k + 1) :=
    le_trans hqb (by nlinarith)
  -- First force `k ≤ 9`
  have hk_le9 : k ≤ 9 := by
    by_contra hgt
    have hm5 : 5 ≤ k / 2 := by omega
    have hpow := pow_gt_linear_of_ge_five hd2 hm5
    have hk_le : k + 1 ≤ 2 * (k / 2) + 2 := by omega
    have h1 : 1 + d * (k + 1) ≤ 1 + d * (2 * (k / 2) + 2) := by nlinarith
    omega
  -- Now bound `d` for each `k ∈ 4..9`, getting `d ≤ 6`
  have hd_le6 : d ≤ 6 := by
    interval_cases k
    · -- k = 4, j = 2: d^2 ≤ 1 + 5d ⇒ d ≤ 5
      change d ^ 2 ≤ 1 + d * 5 at hqb_d; nlinarith
    · -- k = 5, j = 2: d^2 ≤ 1 + 6d ⇒ d ≤ 6
      change d ^ 2 ≤ 1 + d * 6 at hqb_d; nlinarith
    · -- k = 6, j = 3: d^3 ≤ 1 + 7d ⇒ d ≤ 2
      change d ^ 3 ≤ 1 + d * 7 at hqb_d
      by_contra hgt
      have hsq : 36 ≤ d ^ 2 := by nlinarith
      have hcu : d ^ 3 = d * d ^ 2 := by ring
      nlinarith
    · -- k = 7, j = 3: d^3 ≤ 1 + 8d ⇒ d ≤ 2
      change d ^ 3 ≤ 1 + d * 8 at hqb_d
      by_contra hgt
      have hsq : 36 ≤ d ^ 2 := by nlinarith
      have hcu : d ^ 3 = d * d ^ 2 := by ring
      nlinarith
    · -- k = 8, j = 4: d^4 ≤ 1 + 9d ⇒ d ≤ 2
      change d ^ 4 ≤ 1 + d * 9 at hqb_d
      by_contra hgt
      have hsq : 36 ≤ d ^ 2 := by nlinarith
      have h4 : d ^ 4 = d ^ 2 * d ^ 2 := by ring
      nlinarith
    · -- k = 9, j = 4: d^4 ≤ 1 + 10d ⇒ d ≤ 2
      change d ^ 4 ≤ 1 + d * 10 at hqb_d
      by_contra hgt
      have hsq : 36 ≤ d ^ 2 := by nlinarith
      have h4 : d ^ 4 = d ^ 2 * d ^ 2 := by ring
      nlinarith
  have hclass := G.minimal_orbit_classification hmin
  -- Rule out Type B2 immediately: `k ≥ 4` odd ⇒ `k + 2 ≥ 7`, but `(k + 2) ∣ d` and `d ≤ 6`!
  have hno_B2 : ¬ (k % 2 = 1 ∧ ∃ t : ℕ, (k + 2) ∣ t ∧ t ∣ d ∧
      moore d k + 1 = 2 + (k + 2) + (G.aParam * k - 1) * (2 * t)) := by
    rintro ⟨hk_odd, t, hkt, htd, _⟩
    have hkd : (k + 2) ∣ d := dvd_trans hkt htd
    have hle := Nat.le_of_dvd (by omega) hkd
    omega
  -- Check the finite set of `(k, d, a)` with `4 ≤ k ≤ 9`, `2 ≤ d ≤ 6`, `1 ≤ a ≤ d`
  have hN_check :
      (1 + G.aParam * k) ∣ (moore d k + 1) ∨
      (∃ t : ℕ, 2 ≤ t ∧ t ∣ (d - 1) ∧ moore d k + 1 = (k + 2) + G.aParam * k * ((k + 2) * t)) ∨
      (∃ t : ℕ, 2 ≤ t ∧ t ∣ d ∧ moore d k + 1 = 2 + G.aParam * k * (2 * t)) := by
    rcases hclass with ⟨ω, _, _, hN⟩ | ⟨_, t, ht2, htd, _, _, hN⟩ | ⟨_, t, ht2, htd, _, _, hN⟩ | hB2
    · exact Or.inl ⟨ω, by linarith⟩
    · exact Or.inr (Or.inl ⟨t, ht2, htd, hN⟩)
    · exact Or.inr (Or.inr ⟨t, ht2, htd, hN⟩)
    · exact absurd hB2 hno_B2
  -- Extract `a` as a plain `ℕ` so `interval_cases` does not touch `G`'s type
  set a : ℕ := G.aParam with ha_def
  have hcheck_aux : ∀ (k0 d0 a0 : ℕ),
      4 ≤ k0 → k0 ≤ 9 → 2 ≤ d0 → d0 ≤ 6 → 1 ≤ a0 → a0 ≤ d0 →
      d0 ^ (k0 / 2) ≤ 1 + a0 * (k0 + 1) →
      ((1 + a0 * k0) ∣ (moore d0 k0 + 1) ∨
       (∃ t : ℕ, 2 ≤ t ∧ t ∣ (d0 - 1) ∧ moore d0 k0 + 1 = (k0 + 2) + a0 * k0 * ((k0 + 2) * t)) ∨
       (∃ t : ℕ, 2 ≤ t ∧ t ∣ d0 ∧ moore d0 k0 + 1 = 2 + a0 * k0 * (2 * t))) →
      k0 = 7 ∧ d0 = 2 ∧ a0 = 1 := by
    intro k0 d0 a0 hk0l hk0u hd0l hd0u ha0l ha0u hbd hdisj
    have hfinite :
        (1 + a0 * k0) ∣ (moore d0 k0 + 1) ∨
        (∃ t ∈ Finset.Icc 2 (d0 - 1), t ∣ (d0 - 1) ∧ moore d0 k0 + 1 = (k0 + 2) + a0 * k0 * ((k0 + 2) * t)) ∨
        (∃ t ∈ Finset.Icc 2 d0, t ∣ d0 ∧ moore d0 k0 + 1 = 2 + a0 * k0 * (2 * t)) := by
      rcases hdisj with h1 | ⟨t, ht2, htd, hN⟩ | ⟨t, ht2, htd, hN⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨t, Finset.mem_Icc.mpr ⟨ht2, Nat.le_of_dvd (by omega) htd⟩, htd, hN⟩)
      · exact Or.inr (Or.inr ⟨t, Finset.mem_Icc.mpr ⟨ht2, Nat.le_of_dvd (by omega) htd⟩, htd, hN⟩)
    interval_cases k0 <;> interval_cases d0 <;> interval_cases a0 <;>
      first
      | (exfalso; revert hbd; decide)
      | (exfalso; revert hfinite; decide)
      | exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hk7, hd2', ha1'⟩ := hcheck_aux k d a hk4 hk_le9 hd2 hd_le6 ha1 ha_le hqb hN_check
  exact G.no_d2_k7_a1 hd2' hk7 (by rw [← ha_def]; exact ha1')

/-- Main `k ≥ 4` theorem: no `(d, k; +1)`-digraph exists for any `d ≥ 2, k ≥ 4`. -/
theorem no_excessOne_ge_four {d k : ℕ} (hk4 : 4 ≤ k) (G : ExcessOne d k) : False := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      exact no_minimal_excessOne_ge_four hk4 G fun d' hd'2 hd'lt =>
        ⟨fun G' => ih d' hd'lt G'⟩

end EliminateKGeFour

end ExcessOne

end ARX2109

namespace ARX2109

open Polynomial

/-!
# Irreducibility of `F_{n, k}(x) = Φ_n(1 + x + ... + x^k)` for `k = 2, 3`

Unified self-contained autocorrelation proof (simplifying Kaur–Kumar, arXiv:2608.08997,
via the embedding AM-GM inequality `∑_σ (|σ(p₀)|² + |σ(p_{k+1})|²) > ∑_σ |σ(ζ_n) - 1|²`,
which forces at most one middle nonzero coefficient simultaneously for all `k ≥ 2, n ≥ 3`):
1. `F_{n, 2}` is irreducible over `ℚ` for all `n ≥ 3, n ≠ 4`, and
   `F_{4, 2} = (X² + 1)(X² + 2X + 2)` (both irreducible over `ℚ`).
2. `F_{n, 3}` is irreducible over `ℚ` for all `n ≥ 3, n ≠ 10`, and
   `F_{10, 3} = Φ₅(X) * H10_3(X)` with `H10_3` monic of degree 8 and irreducible over `ℚ`.
-/

section CyclotomicHelpers

/-- Geometric sum polynomial `s_k(x) = 1 + x + ... + x^k` over any semiring `R`. -/
noncomputable def skPoly (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  ∑ l ∈ Finset.range (k + 1), X ^ l

lemma skPoly_monic (R : Type*) [Semiring R] [Nontrivial R] (k : ℕ) : (skPoly R k).Monic := by
  unfold skPoly
  rw [Finset.sum_range_succ, add_comm]
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow k)
  rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Polynomial.coeff_X_pow]
  have hxm : x ≠ m := by have := Finset.mem_range.mp hx; omega
  simp [hxm.symm]

lemma skPoly_natDegree (R : Type*) [Semiring R] [Nontrivial R] (k : ℕ) :
    (skPoly R k).natDegree = k := by
  unfold skPoly
  rw [Finset.sum_range_succ, add_comm]
  have hlt : (∑ x ∈ Finset.range k, (X : R[X]) ^ x).degree < ((X : R[X]) ^ k).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Polynomial.coeff_X_pow]
    have hxm : x ≠ m := by have := Finset.mem_range.mp hx; omega
    simp [hxm.symm]
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlt
  rw [Polynomial.degree_X_pow] at hdeg
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma map_skPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    (skPoly R k).map f = skPoly S k := by
  simp [skPoly, Polynomial.map_sum]

lemma skPoly_two (R : Type*) [Semiring R] : skPoly R 2 = 1 + X + X ^ 2 := by
  simp [skPoly, Finset.sum_range_succ]

lemma skPoly_three (R : Type*) [Semiring R] : skPoly R 3 = 1 + X + X ^ 2 + X ^ 3 := by
  simp [skPoly, Finset.sum_range_succ]

lemma cyclotomic_four_rat : cyclotomic 4 ℚ = X ^ 2 + 1 := by
  have h4 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 4) ℚ
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two] at h4
  have hfac : (X : ℚ[X]) ^ 4 - 1 = (X - 1) * ((X + 1) * (X ^ 2 + 1)) := by ring
  rw [hfac] at h4
  have hne1 : (X - 1 : ℚ[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)
  have hne2 : (X + 1 : ℚ[X]) ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℚ)
  exact mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 h4)

lemma cyclotomic_five_rat : cyclotomic 5 ℚ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime ℚ 5]
  simp [Finset.sum_range_succ]

lemma cyclotomic_ten_rat : cyclotomic 10 ℚ = 1 - X + X ^ 2 - X ^ 3 + X ^ 4 := by
  have h10 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 10) ℚ
  have hdiv : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_five_rat] at h10
  have hfac : (X : ℚ[X]) ^ 10 - 1 =
      (X - 1) * ((X + 1) * ((1 + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4))) := by
    ring
  rw [hfac] at h10
  have hne1 : (X - 1 : ℚ[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)
  have hne2 : (X + 1 : ℚ[X]) ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℚ)
  have hne5 : (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℚ[X]) ≠ 0 := by
    rw [← cyclotomic_five_rat]
    exact Polynomial.cyclotomic_ne_zero 5 ℚ
  exact mul_left_cancel₀ hne5 (mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 h10))

/-- Explicit degree-8 irreducible factor of `F_{10, 3}`. -/
noncomputable def H10_3 : ℚ[X] :=
  1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + X ^ 8

private lemma H10_3_tail_deg_lt :
    (1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 : ℚ[X]).degree <
      ((X : ℚ[X]) ^ 8).degree := by
  rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hne0 : m ≠ 0 := by omega
  have hne1 : 1 ≠ m := by omega
  have hne2 : m ≠ 2 := by omega
  have hne3 : m ≠ 3 := by omega
  have hne4 : m ≠ 4 := by omega
  have hne5 : m ≠ 5 := by omega
  have hne6 : m ≠ 6 := by omega
  have hne7 : m ≠ 7 := by omega
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X,
    hne0, hne1, hne2, hne3, hne4, hne5, hne6, hne7]

lemma H10_3_monic : H10_3.Monic := by
  unfold H10_3
  have hrew : (1 : ℚ[X]) + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 +
      3 * X ^ 7 + X ^ 8 =
      X ^ 8 + (1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7) := by
    ring
  rw [hrew]
  exact (Polynomial.monic_X_pow 8).add_of_left H10_3_tail_deg_lt

lemma H10_3_natDegree : H10_3.natDegree = 8 := by
  unfold H10_3
  have hrew : (1 : ℚ[X]) + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 +
      3 * X ^ 7 + X ^ 8 =
      X ^ 8 + (1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7) := by
    ring
  rw [hrew]
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt H10_3_tail_deg_lt
  rw [Polynomial.degree_X_pow] at hdeg
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma F_10_3_eq : (cyclotomic 10 ℚ).comp (skPoly ℚ 3) = cyclotomic 5 ℚ * H10_3 := by
  rw [cyclotomic_ten_rat, cyclotomic_five_rat, skPoly_three, H10_3]
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.pow_comp]
  ring

lemma F_4_2_eq : (cyclotomic 4 ℚ).comp (skPoly ℚ 2) = (X ^ 2 + 1) * (X ^ 2 + 2 * X + 2) := by
  rw [cyclotomic_four_rat, skPoly_two]
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp]
  ring

lemma X_sq_add_one_irred_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  rw [← cyclotomic_four_rat]
  exact Polynomial.cyclotomic.irreducible_rat (by omega)

lemma X_sq_add_two_X_add_two_irred_rat : Irreducible (X ^ 2 + 2 * X + 2 : ℚ[X]) := by
  have htail_lt : (2 * X + 2 : ℚ[X]).degree < ((X : ℚ[X]) ^ 2).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    have h2 : (2 : ℚ[X]) = Polynomial.C 2 := rfl
    rw [Polynomial.coeff_add, h2, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp [h0, h1]
  have hmon : (X ^ 2 + 2 * X + 2 : ℚ[X]).Monic := by
    have : (X ^ 2 + 2 * X + 2 : ℚ[X]) = X ^ 2 + (2 * X + 2) := by ring
    rw [this]
    exact (Polynomial.monic_X_pow 2).add_of_left htail_lt
  have hdeg : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by
    have : (X ^ 2 + 2 * X + 2 : ℚ[X]) = X ^ 2 + (2 * X + 2) := by ring
    rw [this]
    have hd := Polynomial.degree_add_eq_left_of_degree_lt htail_lt
    rw [Polynomial.degree_X_pow] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hnoroot : ∀ q : ℚ, (X ^ 2 + 2 * X + 2 : ℚ[X]).eval q ≠ 0 := by
    intro q
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    nlinarith [sq_nonneg (q + 1)]
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
    have hd : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        let r : ℚ := -a.coeff 0 / a.coeff 1
        have ha1_ne : a.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr ha0
          rwa [Polynomial.leadingCoeff, ha1] at this
        have ha_eq : a = Polynomial.C (a.coeff 1) * X + Polynomial.C (a.coeff 0) := by
          ext m
          match m with
          | 0 => simp
          | 1 => simp
          | m + 2 =>
              have hgt : a.natDegree < m + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have hev : a.eval r = 0 := by
          rw [ha_eq]
          simp [r]
          field_simp [ha1_ne]
          ring
        have htot : (X ^ 2 + 2 * X + 2 : ℚ[X]).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hev, zero_mul]
        exact hnoroot r htot

end CyclotomicHelpers

section AutocorrelationEngine

/-- Canonical primitive `n`-th root of unity `ζ_n = exp(2π i / n) ∈ ℂ`. -/
noncomputable def zetaC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

lemma zetaC_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zetaC n) n :=
  Complex.isPrimitiveRoot_exp n hn

lemma zetaC_norm {n : ℕ} (_hn : n ≠ 0) : ‖zetaC n‖ = 1 := by
  unfold zetaC
  have harg : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma zetaC_conj {n : ℕ} (hn : n ≠ 0) : starRingEnd ℂ (zetaC n) = (zetaC n)⁻¹ := by
  have h1 : ‖zetaC n‖ = 1 := zetaC_norm hn
  have hns : Complex.normSq (zetaC n) = 1 := by
    rw [← Complex.sq_norm, h1, one_pow]
  have hmul : zetaC n * starRingEnd ℂ (zetaC n) = 1 := by
    rw [Complex.mul_conj, hns, Complex.ofReal_one]
  have hne : zetaC n ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Cyclotomic subfield `K_n = ℚ(ζ_n) ⊆ ℂ`. -/
noncomputable abbrev CycField (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({zetaC n} : Set ℂ)

/-- `ζ_n` viewed as an element of `CycField n`. -/
noncomputable def zetaK (n : ℕ) : CycField n :=
  ⟨zetaC n, IntermediateField.mem_adjoin_simple_self ℚ (zetaC n)⟩

lemma zetaK_val (n : ℕ) : ((zetaK n : CycField n) : ℂ) = zetaC n := rfl

lemma conj_mem_cycField {n : ℕ} (hn : n ≠ 0) {x : ℂ} (hx : x ∈ CycField n) :
    starRingEnd ℂ x ∈ CycField n := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | starRingEnd ℂ z ∈ CycField n}
      mul_mem' := fun {a b} ha hb => by
        show starRingEnd ℂ (a * b) ∈ CycField n
        rw [map_mul]; exact mul_mem ha hb
      one_mem' := by
        show starRingEnd ℂ (1 : ℂ) ∈ CycField n
        rw [map_one]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        show starRingEnd ℂ (a + b) ∈ CycField n
        rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        show starRingEnd ℂ (0 : ℂ) ∈ CycField n
        rw [map_zero]; exact zero_mem _
      inv_mem' := fun a ha => by
        show starRingEnd ℂ a⁻¹ ∈ CycField n
        rw [map_inv₀]; exact inv_mem ha
      algebraMap_mem' := fun q => by
        show starRingEnd ℂ (algebraMap ℚ ℂ q) ∈ CycField n
        have hq : starRingEnd ℂ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by simp
        rw [hq]
        exact (CycField n).algebraMap_mem q }
  have hle : CycField n ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    change starRingEnd ℂ (zetaC n) ∈ CycField n
    rw [zetaC_conj hn]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaC n))
  exact hle hx

/-- Complex conjugation restricted to `CycField n →+* CycField n`. -/
noncomputable def conjK {n : ℕ} (hn : n ≠ 0) : CycField n →+* CycField n where
  toFun x := ⟨starRingEnd ℂ x.1, conj_mem_cycField hn x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma conjK_val {n : ℕ} (hn : n ≠ 0) (x : CycField n) :
    ((conjK hn x : CycField n) : ℂ) = starRingEnd ℂ x.1 := rfl

lemma conjK_conjK {n : ℕ} (hn : n ≠ 0) (x : CycField n) :
    conjK hn (conjK hn x) = x := Subtype.ext (Complex.conj_conj x.1)

lemma conjK_zetaK {n : ℕ} (hn : n ≠ 0) : conjK hn (zetaK n) = (zetaK n)⁻¹ :=
  Subtype.ext (zetaC_conj hn)

lemma cycField_algHom_ext {n : ℕ} {f g : CycField n →ₐ[ℚ] ℂ}
    (h : f (zetaK n) = g (zetaK n)) : f = g := by
  ext x
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ CycField n, f ⟨z, hz⟩ = g ⟨z, hz⟩}
      mul_mem' := by
        rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
        refine ⟨mul_mem ha hb, ?_⟩
        change f (⟨a, ha⟩ * ⟨b, hb⟩) = g (⟨a, ha⟩ * ⟨b, hb⟩)
        rw [map_mul, map_mul, hfa, hfb]
      one_mem' := ⟨one_mem _, by
        change f 1 = g 1; rw [map_one, map_one]⟩
      add_mem' := by
        rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
        refine ⟨add_mem ha hb, ?_⟩
        change f (⟨a, ha⟩ + ⟨b, hb⟩) = g (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, hfa, hfb]
      zero_mem' := ⟨zero_mem _, by
        change f 0 = g 0; rw [map_zero, map_zero]⟩
      inv_mem' := by
        rintro a ⟨ha, hfa⟩
        refine ⟨inv_mem ha, ?_⟩
        change f (⟨a, ha⟩⁻¹) = g (⟨a, ha⟩⁻¹)
        rw [map_inv₀, map_inv₀, hfa]
      algebraMap_mem' := fun q => ⟨(CycField n).algebraMap_mem q, by
        change f (algebraMap ℚ (CycField n) q) = g (algebraMap ℚ (CycField n) q)
        rw [AlgHom.commutes, AlgHom.commutes]⟩ }
  have hle : CycField n ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨IntermediateField.mem_adjoin_simple_self ℚ (zetaC n), h⟩
  obtain ⟨hx', hfg⟩ := hle x.2
  exact hfg

lemma algHom_conjK {n : ℕ} (hn : n ≠ 0) (σ : CycField n →ₐ[ℚ] ℂ) (x : CycField n) :
    σ (conjK hn x) = starRingEnd ℂ (σ x) := by
  let f : CycField n →ₐ[ℚ] ℂ :=
    { toFun := fun y => σ (conjK hn y)
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun q => by
        have hq : conjK hn (algebraMap ℚ (CycField n) q) = algebraMap ℚ (CycField n) q :=
          Subtype.ext (by simp)
        rw [hq, AlgHom.commutes] }
  let g : CycField n →ₐ[ℚ] ℂ :=
    { toFun := fun y => starRingEnd ℂ (σ y)
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun q => by
        rw [AlgHom.commutes]; simp }
  have hfg : f = g := by
    apply cycField_algHom_ext
    change σ (conjK hn (zetaK n)) = starRingEnd ℂ (σ (zetaK n))
    rw [conjK_zetaK hn, map_inv₀]
    have hpow : (σ (zetaK n)) ^ n = 1 := by
      rw [← map_pow]
      have hz : (zetaK n) ^ n = 1 := Subtype.ext (by
        change (zetaC n) ^ n = 1
        exact (zetaC_isPrimitiveRoot hn).pow_eq_one)
      rw [hz, map_one]
    have hnorm : ‖σ (zetaK n)‖ = 1 := by
      have hnp : ‖σ (zetaK n)‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ‖σ (zetaK n)‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg _) hn
        simp at h1; linarith
      · have h1 : 1 ^ n < ‖σ (zetaK n)‖ ^ n := pow_lt_pow_left₀ hgt (by norm_num) hn
        simp at h1; linarith
    have hns : Complex.normSq (σ (zetaK n)) = 1 := by rw [← Complex.sq_norm, hnorm, one_pow]
    have hmul : σ (zetaK n) * starRingEnd ℂ (σ (zetaK n)) = 1 := by
      rw [Complex.mul_conj, hns, Complex.ofReal_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  exact AlgHom.congr_fun hfg x

lemma algHom_zetaK_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) (σ : CycField n →ₐ[ℚ] ℂ) :
    IsPrimitiveRoot (σ (zetaK n)) n := by
  have hprim := zetaC_isPrimitiveRoot hn
  have hmin : minpoly ℚ (zetaC n) = cyclotomic n ℚ := by
    have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn⟩
    exact (hprim.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))).symm
  have hcy0 : Polynomial.aeval (zetaK n) (cyclotomic n ℚ) = 0 := by
    apply Subtype.ext
    have hval : (CycField n).val (Polynomial.aeval (zetaK n) (cyclotomic n ℚ)) =
        Polynomial.aeval (zetaC n) (cyclotomic n ℚ) :=
      (Polynomial.aeval_algHom_apply (CycField n).val (zetaK n) (cyclotomic n ℚ)).symm
    change (CycField n).val (Polynomial.aeval (zetaK n) (cyclotomic n ℚ)) = 0
    rw [hval, ← hmin]
    exact minpoly.aeval ℚ (zetaC n)
  have hσ0 : Polynomial.aeval (σ (zetaK n)) (cyclotomic n ℚ) = 0 := by
    have h := Polynomial.aeval_algHom_apply σ (zetaK n) (cyclotomic n ℚ)
    rw [hcy0, map_zero] at h
    exact h
  have hmap : (cyclotomic n ℂ).eval (σ (zetaK n)) = 0 := by
    rw [← Polynomial.map_cyclotomic n (algebraMap ℚ ℂ), ← Polynomial.eval₂_eq_eval_map]
    exact hσ0
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hmap
  rcases hmap with ⟨μ, hμ, hev⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hev
  rw [hev]
  exact (mem_primitiveRoots (Nat.pos_of_ne_zero hn)).mp hμ

lemma norm_sub_one_lt_two {z : ℂ} (hnorm : ‖z‖ = 1) (hne : z ≠ -1) : ‖z - 1‖ < 2 := by
  have hsq : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hzsq : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hnorm, one_pow]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  have hre_gt : -1 < z.re := by
    have hle : |z.re| ≤ 1 := by
      rw [abs_le]
      have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
      have h2 : (-z).re ≤ ‖-z‖ := Complex.re_le_norm (-z)
      simp [hnorm] at h1 h2
      exact ⟨by linarith, h1⟩
    have hge : -1 ≤ z.re := (abs_le.mp hle).1
    by_contra hnot
    have hre1 : z.re = -1 := by linarith
    have hzsq : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hnorm, one_pow]
    have him0 : z.im = 0 := by rw [hre1] at hzsq; nlinarith
    exact hne (Complex.ext (by simp [hre1]) (by simp [him0]))
  have hsq_lt : ‖z - 1‖ ^ 2 < 4 := by linarith
  nlinarith [norm_nonneg (z - 1)]

lemma cycField_finiteDimensional {n : ℕ} (hn : n ≠ 0) : FiniteDimensional ℚ (CycField n) := by
  apply IntermediateField.adjoin.finiteDimensional
  refine ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn, ?_⟩
  simp [(zetaC_isPrimitiveRoot hn).pow_eq_one]

/-- AM-GM trace lower bound: for nonzero integral `β ∈ CycField n`,
`∑_{σ : K →ₐ[ℚ] ℂ} ‖σ β‖² ≥ |K →ₐ[ℚ] ℂ|`. -/
lemma sum_embeddings_norm_sq_ge {n : ℕ} (hn : n ≠ 0)
    [I : Fintype (CycField n →ₐ[ℚ] ℂ)]
    {β : CycField n} (hβ0 : β ≠ 0) (hint : IsIntegral ℤ (β : ℂ)) :
    (Fintype.card (CycField n →ₐ[ℚ] ℂ) : ℝ) ≤
      ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ ^ 2 := by
  have : FiniteDimensional ℚ (CycField n) := cycField_finiteDimensional hn
  have hβ_int : IsIntegral ℤ β := by
    rcases hint with ⟨p, hp_mon, hp_ev⟩
    refine ⟨p, hp_mon, ?_⟩
    apply Subtype.ext
    change ((Polynomial.eval₂ (Int.castRingHom (CycField n)) β p : CycField n) : ℂ) = 0
    have hval : ((Polynomial.eval₂ (Int.castRingHom (CycField n)) β p : CycField n) : ℂ) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (β : ℂ) p := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      push_cast
      rfl
    rw [hval]
    exact hp_ev
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ β) := Algebra.isIntegral_norm ℚ hβ_int
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne0 : Algebra.norm ℚ β ≠ 0 := by
    rw [ne_eq, Algebra.norm_eq_zero_iff]
    exact hβ0
  have hz_ne0 : z ≠ 0 := by
    intro h0
    apply hnorm_ne0
    rw [← hz, h0, map_zero]
  have hprod_eq : ((z : ℚ) : ℂ) = ∏ σ : CycField n →ₐ[ℚ] ℂ, σ β := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ β
    rw [← hz] at h
    have hcast : algebraMap ℚ ℂ (algebraMap ℤ ℚ z) = ((z : ℚ) : ℂ) := by simp
    rw [hcast] at h
    rw [h]
    exact Finset.prod_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)
  have hprod_ge1 : (1 : ℝ) ≤ ∏ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ ^ 2 := by
    have hz_ge1 : (1 : ℝ) ≤ ‖((z : ℚ) : ℂ)‖ := by
      have hz_abs : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne0
      have hcast : ‖((z : ℚ) : ℂ)‖ = ((|z| : ℤ) : ℝ) := by
        rw [Rat.cast_intCast, Complex.norm_intCast, Int.cast_abs]
      rw [hcast]
      exact_mod_cast hz_abs
    have hnorm_prod : ‖∏ σ : CycField n →ₐ[ℚ] ℂ, σ β‖ = ∏ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ := by
      rw [norm_prod]
    rw [hprod_eq, hnorm_prod] at hz_ge1
    have hsq : (1 : ℝ) ≤ (∏ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖) ^ 2 := by nlinarith
    rwa [← Finset.prod_pow] at hsq
  let m : ℕ := Fintype.card (CycField n →ₐ[ℚ] ℂ)
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨(CycField n).val⟩
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hsum_w : ∑ _σ : CycField n →ₐ[ℚ] ℂ, ((1 : ℝ) / (m : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hm_posR)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun (_ : CycField n →ₐ[ℚ] ℂ) => (1 : ℝ) / (m : ℝ))
    (fun σ => ‖σ β‖ ^ 2)
    (fun _ _ => by positivity)
    hsum_w
    (fun _ _ => sq_nonneg _)
  have hrpow : ∏ σ : CycField n →ₐ[ℚ] ℂ, (‖σ β‖ ^ 2) ^ ((1 : ℝ) / (m : ℝ)) =
      (∏ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ ^ 2) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.finsetProd_rpow (Finset.univ : Finset (CycField n →ₐ[ℚ] ℂ))
      (fun σ => ‖σ β‖ ^ 2) (fun _ _ => sq_nonneg _) ((1 : ℝ) / (m : ℝ))
  rw [hrpow, ← Finset.mul_sum] at hamgm
  have h1le : (1 : ℝ) ≤ (∏ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ ^ 2) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.one_le_rpow hprod_ge1 (by positivity)
  have hdiv : (1 : ℝ) ≤ (1 : ℝ) / (m : ℝ) * ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ β‖ ^ 2 :=
    le_trans h1le hamgm
  have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hm_posR)
  rw [mul_one, ← mul_assoc, mul_one_div_cancel (ne_of_gt hm_posR), one_mul] at hmul
  exact hmul

/-- Conjugate reciprocal `f# = ∑_{i ≤ deg f} conjK(f_i) X^{deg f - i}` in `(CycField n)[X]`. -/
noncomputable def conjRecip {n : ℕ} (hn : n ≠ 0) (f : (CycField n)[X]) : (CycField n)[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (conjK hn (f.coeff i)) * X ^ (f.natDegree - i)

lemma conjRecip_eval_C {n : ℕ} (hn : n ≠ 0) (f : (CycField n)[X]) {t : ℂ} (ht : t ≠ 0) :
    ((conjRecip hn f).map (CycField n).val.toRingHom).eval t =
      t ^ f.natDegree * (f.map ((CycField n).val.toRingHom.comp (conjK hn))).eval t⁻¹ := by
  unfold conjRecip
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ f.natDegree := by have := Finset.mem_range.mp hi; omega
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    RingHom.comp_apply]
  rw [inv_pow, mul_left_comm (t ^ f.natDegree), ← pow_sub_mul_pow t hile, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero i ht), mul_one]

lemma map_val_injective (n : ℕ) :
    Function.Injective (Polynomial.map (CycField n).val.toRingHom) :=
  Polynomial.map_injective _ Subtype.val_injective

lemma conjRecip_mul {n : ℕ} (hn : n ≠ 0) {f g : (CycField n)[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    conjRecip hn (f * g) = conjRecip hn f * conjRecip hn g := by
  apply map_val_injective n
  apply eq_of_eval_ne_zero
  intro t ht
  rw [Polynomial.map_mul, Polynomial.eval_mul, conjRecip_eval_C hn (f * g) ht,
    conjRecip_eval_C hn f ht, conjRecip_eval_C hn g ht,
    Polynomial.natDegree_mul hf hg, pow_add, Polynomial.map_mul, Polynomial.eval_mul]
  ring

lemma conjRecip_X_sub_one {n : ℕ} (hn : n ≠ 0) :
    conjRecip hn (X - 1 : (CycField n)[X]) = -(X - 1) := by
  have hd : (X - 1 : (CycField n)[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  unfold conjRecip
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub,
    Polynomial.coeff_X_one, Polynomial.coeff_one, (by decide : ¬ (1 : ℕ) = 0), ↓reduceIte, sub_zero,
    map_neg, map_one]
  ring

lemma conjRecip_sk_sub_zeta {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    conjRecip hn (skPoly (CycField n) k - Polynomial.C (zetaK n)) =
      skPoly (CycField n) k - Polynomial.C ((zetaK n)⁻¹) * X ^ k := by
  let q : (CycField n)[X] := skPoly (CycField n) k - Polynomial.C (zetaK n)
  have hdeg : q.natDegree = k := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) k).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ k).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (k : WithBot ℕ) := by exact_mod_cast (by omega : 0 < k)
    have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree (skPoly_monic _ k).ne_zero, skPoly_natDegree] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  apply map_val_injective n
  apply eq_of_eval_ne_zero
  intro t ht
  change ((conjRecip hn q).map (CycField n).val.toRingHom).eval t = _
  rw [conjRecip_eval_C hn q ht, hdeg]
  have hq_map : q.map ((CycField n).val.toRingHom.comp (conjK hn)) =
      skPoly ℂ k - Polynomial.C ((zetaC n)⁻¹) := by
    simp only [q, Polynomial.map_sub, map_skPoly, Polynomial.map_C, RingHom.comp_apply]
    congr 2
    exact zetaC_conj hn
  rw [hq_map, Polynomial.eval_sub, Polynomial.eval_C]
  have hsk_inv : t ^ k * (skPoly ℂ k).eval t⁻¹ = (skPoly ℂ k).eval t := by
    unfold skPoly
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
    have h1 : ∑ l ∈ Finset.range (k + 1), t ^ k * (t⁻¹) ^ l =
        ∑ l ∈ Finset.range (k + 1), t ^ (k - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlk : l ≤ k := by have := Finset.mem_range.mp hl; omega
      rw [inv_pow, ← pow_sub_mul_pow t hlk, mul_assoc, mul_inv_cancel₀ (pow_ne_zero l ht), mul_one]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [h1]
    exact Finset.sum_range_reflect (fun j => t ^ j) (k + 1)
  rw [mul_sub, hsk_inv]
  simp only [Polynomial.map_sub, map_skPoly, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hziv : (CycField n).val.toRingHom (zetaK n)⁻¹ = (zetaC n)⁻¹ := by
    rw [map_inv₀]; rfl
  rw [hziv, mul_comm]

lemma common_root_q_conjRecip {n k : ℕ} (hn3 : 3 ≤ n) (hk2 : 2 ≤ k) {α : ℂ}
    (hq : ((skPoly (CycField n) k - Polynomial.C (zetaK n)).map (CycField n).val).eval α = 0)
    (hqs : ((conjRecip (by omega : n ≠ 0) (skPoly (CycField n) k - Polynomial.C (zetaK n))).map
      (CycField n).val).eval α = 0) :
    α = -(zetaC n)⁻¹ ∧ (-(zetaC n)⁻¹) ^ (k + 2) = 1 := by
  have hn0 : n ≠ 0 := by omega
  rw [conjRecip_sk_sub_zeta hn0 hk2] at hqs
  have hq' : (∑ l ∈ Finset.range (k + 1), α ^ l) = zetaC n := by
    rw [Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
      sub_eq_zero] at hq
    simpa [skPoly, Polynomial.eval_finsetSum, zetaK_val] using hq
  have hqs' : (∑ l ∈ Finset.range (k + 1), α ^ l) = (zetaC n)⁻¹ * α ^ k := by
    rw [Polynomial.map_sub, map_skPoly, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hqs
    simpa [skPoly, Polynomial.eval_finsetSum, zetaK_val] using hqs
  have hζ_ne0 : zetaC n ≠ 0 := by
    intro h0; have := zetaC_norm hn0; rw [h0, norm_zero] at this; norm_num at this
  have hαk : α ^ k = (zetaC n) ^ 2 := by
    have h1 : zetaC n = (zetaC n)⁻¹ * α ^ k := hq'.symm.trans hqs'
    calc α ^ k = zetaC n * ((zetaC n)⁻¹ * α ^ k) := by rw [← mul_assoc, mul_inv_cancel₀ hζ_ne0, one_mul]
      _ = zetaC n * zetaC n := by rw [← h1]
      _ = (zetaC n) ^ 2 := by ring
  have hα_norm : ‖α‖ = 1 := by
    have hnp : ‖α‖ ^ k = 1 := by
      rw [← norm_pow, hαk, norm_pow, zetaC_norm hn0, one_pow]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega : k ≠ 0)
      simp at this; linarith
    · have := pow_lt_pow_left₀ hgt (by norm_num) (by omega : k ≠ 0)
      simp at this; linarith
  have hα_ne1 : α ≠ 1 := by
    intro h1
    rw [h1] at hq'
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hq'
    have hnorm := congrArg norm hq'
    rw [zetaC_norm hn0, Complex.norm_natCast] at hnorm
    have hk_ge3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
    linarith
  have hgeom : (α - 1) * zetaC n = α ^ (k + 1) - 1 := by
    rw [← hq']; exact mul_geom_sum α (k + 1)
  have hnorm_eq : ‖α ^ (k + 1) - 1‖ = ‖α - 1‖ := by
    rw [← hgeom, norm_mul, zetaC_norm hn0, mul_one]
  have hre_eq : (α ^ (k + 1)).re = α.re := by
    have hsq1 : ‖α - 1‖ ^ 2 = 2 - 2 * α.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hzsq : α.re * α.re + α.im * α.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hα_norm, one_pow]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      linarith
    have hsq2 : ‖α ^ (k + 1) - 1‖ ^ 2 = 2 - 2 * (α ^ (k + 1)).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hpn : ‖α ^ (k + 1)‖ = 1 := by rw [norm_pow, hα_norm, one_pow]
      have hzsq : (α ^ (k + 1)).re * (α ^ (k + 1)).re + (α ^ (k + 1)).im * (α ^ (k + 1)).im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hpn, one_pow]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      linarith
    have hsq : ‖α ^ (k + 1) - 1‖ ^ 2 = ‖α - 1‖ ^ 2 := by rw [hnorm_eq]
    linarith
  have him_sq : (α ^ (k + 1)).im ^ 2 = α.im ^ 2 := by
    have h1 : α.re * α.re + α.im * α.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hα_norm, one_pow]
    have hpn : ‖α ^ (k + 1)‖ = 1 := by rw [norm_pow, hα_norm, one_pow]
    have h2 : (α ^ (k + 1)).re * (α ^ (k + 1)).re + (α ^ (k + 1)).im * (α ^ (k + 1)).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hpn, one_pow]
    rw [hre_eq] at h2
    nlinarith
  have hα_ne0 : α ≠ 0 := by intro h0; rw [h0, norm_zero] at hα_norm; norm_num at hα_norm
  have hcases : (α ^ (k + 1)).im = α.im ∨ (α ^ (k + 1)).im = -α.im := sq_eq_sq_iff_eq_or_eq_neg.mp him_sq
  rcases hcases with hpos | hneg
  · exfalso
    have heq : α ^ (k + 1) = α := Complex.ext hre_eq hpos
    have hαk1 : α ^ k = 1 := mul_right_cancel₀ hα_ne0 (by rwa [← pow_succ, one_mul])
    rw [hαk1] at hαk
    have hprim := zetaC_isPrimitiveRoot hn0
    have hdvd : n ∣ 2 := hprim.dvd_of_pow_eq_one 2 hαk.symm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hconj_α : starRingEnd ℂ α = α⁻¹ := by
      have hns : Complex.normSq α = 1 := by rw [← Complex.sq_norm, hα_norm, one_pow]
      exact eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, hns, Complex.ofReal_one])
    have heq : α ^ (k + 1) = α⁻¹ := by
      rw [← hconj_α]
      exact Complex.ext (by simp [hre_eq]) (by simp [hneg])
    have hkp2 : α ^ (k + 2) = 1 := by
      rw [pow_succ, heq, inv_mul_cancel₀ hα_ne0]
    have hα_eq : α = -(zetaC n)⁻¹ := by
      rw [heq] at hgeom
      have h1 : (α - 1) * zetaC n = (α - 1) * (-α⁻¹) := by
        rw [hgeom]
        field_simp [hα_ne0]
        ring
      have h2 : zetaC n = -α⁻¹ := mul_left_cancel₀ (sub_ne_zero.mpr hα_ne1) h1
      have h3 : α⁻¹ = -(zetaC n) := by linear_combination h2
      calc α = (α⁻¹)⁻¹ := (inv_inv α).symm
        _ = (-(zetaC n))⁻¹ := by rw [h3]
        _ = -(zetaC n)⁻¹ := inv_neg
    exact ⟨hα_eq, by rwa [← hα_eq]⟩

lemma isIntegral_coeff_of_monic_dvd_F {n k : ℕ} (hn : n ≠ 0) (hk : 1 ≤ k) {u : (CycField n)[X]}
    (hu_mon : u.Monic) (hdvd : u ∣ skPoly (CycField n) k - Polynomial.C (zetaK n)) :
    ∀ i : ℕ, IsIntegral ℤ ((u.coeff i : CycField n) : ℂ) := by
  let uC : ℂ[X] := u.map (CycField n).val
  have huC_mon : uC.Monic := hu_mon.map _
  have huC_sp : uC.Splits := IsAlgClosed.splits uC
  have huC_prod : uC = (uC.roots.map (fun r => X - Polynomial.C r)).prod :=
    huC_sp.eq_prod_roots_of_monic huC_mon
  have hroots_int : ∀ r ∈ uC.roots, IsIntegral ℤ r := by
    intro r hr
    have hr0 : uC.eval r = 0 := (Polynomial.mem_roots huC_mon.ne_zero).mp hr
    rcases hdvd with ⟨v, hv⟩
    have hqr : (skPoly ℂ k).eval r = zetaC n := by
      have hm := congrArg (fun p => (p.map (CycField n).val).eval r) hv
      simp only [Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul] at hm
      change (skPoly ℂ k).eval r - zetaC n = uC.eval r * _ at hm
      rw [hr0, zero_mul, sub_eq_zero] at hm
      exact hm
    -- `r` is a root of the monic integer polynomial `(skPoly ℤ k) ^ n - 1`!
    let Fint : ℤ[X] := (skPoly ℤ k) ^ n - 1
    have hF_mon : Fint.Monic := by
      apply Polynomial.Monic.sub_of_left ((skPoly_monic ℤ k).pow n)
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree ((skPoly_monic ℤ k).pow n).ne_zero,
        ((skPoly_monic ℤ k).natDegree_pow n), skPoly_natDegree]
      exact_mod_cast (Nat.mul_pos (Nat.pos_of_ne_zero hn) (by omega : 0 < k))
    refine ⟨Fint, hF_mon, ?_⟩
    rw [← Polynomial.aeval_def]
    simp only [Fint, map_sub, map_pow, map_one]
    have hsk_aeval : Polynomial.aeval r (skPoly ℤ k) = (skPoly ℂ k).eval r := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_skPoly]
    rw [hsk_aeval, hqr, (zetaC_isPrimitiveRoot hn).pow_eq_one, sub_self]
  -- Every coefficient of `∏_{r ∈ S} (X - C r)` is integral over `ℤ` when all `r ∈ S` are!
  have hprod_int : ∀ S : Multiset ℂ, (∀ r ∈ S, IsIntegral ℤ r) →
      ∀ i : ℕ, IsIntegral ℤ ((S.map (fun r => X - Polynomial.C r)).prod.coeff i) := by
    intro S
    induction S using Multiset.induction_on with
    | empty =>
        intro _ i
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
    | cons a T ih =>
        intro hS i
        have ha : IsIntegral ℤ a := hS a (Multiset.mem_cons_self _ _)
        have hT : ∀ i : ℕ, IsIntegral ℤ ((T.map (fun r => X - Polynomial.C r)).prod.coeff i) :=
          ih fun r hr => hS r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul]
        apply IsIntegral.sub
        · cases i with
          | zero => rw [Polynomial.coeff_X_mul_zero]; exact isIntegral_zero
          | succ j => rw [Polynomial.coeff_X_mul]; exact hT j
        · exact ha.mul (hT i)
  intro i
  have hci : ((u.coeff i : CycField n) : ℂ) = uC.coeff i := by
    simp [uC, Polynomial.coeff_map]
  rw [hci, huC_prod]
  exact hprod_int uC.roots hroots_int i

/-- Three-term reconstruction helper for `r_irreducible_over_cycField`. -/
private lemma three_term_recon {n k : ℕ} (hn0 : n ≠ 0) (hk2 : 2 ≤ k)
    {F Q : (CycField n)[X]} (hFdeg : F.natDegree = k + 1) (hF1 : F.eval 1 = 0)
    (hAkp1_F : F.coeff (k + 1) * conjK hn0 (F.coeff 0) = (zetaK n)⁻¹ - 1)
    (hAk_F : F.coeff (k + 1) * conjK hn0 (F.coeff 1) = -(zetaK n)⁻¹)
    (hmid : ∀ i : ℕ, 2 ≤ i → i ≤ k → F.coeff i = 0)
    (hQ_coeff : ∀ i : ℕ, Q.coeff i =
      if i = 0 then zetaK n - 1
      else if i = 1 then -zetaK n
      else if i = k + 1 then 1
      else 0) :
    F = Polynomial.C (F.coeff (k + 1)) * Q := by
  have hc0 : conjK hn0 (F.coeff (k + 1)) * F.coeff 0 = zetaK n - 1 := by
    have h := congrArg (conjK hn0) hAkp1_F
    simp only [map_mul, conjK_conjK, map_sub, map_inv₀, map_one, conjK_zetaK hn0, inv_inv] at h
    exact h
  have hc1 : conjK hn0 (F.coeff (k + 1)) * F.coeff 1 = -zetaK n := by
    have h := congrArg (conjK hn0) hAk_F
    simp only [map_mul, conjK_conjK, map_neg, map_inv₀, conjK_zetaK hn0, inv_inv] at h
    exact h
  have hsumF : F.coeff 0 + F.coeff 1 + F.coeff (k + 1) = 0 := by
    rw [Polynomial.eval_eq_sum_range, hFdeg] at hF1
    have h0m : (0 : ℕ) ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have h1m : (1 : ℕ) ∈ (Finset.range (k + 2)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hkm : (k + 1 : ℕ) ∈ ((Finset.range (k + 2)).erase 0).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m,
      ← Finset.add_sum_erase _ _ hkm] at hF1
    have hrest : ∑ i ∈ (((Finset.range (k + 2)).erase 0).erase 1).erase (k + 1),
        F.coeff i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnk := (Finset.mem_erase.mp hi).1
      have hn1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hn0' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
      have hlt := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2
      exact hmid i (by omega) (by omega)
    simp only [one_pow, mul_one] at hF1
    rw [hrest, add_zero, ← add_assoc] at hF1
    exact hF1
  have hunit : F.coeff (k + 1) * conjK hn0 (F.coeff (k + 1)) = 1 := by
    have hadd : conjK hn0 (F.coeff (k + 1)) * (F.coeff 0 + F.coeff 1) = -1 := by
      rw [mul_add, hc0, hc1]; ring
    have hsub : F.coeff 0 + F.coeff 1 = -F.coeff (k + 1) := eq_neg_of_add_eq_zero_left hsumF
    rw [hsub, mul_neg] at hadd
    have hpos := neg_inj.mp hadd
    rw [mul_comm] at hpos
    exact hpos
  have hF0 : F.coeff 0 = F.coeff (k + 1) * (zetaK n - 1) := by
    calc F.coeff 0 = (F.coeff (k + 1) * conjK hn0 (F.coeff (k + 1))) * F.coeff 0 := by rw [hunit, one_mul]
      _ = F.coeff (k + 1) * (conjK hn0 (F.coeff (k + 1)) * F.coeff 0) := by ring
      _ = F.coeff (k + 1) * (zetaK n - 1) := by rw [hc0]
  have hF1' : F.coeff 1 = F.coeff (k + 1) * (-zetaK n) := by
    calc F.coeff 1 = (F.coeff (k + 1) * conjK hn0 (F.coeff (k + 1))) * F.coeff 1 := by rw [hunit, one_mul]
      _ = F.coeff (k + 1) * (conjK hn0 (F.coeff (k + 1)) * F.coeff 1) := by ring
      _ = F.coeff (k + 1) * (-zetaK n) := by rw [hc1]
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_C_mul, hQ_coeff i]
  by_cases h0 : i = 0
  · subst h0; simp [hF0]
  · by_cases h1 : i = 1
    · subst h1; simp [hF1']
    · by_cases hk' : i = k + 1
      · subst hk'; rw [if_neg h0, if_neg h1, if_pos rfl, mul_one]
      · simp only [if_neg h0, if_neg h1, if_neg hk', mul_zero]
        by_cases hbig : k + 1 < i
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · exact hmid i (by omega) (by omega)

/-- Autocorrelation coefficients at `k + 1`, `2k + 1`, `2k + 2` for `F` of degree `k + 1`. -/
private lemma auto_coeff_three {n k : ℕ} (hn0 : n ≠ 0) (hk2 : 2 ≤ k)
    (F : (CycField n)[X]) (hFdeg : F.natDegree = k + 1) :
    (F * conjRecip hn0 F).coeff (k + 1) =
      ∑ i ∈ Finset.range (k + 2), F.coeff i * conjK hn0 (F.coeff i) ∧
    (F * conjRecip hn0 F).coeff (2 * k + 1) =
      F.coeff k * conjK hn0 (F.coeff 0) + F.coeff (k + 1) * conjK hn0 (F.coeff 1) ∧
    (F * conjRecip hn0 F).coeff (2 * k + 2) =
      F.coeff (k + 1) * conjK hn0 (F.coeff 0) := by
  have hcr_coeff : ∀ j : ℕ, (conjRecip hn0 F).coeff j =
      if j ≤ k + 1 then conjK hn0 (F.coeff (k + 1 - j)) else 0 := by
    intro j
    unfold conjRecip
    rw [hFdeg, Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ k + 1
    · rw [if_pos hj]
      have hmem : k + 1 - j ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k + 1 - j)]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
      · intro i hi hne
        have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · intro h; exact absurd hmem h
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have hF_gt : ∀ j : ℕ, k + 1 < j → F.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F.coeff a * (conjRecip hn0 F).coeff b)]
    apply Finset.sum_congr rfl
    intro i hi
    have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
    rw [hcr_coeff (k + 1 - i), if_pos (by omega), Nat.sub_sub_self hile]
  · rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F.coeff a * (conjRecip hn0 F).coeff b)]
    have hk_mem : k ∈ Finset.range (2 * k + 2) := Finset.mem_range.mpr (by omega)
    have hkp1_mem : k + 1 ∈ (Finset.range (2 * k + 2)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hkp1_mem]
    have hrest : ∑ i ∈ ((Finset.range (2 * k + 2)).erase k).erase (k + 1),
        F.coeff i * (conjRecip hn0 F).coeff (2 * k + 1 - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne1 := (Finset.mem_erase.mp hi).1
      have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      by_cases hbig : k + 1 < i
      · rw [hF_gt i hbig, zero_mul]
      · rw [hcr_coeff (2 * k + 1 - i), if_neg (by omega), mul_zero]
    rw [hrest, add_zero, hcr_coeff (2 * k + 1 - k), if_pos (by omega),
      hcr_coeff (2 * k + 1 - (k + 1)), if_pos (by omega)]
    simp only [show k + 1 - (2 * k + 1 - k) = 0 by omega,
      show k + 1 - (2 * k + 1 - (k + 1)) = 1 by omega]
  · rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F.coeff a * (conjRecip hn0 F).coeff b)]
    have hkp1_mem : k + 1 ∈ Finset.range (2 * k + 3) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k + 1)]
    · rw [hcr_coeff (2 * k + 2 - (k + 1)), if_pos (by omega)]
      simp only [show k + 1 - (2 * k + 2 - (k + 1)) = 0 by omega]
    · intro i _ hne
      by_cases hbig : k + 1 < i
      · rw [hF_gt i hbig, zero_mul]
      · rw [hcr_coeff (2 * k + 2 - i), if_neg (by omega), mul_zero]
    · intro h; exact absurd hkp1_mem h

/-- Core embedding AM-GM inequality: at most 1 nonzero coefficient of `P` in `1 ≤ i ≤ k`. -/
private lemma mid_support_le_one {n k : ℕ} (hn3 : 3 ≤ n) (hn0 : n ≠ 0)
    [Fintype (CycField n →ₐ[ℚ] ℂ)]
    {P : (CycField n)[X]}
    (hA0_P : ∑ i ∈ Finset.range (k + 2), P.coeff i * conjK hn0 (P.coeff i) =
      4 - zetaK n - (zetaK n)⁻¹)
    (hAkp1_P : P.coeff (k + 1) * conjK hn0 (P.coeff 0) = (zetaK n)⁻¹ - 1)
    (hP_int : ∀ i : ℕ, IsIntegral ℤ ((P.coeff i : CycField n) : ℂ)) :
    ((Finset.Icc 1 k).filter fun i => P.coeff i ≠ 0).card ≤ 1 := by
  let Smid : Finset ℕ := (Finset.Icc 1 k).filter fun i => P.coeff i ≠ 0
  let m : ℕ := Fintype.card (CycField n →ₐ[ℚ] ℂ)
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨(CycField n).val⟩
  have hσ_bound : ∀ σ : CycField n →ₐ[ℚ] ℂ,
      ∑ i ∈ Finset.Icc 1 k, ‖σ (P.coeff i)‖ ^ 2 < 2 := by
    intro σ
    have hprimσ := algHom_zetaK_isPrimitiveRoot hn0 σ
    let ζσ : ℂ := σ (zetaK n)
    have hζσ_norm : ‖ζσ‖ = 1 := by
      have hp : ‖ζσ‖ ^ n = 1 := by rw [← norm_pow, hprimσ.pow_eq_one, norm_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hn0; simp at this; linarith
      · have := pow_lt_pow_left₀ hgt (by norm_num) hn0; simp at this; linarith
    have hζσ_ne_neg1 : ζσ ≠ -1 := by
      intro hneg
      have hsq : ζσ ^ 2 = 1 := by rw [hneg]; ring
      have hd := hprimσ.dvd_of_pow_eq_one 2 hsq
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hζσ_ne_1 : ζσ ≠ 1 := by
      intro h1
      have hd := hprimσ.dvd_of_pow_eq_one 1 (by simpa using h1)
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hζσ_conj : starRingEnd ℂ ζσ = ζσ⁻¹ := by
      have hns : Complex.normSq ζσ = 1 := by rw [← Complex.sq_norm, hζσ_norm, one_pow]
      exact eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, hns, Complex.ofReal_one])
    have hsum_all : ∑ i ∈ Finset.range (k + 2), ‖σ (P.coeff i)‖ ^ 2 = 2 + ‖ζσ - 1‖ ^ 2 := by
      have hσ0 := congrArg (fun x => (σ x).re) hA0_P
      rw [map_sum] at hσ0
      have hlhs : (∑ i ∈ Finset.range (k + 2), σ (P.coeff i * conjK hn0 (P.coeff i))).re =
          ∑ i ∈ Finset.range (k + 2), ‖σ (P.coeff i)‖ ^ 2 := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, algHom_conjK hn0 σ, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
      have hrhs : (σ (4 - zetaK n - (zetaK n)⁻¹)).re = 2 + ‖ζσ - 1‖ ^ 2 := by
        simp only [map_sub, map_ofNat, map_inv₀]
        have h1 : (4 - ζσ - ζσ⁻¹ : ℂ) = 2 + (ζσ - 1) * starRingEnd ℂ (ζσ - 1) := by
          rw [map_sub, map_one, hζσ_conj]
          have hne0 : ζσ ≠ 0 := by intro h; rw [h, norm_zero] at hζσ_norm; norm_num at hζσ_norm
          have hzz : ζσ * ζσ⁻¹ = 1 := mul_inv_cancel₀ hne0
          linear_combination -hzz
        rw [h1, Complex.mul_conj, Complex.add_re, Complex.re_ofNat, Complex.ofReal_re, Complex.sq_norm]
      rw [← hlhs, hσ0, hrhs]
    have hsplit : ∑ i ∈ Finset.range (k + 2), ‖σ (P.coeff i)‖ ^ 2 =
        ‖σ (P.coeff 0)‖ ^ 2 + (∑ i ∈ Finset.Icc 1 k, ‖σ (P.coeff i)‖ ^ 2) +
          ‖σ (P.coeff (k + 1))‖ ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hIcc : ∑ x ∈ Finset.range k, ‖σ (P.coeff (x + 1))‖ ^ 2 =
          ∑ i ∈ Finset.Icc 1 k, ‖σ (P.coeff i)‖ ^ 2 := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩
        · intro a _ b _ h; omega
        · intro i hi; exact ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
            by have := Finset.mem_Icc.mp hi; omega⟩
        · intro x _; rfl
      rw [hIcc]; ring
    have hprod_end : ‖σ (P.coeff (k + 1))‖ * ‖σ (P.coeff 0)‖ = ‖ζσ - 1‖ := by
      have h1 := congrArg (fun x => ‖σ x‖) hAkp1_P
      rw [map_mul, algHom_conjK hn0 σ, norm_mul, Complex.norm_conj, map_sub, map_inv₀, map_one] at h1
      have h2 : ‖ζσ⁻¹ - 1‖ = ‖ζσ - 1‖ := by
        calc ‖ζσ⁻¹ - 1‖ = ‖starRingEnd ℂ ζσ - starRingEnd ℂ 1‖ := by rw [hζσ_conj, map_one]
          _ = ‖starRingEnd ℂ (ζσ - 1)‖ := by rw [← map_sub]
          _ = ‖ζσ - 1‖ := Complex.norm_conj _
      rwa [h2] at h1
    have hamgm_end : 2 * ‖ζσ - 1‖ ≤ ‖σ (P.coeff 0)‖ ^ 2 + ‖σ (P.coeff (k + 1))‖ ^ 2 := by
      nlinarith [sq_nonneg (‖σ (P.coeff 0)‖ - ‖σ (P.coeff (k + 1))‖)]
    have hpos_z : 0 < ‖ζσ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζσ_ne_1)
    have hlt2 : ‖ζσ - 1‖ < 2 := norm_sub_one_lt_two hζσ_norm hζσ_ne_neg1
    have hstrict : ‖ζσ - 1‖ ^ 2 < 2 * ‖ζσ - 1‖ := by nlinarith
    linarith
  have htot_lt : ∑ i ∈ Smid, ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ (P.coeff i)‖ ^ 2 < 2 * (m : ℝ) := by
    calc ∑ i ∈ Smid, ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ (P.coeff i)‖ ^ 2
        ≤ ∑ i ∈ Finset.Icc 1 k, ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ (P.coeff i)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ σ : CycField n →ₐ[ℚ] ℂ, ∑ i ∈ Finset.Icc 1 k, ‖σ (P.coeff i)‖ ^ 2 := Finset.sum_comm
      _ < ∑ _σ : CycField n →ₐ[ℚ] ℂ, (2 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨(CycField n).val, Finset.mem_univ _⟩
              (fun σ _ => hσ_bound σ)
      _ = 2 * (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have htot_ge : (Smid.card : ℝ) * (m : ℝ) ≤
      ∑ i ∈ Smid, ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ (P.coeff i)‖ ^ 2 := by
    calc (Smid.card : ℝ) * (m : ℝ)
        = ∑ _i ∈ Smid, (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Smid, ∑ σ : CycField n →ₐ[ℚ] ℂ, ‖σ (P.coeff i)‖ ^ 2 :=
          Finset.sum_le_sum fun i hi =>
            sum_embeddings_norm_sq_ge hn0 (Finset.mem_filter.mp hi).2 (hP_int i)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hprod_lt : (Smid.card : ℝ) * (m : ℝ) < 2 * (m : ℝ) := lt_of_le_of_lt htot_ge htot_lt
  have hcard_lt2 : (Smid.card : ℝ) < 2 := lt_of_mul_lt_mul_right hprod_lt (le_of_lt hmR)
  have hnat : Smid.card < 2 := by exact_mod_cast hcard_lt2
  change Smid.card ≤ 1
  omega

/-- Involution `conjRecip (conjRecip F) = F` when `(conjRecip F).natDegree = F.natDegree`. -/
private lemma conjRecip_conjRecip {n : ℕ} (hn0 : n ≠ 0) {F : (CycField n)[X]}
    (hcr_deg : (conjRecip hn0 F).natDegree = F.natDegree) :
    conjRecip hn0 (conjRecip hn0 F) = F := by
  apply map_val_injective n
  apply eq_of_eval_ne_zero
  intro t ht
  rw [conjRecip_eval_C hn0 (conjRecip hn0 F) ht, hcr_deg]
  have hmap : (conjRecip hn0 F).map ((CycField n).val.toRingHom.comp (conjK hn0)) =
      ∑ i ∈ Finset.range (F.natDegree + 1),
        Polynomial.C ((F.coeff i : CycField n) : ℂ) * X ^ (F.natDegree - i) := by
    unfold conjRecip
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      conjK_conjK]
  rw [hmap, Polynomial.eval_finsetSum, Finset.mul_sum, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ F.natDegree := by have := Finset.mem_range.mp hi; omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [inv_pow, mul_left_comm (t ^ F.natDegree),
    show t ^ F.natDegree * (t ^ (F.natDegree - i))⁻¹ = t ^ i by
      rw [← pow_sub_mul_pow t (Nat.sub_le F.natDegree i), Nat.sub_sub_self hile, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]]
  rfl

/-- Integrality of all coefficients of `(X - 1) * (gu * conjRecip v)` when `gu` and `v` are monic
factors of `skPoly k - C (zetaK n)`. -/
private lemma P_coeffs_integral {n k : ℕ} (hn0 : n ≠ 0) (hk1 : 1 ≤ k)
    {gu v : (CycField n)[X]} (hgu_mon : gu.Monic) (hv_mon : v.Monic)
    (hgu_dvd : gu ∣ skPoly (CycField n) k - Polynomial.C (zetaK n))
    (hv_dvd : v ∣ skPoly (CycField n) k - Polynomial.C (zetaK n)) :
    ∀ i : ℕ, IsIntegral ℤ ((((X - 1) * (gu * conjRecip hn0 v)).coeff i : CycField n) : ℂ) := by
  have hgu_int : ∀ i : ℕ, IsIntegral ℤ ((gu.coeff i : CycField n) : ℂ) :=
    isIntegral_coeff_of_monic_dvd_F (k := k) hn0 hk1 hgu_mon hgu_dvd
  have hv_int : ∀ i : ℕ, IsIntegral ℤ ((v.coeff i : CycField n) : ℂ) :=
    isIntegral_coeff_of_monic_dvd_F (k := k) hn0 hk1 hv_mon hv_dvd
  have hconj_int : ∀ z : ℂ, IsIntegral ℤ z → IsIntegral ℤ (starRingEnd ℂ z) := by
    rintro z ⟨f, hf_mon, hf_ev⟩
    refine ⟨f, hf_mon, ?_⟩
    have h1 := congrArg (starRingEnd ℂ) hf_ev
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at h1
    rw [Polynomial.eval₂_eq_sum_range]
    simpa [map_mul, map_pow] using h1
  have hcr_v_int : ∀ i : ℕ, IsIntegral ℤ (((conjRecip hn0 v).coeff i : CycField n) : ℂ) := by
    intro i
    unfold conjRecip
    rw [Polynomial.finsetSum_coeff]
    push_cast
    apply IsIntegral.sum
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [conjK_val]; exact hconj_int _ (hv_int j)
    · exact isIntegral_zero
  have hmul_int : ∀ (A B : (CycField n)[X]),
      (∀ i, IsIntegral ℤ ((A.coeff i : CycField n) : ℂ)) →
      (∀ i, IsIntegral ℤ ((B.coeff i : CycField n) : ℂ)) →
      ∀ i, IsIntegral ℤ (((A * B).coeff i : CycField n) : ℂ) := by
    intro A B hA hB i
    rw [Polynomial.coeff_mul]
    push_cast
    apply IsIntegral.sum
    intro x _
    exact (hA x.1).mul (hB x.2)
  have hx_int : ∀ i : ℕ, IsIntegral ℤ ((((X - 1 : (CycField n)[X]).coeff i : CycField n) : ℂ)) := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    split_ifs <;> simp [isIntegral_zero, isIntegral_one]
  exact hmul_int (X - 1) (gu * conjRecip hn0 v) hx_int
    (hmul_int gu (conjRecip hn0 v) hgu_int hcr_v_int)

private lemma conjRecip_neg {n : ℕ} (hn0 : n ≠ 0) (F : (CycField n)[X]) :
    conjRecip hn0 (-F) = -conjRecip hn0 F := by
  unfold conjRecip
  rw [Polynomial.natDegree_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.coeff_neg]

/-- Unified irreducibility theorem over `CycField n`:
if `q = g * r` (`g` monic, `r` monic) and `r` has no common complex root with `conjRecip q`,
then `r` is irreducible over `CycField n`! -/
theorem r_irreducible_over_cycField {n k : ℕ} (hn3 : 3 ≤ n) (hk2 : 2 ≤ k)
    {g r : (CycField n)[X]} (hg_mon : g.Monic) (hr_mon : r.Monic)
    (hqr : skPoly (CycField n) k - Polynomial.C (zetaK n) = g * r)
    (hr_deg : 1 ≤ r.natDegree)
    (hno_common : ∀ α : ℂ, (r.map (CycField n).val).eval α = 0 →
      ((conjRecip (by omega : n ≠ 0) (skPoly (CycField n) k - Polynomial.C (zetaK n))).map
        (CycField n).val).eval α ≠ 0) :
    Irreducible r := by
  have hn0 : n ≠ 0 := by omega
  have : FiniteDimensional ℚ (CycField n) := cycField_finiteDimensional hn0
  have : Fintype (CycField n →ₐ[ℚ] ℂ) := Fintype.ofFinite _
  let q : (CycField n)[X] := skPoly (CycField n) k - Polynomial.C (zetaK n)
  have hq_mon : q.Monic := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) k).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ k).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (k : WithBot ℕ) := by exact_mod_cast (by omega : 0 < k)
    exact (skPoly_monic _ k).sub_of_left hlt
  have hq_deg : q.natDegree = k := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) k).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ k).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (k : WithBot ℕ) := by exact_mod_cast (by omega : 0 < k)
    have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree (skPoly_monic _ k).ne_zero, skPoly_natDegree] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u₀ v₀ hr_eq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hu₀_nu, hv₀_nu⟩
    have hu₀0 : u₀ ≠ 0 := fun h => by rw [h, zero_mul] at hr_eq; exact hr_mon.ne_zero hr_eq
    have hv₀0 : v₀ ≠ 0 := fun h => by rw [h, mul_zero] at hr_eq; exact hr_mon.ne_zero hr_eq
    -- Normalize `u₀, v₀` to monic `u, v`
    let u : (CycField n)[X] := Polynomial.C u₀.leadingCoeff⁻¹ * u₀
    let v : (CycField n)[X] := Polynomial.C v₀.leadingCoeff⁻¹ * v₀
    have hu_mon : u.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hu₀0))
    have hv_mon : v.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hv₀0))
    have hlc_prod : u₀.leadingCoeff * v₀.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hr_eq
      rw [hr_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hr_uv : r = u * v := by
      dsimp only [u, v]
      calc r = u₀ * v₀ := hr_eq
        _ = Polynomial.C ((u₀.leadingCoeff * v₀.leadingCoeff)⁻¹) * (u₀ * v₀) := by
              rw [hlc_prod, inv_one, map_one, one_mul]
        _ = Polynomial.C u₀.leadingCoeff⁻¹ * u₀ * (Polynomial.C v₀.leadingCoeff⁻¹ * v₀) := by
              rw [mul_inv, map_mul]; ring
    have hu_deg : 1 ≤ u.natDegree := by
      by_contra h0
      have hdu0 : u₀.natDegree = 0 := by
        have : u.natDegree = u₀.natDegree :=
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu₀0))
        omega
      exact hu₀_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hu₀0, hdu0]; rfl))
    have hv_deg : 1 ≤ v.natDegree := by
      by_contra h0
      have hdv0 : v₀.natDegree = 0 := by
        have : v.natDegree = v₀.natDegree :=
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv₀0))
        omega
      exact hv₀_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hv₀0, hdv0]; rfl))
    have hq_guv : q = g * u * v := by dsimp only [q]; rw [hqr, hr_uv]; ring
    have hq_c0 : q.coeff 0 = 1 - zetaK n := by
      simp [q, skPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have hq_c0_ne : q.coeff 0 ≠ 0 := by
      rw [hq_c0]; intro h0
      have h1 : zetaC n = 1 := by
        have := congrArg Subtype.val h0
        simp [zetaK_val] at this; linear_combination -this
      have hd := (zetaC_isPrimitiveRoot hn0).dvd_of_pow_eq_one 1 (by simpa using h1)
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hv_c0_ne : v.coeff 0 ≠ 0 := by
      intro h0; apply hq_c0_ne
      rw [hq_guv, Polynomial.mul_coeff_zero, h0, mul_zero]
    have hgu_c0_ne : (g * u).coeff 0 ≠ 0 := by
      intro h0; apply hq_c0_ne
      rw [hq_guv, Polynomial.mul_coeff_zero, h0, zero_mul]
    -- Define `P = (X - 1) * g * u * conjRecip v` and `Q = (X - 1) * q`
    let P : (CycField n)[X] := (X - 1) * (g * u * conjRecip hn0 v)
    let Q : (CycField n)[X] := (X - 1) * q
    have hx1_ne : (X - 1 : (CycField n)[X]) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : CycField n)
    have hx1_deg : (X - 1 : (CycField n)[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : CycField n)
    have hQ_eq : Q = X ^ (k + 1) - Polynomial.C (zetaK n) * X + Polynomial.C (zetaK n - 1) := by
      have h1 : (X - 1 : (CycField n)[X]) * skPoly (CycField n) k = X ^ (k + 1) - 1 :=
        mul_geom_sum (X : (CycField n)[X]) (k + 1)
      dsimp only [Q, q]
      rw [mul_sub, h1, map_sub, map_one]
      ring
    have hQ_deg : Q.natDegree = k + 1 := by
      dsimp only [Q]
      rw [Polynomial.natDegree_mul hx1_ne hq_mon.ne_zero, hx1_deg, hq_deg]; omega
    have hcr_v_deg : (conjRecip hn0 v).natDegree = v.natDegree := by
      apply le_antisymm
      · unfold conjRecip
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X_pow]; omega)
      · apply Polynomial.le_natDegree_of_ne_zero
        unfold conjRecip
        rw [Polynomial.finsetSum_coeff]
        have h0mem : 0 ∈ Finset.range (v.natDegree + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.sub_zero, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          intro h0
          have := congrArg (conjK hn0) h0
          rw [conjK_conjK, map_zero] at this
          exact hv_c0_ne this
        · intro i hi hi0
          have hile : i ≤ v.natDegree := by have := Finset.mem_range.mp hi; omega
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · intro h; exact absurd h0mem h
    have hcr_v_ne : conjRecip hn0 v ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hcr_v_deg; omega
    have hP_deg : P.natDegree = k + 1 := by
      have hgu_mon : (g * u).Monic := hg_mon.mul hu_mon
      have hguv_deg : (g * u).natDegree + v.natDegree = k := by
        rw [← Polynomial.natDegree_mul hgu_mon.ne_zero hv_mon.ne_zero, ← hq_guv, hq_deg]
      dsimp only [P]
      rw [Polynomial.natDegree_mul hx1_ne (mul_ne_zero hgu_mon.ne_zero hcr_v_ne),
        hx1_deg, Polynomial.natDegree_mul hgu_mon.ne_zero hcr_v_ne, hcr_v_deg]
      omega
    have hP_c0_ne : P.coeff 0 ≠ 0 := by
      have hcr_c0 : (conjRecip hn0 v).coeff 0 = 1 := by
        unfold conjRecip
        rw [Polynomial.finsetSum_coeff]
        have hvmem : v.natDegree ∈ Finset.range (v.natDegree + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single v.natDegree]
        · simp only [Nat.sub_self, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          change conjK hn0 v.leadingCoeff = 1
          rw [hv_mon.leadingCoeff, map_one]
        · intro i hi hne
          have hile : i ≤ v.natDegree := by have := Finset.mem_range.mp hi; omega
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · intro h; exact absurd hvmem h
      dsimp only [P]
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hcr_c0, mul_one]
      have hx1 : (X - 1 : (CycField n)[X]).coeff 0 = -1 := by simp
      rw [hx1, neg_one_mul, neg_ne_zero]
      exact hgu_c0_ne
    have hcr_cr_v : conjRecip hn0 (conjRecip hn0 v) = v :=
      conjRecip_conjRecip hn0 hcr_v_deg
    have hPP_eq_QQ : P * conjRecip hn0 P = Q * conjRecip hn0 Q := by
      have hgu_ne : g * u ≠ 0 := (hg_mon.mul hu_mon).ne_zero
      dsimp only [P, Q]
      rw [conjRecip_mul hn0 hx1_ne (mul_ne_zero hgu_ne hcr_v_ne),
        conjRecip_mul hn0 hgu_ne hcr_v_ne, hcr_cr_v,
        hq_guv, conjRecip_mul hn0 hx1_ne (mul_ne_zero hgu_ne hv_mon.ne_zero),
        conjRecip_mul hn0 hgu_ne hv_mon.ne_zero]
      ring
    -- Helper: coefficients of `F * conjRecip F` for any `F` of degree `k + 1`
    have hauto_coeff := fun (F : (CycField n)[X]) (hFdeg : F.natDegree = k + 1) =>
      auto_coeff_three hn0 hk2 F hFdeg
    -- Evaluate `Q`'s coefficients explicitly
    have hQ_coeff : ∀ i : ℕ, Q.coeff i =
        if i = 0 then zetaK n - 1
        else if i = 1 then -zetaK n
        else if i = k + 1 then 1
        else 0 := by
      intro i
      rw [hQ_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have hk0 : k ≠ 0 := by omega
      by_cases h0 : i = 0
      · subst h0
        simp
      · by_cases h1 : i = 1
        · subst h1
          simp [hk0]
        · by_cases hk' : i = k + 1
          · subst hk'
            simp [hk0]
          · have h1' : ¬ (1 : ℕ) = i := fun h => h1 h.symm
            simp [h0, h1, h1', hk']
    have hQ_auto := hauto_coeff Q hQ_deg
    have hP_auto := hauto_coeff P hP_deg
    have hA0_Q : (Q * conjRecip hn0 Q).coeff (k + 1) = 4 - zetaK n - (zetaK n)⁻¹ := by
      rw [hQ_auto.1]
      have h0m : (0 : ℕ) ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      have h1m : (1 : ℕ) ∈ (Finset.range (k + 2)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hkm : (k + 1 : ℕ) ∈ ((Finset.range (k + 2)).erase 0).erase 1 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
      rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m,
        ← Finset.add_sum_erase _ _ hkm]
      have hrest : ∑ i ∈ (((Finset.range (k + 2)).erase 0).erase 1).erase (k + 1),
          Q.coeff i * conjK hn0 (Q.coeff i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hnk := (Finset.mem_erase.mp hi).1
        have hn1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hn0' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        rw [hQ_coeff i, if_neg hn0', if_neg hn1, if_neg hnk, zero_mul]
      rw [hrest, add_zero, hQ_coeff 0, hQ_coeff 1, hQ_coeff (k + 1)]
      rw [if_pos rfl, if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl,
        if_neg (by omega : k + 1 ≠ 0), if_neg (by omega : k + 1 ≠ 1), if_pos rfl]
      simp only [map_sub, map_neg, map_one, conjK_zetaK hn0]
      have hzz : zetaK n * (zetaK n)⁻¹ = 1 := mul_inv_cancel₀ (by
        intro h0
        have hz0 : zetaC n = 0 := congrArg Subtype.val h0
        have h1 := zetaC_norm hn0
        rw [hz0, norm_zero] at h1
        norm_num at h1)
      linear_combination 2 * hzz
    have hAk_Q : (Q * conjRecip hn0 Q).coeff (2 * k + 1) = -(zetaK n)⁻¹ := by
      rw [hQ_auto.2.1, hQ_coeff k, hQ_coeff 0, hQ_coeff (k + 1), hQ_coeff 1]
      rw [if_neg (by omega : k ≠ 0), if_neg (by omega : k ≠ 1), if_neg (by omega : k ≠ k + 1),
        if_pos rfl, if_neg (by omega : k + 1 ≠ 0), if_neg (by omega : k + 1 ≠ 1), if_pos rfl,
        if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl]
      simp only [zero_mul, zero_add, one_mul, map_neg, conjK_zetaK hn0]
    have hAkp1_Q : (Q * conjRecip hn0 Q).coeff (2 * k + 2) = (zetaK n)⁻¹ - 1 := by
      rw [hQ_auto.2.2, hQ_coeff (k + 1), hQ_coeff 0]
      rw [if_neg (by omega : k + 1 ≠ 0), if_neg (by omega : k + 1 ≠ 1), if_pos rfl, if_pos rfl]
      simp only [one_mul, map_sub, map_one, conjK_zetaK hn0]
    -- Extract the three autocorrelation equations for `P`!
    have hA0_P : ∑ i ∈ Finset.range (k + 2), P.coeff i * conjK hn0 (P.coeff i) =
        4 - zetaK n - (zetaK n)⁻¹ := by
      rw [← hP_auto.1, hPP_eq_QQ, hA0_Q]
    have hAk_P : P.coeff k * conjK hn0 (P.coeff 0) + P.coeff (k + 1) * conjK hn0 (P.coeff 1) =
        -(zetaK n)⁻¹ := by
      rw [← hP_auto.2.1, hPP_eq_QQ, hAk_Q]
    have hAkp1_P : P.coeff (k + 1) * conjK hn0 (P.coeff 0) = (zetaK n)⁻¹ - 1 := by
      rw [← hP_auto.2.2, hPP_eq_QQ, hAkp1_Q]
    -- Show every coefficient of `P` is integral over `ℤ`
    have hP_int : ∀ i : ℕ, IsIntegral ℤ ((P.coeff i : CycField n) : ℂ) :=
      P_coeffs_integral hn0 (by omega) (hg_mon.mul hu_mon) hv_mon
        ⟨v, hq_guv⟩ ⟨g * u, by dsimp only [q] at hq_guv; rw [mul_comm]; exact hq_guv⟩
    -- **CORE EMBEDDING AM-GM INEQUALITY:** at most 1 nonzero coefficient among `1 ≤ i ≤ k`!
    let Smid : Finset ℕ := (Finset.Icc 1 k).filter fun i => P.coeff i ≠ 0
    have hSmid_le1 : Smid.card ≤ 1 := mid_support_le_one hn3 hn0 hA0_P hAkp1_P hP_int
    -- From `hAk_P ≠ 0`, either `P.coeff 1 ≠ 0` or `P.coeff k ≠ 0`!
    have h1_or_k : P.coeff 1 ≠ 0 ∨ P.coeff k ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, hk0⟩
      rw [h1, hk0, map_zero, zero_mul, mul_zero, add_zero] at hAk_P
      have hne0 : (zetaK n)⁻¹ ≠ 0 := inv_ne_zero (by
        intro h
        have hz0 : zetaC n = 0 := congrArg Subtype.val h
        have hn1 := zetaC_norm hn0
        rw [hz0, norm_zero] at hn1
        norm_num at hn1)
      exact hne0 (neg_eq_zero.mp hAk_P.symm)
    -- Reusable 3-term reconstruction wrapper using standalone `three_term_recon`
    have hthree_term : ∀ F : (CycField n)[X], F.natDegree = k + 1 → F.eval 1 = 0 →
        F * conjRecip hn0 F = Q * conjRecip hn0 Q →
        (∀ i : ℕ, 2 ≤ i → i ≤ k → F.coeff i = 0) →
        F = Polynomial.C (F.coeff (k + 1)) * Q := by
      intro F hFdeg hF1 hFF hmid
      have hFa := hauto_coeff F hFdeg
      have hAkp1_F : F.coeff (k + 1) * conjK hn0 (F.coeff 0) = (zetaK n)⁻¹ - 1 := by
        rw [← hFa.2.2, hFF, hAkp1_Q]
      have hAk_F : F.coeff (k + 1) * conjK hn0 (F.coeff 1) = -(zetaK n)⁻¹ := by
        have h1 := hFa.2.1
        rw [hFF, hAk_Q, hmid k hk2 le_rfl, zero_mul, zero_add] at h1
        exact h1.symm
      exact three_term_recon hn0 hk2 hFdeg hF1 hAkp1_F hAk_F hmid hQ_coeff
    rcases h1_or_k with h1_ne | hk_ne
    · -- Case 1: `1 ∈ Smid`, so `P.coeff i = 0` for all `2 ≤ i ≤ k` → `P = C λ * Q` → `v ∣ q#`!
      have hmidP : ∀ i : ℕ, 2 ≤ i → i ≤ k → P.coeff i = 0 := by
        intro i hi2 hik
        by_contra hne
        have h1m : 1 ∈ Smid := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h1_ne⟩
        have him : i ∈ Smid := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hik⟩, hne⟩
        have h2le : 2 ≤ Smid.card := by
          calc 2 = ({1, i} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
            _ ≤ Smid.card := Finset.card_le_card (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
        omega
      have hP1 : P.eval 1 = 0 := by simp [P]
      have hPQ := hthree_term P hP_deg hP1 hPP_eq_QQ hmidP
      have hv_eq : conjRecip hn0 v = Polynomial.C (P.coeff (k + 1)) * v := by
        have h1 : (X - 1) * (g * u) * conjRecip hn0 v = (X - 1) * (g * u) * (Polynomial.C (P.coeff (k + 1)) * v) := by
          dsimp only [P, Q] at hPQ
          rw [hq_guv] at hPQ
          linear_combination hPQ
        exact mul_left_cancel₀ (mul_ne_zero hx1_ne (hg_mon.mul hu_mon).ne_zero) h1
      -- Pick a complex root `α` of `v`!
      let vC : ℂ[X] := v.map (CycField n).val
      have hvC_deg : vC.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (hv_mon.map _).ne_zero, hv_mon.natDegree_map]
        exact_mod_cast (by omega : v.natDegree ≠ 0)
      obtain ⟨α, hαv⟩ := IsAlgClosed.exists_root vC hvC_deg
      have hαr : (r.map (CycField n).val).eval α = 0 := by
        rw [hr_uv, Polynomial.map_mul, Polynomial.eval_mul]
        change _ * vC.eval α = 0
        rw [hαv, mul_zero]
      have hαqs : ((conjRecip hn0 q).map (CycField n).val).eval α = 0 := by
        rw [hq_guv, conjRecip_mul hn0 (hg_mon.mul hu_mon).ne_zero hv_mon.ne_zero, hv_eq,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_mul]
        change _ * (_ * vC.eval α) = 0
        rw [hαv, mul_zero, mul_zero]
      exact hno_common α hαr hαqs
    · -- Case 2: `k ∈ Smid`, so `P' := -conjRecip P` has `P'.coeff i = 0` for `2 ≤ i ≤ k` → `u ∣ q#`!
      have hmidP : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → P.coeff i = 0 := by
        intro i hi1 hik
        by_contra hne
        have hkm : k ∈ Smid := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hk_ne⟩
        have him : i ∈ Smid := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, hne⟩
        have h2le : 2 ≤ Smid.card := by
          calc 2 = ({i, k} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
            _ ≤ Smid.card := Finset.card_le_card (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
        omega
      let P' : (CycField n)[X] := -conjRecip hn0 P
      have hP'_eq : P' = (X - 1) * (conjRecip hn0 (g * u) * v) := by
        dsimp only [P', P]
        rw [conjRecip_mul hn0 hx1_ne (mul_ne_zero (hg_mon.mul hu_mon).ne_zero hcr_v_ne),
          conjRecip_X_sub_one hn0, conjRecip_mul hn0 (hg_mon.mul hu_mon).ne_zero hcr_v_ne, hcr_cr_v]
        ring
      have hP'_coeff : ∀ j : ℕ, P'.coeff j =
          if j ≤ k + 1 then -conjK hn0 (P.coeff (k + 1 - j)) else 0 := by
        intro j
        dsimp only [P']
        rw [Polynomial.coeff_neg]
        unfold conjRecip
        rw [hP_deg, Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ k + 1
        · rw [if_pos hj]
          have hmem : k + 1 - j ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (k + 1 - j)]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
          · intro i hi hne
            have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · intro h; exact absurd hmem h
        · rw [if_neg hj]
          have h0 : ∑ i ∈ Finset.range (k + 2),
              (Polynomial.C (conjK hn0 (P.coeff i)) * X ^ (k + 1 - i)).coeff j = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hile : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          rw [h0, neg_zero]
      have hP'_deg : P'.natDegree = k + 1 := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj; rw [hP'_coeff j, if_neg (by omega)]
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [hP'_coeff (k + 1), if_pos le_rfl, Nat.sub_self, neg_ne_zero]
          intro h0
          have := congrArg (conjK hn0) h0
          rw [conjK_conjK, map_zero] at this
          exact hP_c0_ne this
      have hP'_1 : P'.eval 1 = 0 := by rw [hP'_eq]; simp
      have hP'P'_eq_QQ : P' * conjRecip hn0 P' = Q * conjRecip hn0 Q := by
        have hcr_neg : conjRecip hn0 P' = -P := by
          have hcrP_deg : (conjRecip hn0 P).natDegree = P.natDegree := by
            rw [← Polynomial.natDegree_neg, hP_deg]; exact hP'_deg
          rw [show P' = -conjRecip hn0 P from rfl, conjRecip_neg hn0 (conjRecip hn0 P),
            conjRecip_conjRecip hn0 hcrP_deg]
        rw [hcr_neg]
        calc P' * (-P) = (-conjRecip hn0 P) * (-P) := rfl
          _ = P * conjRecip hn0 P := by ring
          _ = Q * conjRecip hn0 Q := hPP_eq_QQ
      have hmidP' : ∀ i : ℕ, 2 ≤ i → i ≤ k → P'.coeff i = 0 := by
        intro i hi2 hik
        rw [hP'_coeff i, if_pos (by omega), hmidP (k + 1 - i) (by omega) (by omega), map_zero, neg_zero]
      have hP'Q := hthree_term P' hP'_deg hP'_1 hP'P'_eq_QQ hmidP'
      have hgu_eq : conjRecip hn0 (g * u) = Polynomial.C (P'.coeff (k + 1)) * (g * u) := by
        have hP'Q' : (X - 1) * (conjRecip hn0 (g * u) * v) =
            Polynomial.C (P'.coeff (k + 1)) * ((X - 1) * (g * u * v)) := by
          calc (X - 1) * (conjRecip hn0 (g * u) * v) = P' := hP'_eq.symm
            _ = Polynomial.C (P'.coeff (k + 1)) * Q := hP'Q
            _ = Polynomial.C (P'.coeff (k + 1)) * ((X - 1) * (g * u * v)) := by
              dsimp only [Q]; rw [hq_guv]
        have h1 : (X - 1) * v * conjRecip hn0 (g * u) =
            (X - 1) * v * (Polynomial.C (P'.coeff (k + 1)) * (g * u)) := by
          linear_combination hP'Q'
        exact mul_left_cancel₀ (mul_ne_zero hx1_ne hv_mon.ne_zero) h1
      -- Pick a complex root `α` of `u`!
      let uC : ℂ[X] := u.map (CycField n).val
      have huC_deg : uC.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (hu_mon.map _).ne_zero, hu_mon.natDegree_map]
        exact_mod_cast (by omega : u.natDegree ≠ 0)
      obtain ⟨α, hαu⟩ := IsAlgClosed.exists_root uC huC_deg
      have hαr : (r.map (CycField n).val).eval α = 0 := by
        rw [hr_uv, Polynomial.map_mul, Polynomial.eval_mul]
        change uC.eval α * _ = 0
        rw [hαu, zero_mul]
      have hαqs : ((conjRecip hn0 q).map (CycField n).val).eval α = 0 := by
        rw [hq_guv, conjRecip_mul hn0 (hg_mon.mul hu_mon).ne_zero hv_mon.ne_zero, hgu_eq,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul]
        change _ * (_ * uC.eval α) * _ = 0
        rw [hαu, mul_zero, mul_zero, zero_mul]
      exact hno_common α hαr hαqs

end AutocorrelationEngine

section DescentToQ

/-- Degree-tower descent: if `r ∈ (CycField n)[X]` is monic irreducible dividing `s_k - ζ_n`,
`H ∈ ℚ[X]` is monic of degree `r.natDegree * φ(n)`, and every complex root `α` of `r` is a root of `H`,
then `H` is irreducible over `ℚ`! -/
private lemma irred_rat_of_factor_irred {n k : ℕ} (hn3 : 3 ≤ n) (_hk2 : 2 ≤ k)
    {r : (CycField n)[X]} (hr_mon : r.Monic) (hr_irr : Irreducible r)
    (hr_dvd : r ∣ skPoly (CycField n) k - Polynomial.C (zetaK n))
    {H : ℚ[X]} (hH_mon : H.Monic) (hH_deg : H.natDegree = r.natDegree * n.totient)
    (hH_root : ∀ α : ℂ, (r.map (CycField n).val).eval α = 0 → (H.map (algebraMap ℚ ℂ)).eval α = 0) :
    Irreducible H := by
  have hn0 : n ≠ 0 := by omega
  have hr_deg_pos : 1 ≤ r.natDegree := by
    by_contra h0
    have hd0 : r.natDegree = 0 := by omega
    have hr1 : r = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hlc := hr_mon.leadingCoeff
      rw [Polynomial.leadingCoeff, hd0] at hlc
      rw [hC, hlc, map_one]
    exact hr_irr.not_isUnit (hr1 ▸ isUnit_one)
  let rC : ℂ[X] := r.map (CycField n).val
  have hrC_deg : rC.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hr_mon.map _).ne_zero, hr_mon.natDegree_map]
    exact_mod_cast (by omega : r.natDegree ≠ 0)
  obtain ⟨α, hαr⟩ := IsAlgClosed.exists_root rC hrC_deg
  have hαH : Polynomial.aeval α H = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hH_root α hαr
  have hα_intQ : IsIntegral ℚ α := ⟨H, hH_mon, hαH⟩
  -- Show `zetaC n = (skPoly ℂ k).eval α ∈ ℚ⟮α⟯`
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α}
  have hζ_eq : zetaC n = (skPoly ℂ k).eval α := by
    rcases hr_dvd with ⟨g, hg⟩
    have hm := congrArg (fun p => (p.map (CycField n).val).eval α) hg
    simp only [Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul] at hm
    change (skPoly ℂ k).eval α - zetaC n = rC.eval α * _ at hm
    rw [hαr, zero_mul, sub_eq_zero] at hm
    exact hm.symm
  have hKL : CycField n ≤ L := by
    rw [IntermediateField.adjoin_simple_le_iff, hζ_eq]
    have hαL : α ∈ L := IntermediateField.mem_adjoin_simple_self ℚ α
    unfold skPoly
    rw [Polynomial.eval_finsetSum]
    apply sum_mem
    intro l _
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_mem hαL l
  -- Tower `ℚ ⊆ CycField n ⊆ L`
  let incl : CycField n →ₐ[ℚ] L := IntermediateField.inclusion hKL
  let : Algebra (CycField n) L := incl.toAlgebra
  have : IsScalarTower ℚ (CycField n) L := IsScalarTower.of_algebraMap_eq fun q => by
    apply Subtype.ext
    rfl
  have : FiniteDimensional ℚ (CycField n) := cycField_finiteDimensional hn0
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hα_intQ
  have : FiniteDimensional (CycField n) L := FiniteDimensional.right ℚ (CycField n) L
  let αL : L := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hαL_aeval : Polynomial.aeval αL r = 0 := by
    apply Subtype.ext
    have h1 : ((Polynomial.aeval αL r : L) : ℂ) = rC.eval α := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      simp only [rC, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      push_cast
      rfl
    rw [h1]
    exact hαr
  have hαL_intK : IsIntegral (CycField n) αL := ⟨r, hr_mon, hαL_aeval⟩
  have hminK : minpoly (CycField n) αL = r := by
    have hdvd : minpoly (CycField n) αL ∣ r := minpoly.dvd (CycField n) αL hαL_aeval
    rcases hdvd with ⟨g, hg⟩
    have hmin_irr := minpoly.irreducible hαL_intK
    have hmin_mon := minpoly.monic hαL_intK
    have hgu : IsUnit g := (hr_irr.isUnit_or_isUnit hg).resolve_left hmin_irr.not_isUnit
    have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
    have hglc : g.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hg
      rw [hr_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hg1 : g = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hg0
      rw [Polynomial.leadingCoeff, hg0] at hglc
      rw [hC, hglc, map_one]
    rw [hg, hg1, mul_one]
  -- `L` is generated over `CycField n` by `αL`, so `finrank (CycField n) L = r.natDegree`
  have htop : IntermediateField.adjoin (CycField n) ({αL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let E : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ L, (⟨z, hz⟩ : L) ∈ IntermediateField.adjoin (CycField n) ({αL} : Set L)}
        mul_mem' := by
          rintro a b ⟨ha, haE⟩ ⟨hb, hbE⟩
          exact ⟨mul_mem ha hb, mul_mem haE hbE⟩
        one_mem' := ⟨one_mem _, one_mem _⟩
        add_mem' := by
          rintro a b ⟨ha, haE⟩ ⟨hb, hbE⟩
          exact ⟨add_mem ha hb, add_mem haE hbE⟩
        zero_mem' := ⟨zero_mem _, zero_mem _⟩
        inv_mem' := by rintro a ⟨ha, haE⟩; exact ⟨inv_mem ha, inv_mem haE⟩
        algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, by
          change algebraMap ℚ L q ∈ IntermediateField.adjoin (CycField n) ({αL} : Set L)
          rw [IsScalarTower.algebraMap_apply ℚ (CycField n) L q]
          exact (IntermediateField.adjoin (CycField n) ({αL} : Set L)).algebraMap_mem _⟩ }
    have hLE : L ≤ E := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨IntermediateField.mem_adjoin_simple_self ℚ α,
        IntermediateField.mem_adjoin_simple_self (CycField n) αL⟩
    obtain ⟨hxL, hxMem⟩ := hLE x.2
    exact hxMem
  have hfin_KL : Module.finrank (CycField n) L = r.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hαL_intK
    rw [htop, IntermediateField.finrank_top', hminK] at h1
    exact h1
  have hζ_int : IsIntegral ℚ (zetaC n) := by
    refine ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn0, ?_⟩
    simp [(zetaC_isPrimitiveRoot hn0).pow_eq_one]
  have hfin_QK : Module.finrank ℚ (CycField n) = n.totient := by
    have h1 := IntermediateField.adjoin.finrank hζ_int
    have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr hn0⟩
    have hminζ : cyclotomic n ℚ = minpoly ℚ (zetaC n) :=
      (zetaC_isPrimitiveRoot hn0).minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (by omega))
    rw [← hminζ, Polynomial.natDegree_cyclotomic] at h1
    exact h1
  have hfin_QL : Module.finrank ℚ L = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.finrank hα_intQ
  have hdeg_min : (minpoly ℚ α).natDegree = H.natDegree := by
    have htower := Module.finrank_mul_finrank ℚ (CycField n) L
    rw [hfin_QK, hfin_KL, hfin_QL] at htower
    rw [hH_deg, mul_comm]
    exact htower.symm
  have hdvdH : minpoly ℚ α ∣ H := minpoly.dvd ℚ α hαH
  rcases hdvdH with ⟨c, hc⟩
  have hmin_mon : (minpoly ℚ α).Monic := minpoly.monic hα_intQ
  have hc_ne : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact hH_mon.ne_zero hc
  have hc_deg : c.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_mul hmin_mon.ne_zero hc_ne, hdeg_min] at this
    omega
  have hc_lc : c.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hc
    rw [hH_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul] at this
    exact this.symm
  have hc1 : c = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
    rw [Polynomial.leadingCoeff, hc_deg] at hc_lc
    rw [hC, hc_lc, map_one]
  rw [hc, hc1, mul_one]
  exact minpoly.irreducible hα_intQ

/-- `F_{n, 2}(x) = Φ_n(1 + x + x^2)` is irreducible over `ℚ` for every `n ≥ 3, n ≠ 4`. -/
theorem F_n_2_irreducible {n : ℕ} (hn3 : 3 ≤ n) (hne4 : n ≠ 4) :
    Irreducible ((cyclotomic n ℚ).comp (skPoly ℚ 2)) := by
  have hn0 : n ≠ 0 := by omega
  let q : (CycField n)[X] := skPoly (CycField n) 2 - Polynomial.C (zetaK n)
  have hq_mon : q.Monic := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) 2).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 2).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (2 : WithBot ℕ) := by decide
    exact (skPoly_monic _ 2).sub_of_left hlt
  have hq_deg : q.natDegree = 2 := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) 2).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 2).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (2 : WithBot ℕ) := by decide
    have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 2).ne_zero, skPoly_natDegree] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hq_irr : Irreducible q := by
    apply r_irreducible_over_cycField hn3 le_rfl Polynomial.monic_one hq_mon (one_mul q).symm
      (by omega)
    intro α hαq hαqs
    obtain ⟨_, hpow4⟩ := common_root_q_conjRecip hn3 le_rfl hαq hαqs
    have hζ4 : (zetaC n) ^ 4 = 1 := by
      have h1 : (-(zetaC n)⁻¹) ^ 4 = ((zetaC n) ^ 4)⁻¹ := by
        rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, inv_pow]
      rw [h1] at hpow4
      exact inv_eq_one.mp hpow4
    have hdvd := (zetaC_isPrimitiveRoot hn0).dvd_of_pow_eq_one 4 hζ4
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases n <;> simp_all
  let H : ℚ[X] := (cyclotomic n ℚ).comp (skPoly ℚ 2)
  have hH_mon : H.Monic := (Polynomial.cyclotomic.monic n ℚ).comp (skPoly_monic ℚ 2) (by
    rw [skPoly_natDegree]; omega)
  have hH_deg : H.natDegree = q.natDegree * n.totient := by
    dsimp only [H]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, skPoly_natDegree, hq_deg, mul_comm]
  apply irred_rat_of_factor_irred hn3 le_rfl hq_mon hq_irr dvd_rfl hH_mon hH_deg
  intro α hαq
  have hsk : (skPoly ℂ 2).eval α = zetaC n := by
    simp only [q, Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hαq
    exact hαq
  dsimp only [H]
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly, Polynomial.eval_comp, hsk]
  have hprim := zetaC_isPrimitiveRoot hn0
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ((mem_primitiveRoots (by omega)).mpr hprim) (by simp)

/-- `F_{n, 3}(x) = Φ_n(1 + x + x^2 + x^3)` is irreducible over `ℚ` for every `n ≥ 3, n ≠ 10`. -/
theorem F_n_3_irreducible {n : ℕ} (hn3 : 3 ≤ n) (hne10 : n ≠ 10) :
    Irreducible ((cyclotomic n ℚ).comp (skPoly ℚ 3)) := by
  have hn0 : n ≠ 0 := by omega
  let q : (CycField n)[X] := skPoly (CycField n) 3 - Polynomial.C (zetaK n)
  have hq_mon : q.Monic := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) 3).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 3).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (3 : WithBot ℕ) := by decide
    exact (skPoly_monic _ 3).sub_of_left hlt
  have hq_deg : q.natDegree = 3 := by
    have hlt : (Polynomial.C (zetaK n) : (CycField n)[X]).degree < (skPoly (CycField n) 3).degree := by
      rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 3).ne_zero, skPoly_natDegree]
      calc (Polynomial.C (zetaK n)).degree ≤ 0 := Polynomial.degree_C_le
        _ < (3 : WithBot ℕ) := by decide
    have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_eq_natDegree (skPoly_monic _ 3).ne_zero, skPoly_natDegree] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hq_irr : Irreducible q := by
    apply r_irreducible_over_cycField hn3 (by omega) Polynomial.monic_one hq_mon (one_mul q).symm
      (by omega)
    intro α hαq hαqs
    obtain ⟨_, hpow5⟩ := common_root_q_conjRecip hn3 (by omega) hαq hαqs
    have hζ5 : (zetaC n) ^ 5 = -1 := by
      have h1 : (-(zetaC n)⁻¹) ^ 5 = -((zetaC n) ^ 5)⁻¹ := by
        rw [neg_pow, show (-1 : ℂ) ^ 5 = -1 by norm_num, neg_one_mul, inv_pow]
      rw [h1] at hpow5
      have h2 : ((zetaC n) ^ 5)⁻¹ = -1 := by linear_combination -hpow5
      have := congrArg Inv.inv h2
      simpa using this
    have hζ10 : (zetaC n) ^ 10 = 1 := by
      calc (zetaC n) ^ 10 = ((zetaC n) ^ 5) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hζ5]
        _ = 1 := by norm_num
    have hdvd10 := (zetaC_isPrimitiveRoot hn0).dvd_of_pow_eq_one 10 hζ10
    have hnot5 : ¬ (n ∣ 5) := by
      intro hd5
      have h1 := (zetaC_isPrimitiveRoot hn0).pow_eq_one_iff_dvd 5 |>.mpr hd5
      rw [hζ5] at h1
      norm_num at h1
    have hle10 := Nat.le_of_dvd (by omega) hdvd10
    interval_cases n <;> simp_all
  let H : ℚ[X] := (cyclotomic n ℚ).comp (skPoly ℚ 3)
  have hH_mon : H.Monic := (Polynomial.cyclotomic.monic n ℚ).comp (skPoly_monic ℚ 3) (by
    rw [skPoly_natDegree]; omega)
  have hH_deg : H.natDegree = q.natDegree * n.totient := by
    dsimp only [H]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, skPoly_natDegree, hq_deg, mul_comm]
  apply irred_rat_of_factor_irred hn3 (by omega) hq_mon hq_irr dvd_rfl hH_mon hH_deg
  intro α hαq
  have hsk : (skPoly ℂ 3).eval α = zetaC n := by
    simp only [q, Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hαq
    exact hαq
  dsimp only [H]
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly, Polynomial.eval_comp, hsk]
  have hprim := zetaC_isPrimitiveRoot hn0
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ((mem_primitiveRoots (by omega)).mpr hprim) (by simp)

/-- `H10_3` (the degree-8 factor of `F_{10, 3}`) is irreducible over `ℚ`. -/
theorem H10_3_irreducible : Irreducible H10_3 := by
  have hn3 : (3 : ℕ) ≤ 10 := by omega
  have hn0 : (10 : ℕ) ≠ 0 := by omega
  let ζ := zetaK 10
  have hζ5C : (zetaC 10) ^ 5 = -1 := by
    have hprim := zetaC_isPrimitiveRoot hn0
    have h10 : (zetaC 10) ^ 10 = 1 := hprim.pow_eq_one
    have hfac : ((zetaC 10) ^ 5 - 1) * ((zetaC 10) ^ 5 + 1) = 0 := by
      linear_combination h10
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hd := hprim.dvd_of_pow_eq_one 5 (sub_eq_zero.mp h1)
      have := Nat.le_of_dvd (by omega) hd
      omega
    · linear_combination h2
  have hζ5 : ζ ^ 5 = -1 := Subtype.ext hζ5C
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hζ5; norm_num at hζ5
  let g : (CycField 10)[X] := X + Polynomial.C (ζ⁻¹)
  let r : (CycField 10)[X] := X ^ 2 + Polynomial.C (1 - ζ⁻¹) * X + Polynomial.C (1 - ζ⁻¹ + (ζ⁻¹) ^ 2)
  have hqr : skPoly (CycField 10) 3 - Polynomial.C ζ = g * r := by
    rw [skPoly_three]
    dsimp only [g, r]
    have h1 : (ζ⁻¹) ^ 3 + ζ = 1 - ζ⁻¹ + (ζ⁻¹) ^ 2 + ζ - (1 - ζ⁻¹ + (ζ⁻¹) ^ 2 - (ζ⁻¹) ^ 3) := by ring
    have hcy : ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 = 0 := by
      have hfac : (ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1) = ζ ^ 5 + 1 := by ring
      have h0 : ζ ^ 5 + 1 = 0 := by linear_combination hζ5
      have hne_neg1 : ζ + 1 ≠ 0 := by
        intro h
        have h1' : (zetaC 10) ^ 2 = 1 := by
          have : zetaC 10 = -1 := by
            have := congrArg Subtype.val h; simp [ζ, zetaK_val] at this; linear_combination this
          rw [this]; ring
        have hd := (zetaC_isPrimitiveRoot hn0).dvd_of_pow_eq_one 2 h1'
        have := Nat.le_of_dvd (by omega) hd; omega
      exact (mul_eq_zero.mp (hfac.trans h0)).resolve_left hne_neg1
    have hconst : ζ⁻¹ * (1 - ζ⁻¹ + (ζ⁻¹) ^ 2) = 1 - ζ := by
      have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne0
      have hmul : ζ ^ 3 * (ζ⁻¹ * (1 - ζ⁻¹ + (ζ⁻¹) ^ 2) - (1 - ζ)) = 0 := by
        calc ζ ^ 3 * (ζ⁻¹ * (1 - ζ⁻¹ + (ζ⁻¹) ^ 2) - (1 - ζ))
            = ζ ^ 2 * (ζ * ζ⁻¹) - ζ * (ζ * ζ⁻¹) ^ 2 + (ζ * ζ⁻¹) ^ 3 - ζ ^ 3 + ζ ^ 4 := by ring
          _ = ζ ^ 4 - ζ ^ 3 + ζ ^ 2 - ζ + 1 := by rw [hzz]; ring
          _ = 0 := hcy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hζ_ne0))
    have hmul_gr : g * r =
        X ^ 3 + X ^ 2 + X + Polynomial.C (ζ⁻¹ * (1 - ζ⁻¹ + (ζ⁻¹) ^ 2)) := by
      dsimp only [g, r]
      simp only [map_add, map_sub, map_one, map_mul, map_pow]
      ring
    rw [hmul_gr, hconst, map_sub, map_one]
    ring
  have hg_mon : g.Monic := by
    simpa [g, sub_neg_eq_add] using Polynomial.monic_X_sub_C (-ζ⁻¹)
  have hr_tail_lt : (Polynomial.C (1 - ζ⁻¹) * X + Polynomial.C (1 - ζ⁻¹ + (ζ⁻¹) ^ 2)).degree <
      ((X : (CycField 10)[X]) ^ 2).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp [h0, h1]
  have hr_mon : r.Monic := by
    dsimp only [r]
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hr_tail_lt
  have hr_deg : r.natDegree = 2 := by
    dsimp only [r]
    rw [add_assoc]
    have hd := Polynomial.degree_add_eq_left_of_degree_lt hr_tail_lt
    rw [Polynomial.degree_X_pow] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hr_ne_neg_inv : (r.map (CycField 10).val).eval (-(zetaC 10)⁻¹) ≠ 0 := by
    intro h0
    have hval : (r.map (CycField 10).val).eval (-(zetaC 10)⁻¹) =
        3 * ((zetaC 10)⁻¹) ^ 2 - 2 * (zetaC 10)⁻¹ + 1 := by
      have hζv : (CycField 10).val ζ = zetaC 10 := rfl
      have hζiv : (CycField 10).val ζ⁻¹ = (zetaC 10)⁻¹ := by rw [map_inv₀, hζv]
      dsimp only [r]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      change (-(zetaC 10)⁻¹) ^ 2 + (CycField 10).val (1 - ζ⁻¹) * (-(zetaC 10)⁻¹) +
          (CycField 10).val (1 - ζ⁻¹ + ζ⁻¹ ^ 2) = _
      simp only [map_add, map_sub, map_one, map_pow, hζiv]
      ring
    rw [hval] at h0
    -- Multiply by `-(zetaC 10)^2`: `-(zetaC 10)^2 + 2 (zetaC 10) - 3 = 0`, so `2 ζ - ζ^2 = 3`!
    -- Wait: `|2 ζ - ζ^2| ≤ 2 + 1 = 3` with equality iff `ζ = 1` and `ζ^2 = -1`, IMPOSSIBLE!
    have hζC_ne0 : zetaC 10 ≠ 0 := by
      intro h; have := zetaC_norm hn0; rw [h, norm_zero] at this; norm_num at this
    have h3 : (zetaC 10) ^ 2 - 2 * zetaC 10 + 3 = 0 := by
      have hmul := congrArg ((zetaC 10) ^ 2 * ·) h0
      rw [mul_zero] at hmul
      have hzz : zetaC 10 * (zetaC 10)⁻¹ = 1 := mul_inv_cancel₀ hζC_ne0
      linear_combination hmul + 2 * zetaC 10 * hzz - 3 * (zetaC 10 * (zetaC 10)⁻¹ + 1) * hzz
    have hre := congrArg Complex.re h3
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.zero_re] at hre
    have hre1 : (zetaC 10).re ≤ 1 := by
      have := Complex.re_le_norm (zetaC 10); rwa [zetaC_norm hn0] at this
    have hre2 : -1 ≤ ((zetaC 10) ^ 2).re := by
      have h := Complex.re_le_norm (-(zetaC 10) ^ 2)
      rw [Complex.neg_re, norm_neg, norm_pow, zetaC_norm hn0, one_pow] at h
      linarith
    have hre_eq1 : (zetaC 10).re = 1 := by linarith
    have hzsq : (zetaC 10).re * (zetaC 10).re + (zetaC 10).im * (zetaC 10).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, zetaC_norm hn0, one_pow]
    have him0 : (zetaC 10).im = 0 := by rw [hre_eq1] at hzsq; nlinarith
    have hz1 : zetaC 10 = 1 := Complex.ext (by simp [hre_eq1]) (by simp [him0])
    have hd := (zetaC_isPrimitiveRoot hn0).dvd_of_pow_eq_one 1 (by simpa using hz1)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hr_irr : Irreducible r := by
    apply r_irreducible_over_cycField hn3 (by omega) hg_mon hr_mon hqr (by rw [hr_deg]; omega)
    intro α hαr hαqs
    have hαq : ((skPoly (CycField 10) 3 - Polynomial.C ζ).map (CycField 10).val).eval α = 0 := by
      rw [hqr, Polynomial.map_mul, Polynomial.eval_mul, hαr, mul_zero]
    obtain ⟨hα_eq, _⟩ := common_root_q_conjRecip hn3 (by omega) hαq hαqs
    rw [hα_eq] at hαr
    exact hr_ne_neg_inv hαr
  have hH_deg : H10_3.natDegree = r.natDegree * (10 : ℕ).totient := by
    rw [H10_3_natDegree, hr_deg]
    decide
  apply irred_rat_of_factor_irred (k := 3) hn3 (by omega) hr_mon hr_irr ⟨g, by rw [mul_comm, hqr]⟩
    H10_3_monic hH_deg
  intro α hαr
  have hαq : ((skPoly (CycField 10) 3 - Polynomial.C ζ).map (CycField 10).val).eval α = 0 := by
    rw [hqr, Polynomial.map_mul, Polynomial.eval_mul, hαr, mul_zero]
  have hsk : (skPoly ℂ 3).eval α = zetaC 10 := by
    simp only [Polynomial.map_sub, map_skPoly, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hαq
    exact hαq
  have hF10_0 : (((cyclotomic 10 ℚ).comp (skPoly ℚ 3)).map (algebraMap ℚ ℂ)).eval α = 0 := by
    rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly, Polynomial.eval_comp, hsk]
    have hprim := zetaC_isPrimitiveRoot hn0
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((mem_primitiveRoots (by omega)).mpr hprim) (by simp)
  rw [F_10_3_eq, Polynomial.map_mul, Polynomial.eval_mul] at hF10_0
  have hPhi5_ne : ((cyclotomic 5 ℚ).map (algebraMap ℚ ℂ)).eval α ≠ 0 := by
    intro h5
    rw [cyclotomic_five_rat] at h5
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow] at h5
    have hsk' : 1 + α + α ^ 2 + α ^ 3 = zetaC 10 := by
      simpa [skPoly_three] using hsk
    have hα4 : α ^ 4 = -zetaC 10 := by linear_combination h5 - hsk'
    have hα5 : α ^ 5 = 1 := by
      have h1 : (α - 1) * (1 + α + α ^ 2 + α ^ 3 + α ^ 4) = α ^ 5 - 1 := by ring
      rw [h5, mul_zero] at h1
      linear_combination -h1
    have hα_eq : α = -(zetaC 10)⁻¹ := by
      have hζC_ne0 : zetaC 10 ≠ 0 := by
        intro h; have := zetaC_norm hn0; rw [h, norm_zero] at this; norm_num at this
      have hmul : α * (-zetaC 10) = 1 := by
        calc α * (-zetaC 10) = α * α ^ 4 := by rw [hα4]
          _ = α ^ 5 := by ring
          _ = 1 := hα5
      calc α = α * (-zetaC 10) * (-(zetaC 10)⁻¹) := by
              rw [mul_assoc, neg_mul_neg, mul_inv_cancel₀ hζC_ne0, mul_one]
        _ = -(zetaC 10)⁻¹ := by rw [hmul, one_mul]
    rw [hα_eq] at hαr
    exact hr_ne_neg_inv hαr
  exact (mul_eq_zero.mp hF10_0).resolve_left hPhi5_ne

end DescentToQ

end ARX2109

namespace ARX2109

open Matrix Polynomial OMA.S_arxiv_2109_14488

/-!
# Elimination of `k = 3` and `k = 2`

1. Elementary Vieta power-sum formulas (`p₁`, `p₂`) for monic polynomials over `ℂ`.
2. Explicit eigenbasis computation of `charpoly (-P)` and cyclotomic factorization of
   `(X + 1) * charpoly (J - P)`.
3. Complete elimination of `k = 3` for all `d ≥ 2` via `Tr(A²) - Tr(A) = d² - d = 0`.
4. Complete elimination of `k = 2` for all `d ≥ 2`:
   - Accounting identity `d² - d + 1 = (a₁ - a₂) + 2(b₁ - b₂)` with `a₁ + a₂ = m_even`, `b₁ + b₂ = m₄`,
     forcing `m_even` odd and `d ≤ 7`.
   - Minimal-`d` classification reduces to ONLY `(d = 3, ω = 2)` and `(d = 6, ω = 4)`.
   - `(d = 3, ω = 2)` killed by 7-vertex quotient tournament + `Bool` XOR parity.
   - `(d = 6, ω = 4)` killed by `Tr(A³) = 240`, `|B| = 24`, `|Bᶜ| = 20`, `23 ≤ 12`.
-/

section VietaPowerSums

lemma prod_X_sub_C_monic (S : Multiset ℂ) : (S.map (fun r => X - Polynomial.C r)).prod.Monic := by
  induction S using Multiset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | cons a T ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (Polynomial.monic_X_sub_C a).mul ih

lemma prod_X_sub_C_natDegree (S : Multiset ℂ) :
    (S.map (fun r => X - Polynomial.C r)).prod.natDegree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (prod_X_sub_C_monic T).ne_zero,
        Polynomial.natDegree_X_sub_C, ih]
      omega

lemma prod_X_sub_C_coeff_sub_one (S : Multiset ℂ) (h : 1 ≤ S.card) :
    (S.map (fun r => X - Polynomial.C r)).prod.coeff (S.card - 1) = -S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons a T ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
        Multiset.sum_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hT : T = 0
      · subst hT; simp
      · have hT1 : 1 ≤ T.card := by
          have := Multiset.card_pos.mpr hT; omega
        have hTcard : T.card = (T.card - 1) + 1 := by omega
        have hX : (X * (T.map (fun r => X - Polynomial.C r)).prod).coeff T.card =
            (T.map (fun r => X - Polynomial.C r)).prod.coeff (T.card - 1) := by
          conv_lhs => rw [hTcard, Polynomial.coeff_X_mul]
        have hlc : (T.map (fun r => X - Polynomial.C r)).prod.coeff T.card = 1 := by
          rw [← prod_X_sub_C_natDegree T]
          exact (prod_X_sub_C_monic T).leadingCoeff
        rw [hX, ih hT1, hlc, mul_one]
        ring

lemma prod_X_sub_C_coeff_sub_two (S : Multiset ℂ) (h : 2 ≤ S.card) :
    2 * (S.map (fun r => X - Polynomial.C r)).prod.coeff (S.card - 2) =
      S.sum ^ 2 - (S.map (fun r => r ^ 2)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp at h
  | cons a T ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hT1 : 1 ≤ T.card := by
        simp only [Multiset.card_cons] at h; omega
      by_cases hT2 : 2 ≤ T.card
      · have hidx : T.card + 1 - 2 = (T.card - 2) + 1 := by omega
        have hX : (X * (T.map (fun r => X - Polynomial.C r)).prod).coeff (T.card + 1 - 2) =
            (T.map (fun r => X - Polynomial.C r)).prod.coeff (T.card - 2) := by
          rw [hidx, Polynomial.coeff_X_mul]
        have hsub1 : T.card + 1 - 2 = T.card - 1 := by omega
        rw [hX, hsub1, prod_X_sub_C_coeff_sub_one T hT1]
        have hih := ih hT2
        linear_combination hih
      · have hTc1 : T.card = 1 := by omega
        obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hTc1
        simp only [Multiset.card_singleton, Nat.reduceAdd, Nat.sub_self, Multiset.map_singleton,
          Multiset.prod_singleton, Multiset.sum_singleton, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
        ring

lemma power_sum_one_of_monic {P : ℂ[X]} (hP : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    P.roots.sum = -P.coeff (P.natDegree - 1) := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
  have hprod : (P.roots.map (fun r => X - Polynomial.C r)).prod = P :=
    (hsp.eq_prod_roots_of_monic hP).symm
  have h1 := prod_X_sub_C_coeff_sub_one P.roots (by omega)
  rw [hprod, hcard] at h1
  linear_combination h1

lemma power_sum_two_of_monic {P : ℂ[X]} (hP : P.Monic) (hdeg : 2 ≤ P.natDegree) :
    (P.roots.map (fun r => r ^ 2)).sum =
      P.coeff (P.natDegree - 1) ^ 2 - 2 * P.coeff (P.natDegree - 2) := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
  have hprod : (P.roots.map (fun r => X - Polynomial.C r)).prod = P :=
    (hsp.eq_prod_roots_of_monic hP).symm
  have h1 := power_sum_one_of_monic hP (by omega)
  have h2 := prod_X_sub_C_coeff_sub_two P.roots (by omega)
  rw [hprod, hcard, h1] at h2
  linear_combination h2

lemma power_sum_two_eq_one_of_cubic (c : ℂ) :
    let P : ℂ[X] := X ^ 3 + X ^ 2 + X + Polynomial.C c
    (P.roots.map (fun r => r ^ 2)).sum = P.roots.sum := by
  intro P
  have htail : (X ^ 2 + X + Polynomial.C c : ℂ[X]).degree < ((X : ℂ[X]) ^ 3).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have h0 : m ≠ 0 := by omega
    have h1 : 1 ≠ m := by omega
    have h2 : m ≠ 2 := by omega
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, h0, h1, h2]
  have hrew : P = X ^ 3 + (X ^ 2 + X + Polynomial.C c) := by dsimp only [P]; ring
  have hmon : P.Monic := by rw [hrew]; exact (Polynomial.monic_X_pow 3).add_of_left htail
  have hdeg : P.natDegree = 3 := by
    rw [hrew]
    have hd := Polynomial.degree_add_eq_left_of_degree_lt htail
    rw [Polynomial.degree_X_pow] at hd
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  rw [power_sum_two_of_monic hmon (by omega), power_sum_one_of_monic hmon (by omega), hdeg]
  have hc2 : P.coeff 2 = 1 := by
    dsimp only [P]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc1 : P.coeff 1 = 1 := by
    dsimp only [P]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hc2, hc1]; ring

lemma power_sum_two_eq_one_F_n_3 {n : ℕ} (hn : 1 ≤ n) :
    let P : ℂ[X] := ((cyclotomic n ℚ).comp (skPoly ℚ 3)).map (algebraMap ℚ ℂ)
    (P.roots.map (fun r => r ^ 2)).sum = P.roots.sum := by
  intro P
  have hn0 : n ≠ 0 := by omega
  have hprim := zetaC_isPrimitiveRoot hn0
  have hP : P = ∏ μ ∈ primitiveRoots n ℂ, (X ^ 3 + X ^ 2 + X + Polynomial.C (1 - μ)) := by
    dsimp only [P]
    rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly,
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro μ _
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, skPoly_three, map_sub, map_one]
    ring
  have hne : ∀ μ ∈ primitiveRoots n ℂ, (X ^ 3 + X ^ 2 + X + Polynomial.C (1 - μ) : ℂ[X]) ≠ 0 := by
    intro μ _
    have htail : (X ^ 2 + X + Polynomial.C (1 - μ) : ℂ[X]).degree < ((X : ℂ[X]) ^ 3).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      have h0 : m ≠ 0 := by omega
      have h1 : 1 ≠ m := by omega
      have h2 : m ≠ 2 := by omega
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C]
      simp [h0, h1, h2]
    have hrew : (X ^ 3 + X ^ 2 + X + Polynomial.C (1 - μ) : ℂ[X]) =
        X ^ 3 + (X ^ 2 + X + Polynomial.C (1 - μ)) := by ring
    rw [hrew]
    exact ((Polynomial.monic_X_pow 3).add_of_left htail).ne_zero
  have hroots : P.roots = ∑ μ ∈ primitiveRoots n ℂ, (X ^ 3 + X ^ 2 + X + Polynomial.C (1 - μ)).roots := by
    rw [hP]
    exact Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)
  have hms : ∀ (s : Finset ℂ) (f : ℂ → Multiset ℂ),
      ((∑ μ ∈ s, f μ).map (fun r => r ^ 2)).sum = ∑ μ ∈ s, ((f μ).map (fun r => r ^ 2)).sum := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  rw [hroots, hms, Multiset.sum_sum]
  apply Finset.sum_congr rfl
  intro μ _
  exact power_sum_two_eq_one_of_cubic (1 - μ)

lemma two_mul_power_sum_one_add_deg_F_n_2 {n : ℕ} (hn : 1 ≤ n) :
    let P : ℂ[X] := ((cyclotomic n ℚ).comp (skPoly ℚ 2)).map (algebraMap ℚ ℂ)
    2 * P.roots.sum + (P.natDegree : ℂ) = 0 := by
  intro P
  have hn0 : n ≠ 0 := by omega
  have hprim := zetaC_isPrimitiveRoot hn0
  have hP : P = ∏ μ ∈ primitiveRoots n ℂ, (X ^ 2 + X + Polynomial.C (1 - μ)) := by
    dsimp only [P]
    rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly,
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro μ _
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, skPoly_two, map_sub, map_one]
    ring
  have hquad : ∀ c : ℂ,
      let q : ℂ[X] := X ^ 2 + X + Polynomial.C c
      q.Monic ∧ q.natDegree = 2 ∧ q.roots.sum = -1 := by
    intro c q
    have htail : (X + Polynomial.C c : ℂ[X]).degree < ((X : ℂ[X]) ^ 2).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      have h0 : m ≠ 0 := by omega
      have h1 : 1 ≠ m := by omega
      simp [Polynomial.coeff_X, Polynomial.coeff_C, h0, h1]
    have hrew : q = X ^ 2 + (X + Polynomial.C c) := by dsimp only [q]; ring
    have hmon : q.Monic := by rw [hrew]; exact (Polynomial.monic_X_pow 2).add_of_left htail
    have hdeg : q.natDegree = 2 := by
      rw [hrew]
      have hd := Polynomial.degree_add_eq_left_of_degree_lt htail
      rw [Polynomial.degree_X_pow] at hd
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    refine ⟨hmon, hdeg, ?_⟩
    rw [power_sum_one_of_monic hmon (by omega), hdeg]
    have hc1 : q.coeff 1 = 1 := by dsimp only [q]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [hc1]
  have hroots : P.roots = ∑ μ ∈ primitiveRoots n ℂ, (X ^ 2 + X + Polynomial.C (1 - μ)).roots := by
    rw [hP]
    exact Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun μ _ => (hquad (1 - μ)).1.ne_zero)
  have hsp : P.Splits := IsAlgClosed.splits P
  have hdegP : P.natDegree = P.roots.card := hsp.natDegree_eq_card_roots
  rw [hdegP, hroots, Multiset.sum_sum, Multiset.card_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro μ _
  have hq := hquad (1 - μ)
  have hcard : (X ^ 2 + X + Polynomial.C (1 - μ)).roots.card = 2 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hq.2.1]
  rw [hq.2.2, hcard]
  norm_num

end VietaPowerSums

namespace ExcessOne

section FullSpectrum

variable {d k : ℕ} (G : ExcessOne d k)

/-- Adjacency matrix cast to `ℚ`. -/
def A_Q : Matrix (V d k) (V d k) ℚ := G.A.map (Nat.cast : ℕ → ℚ)

/-- Outlier matrix cast to `ℂ`. -/
noncomputable def P_C : Matrix (V d k) (V d k) ℂ := G.P_int.map (Int.cast : ℤ → ℂ)

/-- All-ones matrix over `ℂ`. -/
def J_C (d k : ℕ) : Matrix (V d k) (V d k) ℂ := Matrix.of fun _ _ => 1

lemma A_C_eq_map_Q : G.A_C = G.A_Q.map (algebraMap ℚ ℂ) := by
  ext u v; simp [A_C, A_Q]

lemma sum_A_C_pow : ∑ l ∈ Finset.range (k + 1), G.A_C ^ l = J_C d k - G.P_C := by
  have h := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) G.sum_A_int_pow
  ext u v
  have hv := congrFun (congrFun h u) v
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.sub_apply, G.A_int_pow,
    G.A_C_pow, J_int, J_C, P_C, Matrix.of_apply] at hv ⊢
  simpa using hv

/-- Bijection between orbit-offset pairs `Σ i, Fin (G.orbSize i)` and `V d k`. -/
noncomputable def orbPairEquiv : (Σ i : Fin G.numOrbits, Fin (G.orbSize i)) ≃ V d k := by
  let f : (Σ i : Fin G.numOrbits, Fin (G.orbSize i)) → V d k :=
    fun p => (G.oPerm ^ p.2.1) (G.orbRep p.1)
  have hfinj : Function.Injective f := by
    intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    have horb : i₁ = i₂ := by
      have h1 := congrArg G.orbOf heq
      dsimp only [f] at h1
      rwa [G.orbOf_oPerm_pow, G.orbOf_oPerm_pow, G.orbOf_orbRep, G.orbOf_orbRep] at h1
    subst horb
    congr 1
    apply Fin.ext
    by_contra hne
    have hdiff : ∀ a b : ℕ, a < b → b < G.orbSize i₁ →
        (G.oPerm ^ a) (G.orbRep i₁) = (G.oPerm ^ b) (G.orbRep i₁) → False := by
      intro a b hab hbs h
      have hba : (G.oPerm ^ (b - a)) (G.orbRep i₁) = G.orbRep i₁ := by
        apply (G.oPerm ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab), ← h]
      have hdvd := (G.orbSize_dvd_iff_rep i₁ (b - a)).mpr hba
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdiff r₁.1 r₂.1 hlt r₂.2 heq
    · exact hdiff r₂.1 r₁.1 hgt r₁.2 heq.symm
  have hfsurj : Function.Surjective f := by
    intro v
    let i := G.orbOf v
    have hox : G.orbOf (G.orbRep i) = G.orbOf v := G.orbOf_orbRep i
    obtain ⟨m, hm⟩ := G.exists_nat_pow_of_orbOf_eq hox
    have hs_pos : 0 < G.orbSize i := by have := G.orbSize_ge_two i; omega
    refine ⟨⟨i, ⟨m % G.orbSize i, Nat.mod_lt m hs_pos⟩⟩, ?_⟩
    dsimp only [f]
    have hdiv : (G.oPerm ^ (G.orbSize i * (m / G.orbSize i))) (G.orbRep i) = G.orbRep i :=
      (G.orbSize_dvd_iff_rep i _).mp (dvd_mul_right _ _)
    rw [← hm]
    conv_rhs => rw [← Nat.div_add_mod m (G.orbSize i), add_comm, pow_add, Equiv.Perm.mul_apply, hdiv]
  exact Equiv.ofBijective f ⟨hfinj, hfsurj⟩

/-- Exact characteristic polynomial of `-P_C` via explicit Fourier eigenbasis on `oPerm`-orbits. -/
theorem charpoly_neg_P_C :
    (-G.P_C).charpoly =
      ∏ i : Fin G.numOrbits, (X ^ G.orbSize i - Polynomial.C ((-1 : ℂ) ^ G.orbSize i)) := by
  let Idx := Σ i : Fin G.numOrbits, Fin (G.orbSize i)
  let ev : Idx → ℂ := fun p => -(zetaC (G.orbSize p.1) ^ p.2.1)
  let e : Idx → (V d k → ℂ) := fun p v =>
    let q := G.orbPairEquiv.symm v
    if q.1 = p.1 then (zetaC (G.orbSize p.1) ^ p.2.1) ^ q.2.1 else 0
  have he_eval : ∀ (p : Idx) (j : Fin G.numOrbits) (m : Fin (G.orbSize j)),
      e p (G.orbPairEquiv ⟨j, m⟩) =
        if j = p.1 then (zetaC (G.orbSize p.1) ^ p.2.1) ^ m.1 else 0 := by
    intro p j m
    dsimp only [e]
    rw [Equiv.symm_apply_apply]
  -- Each `e p` is an eigenvector of `-G.P_C` with eigenvalue `ev p`
  have heig : ∀ p : Idx, Matrix.toLin' (-G.P_C) (e p) = ev p • e p := by
    intro ⟨i, r⟩
    ext v
    have hrow : (Matrix.toLin' (-G.P_C) (e ⟨i, r⟩)) v = -e ⟨i, r⟩ (G.oPerm v) := by
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, P_C, P_int,
        Matrix.map_apply, Matrix.of_apply, oPerm_apply]
      rw [Finset.sum_eq_single (G.o v)]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow, Pi.smul_apply, smul_eq_mul]
    obtain ⟨⟨j, m⟩, rfl⟩ : ∃ q, G.orbPairEquiv q = v := G.orbPairEquiv.surjective v
    have hs_pos : 0 < G.orbSize j := by have := G.orbSize_ge_two j; omega
    have hs_ne0 : G.orbSize j ≠ 0 := by omega
    have hstep : G.oPerm (G.orbPairEquiv ⟨j, m⟩) =
        G.orbPairEquiv ⟨j, ⟨(m.1 + 1) % G.orbSize j, Nat.mod_lt _ hs_pos⟩⟩ := by
      change G.oPerm ((G.oPerm ^ m.1) (G.orbRep j)) =
        (G.oPerm ^ ((m.1 + 1) % G.orbSize j)) (G.orbRep j)
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hdiv : (G.oPerm ^ (G.orbSize j * ((m.1 + 1) / G.orbSize j))) (G.orbRep j) = G.orbRep j :=
        (G.orbSize_dvd_iff_rep j _).mp (dvd_mul_right _ _)
      conv_lhs => rw [← Nat.div_add_mod (m.1 + 1) (G.orbSize j), add_comm, pow_add,
        Equiv.Perm.mul_apply, hdiv]
    rw [hstep, he_eval, he_eval]
    dsimp only [ev]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hprim := zetaC_isPrimitiveRoot hs_ne0
      have hpow_mod : (zetaC (G.orbSize j) ^ r.1) ^ ((m.1 + 1) % G.orbSize j) =
          (zetaC (G.orbSize j) ^ r.1) ^ (m.1 + 1) := by
        have hord : (zetaC (G.orbSize j) ^ r.1) ^ G.orbSize j = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
        conv_rhs => rw [← Nat.div_add_mod (m.1 + 1) (G.orbSize j), pow_add, pow_mul, hord,
          one_pow, one_mul]
      rw [hpow_mod, pow_succ']
      ring
    · simp [hji]
  -- Pairwise orthogonality of `e` → `LinearIndependent ℂ e`
  have horth : ∀ p q : Idx,
      ∑ v : V d k, starRingEnd ℂ (e p v) * e q v = if p = q then (G.orbSize p.1 : ℂ) else 0 := by
    intro ⟨i, r⟩ ⟨j, t⟩
    rw [← Equiv.sum_comp G.orbPairEquiv]
    have hfun : ∀ x : Idx,
        starRingEnd ℂ (e ⟨i, r⟩ (G.orbPairEquiv x)) * e ⟨j, t⟩ (G.orbPairEquiv x) =
          starRingEnd ℂ (if x.1 = i then (zetaC (G.orbSize i) ^ r.1) ^ x.2.1 else 0) *
            (if x.1 = j then (zetaC (G.orbSize j) ^ t.1) ^ x.2.1 else 0) := by
      rintro ⟨a, b⟩
      rw [he_eval, he_eval]
    simp_rw [hfun]
    by_cases hij : i = j
    · subst hij
      have hsum_i : ∑ x : Idx,
          starRingEnd ℂ (if x.1 = i then (zetaC (G.orbSize i) ^ r.1) ^ x.2.1 else 0) *
            (if x.1 = i then (zetaC (G.orbSize i) ^ t.1) ^ x.2.1 else 0) =
          ∑ m : Fin (G.orbSize i),
            starRingEnd ℂ ((zetaC (G.orbSize i) ^ r.1) ^ m.1) *
              (zetaC (G.orbSize i) ^ t.1) ^ m.1 := by
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_i]
      have hs_ne0 : G.orbSize i ≠ 0 := by have := G.orbSize_ge_two i; omega
      have hprim := zetaC_isPrimitiveRoot hs_ne0
      by_cases hrt : r = t
      · subst hrt
        rw [if_pos rfl]
        have h1 : ∀ m : Fin (G.orbSize i),
            starRingEnd ℂ ((zetaC (G.orbSize i) ^ r.1) ^ m.1) * (zetaC (G.orbSize i) ^ r.1) ^ m.1 = 1 := by
          intro m
          rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, norm_pow, norm_pow,
            zetaC_norm hs_ne0, one_pow, one_pow, one_pow, Complex.ofReal_one]
        simp_rw [h1]
        simp
      · have hne : (⟨i, r⟩ : Idx) ≠ ⟨i, t⟩ := fun h => hrt (by cases h; rfl)
        rw [if_neg hne]
        let ω : ℂ := zetaC (G.orbSize i)
        let ratio : ℂ := ω⁻¹ ^ r.1 * ω ^ t.1
        have hterm : ∀ m : Fin (G.orbSize i),
            starRingEnd ℂ ((ω ^ r.1) ^ m.1) * (ω ^ t.1) ^ m.1 = ratio ^ m.1 := by
          intro m
          rw [map_pow, map_pow, zetaC_conj hs_ne0, ← mul_pow]
        rw [show ∑ m : Fin (G.orbSize i),
            starRingEnd ℂ ((zetaC (G.orbSize i) ^ r.1) ^ m.1) *
              (zetaC (G.orbSize i) ^ t.1) ^ m.1 =
            ∑ m : Fin (G.orbSize i), ratio ^ m.1 from
          Finset.sum_congr rfl fun m _ => hterm m]
        rw [Fin.sum_univ_eq_sum_range (fun m => ratio ^ m)]
        have hrat_pow : ratio ^ G.orbSize i = 1 := by
          dsimp only [ratio]
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r.1, mul_comm t.1, pow_mul, pow_mul,
            inv_pow, hprim.pow_eq_one, inv_one, one_pow, one_pow, mul_one]
        have hrat_ne1 : ratio ≠ 1 := by
          intro h1
          have hpow_eq : ω ^ t.1 = ω ^ r.1 := by
            dsimp only [ratio] at h1
            have hinv : ω ^ r.1 * (ω⁻¹ ^ r.1 * ω ^ t.1) = ω ^ r.1 := by rw [h1, mul_one]
            have hω0 : ω ≠ 0 := by
              intro h0; dsimp only [ω] at h0
              have := zetaC_norm hs_ne0; rw [h0, norm_zero] at this; norm_num at this
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_mul] at hinv
            exact hinv
          have hfin := hprim.pow_inj t.2 r.2 hpow_eq
          exact hrt (Fin.ext hfin.symm)
        have hmul := mul_geom_sum ratio (G.orbSize i)
        rw [hrat_pow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hrat_ne1)
    · have hne : (⟨i, r⟩ : Idx) ≠ ⟨j, t⟩ := fun h => hij (by cases h; rfl)
      rw [if_neg hne]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxi : x.1 = i
      · have hxj : x.1 ≠ j := fun h => hij (hxi.symm.trans h)
        rw [if_neg hxj, mul_zero]
      · rw [if_neg hxi, map_zero, zero_mul]
  have hlin : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hdot : ∑ v : V d k, starRingEnd ℂ (e p v) * (∑ q : Idx, c q • e q) v = 0 := by
      rw [hc]; simp
    have hswap : ∑ v : V d k, starRingEnd ℂ (e p v) * (∑ q : Idx, c q • e q) v =
        ∑ q : Idx, c q * ∑ v : V d k, starRingEnd ℂ (e p v) * e q v := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hswap] at hdot
    simp_rw [horth] at hdot
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
    have hs_ne0 : (G.orbSize p.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := G.orbSize_ge_two p.1; omega)
    exact (mul_eq_zero.mp hdot).resolve_right hs_ne0
  have hcard_idx : Fintype.card Idx = Module.finrank ℂ (V d k → ℂ) := by
    rw [Module.finrank_fin_fun, Fintype.card_congr G.orbPairEquiv, Fintype.card_fin]
  have : Nonempty Idx := ⟨G.orbPairEquiv.symm ⟨0, Nat.succ_pos _⟩⟩
  let b : Module.Basis Idx ℂ (V d k → ℂ) := basisOfLinearIndependentOfCardEqFinrank hlin hcard_idx
  have hb_apply : ∀ p, b p = e p := fun p => by
    dsimp only [b]; exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin hcard_idx) p
  have htoMat : LinearMap.toMatrix b b (Matrix.toLin' (-G.P_C)) = Matrix.diagonal ev := by
    ext p q
    rw [LinearMap.toMatrix_apply, hb_apply, heig q, map_smul, Finsupp.smul_apply,
      ← hb_apply q, Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  have hchar : (-G.P_C).charpoly = ∏ p : Idx, (X - Polynomial.C (ev p)) := by
    rw [← charpoly_toLin'_eq, ← LinearMap.charpoly_toMatrix (Matrix.toLin' (-G.P_C)) b, htoMat]
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hdiag_eq : (Matrix.scalar Idx) X - Polynomial.C.mapMatrix (Matrix.diagonal ev) =
        Matrix.diagonal (fun p => X - Polynomial.C (ev p)) := by
      ext p q
      by_cases h : p = q
      · subst h; simp [Matrix.scalar]
      · simp [Matrix.scalar, h]
    rw [hdiag_eq, Matrix.det_diagonal]
  rw [hchar, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  -- `∏ r : Fin s, (X + C (zetaC s ^ r)) = X ^ s - C ((-1) ^ s)`
  let s := G.orbSize i
  have hs_ne0 : s ≠ 0 := by have := G.orbSize_ge_two i; omega
  have hprim := zetaC_isPrimitiveRoot hs_ne0
  let LHS : ℂ[X] := ∏ r : Fin s, (X - Polynomial.C (-(zetaC s ^ r.1)))
  let RHS : ℂ[X] := X ^ s - Polynomial.C ((-1 : ℂ) ^ s)
  have hLHS_mon : LHS.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
  have hRHS_mon : RHS.Monic := Polynomial.monic_X_pow_sub_C _ hs_ne0
  have hLHS_deg : LHS.natDegree = s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hRHS_deg : RHS.natDegree = s := Polynomial.natDegree_X_pow_sub_C
  have hdvd : LHS ∣ RHS := by
    apply Finset.prod_dvd_of_coprime
    · intro r₁ _ r₂ _ hne
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      intro h0
      have heq : zetaC s ^ r₁.1 = zetaC s ^ r₂.1 := by linear_combination -h0
      exact hne (Fin.ext (hprim.pow_inj r₁.2 r₂.2 heq))
    · intro r _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      dsimp only [RHS]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        neg_pow, ← pow_mul, mul_comm r.1, pow_mul, hprim.pow_eq_one, one_pow, mul_one, sub_self]
  rcases hdvd with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact hRHS_mon.ne_zero hc
  have hc_deg : c.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_mul hLHS_mon.ne_zero hc_ne, hLHS_deg, hRHS_deg] at this
    omega
  have hc_lc : c.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hc
    rw [hRHS_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hLHS_mon.leadingCoeff, one_mul] at this
    exact this.symm
  have hc1 : c = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
    rw [Polynomial.leadingCoeff, hc_deg] at hc_lc
    rw [hC, hc_lc, map_one]
  change LHS = RHS
  rw [hc, hc1, mul_one]

/-- Exact cyclotomic factorization of `(X + 1) * (J_C - P_C).charpoly`. -/
theorem charpoly_J_sub_P_C :
    (X + 1) * (J_C d k - G.P_C).charpoly =
      (X - Polynomial.C (moore d k : ℂ)) *
        ∏ i : Fin G.numOrbits, (X ^ G.orbSize i - Polynomial.C ((-1 : ℂ) ^ G.orbSize i)) := by
  have hrow : ∀ u : V d k, ∑ v : V d k, G.P_C u v = 1 := by
    intro u
    rw [Finset.sum_eq_single (G.o u)]
    · simp [P_C, P_int]
    · intro v _ hne; simp [P_C, P_int, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol : ∀ v : V d k, ∑ u : V d k, G.P_C u v = 1 := by
    intro v
    rw [Finset.sum_eq_single (G.oPerm.symm v)]
    · have ho : G.o (G.oPerm.symm v) = v := G.oPerm.apply_symm_apply v
      simp [P_C, P_int, ho]
    · intro u _ hne
      have hne' : v ≠ G.o u := fun h => hne (by
        apply G.oPerm.injective; rw [Equiv.apply_symm_apply]; exact h.symm)
      simp [P_C, P_int, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h := charpoly_J_sub_eq (n := moore d k + 1) (by omega) G.P_C hrow hcol
  have hN : (((moore d k + 1 : ℕ) : ℂ) - 1) = (moore d k : ℂ) := by push_cast; ring
  rw [hN, G.charpoly_neg_P_C] at h
  exact h

/-- Number of even-size `oPerm`-orbits. -/
noncomputable def mEven : ℕ :=
  (Finset.univ.filter fun i : Fin G.numOrbits => 2 ∣ G.orbSize i).card

/-- Number of `oPerm`-orbits of size divisible by `4`. -/
noncomputable def mFour : ℕ :=
  (Finset.univ.filter fun i : Fin G.numOrbits => 4 ∣ G.orbSize i).card

lemma mFour_le_mEven : G.mFour ≤ G.mEven := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact dvd_trans (by decide : 2 ∣ 4) hi

lemma mEven_le_numOrbits : G.mEven ≤ G.numOrbits := by
  calc G.mEven ≤ (Finset.univ : Finset (Fin G.numOrbits)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = G.numOrbits := Finset.card_fin _

/-- Cyclotomic factorization of `X ^ s - (-1)^s` for any `s ≥ 2`. -/
private lemma X_pow_sub_neg_one_pow_cyclotomic {s : ℕ} (hs : 2 ≤ s) :
    (X ^ s - Polynomial.C ((-1 : ℂ) ^ s) : ℂ[X]) =
      (if 2 ∣ s then X - 1 else 1) * (X + 1) *
        (if 4 ∣ s then cyclotomic 4 ℂ else 1) *
        ∏ m ∈ ((if 2 ∣ s then s.divisors else (2 * s).divisors \ s.divisors).filter
            fun m => 3 ≤ m ∧ m ≠ 4), cyclotomic m ℂ := by
  have hs0 : 0 < s := by omega
  by_cases h2 : 2 ∣ s
  · have hneg : (-1 : ℂ) ^ s = 1 := by
      rcases h2 with ⟨r, rfl⟩; rw [pow_mul]; norm_num
    rw [if_pos h2, if_pos h2, hneg, map_one, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hs0 ℂ]
    have h1m : 1 ∈ s.divisors := Nat.one_mem_divisors.mpr (by omega)
    have h2m : 2 ∈ s.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨h2, by omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ h1m, ← Finset.mul_prod_erase _ _ h2m,
      Polynomial.cyclotomic_one, Polynomial.cyclotomic_two]
    by_cases h4 : 4 ∣ s
    · rw [if_pos h4]
      have h4m : 4 ∈ (s.divisors.erase 1).erase 2 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨h4, by omega⟩⟩⟩
      rw [← Finset.mul_prod_erase _ _ h4m]
      have hset : ((s.divisors.erase 1).erase 2).erase 4 =
          s.divisors.filter fun m => 3 ≤ m ∧ m ≠ 4 := by
        ext m; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨h4', h2', h1', hm⟩
          have hm0 : m ≠ 0 := by intro h0; subst h0; exact hm.2 (zero_dvd_iff.mp hm.1)
          exact ⟨hm, by omega, h4'⟩
        · rintro ⟨hm, h3, h4'⟩
          exact ⟨h4', by omega, by omega, hm⟩
      rw [hset]; ring
    · rw [if_neg h4, mul_one]
      have hset : (s.divisors.erase 1).erase 2 = s.divisors.filter fun m => 3 ≤ m ∧ m ≠ 4 := by
        ext m; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨h2', h1', hm⟩
          have hm0 : m ≠ 0 := by intro h0; subst h0; exact hm.2 (zero_dvd_iff.mp hm.1)
          have h4' : m ≠ 4 := fun h => h4 (h ▸ hm.1)
          exact ⟨hm, by omega, h4'⟩
        · rintro ⟨hm, h3, _⟩
          exact ⟨by omega, by omega, hm⟩
      rw [hset]; ring
  · have h4 : ¬ (4 ∣ s) := fun h => h2 (dvd_trans (by decide : 2 ∣ 4) h)
    have hneg : (-1 : ℂ) ^ s = -1 := by
      have hodd : Odd s := Nat.odd_iff.mpr (by omega)
      exact hodd.neg_one_pow
    rw [if_neg h2, if_neg h2, if_neg h4, one_mul, mul_one, hneg, map_neg, map_one, sub_neg_eq_add]
    have hprod2s := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * s) ℂ
    have hprods := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hs0 ℂ
    have hsub : s.divisors ⊆ (2 * s).divisors := Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left s 2)
    have hsplit : ∏ m ∈ (2 * s).divisors, cyclotomic m ℂ =
        (∏ m ∈ s.divisors, cyclotomic m ℂ) *
          ∏ m ∈ (2 * s).divisors \ s.divisors, cyclotomic m ℂ :=
      (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
    rw [hprod2s, hprods] at hsplit
    have hfac : (X : ℂ[X]) ^ (2 * s) - 1 = (X ^ s - 1) * (X ^ s + 1) := by
      rw [mul_comm, pow_mul]; ring
    rw [hfac] at hsplit
    have hne : (X ^ s - 1 : ℂ[X]) ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero
    have hxs : (X ^ s + 1 : ℂ[X]) = ∏ m ∈ (2 * s).divisors \ s.divisors, cyclotomic m ℂ :=
      mul_left_cancel₀ hne hsplit
    rw [hxs]
    have h2m : 2 ∈ (2 * s).divisors \ s.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨dvd_mul_right 2 s, by omega⟩, fun h => h2 h.1⟩
    rw [← Finset.mul_prod_erase _ _ h2m, Polynomial.cyclotomic_two]
    have hset : ((2 * s).divisors \ s.divisors).erase 2 =
        ((2 * s).divisors \ s.divisors).filter fun m => 3 ≤ m ∧ m ≠ 4 := by
      ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_divisors]
      constructor
      · rintro ⟨h2', ⟨hmd, h2s0⟩, hnot⟩
        have hm0 : m ≠ 0 := by intro h0; subst h0; exact h2s0 (zero_dvd_iff.mp hmd)
        have hm1 : m ≠ 1 := by intro h1; subst h1; exact hnot ⟨one_dvd s, by omega⟩
        have hm4 : m ≠ 4 := by
          intro h4'; subst h4'
          rcases hmd with ⟨c, hc⟩
          have : 2 ∣ s := ⟨c, by omega⟩
          exact h2 this
        exact ⟨⟨⟨hmd, h2s0⟩, hnot⟩, by omega, hm4⟩
      · rintro ⟨hm, h3, _⟩
        exact ⟨by omega, hm⟩
    rw [hset]

/-- Exact spectral decomposition of `G.A_Q.charpoly = (X - C d) * Q_rem`. -/
theorem exists_Q_rem_spectrum :
    ∃ Q_rem : ℚ[X],
      Q_rem.Monic ∧
      Q_rem.natDegree = moore d k ∧
      G.A_Q.charpoly = (X - Polynomial.C (d : ℚ)) * Q_rem ∧
      let R_rem := (Q_rem.map (algebraMap ℚ ℂ)).roots
      (∀ z ∈ R_rem,
        (skPoly ℂ k).eval z = 1 ∨
        (skPoly ℂ k).eval z = -1 ∨
        ∃ n : ℕ, 3 ≤ n ∧ (cyclotomic n ℂ).eval ((skPoly ℂ k).eval z) = 0) ∧
      (R_rem.map (fun z => (skPoly ℂ k).eval z)).count 1 = G.mEven ∧
      (R_rem.map (fun z => (skPoly ℂ k).eval z)).count (-1) = G.numOrbits - 1 ∧
      (R_rem.map (fun z => (skPoly ℂ k).eval z)).count Complex.I = G.mFour := by
  let N : ℕ := moore d k + 1
  -- Show `(X - C d) ∣ G.A_Q.charpoly`
  let v1 : V d k → ℚ := fun _ => 1
  have hv1_ne : v1 ≠ 0 := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [v1] at this
  have hAQ_d : G.A_Q.mulVec v1 = (d : ℚ) • v1 := by
    ext u
    simp only [A_Q, Matrix.mulVec, dotProduct, Matrix.map_apply, v1, mul_one,
      Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_sum, G.outDeg_eq u]
  have hd_root : G.A_Q.charpoly.eval (d : ℚ) = 0 := by
    rw [Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v1, hv1_ne, ?_⟩
    have hsc : ((Matrix.scalar (V d k)) (d : ℚ)).mulVec v1 = (d : ℚ) • v1 := by
      ext u; simp [Matrix.scalar]
    rw [Matrix.sub_mulVec, hsc, hAQ_d, sub_self]
  obtain ⟨Q_rem, hQ_rem⟩ := Polynomial.dvd_iff_isRoot.mpr hd_root
  have hQ_rem_mon : Q_rem.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ_rem
    rw [G.A_Q.charpoly_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C (d : ℚ)).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_rem_deg : Q_rem.natDegree = moore d k := by
    have hd := congrArg Polynomial.natDegree hQ_rem
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQ_rem_mon.ne_zero,
      Polynomial.natDegree_X_sub_C] at hd
    omega
  refine ⟨Q_rem, hQ_rem_mon, hQ_rem_deg, hQ_rem, ?_⟩
  -- Compare roots via `exists_eig_multiset G.A_C`
  obtain ⟨R, _, hR_spec⟩ := exists_eig_multiset G.A_C
  have hAC_char : G.A_C.charpoly = (X - Polynomial.C (d : ℂ)) * Q_rem.map (algebraMap ℚ ℂ) := by
    rw [G.A_C_eq_map_Q, Matrix.charpoly_map, hQ_rem, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    simp
  have hR_eq : R = (d : ℂ) ::ₘ (Q_rem.map (algebraMap ℚ ℂ)).roots := by
    have h1 := eig_multiset_roots_eq hR_spec X
    simp only [Polynomial.aeval_X, Polynomial.eval_X, Multiset.map_id'] at h1
    rw [hAC_char, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (hQ_rem_mon.map _).ne_zero),
      Polynomial.roots_X_sub_C] at h1
    simpa [Multiset.singleton_add] using h1.symm
  have haeval_sk : Polynomial.aeval G.A_C (skPoly ℂ k) = J_C d k - G.P_C := by
    simp only [skPoly, map_sum, map_pow, Polynomial.aeval_X]
    exact G.sum_A_C_pow
  -- Expand `(X + 1) * (J_C - P_C).charpoly` into linear and cyclotomic factors
  let S_cyc : Fin G.numOrbits → Finset ℕ := fun i =>
    (if 2 ∣ G.orbSize i then (G.orbSize i).divisors
      else (2 * G.orbSize i).divisors \ (G.orbSize i).divisors).filter fun m => 3 ≤ m ∧ m ≠ 4
  let RestPoly : ℂ[X] := ∏ i : Fin G.numOrbits, ∏ m ∈ S_cyc i, cyclotomic m ℂ
  have hRest_mon : RestPoly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.cyclotomic.monic m ℂ
  have hprod_fact :
      ∏ i : Fin G.numOrbits, (X ^ G.orbSize i - Polynomial.C ((-1 : ℂ) ^ G.orbSize i)) =
        (X - 1) ^ G.mEven * (X + 1) ^ G.numOrbits * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly := by
    have hstep : ∀ i : Fin G.numOrbits,
        (X ^ G.orbSize i - Polynomial.C ((-1 : ℂ) ^ G.orbSize i)) =
          (if 2 ∣ G.orbSize i then X - 1 else 1) * (X + 1) *
            (if 4 ∣ G.orbSize i then cyclotomic 4 ℂ else 1) *
            ∏ m ∈ S_cyc i, cyclotomic m ℂ := fun i =>
      X_pow_sub_neg_one_pow_cyclotomic (G.orbSize_ge_two i)
    rw [Finset.prod_congr rfl fun i _ => hstep i]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∏ i : Fin G.numOrbits, (if 2 ∣ G.orbSize i then (X - 1 : ℂ[X]) else 1) =
        (X - 1) ^ G.mEven := by
      rw [← Finset.prod_filter]; simp [mEven]
    have h4 : ∏ i : Fin G.numOrbits, (if 4 ∣ G.orbSize i then cyclotomic 4 ℂ else 1) =
        (cyclotomic 4 ℂ) ^ G.mFour := by
      rw [← Finset.prod_filter]; simp [mFour]
    rw [h1, h4]
  have hchar_JP : (J_C d k - G.P_C).charpoly =
      (X - Polynomial.C (moore d k : ℂ)) *
        ((X - 1) ^ G.mEven * (X + 1) ^ (G.numOrbits - 1) * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly) := by
    have h := G.charpoly_J_sub_P_C
    rw [hprod_fact] at h
    have hw1 : G.numOrbits = (G.numOrbits - 1) + 1 := by have := G.numOrbits_pos; omega
    have hrhs : (X - Polynomial.C (moore d k : ℂ)) *
        ((X - 1) ^ G.mEven * (X + 1) ^ G.numOrbits * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly) =
        (X + 1) * ((X - Polynomial.C (moore d k : ℂ)) *
          ((X - 1) ^ G.mEven * (X + 1) ^ (G.numOrbits - 1) * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly)) := by
      conv_lhs => rw [hw1, pow_succ]
      ring
    rw [hrhs] at h
    have hne : (X + 1 : ℂ[X]) ≠ 0 := by
      simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℂ)
    exact mul_left_cancel₀ hne h
  -- Compute `R_rem.map (skPoly ℂ k).eval`
  have hsk_d : (skPoly ℂ k).eval (d : ℂ) = (moore d k : ℂ) := by
    simp [skPoly, moore, Polynomial.eval_finsetSum]
  have hroots_Rrem :
      ((Q_rem.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ k).eval z)) =
        Multiset.replicate G.mEven (1 : ℂ) +
        Multiset.replicate (G.numOrbits - 1) (-1 : ℂ) +
        G.mFour • (cyclotomic 4 ℂ).roots +
        RestPoly.roots := by
    have h1 := eig_multiset_roots_eq hR_spec (skPoly ℂ k)
    rw [haeval_sk, hchar_JP, hR_eq, Multiset.map_cons, hsk_d] at h1
    have hne_moore : X - Polynomial.C (moore d k : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne_xm1 : (X - 1 : ℂ[X]) ^ G.mEven ≠ 0 :=
      pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ))
    have hne_xp1 : (X + 1 : ℂ[X]) ^ (G.numOrbits - 1) ≠ 0 :=
      pow_ne_zero _ (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℂ))
    have hne_c4 : (cyclotomic 4 ℂ) ^ G.mFour ≠ 0 :=
      pow_ne_zero _ (Polynomial.cyclotomic_ne_zero 4 ℂ)
    have hne_rest : RestPoly ≠ 0 := hRest_mon.ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero hne_moore (mul_ne_zero (mul_ne_zero (mul_ne_zero hne_xm1 hne_xp1) hne_c4) hne_rest)),
      Polynomial.roots_X_sub_C] at h1
    have h2 : ((Q_rem.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ k).eval z)) =
        ((X - 1) ^ G.mEven * (X + 1) ^ (G.numOrbits - 1) * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly).roots := by
      have h1' : (moore d k : ℂ) ::ₘ ((Q_rem.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ k).eval z)) =
          (moore d k : ℂ) ::ₘ ((X - 1) ^ G.mEven * (X + 1) ^ (G.numOrbits - 1) * (cyclotomic 4 ℂ) ^ G.mFour * RestPoly).roots := by
        simpa [Multiset.singleton_add] using h1.symm
      exact (Multiset.cons_inj_right _).mp h1'
    rw [h2,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne_xm1 hne_xp1) hne_c4) hne_rest),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne_xm1 hne_xp1) hne_c4),
      Polynomial.roots_mul (mul_ne_zero hne_xm1 hne_xp1),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow,
      show (X - 1 : ℂ[X]).roots = {1} by simpa using Polynomial.roots_X_sub_C (1 : ℂ),
      show (X + 1 : ℂ[X]).roots = {-1} by simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℂ)]
    simp [Multiset.nsmul_singleton]
  -- Helper: `RestPoly.roots` contains no `1`, `-1`, or `I`, and every root is a root of some `Φ_m`, `m ≥ 3, m ≠ 4`
  have hRest_eval_mem : ∀ w ∈ RestPoly.roots, ∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ (cyclotomic m ℂ).eval w = 0 := by
    intro w hw
    have hw0 : RestPoly.eval w = 0 := (Polynomial.mem_roots hRest_mon.ne_zero).mp hw
    dsimp only [RestPoly] at hw0
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hw0
    rcases hw0 with ⟨i, _, hi0⟩
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hi0
    rcases hi0 with ⟨m, hm, hm0⟩
    have hmf := (Finset.mem_filter.mp hm).2
    exact ⟨m, hmf.1, hmf.2, hm0⟩
  have hRest_no_1 : (1 : ℂ) ∉ RestPoly.roots := by
    intro hmem
    obtain ⟨m, hm3, _, hev⟩ := hRest_eval_mem 1 hmem
    have hprim := zetaC_isPrimitiveRoot (by omega : m ≠ 0)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨μ, hμ, h0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
    have hμp := (mem_primitiveRoots (by omega : 0 < m)).mp hμ
    have hd := hμp.dvd_of_pow_eq_one 1 (by rw [pow_one, ← h0])
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hRest_no_neg1 : (-1 : ℂ) ∉ RestPoly.roots := by
    intro hmem
    obtain ⟨m, hm3, _, hev⟩ := hRest_eval_mem (-1) hmem
    have hprim := zetaC_isPrimitiveRoot (by omega : m ≠ 0)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨μ, hμ, h0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
    have hμp := (mem_primitiveRoots (by omega : 0 < m)).mp hμ
    have hsq : μ ^ 2 = 1 := by rw [← h0]; norm_num
    have hd := hμp.dvd_of_pow_eq_one 2 hsq
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hRest_no_I : Complex.I ∉ RestPoly.roots := by
    intro hmem
    obtain ⟨m, hm3, hm4, hev⟩ := hRest_eval_mem Complex.I hmem
    have hprim := zetaC_isPrimitiveRoot (by omega : m ≠ 0)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨μ, hμ, h0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
    have hμp := (mem_primitiveRoots (by omega : 0 < m)).mp hμ
    have h4 : μ ^ 4 = 1 := by rw [← h0]; simp [pow_succ]
    have hd := hμp.dvd_of_pow_eq_one 4 h4
    have := Nat.le_of_dvd (by omega) hd
    interval_cases m <;> simp_all
  have hc4_roots : (cyclotomic 4 ℂ).roots = {Complex.I, -Complex.I} := by
    have h4 : cyclotomic 4 ℂ = (X - Polynomial.C Complex.I) * (X - Polynomial.C (-Complex.I)) := by
      rw [← Polynomial.map_cyclotomic 4 (algebraMap ℚ ℂ), cyclotomic_four_rat]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      have hI : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      rw [map_neg]
      linear_combination hI
    rw [h4, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hI_ne1 : Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
  have hI_ne_neg1 : Complex.I ≠ -1 := by intro h; have := congrArg Complex.im h; simp at this
  have hnegI_ne1 : -Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
  have hnegI_ne_neg1 : -Complex.I ≠ -1 := by intro h; have := congrArg Complex.im h; simp at this
  have hI_ne_negI : Complex.I ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hmem : (skPoly ℂ k).eval z ∈
        Multiset.replicate G.mEven (1 : ℂ) +
        Multiset.replicate (G.numOrbits - 1) (-1 : ℂ) +
        G.mFour • (cyclotomic 4 ℂ).roots +
        RestPoly.roots := by
      rw [← hroots_Rrem]; exact Multiset.mem_map_of_mem _ hz
    simp only [Multiset.mem_add] at hmem
    rcases hmem with ((h1 | hm1) | h4) | hrest
    · exact Or.inl (Multiset.eq_of_mem_replicate h1)
    · exact Or.inr (Or.inl (Multiset.eq_of_mem_replicate hm1))
    · right; right
      refine ⟨4, by omega, ?_⟩
      have hmem4 : (skPoly ℂ k).eval z ∈ (cyclotomic 4 ℂ).roots := Multiset.mem_of_mem_nsmul h4
      exact (Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero 4 ℂ)).mp hmem4
    · right; right
      obtain ⟨m, hm3, _, hev⟩ := hRest_eval_mem _ hrest
      exact ⟨m, hm3, hev⟩
  · rw [hroots_Rrem, Multiset.count_add, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate_self, Multiset.count_replicate,
      if_neg (by norm_num : (-1 : ℂ) ≠ 1), Multiset.count_nsmul, hc4_roots,
      Multiset.count_eq_zero.mpr hRest_no_1]
    have hc4_1 : Multiset.count (1 : ℂ) ({Complex.I, -Complex.I} : Multiset ℂ) = 0 := by
      rw [Multiset.count_eq_zero]; simp [hI_ne1.symm, hnegI_ne1.symm]
    rw [hc4_1]; simp
  · rw [hroots_Rrem, Multiset.count_add, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate, if_neg (by norm_num : (1 : ℂ) ≠ -1),
      Multiset.count_replicate_self, Multiset.count_nsmul, hc4_roots,
      Multiset.count_eq_zero.mpr hRest_no_neg1]
    have hc4_m1 : Multiset.count (-1 : ℂ) ({Complex.I, -Complex.I} : Multiset ℂ) = 0 := by
      rw [Multiset.count_eq_zero]; simp [hI_ne_neg1.symm, hnegI_ne_neg1.symm]
    rw [hc4_m1]; simp
  · rw [hroots_Rrem, Multiset.count_add, Multiset.count_add, Multiset.count_add,
      Multiset.count_replicate, if_neg hI_ne1.symm,
      Multiset.count_replicate, if_neg hI_ne_neg1.symm,
      Multiset.count_nsmul, hc4_roots, Multiset.count_eq_zero.mpr hRest_no_I]
    have hc4_I : Multiset.count Complex.I ({Complex.I, -Complex.I} : Multiset ℂ) = 1 := by
      simp [hI_ne_negI]
    rw [hc4_I]; simp

end FullSpectrum

section EliminateKThree

private lemma k3_factor_power_sum_eq :
    ∀ n : ℕ, ∀ P : ℚ[X], P.natDegree = n → P.Monic →
      (∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots,
        (skPoly ℂ 3).eval z = 1 ∨
        (skPoly ℂ 3).eval z = -1 ∨
        ∃ m : ℕ, 3 ≤ m ∧ (cyclotomic m ℂ).eval ((skPoly ℂ 3).eval z) = 0) →
      ((P.map (algebraMap ℚ ℂ)).roots.map (fun r => r ^ 2)).sum =
        (P.map (algebraMap ℚ ℂ)).roots.sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro P hdeg hP_mon hPr
      by_cases hn0 : n = 0
      · have hP1 : P = 1 := by
          have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)
          have hlc := hP_mon.leadingCoeff
          rw [Polynomial.leadingCoeff, show P.natDegree = 0 by omega] at hlc
          rw [hC, hlc, map_one]
        rw [hP1]; simp
      · let PC : ℂ[X] := P.map (algebraMap ℚ ℂ)
        have hPC_mon : PC.Monic := hP_mon.map _
        have hPC_deg : PC.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hPC_mon.ne_zero, hP_mon.natDegree_map, hdeg]
          exact_mod_cast hn0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC hPC_deg
        have hza : Polynomial.aeval z P = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
        have hint : IsIntegral ℚ z := ⟨P, hP_mon, hza⟩
        let μ : ℚ[X] := minpoly ℚ z
        have hμ_mon : μ.Monic := minpoly.monic hint
        have hμ_irr : Irreducible μ := minpoly.irreducible hint
        have hμ_dvd : μ ∣ P := minpoly.dvd ℚ z hza
        have hz_mem : z ∈ PC.roots := (Polynomial.mem_roots hPC_mon.ne_zero).mpr hz
        -- Show `((μ.map (algebraMap ℚ ℂ)).roots.map (·^2)).sum = (μ.map (algebraMap ℚ ℂ)).roots.sum`!
        have hμ_eq_of_irred : ∀ q : ℚ[X], q.Monic → Irreducible q →
            (q.map (algebraMap ℚ ℂ)).eval z = 0 → μ = q := by
          intro q hq_mon hq_irr hqz
          have hd : μ ∣ q := minpoly.dvd ℚ z (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hqz)
          rcases hd with ⟨c, hc⟩
          have hcu : IsUnit c := (hq_irr.isUnit_or_isUnit hc).resolve_left hμ_irr.not_isUnit
          have hc0 : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcu
          have hclc : c.leadingCoeff = 1 := by
            have := congrArg Polynomial.leadingCoeff hc
            rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul] at this
            exact this.symm
          have hc1 : c = 1 := by
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hc0
            rw [Polynomial.leadingCoeff, hc0] at hclc
            rw [hC, hclc, map_one]
          rw [hc, hc1, mul_one]
        have hμ_ps : ((μ.map (algebraMap ℚ ℂ)).roots.map (fun r => r ^ 2)).sum =
            (μ.map (algebraMap ℚ ℂ)).roots.sum := by
          rcases hPr z hz_mem with h1 | hm1 | ⟨m, hm3, hm_ev⟩
          · -- `1 + z + z^2 + z^3 = 1` ⇒ `z * (z^2 + z + 1) = 0`!
            have hfac : z * (z ^ 2 + z + 1) = 0 := by
              rw [skPoly_three] at h1
              simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow] at h1
              linear_combination h1
            rcases mul_eq_zero.mp hfac with hz0 | hz3
            · have hμX : μ = X := hμ_eq_of_irred X Polynomial.monic_X Polynomial.irreducible_X (by simp [hz0])
              rw [hμX]; simp
            · have hcy3 : cyclotomic 3 ℚ = 1 + X + X ^ 2 := by
                have : Fact (Nat.Prime 3) := ⟨by decide⟩
                rw [Polynomial.cyclotomic_prime ℚ 3]; simp [Finset.sum_range_succ]
              have hμ3 : μ = cyclotomic 3 ℚ := hμ_eq_of_irred (cyclotomic 3 ℚ)
                (Polynomial.cyclotomic.monic 3 ℚ) (Polynomial.cyclotomic.irreducible_rat (by omega))
                (by rw [hcy3]; simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
                  Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
                  Polynomial.eval_pow]; linear_combination hz3)
              rw [hμ3, hcy3]
              have hmon : (1 + X + X ^ 2 : ℂ[X]).Monic := by
                have : (1 + X + X ^ 2 : ℂ[X]) = X ^ 2 + (X + 1) := by ring
                rw [this]; apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
                rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
                intro j hj
                have h0 : j ≠ 0 := by omega
                have h1' : 1 ≠ j := by omega
                simp [Polynomial.coeff_X, Polynomial.coeff_one, h0, h1']
              have hdeg2 : (1 + X + X ^ 2 : ℂ[X]).natDegree = 2 := by
                have : (1 + X + X ^ 2 : ℂ[X]) = X ^ 2 + (X + 1) := by ring
                rw [this]; have hlt : (X + 1 : ℂ[X]).degree < ((X : ℂ[X]) ^ 2).degree := by
                  rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
                  intro j hj
                  have h0 : j ≠ 0 := by omega
                  have h1' : 1 ≠ j := by omega
                  simp [Polynomial.coeff_X, Polynomial.coeff_one, h0, h1']
                have hd := Polynomial.degree_add_eq_left_of_degree_lt hlt
                rw [Polynomial.degree_X_pow] at hd; exact Polynomial.natDegree_eq_of_degree_eq_some hd
              have hmap : ((1 + X + X ^ 2 : ℚ[X]).map (algebraMap ℚ ℂ)) = 1 + X + X ^ 2 := by simp
              rw [hmap, power_sum_two_of_monic hmon (by omega), power_sum_one_of_monic hmon (by omega), hdeg2]
              have hc1 : (1 + X + X ^ 2 : ℂ[X]).coeff 1 = 1 := by
                simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
              have hc0 : (1 + X + X ^ 2 : ℂ[X]).coeff 0 = 1 := by
                simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
              rw [hc1, hc0]; ring
          · -- `(skPoly ℂ 3).eval z = -1` ⇒ `μ = fk_Q 3`!
            have hμfk : μ = fk_Q 3 := hμ_eq_of_irred (fk_Q 3) (fk_Q_monic (by omega))
              (fk_Q_irreducible (by omega)) (by
                rw [fk_Q_map_C, fk_C_eval_eq]
                have hm1' : ∑ l ∈ Finset.range 4, z ^ l = -1 := by
                  simpa [skPoly, Polynomial.eval_finsetSum] using hm1
                linear_combination hm1')
            rw [hμfk, fk_Q_map_C]
            have hp1 := fk_C_power_sum (k := 3) (by omega) (ℓ := 1) le_rfl (by omega)
            have hp2 := fk_C_power_sum (k := 3) (by omega) (ℓ := 2) (by omega) (by omega)
            simp only [pow_one, Multiset.map_id'] at hp1
            rw [hp1, hp2]
          · -- `(cyclotomic m ℂ).eval ((skPoly ℂ 3).eval z) = 0` with `3 ≤ m`!
            have hF_ev : (((cyclotomic m ℚ).comp (skPoly ℚ 3)).map (algebraMap ℚ ℂ)).eval z = 0 := by
              rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly, Polynomial.eval_comp]
              exact hm_ev
            by_cases hm10 : m = 10
            · subst hm10
              rw [F_10_3_eq, Polynomial.map_mul, Polynomial.eval_mul] at hF_ev
              rcases mul_eq_zero.mp hF_ev with h5 | hH
              · have hμ5 : μ = cyclotomic 5 ℚ := hμ_eq_of_irred (cyclotomic 5 ℚ)
                  (Polynomial.cyclotomic.monic 5 ℚ) (Polynomial.cyclotomic.irreducible_rat (by omega)) h5
                rw [hμ5]
                have hmon : (cyclotomic 5 ℂ).Monic := Polynomial.cyclotomic.monic 5 ℂ
                have hdeg4 : (cyclotomic 5 ℂ).natDegree = 4 := by rw [Polynomial.natDegree_cyclotomic]; decide
                rw [Polynomial.map_cyclotomic, power_sum_two_of_monic hmon (by omega),
                  power_sum_one_of_monic hmon (by omega), hdeg4]
                have h5C : cyclotomic 5 ℂ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
                  rw [← Polynomial.map_cyclotomic 5 (algebraMap ℚ ℂ), cyclotomic_five_rat]; simp
                rw [h5C]
                have hc3 : (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℂ[X]).coeff 3 = 1 := by
                  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
                have hc2 : (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℂ[X]).coeff 2 = 1 := by
                  simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
                rw [hc3, hc2]; ring
              · have hμH : μ = H10_3 := hμ_eq_of_irred H10_3 H10_3_monic H10_3_irreducible hH
                rw [hμH]
                let HC : ℂ[X] := H10_3.map (algebraMap ℚ ℂ)
                have hmon : HC.Monic := H10_3_monic.map _
                have hdeg8 : HC.natDegree = 8 := by rw [H10_3_monic.natDegree_map, H10_3_natDegree]
                rw [power_sum_two_of_monic hmon (by omega), power_sum_one_of_monic hmon (by omega), hdeg8]
                have hc7 : HC.coeff 7 = 3 := by
                  dsimp only [HC, H10_3]
                  rw [Polynomial.coeff_map]
                  have h7 : (1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + X ^ 8 : ℚ[X]).coeff 7 = 3 := by
                    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
                  rw [h7]; norm_num
                have hc6 : HC.coeff 6 = 6 := by
                  dsimp only [HC, H10_3]
                  rw [Polynomial.coeff_map]
                  have h6 : (1 + X + 4 * X ^ 2 + 7 * X ^ 3 + 9 * X ^ 4 + 9 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 + X ^ 8 : ℚ[X]).coeff 6 = 6 := by
                    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
                  rw [h6]; norm_num
                rw [hc7, hc6]; norm_num
            · have hF_mon : ((cyclotomic m ℚ).comp (skPoly ℚ 3)).Monic :=
                (Polynomial.cyclotomic.monic m ℚ).comp (skPoly_monic ℚ 3) (by rw [skPoly_natDegree]; omega)
              have hμF : μ = (cyclotomic m ℚ).comp (skPoly ℚ 3) :=
                hμ_eq_of_irred _ hF_mon (F_n_3_irreducible hm3 hm10) hF_ev
              rw [hμF]
              exact power_sum_two_eq_one_F_n_3 (by omega)
        -- Peel `μ` from `P` and apply strong induction!
        rcases hμ_dvd with ⟨P', hP'⟩
        have hP'_mon : P'.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hP'
          rw [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hμ_deg_pos : 1 ≤ μ.natDegree := by
          by_contra h0
          have hd0 : μ.natDegree = 0 := by omega
          have hμ1 : μ = 1 := by
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
            have hlc := hμ_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hd0] at hlc
            rw [hC, hlc, map_one]
          exact hμ_irr.not_isUnit (hμ1 ▸ isUnit_one)
        have hP'_deg : P'.natDegree < n := by
          have hd := congrArg Polynomial.natDegree hP'
          rw [Polynomial.natDegree_mul hμ_mon.ne_zero hP'_mon.ne_zero, hdeg] at hd
          omega
        have hP'_roots : ∀ w ∈ (P'.map (algebraMap ℚ ℂ)).roots,
            (skPoly ℂ 3).eval w = 1 ∨
            (skPoly ℂ 3).eval w = -1 ∨
            ∃ m : ℕ, 3 ≤ m ∧ (cyclotomic m ℂ).eval ((skPoly ℂ 3).eval w) = 0 := by
          intro w hw
          apply hPr w
          change w ∈ PC.roots
          rw [show PC = (μ.map (algebraMap ℚ ℂ)) * (P'.map (algebraMap ℚ ℂ)) by
            dsimp only [PC]; rw [hP', Polynomial.map_mul],
            Polynomial.roots_mul (mul_ne_zero (hμ_mon.map _).ne_zero (hP'_mon.map _).ne_zero)]
          exact Multiset.mem_add.mpr (Or.inr hw)
        have hih := ih P'.natDegree hP'_deg P' rfl hP'_mon hP'_roots
        have hroots_split : PC.roots = (μ.map (algebraMap ℚ ℂ)).roots + (P'.map (algebraMap ℚ ℂ)).roots := by
          dsimp only [PC]
          rw [hP', Polynomial.map_mul,
            Polynomial.roots_mul (mul_ne_zero (hμ_mon.map _).ne_zero (hP'_mon.map _).ne_zero)]
        change (PC.roots.map (fun r => r ^ 2)).sum = PC.roots.sum
        rw [hroots_split, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hμ_ps, hih]

/-- Complete elimination of `k = 3` for ALL `d ≥ 2`! -/
theorem no_excessOne_k3 {d : ℕ} (G : ExcessOne d 3) : False := by
  obtain ⟨Q_rem, hQ_mon, _, hQ_char, hQ_spec, _, _, _⟩ := G.exists_Q_rem_spectrum
  have hps := k3_factor_power_sum_eq Q_rem.natDegree Q_rem rfl hQ_mon hQ_spec
  obtain ⟨R, _, hR_spec⟩ := exists_eig_multiset G.A_C
  have hAC_char : G.A_C.charpoly = (X - Polynomial.C (d : ℂ)) * Q_rem.map (algebraMap ℚ ℂ) := by
    rw [G.A_C_eq_map_Q, Matrix.charpoly_map, hQ_char, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    simp
  have hR_eq : R = (d : ℂ) ::ₘ (Q_rem.map (algebraMap ℚ ℂ)).roots := by
    have h1 := eig_multiset_roots_eq hR_spec X
    simp only [Polynomial.aeval_X, Polynomial.eval_X, Multiset.map_id'] at h1
    rw [hAC_char, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (hQ_mon.map _).ne_zero),
      Polynomial.roots_X_sub_C] at h1
    simpa [Multiset.singleton_add] using h1.symm
  have htr1 : G.A_C.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, A_C, Matrix.map_apply]
    apply Finset.sum_eq_zero; intro u _; simp [G.diag_zero u]
  have htr2 : (G.A_C ^ 2).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, G.A_C_pow, Matrix.map_apply]
    apply Finset.sum_eq_zero; intro u _; simp [G.diag_pow_zero (l := 2) (by omega) (by omega) u]
  have h1 := eig_multiset_trace_pow hR_spec 1
  have h2 := eig_multiset_trace_pow hR_spec 2
  rw [pow_one, htr1, hR_eq] at h1
  rw [htr2, hR_eq] at h2
  simp only [Multiset.map_cons, Multiset.sum_cons, pow_one, Multiset.map_id'] at h1 h2
  have hd_eq : (d : ℂ) ^ 2 = (d : ℂ) := by
    linear_combination h1 - h2 - hps
  have hd_nat : d ^ 2 = d := by
    have hcast : ((d ^ 2 : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by push_cast; exact hd_eq
    exact Nat.cast_injective hcast
  have hd2 := G.hd
  nlinarith

end EliminateKThree

section EliminateKTwo

/-- Accounting decomposition for any monic `P ∈ ℚ[X]` whose complex roots map under `s₂`
into `{1, -1} ∪ ⋃_{m ≥ 3} roots(Φ_m)`. -/
private lemma k2_factor_accounting :
    ∀ n : ℕ, ∀ P : ℚ[X], P.natDegree = n → P.Monic →
      (∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots,
        (skPoly ℂ 2).eval z = 1 ∨
        (skPoly ℂ 2).eval z = -1 ∨
        ∃ m : ℕ, 3 ≤ m ∧ (cyclotomic m ℂ).eval ((skPoly ℂ 2).eval z) = 0) →
      ∃ a₁ a₂ c_fk b₁ b₂ : ℕ, ∃ Prest : ℚ[X],
        Prest.Monic ∧
        P = X ^ a₁ * (X + 1) ^ a₂ * (fk_Q 2) ^ c_fk * (X ^ 2 + 1) ^ b₁ *
            (X ^ 2 + 2 * X + 2) ^ b₂ * Prest ∧
        2 * (P.map (algebraMap ℚ ℂ)).roots.sum + (P.natDegree : ℂ) =
          ((a₁ : ℂ) - (a₂ : ℂ)) + 2 * ((b₁ : ℂ) - (b₂ : ℂ)) ∧
        a₁ + a₂ = ((P.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ 2).eval z)).count 1 ∧
        2 * c_fk = ((P.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ 2).eval z)).count (-1) ∧
        b₁ + b₂ = ((P.map (algebraMap ℚ ℂ)).roots.map (fun z => (skPoly ℂ 2).eval z)).count Complex.I := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro P hdeg hP_mon hPr
      by_cases hn0 : n = 0
      · have hP1 : P = 1 := by
          have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)
          have hlc := hP_mon.leadingCoeff
          rw [Polynomial.leadingCoeff, show P.natDegree = 0 by omega] at hlc
          rw [hC, hlc, map_one]
        refine ⟨0, 0, 0, 0, 0, 1, Polynomial.monic_one, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hP1]
      · let PC : ℂ[X] := P.map (algebraMap ℚ ℂ)
        have hPC_mon : PC.Monic := hP_mon.map _
        have hPC_deg : PC.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hPC_mon.ne_zero, hP_mon.natDegree_map, hdeg]
          exact_mod_cast hn0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC hPC_deg
        have hza : Polynomial.aeval z P = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
        have hint : IsIntegral ℚ z := ⟨P, hP_mon, hza⟩
        let μ : ℚ[X] := minpoly ℚ z
        have hμ_mon : μ.Monic := minpoly.monic hint
        have hμ_irr : Irreducible μ := minpoly.irreducible hint
        have hμ_dvd : μ ∣ P := minpoly.dvd ℚ z hza
        have hz_mem : z ∈ PC.roots := (Polynomial.mem_roots hPC_mon.ne_zero).mpr hz
        rcases hμ_dvd with ⟨P', hP'⟩
        have hP'_mon : P'.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hP'
          rw [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hμ_deg_pos : 1 ≤ μ.natDegree := by
          by_contra h0
          have hd0 : μ.natDegree = 0 := by omega
          have hμ1 : μ = 1 := by
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
            have hlc := hμ_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hd0] at hlc
            rw [hC, hlc, map_one]
          exact hμ_irr.not_isUnit (hμ1 ▸ isUnit_one)
        have hP'_deg : P'.natDegree < n := by
          have hd := congrArg Polynomial.natDegree hP'
          rw [Polynomial.natDegree_mul hμ_mon.ne_zero hP'_mon.ne_zero, hdeg] at hd
          omega
        have hP'_roots : ∀ w ∈ (P'.map (algebraMap ℚ ℂ)).roots,
            (skPoly ℂ 2).eval w = 1 ∨
            (skPoly ℂ 2).eval w = -1 ∨
            ∃ m : ℕ, 3 ≤ m ∧ (cyclotomic m ℂ).eval ((skPoly ℂ 2).eval w) = 0 := by
          intro w hw
          apply hPr w
          change w ∈ PC.roots
          rw [show PC = (μ.map (algebraMap ℚ ℂ)) * (P'.map (algebraMap ℚ ℂ)) by
            dsimp only [PC]; rw [hP', Polynomial.map_mul],
            Polynomial.roots_mul (mul_ne_zero (hμ_mon.map _).ne_zero (hP'_mon.map _).ne_zero)]
          exact Multiset.mem_add.mpr (Or.inr hw)
        obtain ⟨a₁, a₂, c_fk, b₁, b₂, Prest, hPrest_mon, hP'_eq, hacc, hc1, hcm1, hcI⟩ :=
          ih P'.natDegree hP'_deg P' rfl hP'_mon hP'_roots
        have hroots_split : PC.roots = (μ.map (algebraMap ℚ ℂ)).roots + (P'.map (algebraMap ℚ ℂ)).roots := by
          dsimp only [PC]
          rw [hP', Polynomial.map_mul,
            Polynomial.roots_mul (mul_ne_zero (hμ_mon.map _).ne_zero (hP'_mon.map _).ne_zero)]
        have hdeg_split : P.natDegree = μ.natDegree + P'.natDegree := by
          rw [hP', Polynomial.natDegree_mul hμ_mon.ne_zero hP'_mon.ne_zero]
        have hμ_eq_of_irred : ∀ q : ℚ[X], q.Monic → Irreducible q →
            (q.map (algebraMap ℚ ℂ)).eval z = 0 → μ = q := by
          intro q hq_mon hq_irr hqz
          have hd : μ ∣ q := minpoly.dvd ℚ z (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hqz)
          rcases hd with ⟨c, hc⟩
          have hcu : IsUnit c := (hq_irr.isUnit_or_isUnit hc).resolve_left hμ_irr.not_isUnit
          have hc0 : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcu
          have hclc : c.leadingCoeff = 1 := by
            have := congrArg Polynomial.leadingCoeff hc
            rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul] at this
            exact this.symm
          have hc1' : c = 1 := by
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hc0
            rw [Polynomial.leadingCoeff, hc0] at hclc
            rw [hC, hclc, map_one]
          rw [hc, hc1', mul_one]
        have hI_ne1 : Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
        have hI_ne_neg1 : Complex.I ≠ -1 := by intro h; have := congrArg Complex.im h; simp at this
        have hnegI_ne1 : -Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
        have hnegI_ne_neg1 : -Complex.I ≠ -1 := by intro h; have := congrArg Complex.im h; simp at this
        have hI_ne_negI : Complex.I ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this; linarith
        -- Case split on `μ`!
        rcases hPr z hz_mem with h1 | hm1 | ⟨m, hm3, hm_ev⟩
        · -- `1 + z + z^2 = 1` ⇒ `z = 0 ∨ z = -1`
          have hfac : z * (z + 1) = 0 := by
            rw [skPoly_two] at h1
            simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow] at h1
            linear_combination h1
          rcases mul_eq_zero.mp hfac with hz0 | hzm1
          · have hμX : μ = X := hμ_eq_of_irred X Polynomial.monic_X Polynomial.irreducible_X (by simp [hz0])
            have hev0 : (skPoly ℂ 2).eval 0 = 1 := by rw [skPoly_two]; simp
            refine ⟨a₁ + 1, a₂, c_fk, b₁, b₂, Prest, hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hP', hμX, hP'_eq]; ring
            · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
              rw [hroots_split, Multiset.sum_add, hdeg_split, hμX]
              simp only [Polynomial.map_X, Polynomial.roots_X, Multiset.sum_singleton,
                Polynomial.natDegree_X, Nat.cast_add, Nat.cast_one]
              linear_combination hacc
            · change a₁ + 1 + a₂ = (PC.roots.map _).count 1
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX, Polynomial.map_X,
                Polynomial.roots_X, Multiset.map_singleton, hev0, Multiset.count_singleton_self]
              omega
            · change 2 * c_fk = (PC.roots.map _).count (-1)
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX, Polynomial.map_X,
                Polynomial.roots_X, Multiset.map_singleton, hev0, Multiset.count_singleton,
                if_neg (by norm_num : (-1 : ℂ) ≠ 1), zero_add]
              exact hcm1
            · change b₁ + b₂ = (PC.roots.map _).count Complex.I
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX, Polynomial.map_X,
                Polynomial.roots_X, Multiset.map_singleton, hev0, Multiset.count_singleton,
                if_neg hI_ne1, zero_add]
              exact hcI
          · have hxp1_mon : (X + 1 : ℚ[X]).Monic := by
              simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-1 : ℚ)
            have hxp1_irr : Irreducible (X + 1 : ℚ[X]) := by
              rw [← Polynomial.cyclotomic_two]; exact Polynomial.cyclotomic.irreducible_rat (by omega)
            have hμX1 : μ = X + 1 := hμ_eq_of_irred (X + 1) hxp1_mon hxp1_irr (by simp [hzm1])
            have hroots_xp1 : ((X + 1 : ℚ[X]).map (algebraMap ℚ ℂ)).roots = {-1} := by
              simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
              simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℂ)
            refine ⟨a₁, a₂ + 1, c_fk, b₁, b₂, Prest, hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hP', hμX1, hP'_eq]; ring
            · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
              rw [hroots_split, Multiset.sum_add, hdeg_split, hμX1, hroots_xp1,
                show (X + 1 : ℚ[X]).natDegree = 1 by simpa [sub_neg_eq_add] using Polynomial.natDegree_X_sub_C (-1 : ℚ)]
              simp only [Multiset.sum_singleton, Nat.cast_add, Nat.cast_one]
              linear_combination hacc
            · change a₁ + (a₂ + 1) = (PC.roots.map _).count 1
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX1, hroots_xp1,
                Multiset.map_singleton]
              have hev : (skPoly ℂ 2).eval (-1) = 1 := by rw [skPoly_two]; simp
              rw [hev, Multiset.count_singleton_self]; omega
            · change 2 * c_fk = (PC.roots.map _).count (-1)
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX1, hroots_xp1,
                Multiset.map_singleton]
              have hev : (skPoly ℂ 2).eval (-1) = 1 := by rw [skPoly_two]; simp
              rw [hev, Multiset.count_singleton, if_neg (by norm_num : (-1 : ℂ) ≠ 1), zero_add]
              exact hcm1
            · change b₁ + b₂ = (PC.roots.map _).count Complex.I
              rw [hroots_split, Multiset.map_add, Multiset.count_add, hμX1, hroots_xp1,
                Multiset.map_singleton]
              have hev : (skPoly ℂ 2).eval (-1) = 1 := by rw [skPoly_two]; simp
              rw [hev, Multiset.count_singleton, if_neg hI_ne1, zero_add]
              exact hcI
        · -- `(skPoly ℂ 2).eval z = -1` ⇒ `μ = fk_Q 2`!
          have hμfk : μ = fk_Q 2 := hμ_eq_of_irred (fk_Q 2) (fk_Q_monic (by omega))
            (fk_Q_irreducible (by omega)) (by
              rw [fk_Q_map_C, fk_C_eval_eq]
              have hm1' : ∑ l ∈ Finset.range 3, z ^ l = -1 := by
                simpa [skPoly, Polynomial.eval_finsetSum] using hm1
              linear_combination hm1')
          have hfk_map : (fk_C 2).roots.map (fun w => (skPoly ℂ 2).eval w) = Multiset.replicate 2 (-1 : ℂ) := by
            have hcard : (fk_C 2).roots.card = 2 := by
              rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, fk_C_natDegree (by omega)]
            have hall : ∀ w ∈ (fk_C 2).roots, (skPoly ℂ 2).eval w = -1 := by
              intro w hw
              have h0 := (Polynomial.mem_roots (fk_C_monic (by omega)).ne_zero).mp hw
              rw [Polynomial.IsRoot, fk_C_eval_eq] at h0
              have : (skPoly ℂ 2).eval w = ∑ l ∈ Finset.range 3, w ^ l := by
                simp [skPoly, Polynomial.eval_finsetSum]
              linear_combination h0 + this
            rw [Multiset.map_congr rfl hall, Multiset.map_const', hcard]
          refine ⟨a₁, a₂, c_fk + 1, b₁, b₂, Prest, hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hP', hμfk, hP'_eq]; ring
          · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
            rw [hroots_split, Multiset.sum_add, hdeg_split, hμfk, fk_Q_map_C, fk_Q_natDegree (by omega)]
            have hp1 := fk_C_power_sum (k := 2) le_rfl (ℓ := 1) le_rfl (by omega)
            simp only [pow_one, Multiset.map_id'] at hp1
            rw [hp1, Nat.cast_add]; push_cast; linear_combination hacc
          · change a₁ + a₂ = (PC.roots.map _).count 1
            rw [hroots_split, Multiset.map_add, Multiset.count_add, hμfk, fk_Q_map_C, hfk_map,
              Multiset.count_replicate, if_neg (by norm_num : (-1 : ℂ) ≠ 1), zero_add]
            exact hc1
          · change 2 * (c_fk + 1) = (PC.roots.map _).count (-1)
            rw [hroots_split, Multiset.map_add, Multiset.count_add, hμfk, fk_Q_map_C, hfk_map,
              Multiset.count_replicate_self]
            omega
          · change b₁ + b₂ = (PC.roots.map _).count Complex.I
            rw [hroots_split, Multiset.map_add, Multiset.count_add, hμfk, fk_Q_map_C, hfk_map,
              Multiset.count_replicate, if_neg hI_ne_neg1.symm, zero_add]
            exact hcI
        · -- `(cyclotomic m ℂ).eval ((skPoly ℂ 2).eval z) = 0` with `3 ≤ m`!
          have hF_ev : (((cyclotomic m ℚ).comp (skPoly ℚ 2)).map (algebraMap ℚ ℂ)).eval z = 0 := by
            rw [Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly, Polynomial.eval_comp]
            exact hm_ev
          by_cases hm4 : m = 4
          · subst hm4
            rw [F_4_2_eq, Polynomial.map_mul, Polynomial.eval_mul] at hF_ev
            rcases mul_eq_zero.mp hF_ev with hq1 | hq2
            · -- `μ = X^2 + 1`
              have hq1_mon : (X ^ 2 + 1 : ℚ[X]).Monic := by
                rw [← cyclotomic_four_rat]; exact Polynomial.cyclotomic.monic 4 ℚ
              have hμq1 : μ = X ^ 2 + 1 := hμ_eq_of_irred _ hq1_mon X_sq_add_one_irred_rat hq1
              have hroots_q1 : ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)).roots = {Complex.I, -Complex.I} := by
                have h1 : ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) =
                    (X - Polynomial.C Complex.I) * (X - Polynomial.C (-Complex.I)) := by
                  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
                  have hI : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
                    rw [← map_pow, Complex.I_sq, map_neg, map_one]
                  rw [map_neg]
                  linear_combination hI
                rw [h1, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
                  Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
                rfl
              have hs_q1 : ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)).roots.map (fun w => (skPoly ℂ 2).eval w) =
                  {Complex.I, -Complex.I} := by
                rw [hroots_q1]
                simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, skPoly_two,
                  Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow,
                  Complex.I_sq, neg_sq]
                have h1 : (1 : ℂ) + Complex.I + -1 = Complex.I := by ring
                have h2 : (1 : ℂ) + -Complex.I + -1 = -Complex.I := by ring
                rw [h1, h2]
              refine ⟨a₁, a₂, c_fk, b₁ + 1, b₂, Prest, hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hP', hμq1, hP'_eq]; ring
              · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
                rw [hroots_split, Multiset.sum_add, hdeg_split, hμq1, hroots_q1,
                  show (X ^ 2 + 1 : ℚ[X]).natDegree = 2 by
                    rw [← cyclotomic_four_rat, Polynomial.natDegree_cyclotomic]; decide]
                simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
                  add_neg_cancel, Nat.cast_add]
                linear_combination hacc
              · change a₁ + a₂ = (PC.roots.map _).count 1
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq1, hs_q1]
                have h0 : Multiset.count (1 : ℂ) ({Complex.I, -Complex.I} : Multiset ℂ) = 0 := by
                  rw [Multiset.count_eq_zero]; simp [hI_ne1.symm, hnegI_ne1.symm]
                rw [h0, zero_add]; exact hc1
              · change 2 * c_fk = (PC.roots.map _).count (-1)
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq1, hs_q1]
                have h0 : Multiset.count (-1 : ℂ) ({Complex.I, -Complex.I} : Multiset ℂ) = 0 := by
                  rw [Multiset.count_eq_zero]; simp [hI_ne_neg1.symm, hnegI_ne_neg1.symm]
                rw [h0, zero_add]; exact hcm1
              · change b₁ + 1 + b₂ = (PC.roots.map _).count Complex.I
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq1, hs_q1]
                have h1 : Multiset.count Complex.I ({Complex.I, -Complex.I} : Multiset ℂ) = 1 := by
                  simp [hI_ne_negI]
                rw [h1]; omega
            · -- `μ = X^2 + 2*X + 2`
              have hq2_tail : (2 * X + 2 : ℚ[X]).degree < ((X : ℚ[X]) ^ 2).degree := by
                rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
                intro j hj
                have h0 : j ≠ 0 := by omega
                have h1' : 1 ≠ j := by omega
                have h2 : (2 : ℚ[X]) = Polynomial.C 2 := rfl
                rw [Polynomial.coeff_add, h2, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
                simp [h0, h1']
              have hq2_mon : (X ^ 2 + 2 * X + 2 : ℚ[X]).Monic := by
                rw [show (X ^ 2 + 2 * X + 2 : ℚ[X]) = X ^ 2 + (2 * X + 2) by ring]
                exact (Polynomial.monic_X_pow 2).add_of_left hq2_tail
              have hq2_deg : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by
                rw [show (X ^ 2 + 2 * X + 2 : ℚ[X]) = X ^ 2 + (2 * X + 2) by ring]
                have hd := Polynomial.degree_add_eq_left_of_degree_lt hq2_tail
                rw [Polynomial.degree_X_pow] at hd
                exact Polynomial.natDegree_eq_of_degree_eq_some hd
              have hμq2 : μ = X ^ 2 + 2 * X + 2 :=
                hμ_eq_of_irred _ hq2_mon X_sq_add_two_X_add_two_irred_rat hq2
              have hroots_q2 : ((X ^ 2 + 2 * X + 2 : ℚ[X]).map (algebraMap ℚ ℂ)).roots =
                  {-1 + Complex.I, -1 - Complex.I} := by
                have h1 : ((X ^ 2 + 2 * X + 2 : ℚ[X]).map (algebraMap ℚ ℂ)) =
                    (X - Polynomial.C (-1 + Complex.I)) * (X - Polynomial.C (-1 - Complex.I)) := by
                  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
                    Polynomial.map_ofNat, Polynomial.map_X]
                  have hI : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
                    rw [← map_pow, Complex.I_sq, map_neg, map_one]
                  simp only [map_add, map_sub, map_neg, map_one]
                  linear_combination hI
                rw [h1, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
                  Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
                rfl
              have hs_q2 : ((X ^ 2 + 2 * X + 2 : ℚ[X]).map (algebraMap ℚ ℂ)).roots.map (fun w => (skPoly ℂ 2).eval w) =
                  {-Complex.I, Complex.I} := by
                rw [hroots_q2]
                simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, skPoly_two,
                  Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
                have h1 : (1 : ℂ) + (-1 + Complex.I) + (-1 + Complex.I) ^ 2 = -Complex.I := by
                  linear_combination Complex.I_sq
                have h2 : (1 : ℂ) + (-1 - Complex.I) + (-1 - Complex.I) ^ 2 = Complex.I := by
                  linear_combination Complex.I_sq
                rw [h1, h2]
              refine ⟨a₁, a₂, c_fk, b₁, b₂ + 1, Prest, hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hP', hμq2, hP'_eq]; ring
              · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
                rw [hroots_split, Multiset.sum_add, hdeg_split, hμq2, hroots_q2, hq2_deg]
                simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
                  Nat.cast_add, Nat.cast_ofNat]
                linear_combination hacc
              · change a₁ + a₂ = (PC.roots.map _).count 1
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq2, hs_q2]
                have h0 : Multiset.count (1 : ℂ) ({-Complex.I, Complex.I} : Multiset ℂ) = 0 := by
                  rw [Multiset.count_eq_zero]; simp [hI_ne1.symm, hnegI_ne1.symm]
                rw [h0, zero_add]; exact hc1
              · change 2 * c_fk = (PC.roots.map _).count (-1)
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq2, hs_q2]
                have h0 : Multiset.count (-1 : ℂ) ({-Complex.I, Complex.I} : Multiset ℂ) = 0 := by
                  rw [Multiset.count_eq_zero]; simp [hI_ne_neg1.symm, hnegI_ne_neg1.symm]
                rw [h0, zero_add]; exact hcm1
              · change b₁ + (b₂ + 1) = (PC.roots.map _).count Complex.I
                rw [hroots_split, Multiset.map_add, Multiset.count_add, hμq2, hs_q2]
                have h1 : Multiset.count Complex.I ({-Complex.I, Complex.I} : Multiset ℂ) = 1 := by
                  simp [hI_ne_negI]
                rw [h1]; omega
          · -- `m ≥ 3, m ≠ 4`: `μ = F_{m, 2}`!
            have hF_mon : ((cyclotomic m ℚ).comp (skPoly ℚ 2)).Monic :=
              (Polynomial.cyclotomic.monic m ℚ).comp (skPoly_monic ℚ 2) (by rw [skPoly_natDegree]; omega)
            have hμF : μ = (cyclotomic m ℚ).comp (skPoly ℚ 2) :=
              hμ_eq_of_irred _ hF_mon (F_n_2_irreducible hm3 hm4) hF_ev
            have hF_map_no : ∀ v ∈ ({(1 : ℂ), -1, Complex.I} : Set ℂ),
                v ∉ ((μ.map (algebraMap ℚ ℂ)).roots.map (fun w => (skPoly ℂ 2).eval w)) := by
              intro v hv hmem
              rcases Multiset.mem_map.mp hmem with ⟨w, hw, hwv⟩
              have hw0 : (μ.map (algebraMap ℚ ℂ)).eval w = 0 :=
                (Polynomial.mem_roots (hμ_mon.map _).ne_zero).mp hw
              rw [hμF, Polynomial.map_comp, Polynomial.map_cyclotomic, map_skPoly,
                Polynomial.eval_comp, hwv] at hw0
              have hprim := zetaC_isPrimitiveRoot (by omega : m ≠ 0)
              rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
                Finset.prod_eq_zero_iff] at hw0
              rcases hw0 with ⟨ξ, hξ, hξv⟩
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hξv
              have hξp := (mem_primitiveRoots (by omega : 0 < m)).mp hξ
              rcases hv with rfl | rfl | rfl
              · have hd := hξp.dvd_of_pow_eq_one 1 (by rw [pow_one, ← hξv])
                have := Nat.le_of_dvd (by omega) hd; omega
              · have hd := hξp.dvd_of_pow_eq_one 2 (by rw [← hξv]; norm_num)
                have := Nat.le_of_dvd (by omega) hd; omega
              · have hd := hξp.dvd_of_pow_eq_one 4 (by rw [← hξv]; simp [pow_succ])
                have hle4 := Nat.le_of_dvd (by omega) hd
                have hm3' : m = 3 := by omega
                subst hm3'
                norm_num at hd
            refine ⟨a₁, a₂, c_fk, b₁, b₂, μ * Prest, hμ_mon.mul hPrest_mon, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hP', hP'_eq]; ring
            · change 2 * PC.roots.sum + (P.natDegree : ℂ) = _
              rw [hroots_split, Multiset.sum_add, hdeg_split, hμF]
              have hdegF : ((cyclotomic m ℚ).comp (skPoly ℚ 2)).natDegree =
                  (((cyclotomic m ℚ).comp (skPoly ℚ 2)).map (algebraMap ℚ ℂ)).natDegree :=
                (hF_mon.natDegree_map (algebraMap ℚ ℂ)).symm
              have hzero := two_mul_power_sum_one_add_deg_F_n_2 (n := m) (by omega)
              rw [Nat.cast_add, hdegF]
              linear_combination hacc + hzero
            · change a₁ + a₂ = (PC.roots.map _).count 1
              rw [hroots_split, Multiset.map_add, Multiset.count_add,
                Multiset.count_eq_zero.mpr (hF_map_no 1 (by simp)), zero_add]
              exact hc1
            · change 2 * c_fk = (PC.roots.map _).count (-1)
              rw [hroots_split, Multiset.map_add, Multiset.count_add,
                Multiset.count_eq_zero.mpr (hF_map_no (-1) (by simp)), zero_add]
              exact hcm1
            · change b₁ + b₂ = (PC.roots.map _).count Complex.I
              rw [hroots_split, Multiset.map_add, Multiset.count_add,
                Multiset.count_eq_zero.mpr (hF_map_no Complex.I (by simp)), zero_add]
              exact hcI

/-- Survivor 1 kill: `(d = 3, k = 2, w = 7, ∀ i, orbSize i = 2)` is impossible
(7-vertex quotient tournament + `Bool` XOR 2-cover parity contradiction). -/
private theorem no_d3_k2_omega2 (G : ExcessOne 3 2)
    (ha3 : G.aParam = 3) (hω2 : ∀ i : Fin G.numOrbits, G.orbSize i = 2) : False := by
  have hw7 : G.numOrbits = 7 := by rw [G.numOrbits_eq, ha3]
  have htr1 : G.A_tilde.trace = 0 := by
    have h := G.A_tilde_pow_trace_add_aParam (ℓ := 1) le_rfl (by omega)
    simp only [pow_one] at h; omega
  have hdiag1 : ∀ i : Fin G.numOrbits, G.A_tilde i i = 0 := by
    intro i
    have hle : G.A_tilde i i ≤ G.A_tilde.trace :=
      Finset.single_le_sum (f := fun j => G.A_tilde j j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  -- From `I + A_tilde + A_tilde^2 = 2 J - I` over `ℂ`, extract `ℕ` entry equations!
  have hsum_nat : ∀ i j : Fin G.numOrbits,
      (if i = j then 1 else 0) + G.A_tilde i j + (G.A_tilde ^ 2) i j =
        if i = j then 1 else 2 := by
    intro i j
    have hC := congrFun (congrFun G.sum_A_tilde_pow_C i) j
    simp only [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, G.A_tilde_C_pow, Matrix.map_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.one_apply, hω2 j] at hC
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.cast_ofNat] at hC ⊢
      have hcast : (((1 + G.A_tilde i i + (G.A_tilde ^ 2) i i : ℕ) : ℂ)) = ((1 : ℕ) : ℂ) := by
        push_cast; linear_combination hC
      exact Nat.cast_injective hcast
    · simp only [hij, ↓reduceIte, Nat.cast_ofNat, sub_zero, zero_add] at hC ⊢
      have hcast : (((G.A_tilde i j + (G.A_tilde ^ 2) i j : ℕ) : ℂ)) = ((2 : ℕ) : ℂ) := by
        push_cast; linear_combination hC
      exact Nat.cast_injective hcast
  have hdiag2 : ∀ i : Fin G.numOrbits, (G.A_tilde ^ 2) i i = 0 := by
    intro i
    have h := hsum_nat i i
    simp [hdiag1 i] at h
    exact h
  have hoff : ∀ i j : Fin G.numOrbits, i ≠ j → G.A_tilde i j + (G.A_tilde ^ 2) i j = 2 := by
    intro i j hij
    have h := hsum_nat i j
    simp [hij] at h
    exact h
  -- Step 1: Every entry `G.A_tilde i j ≤ 1` (if `A_tilde i j = 2`, then row sum `3` leaves `r` with `1 + 2 * A_tilde j r = 2`!)
  have hent_le1 : ∀ i j : Fin G.numOrbits, G.A_tilde i j ≤ 1 := by
    intro i j
    by_contra hgt
    have hij : i ≠ j := by intro h; subst h; have := hdiag1 i; omega
    have hle2 : G.A_tilde i j ≤ 2 := by have := hoff i j hij; omega
    have h2 : G.A_tilde i j = 2 := by omega
    have hrow := G.A_tilde_row_sum i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h2] at hrow
    have hsum1 : ∑ x ∈ Finset.univ.erase j, G.A_tilde i x = 1 := by omega
    have hex_r : ∃ r ∈ Finset.univ.erase j, G.A_tilde i r = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ x ∈ Finset.univ.erase j, G.A_tilde i x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hle : G.A_tilde i x ≤ 1 := by
          have := Finset.single_le_sum (f := fun y => G.A_tilde i y) (fun _ _ => Nat.zero_le _) hx
          omega
        have hne := hnone x hx
        omega
      omega
    obtain ⟨r, hr_mem, hr1⟩ := hex_r
    have hrj : r ≠ j := (Finset.mem_erase.mp hr_mem).1
    have hri : r ≠ i := by intro h; subst h; have := hdiag1 r; omega
    have hrest0 : ∀ x : Fin G.numOrbits, x ≠ j → x ≠ r → G.A_tilde i x = 0 := by
      intro x hxj hxr
      have hxm : x ∈ (Finset.univ.erase j).erase r :=
        Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩⟩
      rw [← Finset.add_sum_erase _ _ hr_mem, hr1] at hsum1
      have hle := Finset.single_le_sum (f := fun y => G.A_tilde i y) (fun _ _ => Nat.zero_le _) hxm
      omega
    have hA2_ir : (G.A_tilde ^ 2) i r = 2 * G.A_tilde j r := by
      rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ hr_mem, h2, hr1, hdiag1 r, mul_zero, zero_add]
      have h0 : ∑ x ∈ (Finset.univ.erase j).erase r, G.A_tilde i x * G.A_tilde x r = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [hrest0 x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1, zero_mul]
      rw [h0, add_zero]
    have hpar := hoff i r hri.symm
    rw [hr1, hA2_ir] at hpar
    omega
  -- Step 2: Tournament property: `i ≠ j → A_tilde i j + A_tilde j i = 1`
  have hanti : ∀ i j : Fin G.numOrbits, G.A_tilde i j + G.A_tilde j i ≤ 1 := by
    intro i j
    have hprod : G.A_tilde i j * G.A_tilde j i ≤ (G.A_tilde ^ 2) i i := by
      rw [sq, Matrix.mul_apply]
      exact Finset.single_le_sum (f := fun x => G.A_tilde i x * G.A_tilde x i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hdiag2 i] at hprod
    have h1 := hent_le1 i j; have h2 := hent_le1 j i
    rcases mul_eq_zero.mp (Nat.eq_zero_of_le_zero hprod) with ha | hb <;> omega
  have htourn : ∀ i j : Fin G.numOrbits, i ≠ j → G.A_tilde i j + G.A_tilde j i = 1 := by
    have hsum_all : ∑ i : Fin G.numOrbits, ∑ j ∈ Finset.univ.erase i, (G.A_tilde i j + G.A_tilde j i) =
        ∑ i : Fin G.numOrbits, ∑ _j ∈ Finset.univ.erase i, 1 := by
      have hlhs : ∑ i : Fin G.numOrbits, ∑ j ∈ Finset.univ.erase i, (G.A_tilde i j + G.A_tilde j i) = 42 := by
        have h1 : ∀ i : Fin G.numOrbits, ∑ j ∈ Finset.univ.erase i, G.A_tilde i j = 3 := fun i => by
          have := G.A_tilde_row_sum i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag1 i, zero_add] at this
          exact this
        have h2 : ∑ i : Fin G.numOrbits, ∑ j ∈ Finset.univ.erase i, G.A_tilde j i =
            ∑ j : Fin G.numOrbits, ∑ i ∈ Finset.univ.erase j, G.A_tilde j i := by
          have hrew : ∀ (f : Fin G.numOrbits → Fin G.numOrbits → ℕ),
              (∀ i, f i i = 0) →
              ∑ i : Fin G.numOrbits, ∑ j ∈ Finset.univ.erase i, f j i =
                ∑ j : Fin G.numOrbits, ∑ i : Fin G.numOrbits, f j i := fun f hf => by
            trans (∑ i : Fin G.numOrbits, ∑ j : Fin G.numOrbits, f j i)
            · apply Finset.sum_congr rfl; intro i _
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hf i, zero_add]
            · exact Finset.sum_comm
          rw [hrew G.A_tilde hdiag1]
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag1 j, zero_add]
        simp_rw [Finset.sum_add_distrib]
        rw [h2]
        simp_rw [h1]
        simp [hw7]
      have hrhs : ∑ i : Fin G.numOrbits, ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) = 42 := by
        simp [hw7]
      rw [hlhs, hrhs]
    intro i j hij
    by_contra hne
    have hlt : G.A_tilde i j + G.A_tilde j i < 1 := lt_of_le_of_ne (hanti i j) hne
    have hinner : ∑ x ∈ Finset.univ.erase i, (G.A_tilde i x + G.A_tilde x i) <
        ∑ _x ∈ Finset.univ.erase i, 1 :=
      Finset.sum_lt_sum (fun x _ => hanti i x) ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hlt⟩
    have houter : ∑ a : Fin G.numOrbits, ∑ x ∈ Finset.univ.erase a, (G.A_tilde a x + G.A_tilde x a) <
        ∑ a : Fin G.numOrbits, ∑ _x ∈ Finset.univ.erase a, 1 :=
      Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun x _ => hanti a x) ⟨i, Finset.mem_univ i, hinner⟩
    omega
  -- Step 3: For every `a`, `T a := {b | A_tilde a b = 1}` has card 3 and every `b ∈ T a` has an out-neighbor in `T a`!
  let T : Fin G.numOrbits → Finset (Fin G.numOrbits) := fun a =>
    Finset.univ.filter fun b => G.A_tilde a b = 1
  have hT_card : ∀ a, (T a).card = 3 := by
    intro a
    rw [Finset.card_filter]
    trans (∑ b : Fin G.numOrbits, G.A_tilde a b)
    · apply Finset.sum_congr rfl; intro b _
      have hle := hent_le1 a b
      by_cases h1 : G.A_tilde a b = 1
      · simp [h1]
      · simp [h1]; omega
    · exact G.A_tilde_row_sum a
  have hT_out : ∀ a b, b ∈ T a → ∃ c ∈ T a, G.A_tilde b c = 1 := by
    intro a b hb
    have hab : G.A_tilde a b = 1 := (Finset.mem_filter.mp hb).2
    have hne_ab : a ≠ b := by intro h; subst h; have := hdiag1 a; omega
    -- In `T a` (size 3), `b` has in-degree `1` inside `T a` (since `(A_tilde^2) a b = 1`),
    -- hence out-degree `2 - 1 = 1` inside `T a`!
    have hin1 : ∑ x ∈ (T a).erase b, G.A_tilde x b = 1 := by
      have hA2 : (G.A_tilde ^ 2) a b = 1 := by have := hoff a b hne_ab; omega
      rw [sq, Matrix.mul_apply] at hA2
      rw [← hA2]
      symm
      trans (∑ x ∈ T a, G.A_tilde a x * G.A_tilde x b)
      · exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot => by
          have hle := hent_le1 a x
          have hne1 : G.A_tilde a x ≠ 1 := fun h1 => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          have h0 : G.A_tilde a x = 0 := by omega
          rw [h0, zero_mul]).symm
      · rw [← Finset.add_sum_erase _ _ hb, hdiag1 b, mul_zero, zero_add]
        apply Finset.sum_congr rfl
        intro x hx
        have hax : G.A_tilde a x = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        rw [hax, one_mul]
    have hout1 : ∑ x ∈ (T a).erase b, G.A_tilde b x = 1 := by
      have hsum : ∑ x ∈ (T a).erase b, (G.A_tilde b x + G.A_tilde x b) = 2 := by
        have h1 : ∀ x ∈ (T a).erase b, G.A_tilde b x + G.A_tilde x b = 1 := fun x hx =>
          htourn b x (Finset.mem_erase.mp hx).1.symm
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hb, hT_card a]
        simp
      rw [Finset.sum_add_distrib, hin1] at hsum
      omega
    by_contra hnone
    push Not at hnone
    have hzero : ∑ x ∈ (T a).erase b, G.A_tilde b x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hle := hent_le1 b x
      have hne1 := hnone x (Finset.mem_erase.mp hx).2
      omega
    omega
  -- Pick `i₀`, `i₁ ∈ T i₀`, `i₂ ∈ T i₀` with `i₁ → i₂`, and `i₃ ∈ T i₁` with `i₂ → i₃`!
  let i₀ : Fin G.numOrbits := ⟨0, by omega⟩
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by rw [hT_card i₀]; omega)
  obtain ⟨i₂, hi₂, h12⟩ := hT_out i₀ i₁ hi₁
  have h01 : G.A_tilde i₀ i₁ = 1 := (Finset.mem_filter.mp hi₁).2
  have h02 : G.A_tilde i₀ i₂ = 1 := (Finset.mem_filter.mp hi₂).2
  have hi₂_T1 : i₂ ∈ T i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
  obtain ⟨i₃, hi₃, h23⟩ := hT_out i₁ i₂ hi₂_T1
  have h13 : G.A_tilde i₁ i₃ = 1 := (Finset.mem_filter.mp hi₃).2
  have hne12 : i₁ ≠ i₂ := by intro h; subst h; have := hdiag1 i₁; omega
  -- Step 4: Lift `{i₀, i₁, i₂, i₃}` to the 2-cover `G` using `Bool` shifts!
  have hoo : ∀ v : V 3 2, G.o (G.o v) = v := by
    intro v
    have h2 := (G.orbSize_dvd_iff (G.orbOf v) 2).mp (by rw [hω2]) v ((G.mem_orbSet_iff _ _).mpr rfl)
    simpa [sq, Equiv.Perm.mul_apply, oPerm_apply] using h2
  let flip : Bool → V 3 2 → V 3 2 := fun b v => if b then G.o v else v
  have hflip_comp : ∀ b₁ b₂ v, flip b₁ (flip b₂ v) = flip (xor b₁ b₂) v := by
    intro b₁ b₂ v
    cases b₁ <;> cases b₂ <;> simp [flip, hoo]
  have hflip_A : ∀ b u v, G.A (flip b u) (flip b v) = G.A u v := by
    intro b u v
    cases b
    · rfl
    · exact G.A_o_o u v
  have hflip_inj : ∀ b₁ b₂ v, flip b₁ v = flip b₂ v → b₁ = b₂ := by
    intro b₁ b₂ v h
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd h.symm (G.o_ne_self v)
    · exact absurd h (G.o_ne_self v)
    · rfl
  have hex_shift : ∀ a b : Fin G.numOrbits, G.A_tilde a b = 1 →
      ∃ s : Bool, G.A (G.orbRep a) (flip s (G.orbRep b)) = 1 := by
    intro a b hab
    have horb_pair : G.orbSet b = {G.orbRep b, G.o (G.orbRep b)} := by
      have hsub : ({G.orbRep b, G.o (G.orbRep b)} : Finset (V 3 2)) ⊆ G.orbSet b := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact G.orbRep_mem_orbSet b
        · rw [G.mem_orbSet_iff, G.orbOf_o, G.orbOf_orbRep]
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (G.o_ne_self _).symm]; exact le_of_eq (hω2 b))).symm
    have hsum : G.A (G.orbRep a) (G.orbRep b) + G.A (G.orbRep a) (G.o (G.orbRep b)) = 1 := by
      have h1 : G.A_tilde a b = ∑ y ∈ G.orbSet b, G.A (G.orbRep a) y := rfl
      rw [horb_pair, Finset.sum_pair (G.o_ne_self (G.orbRep b)).symm] at h1
      omega
    have hle1 := G.entry_le_one (G.orbRep a) (G.orbRep b)
    have hle2 := G.entry_le_one (G.orbRep a) (G.o (G.orbRep b))
    by_cases hf : G.A (G.orbRep a) (G.orbRep b) = 1
    · exact ⟨false, hf⟩
    · exact ⟨true, by dsimp only [flip]; simp only [↓reduceIte]; omega⟩
  obtain ⟨s01, hs01⟩ := hex_shift i₀ i₁ h01
  obtain ⟨s02, hs02⟩ := hex_shift i₀ i₂ h02
  obtain ⟨s12, hs12⟩ := hex_shift i₁ i₂ h12
  obtain ⟨s13, hs13⟩ := hex_shift i₁ i₃ h13
  obtain ⟨s23, hs23⟩ := hex_shift i₂ i₃ h23
  -- Helper for 2-walk from `orbRep a` to `flip (xor sab sbc) (orbRep c)` via `flip sab (orbRep b)`
  have h2walk : ∀ a b c s1 s2,
      G.A (G.orbRep a) (flip s1 (G.orbRep b)) = 1 →
      G.A (G.orbRep b) (flip s2 (G.orbRep c)) = 1 →
      G.A (flip s1 (G.orbRep b)) (flip (xor s1 s2) (G.orbRep c)) = 1 := by
    intro a b c s1 s2 _ hbc
    rw [← hflip_comp, hflip_A, hbc]
  -- Parity equation 1: `xor s01 s12 ≠ s02` (1-walk vs 2-walk `i₀ → i₂`)
  have heq1 : xor s01 s12 ≠ s02 := by
    intro h
    let v := flip s02 (G.orbRep i₂)
    have h1 : G.A (G.orbRep i₀) v = 1 := hs02
    have h2 : 1 ≤ (G.A ^ 2) (G.orbRep i₀) v := by
      rw [sq, Matrix.mul_apply]
      have hstep2 := h2walk i₀ i₁ i₂ s01 s12 hs01 hs12
      rw [h] at hstep2
      calc 1 = G.A (G.orbRep i₀) (flip s01 (G.orbRep i₁)) * G.A (flip s01 (G.orbRep i₁)) v := by
              rw [hs01, hstep2, mul_one]
        _ ≤ ∑ x : V 3 2, G.A (G.orbRep i₀) x * G.A x v :=
            Finset.single_le_sum (f := fun x => G.A (G.orbRep i₀) x * G.A x v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hws := G.walkSum_le_one (G.orbRep i₀) v
    have hsum : G.A (G.orbRep i₀) v + (G.A ^ 2) (G.orbRep i₀) v ≤ G.walkSum (G.orbRep i₀) v := by
      unfold walkSum; simp [Finset.sum_range_succ]
    omega
  -- Parity equation 2: `xor s12 s23 ≠ s13` (1-walk vs 2-walk `i₁ → i₃`)
  have heq2 : xor s12 s23 ≠ s13 := by
    intro h
    let v := flip s13 (G.orbRep i₃)
    have h1 : G.A (G.orbRep i₁) v = 1 := hs13
    have h2 : 1 ≤ (G.A ^ 2) (G.orbRep i₁) v := by
      rw [sq, Matrix.mul_apply]
      have hstep2 := h2walk i₁ i₂ i₃ s12 s23 hs12 hs23
      rw [h] at hstep2
      calc 1 = G.A (G.orbRep i₁) (flip s12 (G.orbRep i₂)) * G.A (flip s12 (G.orbRep i₂)) v := by
              rw [hs12, hstep2, mul_one]
        _ ≤ ∑ x : V 3 2, G.A (G.orbRep i₁) x * G.A x v :=
            Finset.single_le_sum (f := fun x => G.A (G.orbRep i₁) x * G.A x v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hws := G.walkSum_le_one (G.orbRep i₁) v
    have hsum : G.A (G.orbRep i₁) v + (G.A ^ 2) (G.orbRep i₁) v ≤ G.walkSum (G.orbRep i₁) v := by
      unfold walkSum; simp [Finset.sum_range_succ]
    omega
  -- Parity equation 3: `xor s01 s13 ≠ xor s02 s23` (two 2-walks `i₀ → i₁ → i₃` and `i₀ → i₂ → i₃`)
  have heq3 : xor s01 s13 ≠ xor s02 s23 := by
    intro h
    let v := flip (xor s01 s13) (G.orbRep i₃)
    let x₁ := flip s01 (G.orbRep i₁)
    let x₂ := flip s02 (G.orbRep i₂)
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have h1 := congrArg G.orbOf heq
      have hf_orb : ∀ b u, G.orbOf (flip b u) = G.orbOf u := fun b u => by
        cases b
        · rfl
        · exact G.orbOf_o u
      dsimp only [x₁, x₂] at h1
      rw [hf_orb, hf_orb, G.orbOf_orbRep, G.orbOf_orbRep] at h1
      exact hne12 h1
    have hw1 : G.A x₁ v = 1 := h2walk i₀ i₁ i₃ s01 s13 hs01 hs13
    have hw2 : G.A x₂ v = 1 := by
      have := h2walk i₀ i₂ i₃ s02 s23 hs02 hs23
      rwa [← h] at this
    have hge2 : 2 ≤ (G.A ^ 2) (G.orbRep i₀) v := by
      rw [sq, Matrix.mul_apply]
      calc 2 = G.A (G.orbRep i₀) x₁ * G.A x₁ v + G.A (G.orbRep i₀) x₂ * G.A x₂ v := by
              rw [hs01, hw1, hs02, hw2]
        _ = ∑ x ∈ ({x₁, x₂} : Finset (V 3 2)), G.A (G.orbRep i₀) x * G.A x v :=
              (Finset.sum_pair (f := fun x => G.A (G.orbRep i₀) x * G.A x v) hx_ne).symm
        _ ≤ ∑ x : V 3 2, G.A (G.orbRep i₀) x * G.A x v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hle1 := G.pow_le_one (l := 2) le_rfl (G.orbRep i₀) v
    omega
  have hbool : ∀ a b c d e : Bool, xor a c ≠ b → xor c e ≠ d → xor a d ≠ xor b e → False := by
    decide
  exact hbool s01 s02 s12 s13 s23 heq1 heq2 heq3

/-- Survivor 2 kill: `(d = 6, k = 2, w = 11, ∀ i, orbSize i = 4)` is impossible
(`Tr(A³) = 240`, `|B| = 24`, `|Bᶜ| = 20`, `23 ≤ 12`). -/
private theorem no_d6_k2_omega4 (G : ExcessOne 6 2)
    (hQ_exact : G.A_Q.charpoly =
      (X - Polynomial.C 6) * (X ^ 10 * (X + 1) * (fk_Q 2) ^ 5 * (X ^ 2 + 1) ^ 11)) : False := by
  -- Step 1: Compute `(G.A_C ^ 3).trace = 240` from the exact characteristic polynomial!
  obtain ⟨R, _, hR_spec⟩ := exists_eig_multiset G.A_C
  have hAC_char : G.A_C.charpoly =
      (X - Polynomial.C 6) * X ^ 10 * (X + 1) * (fk_C 2) ^ 5 * (X ^ 2 + 1) ^ 11 := by
    rw [G.A_C_eq_map_Q, Matrix.charpoly_map, hQ_exact]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, fk_Q_map_C]
    have h6 : (algebraMap ℚ ℂ) 6 = 6 := by norm_num
    rw [h6]; ring
  have htr3_eig : (G.A_C ^ 3).trace = 240 := by
    have hR_eq : R = (6 : ℂ) ::ₘ (10 • {0} + {-1} + 5 • (fk_C 2).roots + 11 • {Complex.I, -Complex.I}) := by
      have h1 := eig_multiset_roots_eq hR_spec X
      simp only [Polynomial.aeval_X, Polynomial.eval_X, Multiset.map_id'] at h1
      rw [hAC_char] at h1
      have hne1 : (X - Polynomial.C (6 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne2 : (X : ℂ[X]) ^ 10 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hne3 : (X + 1 : ℂ[X]) ≠ 0 := by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℂ)
      have hne4 : (fk_C 2) ^ 5 ≠ 0 := pow_ne_zero _ (fk_C_monic (by omega)).ne_zero
      have hne5 : (X ^ 2 + 1 : ℂ[X]) ^ 11 ≠ 0 := pow_ne_zero _ (by
        intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
      have hroots_x21 : (X ^ 2 + 1 : ℂ[X]).roots = {Complex.I, -Complex.I} := by
        have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - Polynomial.C Complex.I) * (X - Polynomial.C (-Complex.I)) := by
          have hI : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
            rw [← map_pow, Complex.I_sq, map_neg, map_one]
          rw [map_neg]
          linear_combination hI
        rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4) hne5),
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4),
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
        Polynomial.roots_mul (mul_ne_zero hne1 hne2),
        Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X,
        show (X + 1 : ℂ[X]).roots = {-1} by simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℂ),
        Polynomial.roots_pow, Polynomial.roots_pow, hroots_x21] at h1
      simpa [Multiset.singleton_add, add_assoc] using h1.symm
    have hfk_p3 : ((fk_C 2).roots.map (fun r => r ^ 3)).sum = 5 := by
      have hfk_eq : fk_C 2 = X ^ 2 + X + Polynomial.C 2 := by
        unfold fk_C fk_int
        have h2 : (Polynomial.C (2 : ℂ) : ℂ[X]) = 2 := rfl
        rw [h2]
        simp [Finset.sum_range_succ]; ring
      have hmon : (fk_C 2).Monic := fk_C_monic (by omega)
      have hdeg : (fk_C 2).natDegree = 2 := fk_C_natDegree (by omega)
      have hp1 : (fk_C 2).roots.sum = -1 := by
        rw [power_sum_one_of_monic hmon (by omega), hdeg, hfk_eq]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
      have hp2 : ((fk_C 2).roots.map (fun r => r ^ 2)).sum = -3 := by
        rw [power_sum_two_of_monic hmon (by omega), hdeg, hfk_eq]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hcub : ∀ r ∈ (fk_C 2).roots, r ^ 3 = -r ^ 2 - 2 * r := by
        intro r hr
        have h0 := (Polynomial.mem_roots hmon.ne_zero).mp hr
        rw [Polynomial.IsRoot, hfk_eq] at h0
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
        linear_combination r * h0
      have hmap : (fk_C 2).roots.map (fun r => r ^ 3) = (fk_C 2).roots.map (fun r => -r ^ 2 - 2 * r) :=
        Multiset.map_congr rfl hcub
      rw [hmap]
      have hsum_lin : ∀ s : Multiset ℂ,
          (s.map (fun r => -r ^ 2 - 2 * r)).sum = -(s.map (fun r => r ^ 2)).sum - 2 * s.sum := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]; ring
      rw [hsum_lin, hp1, hp2]; norm_num
    rw [eig_multiset_trace_pow hR_spec 3, hR_eq]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.insert_eq_cons, hfk_p3]
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
    have hnegI3 : (-Complex.I) ^ 3 = Complex.I := by linear_combination -Complex.I * Complex.I_sq
    rw [hI3, hnegI3]
    norm_num
  -- Step 2: Combinatorial trace `Tr(A^3) = 264 - |B|` where `B = {u | A u (o⁻¹ u) = 1}`
  let B : Finset (V 6 2) := Finset.univ.filter fun u => G.A u (G.oPerm.symm u) = 1
  have hB_card : B.card = 24 := by
    have hmat : G.A_int ^ 3 - 1 = J_int 6 2 * G.A_int - J_int 6 2 + G.P_int - G.P_int * G.A_int := by
      have h1 := G.sum_A_int_pow
      have hmul := congrArg (· * G.A_int) h1
      have h2 : (∑ l ∈ Finset.range 3, G.A_int ^ l) * G.A_int - ∑ l ∈ Finset.range 3, G.A_int ^ l =
          G.A_int ^ 3 - 1 := by
        simp [Finset.sum_range_succ, pow_succ, add_mul]
        abel
      rw [← h2, hmul, h1, sub_mul]; abel
    have hdiag : ∀ u : V 6 2, (G.A_int ^ 3) u u = (6 : ℤ) - (G.A (G.o u) u : ℤ) := by
      intro u
      have he := congrFun (congrFun hmat u) u
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at he
      rw [G.J_mul_A_int, G.PA_entry, G.diregular u] at he
      simp only [J_int, P_int, Matrix.of_apply, if_neg (G.o_ne_self u).symm] at he
      push_cast at he
      linarith
    have htr_int : (G.A_int ^ 3).trace = 264 - (B.card : ℤ) := by
      have hsumB : ∑ u : V 6 2, G.A (G.o u) u = B.card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro u _
        have hAeq : G.A (G.o u) u = G.A u (G.oPerm.symm u) := by
          have := G.A_o_o u (G.oPerm.symm u)
          rwa [show G.o (G.oPerm.symm u) = u from G.oPerm.apply_symm_apply u] at this
        rw [hAeq]
        have hle := G.entry_le_one u (G.oPerm.symm u)
        by_cases h1 : G.A u (G.oPerm.symm u) = 1
        · simp [h1]
        · simp [h1]; omega
      simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_sum, hsumB]
      have hM : moore 6 2 + 1 = 44 := by unfold moore; decide
      rw [hM]; norm_num
    have htr_C : (G.A_C ^ 3).trace = ((G.A_int ^ 3).trace : ℂ) := by
      rw [Matrix.trace, Matrix.trace, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Matrix.diag, G.A_C_pow, G.A_int_pow, Matrix.map_apply, Int.cast_natCast]
    rw [htr_C, htr_int] at htr3_eig
    have hcast : ((264 : ℤ) - (B.card : ℤ)) = 240 := by
      exact Int.cast_injective (α := ℂ) (by simpa using htr3_eig)
    omega
  -- Step 3: For `u, v ∈ B` with `u → v`, we MUST have `v = o⁻¹ u`!
  have hB_out_uniq : ∀ u ∈ B, ∀ v ∈ B, G.A u v = 1 → v = G.oPerm.symm u := by
    intro u hu v hv huv
    have hu1 : G.A u (G.oPerm.symm u) = 1 := (Finset.mem_filter.mp hu).2
    have hv1 : G.A v (G.oPerm.symm v) = 1 := (Finset.mem_filter.mp hv).2
    by_contra hne
    have hauto : G.A (G.oPerm.symm u) (G.oPerm.symm v) = 1 := by
      rw [G.A_oPerm_symm]; exact huv
    have hge2 : 2 ≤ (G.A ^ 2) u (G.oPerm.symm v) := by
      rw [sq, Matrix.mul_apply]
      calc 2 = G.A u v * G.A v (G.oPerm.symm v) +
                G.A u (G.oPerm.symm u) * G.A (G.oPerm.symm u) (G.oPerm.symm v) := by
              rw [huv, hv1, hu1, hauto]
        _ = ∑ x ∈ ({v, G.oPerm.symm u} : Finset (V 6 2)), G.A u x * G.A x (G.oPerm.symm v) :=
              (Finset.sum_pair (f := fun x => G.A u x * G.A x (G.oPerm.symm v)) hne).symm
        _ ≤ ∑ x : V 6 2, G.A u x * G.A x (G.oPerm.symm v) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hle1 := G.pow_le_one (l := 2) le_rfl u (G.oPerm.symm v)
    omega
  -- `B` is closed under `oPerm` and `oPerm.symm`, so every `v ∈ B` has `inN v ∩ B = {o v}` (card 1)!
  have hB_o_mem : ∀ v ∈ B, G.o v ∈ B := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinv : G.oPerm.symm (G.o v) = v := G.oPerm.symm_apply_apply v
    rw [hinv]
    have h1 := G.A_o_o v (G.oPerm.symm v)
    rw [show G.o (G.oPerm.symm v) = v from G.oPerm.apply_symm_apply v] at h1
    rw [h1]; exact hv.2
  have hB_in_Bc : ∀ v ∈ B, (G.inN v \ B).card = 5 := by
    intro v hv
    have hinter : G.inN v ∩ B = {G.o v} := by
      ext u
      simp only [Finset.mem_inter, G.mem_inN_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨huv, huB⟩
        have heq := hB_out_uniq u huB v hv huv
        calc u = G.oPerm (G.oPerm.symm u) := (G.oPerm.apply_symm_apply u).symm
          _ = G.o v := by rw [← heq]; rfl
      · rintro rfl
        have hoB := hB_o_mem v hv
        have hinv : G.oPerm.symm (G.o v) = v := G.oPerm.symm_apply_apply v
        exact ⟨by have := (Finset.mem_filter.mp hoB).2; rwa [hinv] at this, hoB⟩
    have hadd := Finset.card_sdiff_add_card_inter (G.inN v) B
    rw [G.card_inN v, hinter, Finset.card_singleton] at hadd
    omega
  -- Double count arcs `Bᶜ → B`: `|Bᶜ| = 20`, total arcs `= 24 * 5 = 120`, so EVERY `u ∈ Bᶜ` has `outN u ⊆ B`!
  let Bc : Finset (V 6 2) := Finset.univ \ B
  have hBc_card : Bc.card = 20 := by
    have hM : (Finset.univ : Finset (V 6 2)).card = 44 := by
      rw [Finset.card_univ, Fintype.card_fin]; unfold moore; decide
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ B)
    rw [hM, hB_card] at h
    exact h
  have hsum_cross : ∑ u ∈ Bc, (G.outN u ∩ B).card = 120 := by
    have h1 : ∀ u ∈ Bc, (G.outN u ∩ B).card = ∑ v ∈ B, G.A u v := by
      intro u _
      have hfilt : G.outN u ∩ B = B.filter (fun v => G.A u v = 1) := by
        ext v; simp [G.mem_outN_iff, and_comm]
      rw [hfilt, Finset.card_filter]
      apply Finset.sum_congr rfl; intro v _
      have hle := G.entry_le_one u v
      by_cases h : G.A u v = 1
      · simp [h]
      · simp [h]; omega
    have h2 : ∀ v ∈ B, (G.inN v \ B).card = ∑ u ∈ Bc, G.A u v := by
      intro v _
      have hfilt : G.inN v \ B = Bc.filter (fun u => G.A u v = 1) := by
        ext u; simp [Bc, G.mem_inN_iff, and_comm]
      rw [hfilt, Finset.card_filter]
      apply Finset.sum_congr rfl; intro u _
      have hle := G.entry_le_one u v
      by_cases h : G.A u v = 1
      · simp [h]
      · simp [h]; omega
    calc ∑ u ∈ Bc, (G.outN u ∩ B).card
        = ∑ u ∈ Bc, ∑ v ∈ B, G.A u v := Finset.sum_congr rfl h1
      _ = ∑ v ∈ B, ∑ u ∈ Bc, G.A u v := Finset.sum_comm
      _ = ∑ v ∈ B, (G.inN v \ B).card := (Finset.sum_congr rfl h2).symm
      _ = ∑ _v ∈ B, 5 := Finset.sum_congr rfl hB_in_Bc
      _ = 120 := by rw [Finset.sum_const, hB_card]; norm_num
  have hBc_out_sub : ∀ u ∈ Bc, G.outN u ⊆ B := by
    intro u hu
    have hle_all : ∀ x ∈ Bc, (G.outN x ∩ B).card ≤ 6 := fun x _ =>
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq (G.card_outN x))
    have hcard6 : (G.outN u ∩ B).card = 6 := by
      by_contra hne
      have hlt : (G.outN u ∩ B).card < 6 := lt_of_le_of_ne (hle_all u hu) hne
      have hstrict := Finset.sum_lt_sum hle_all ⟨u, hu, hlt⟩
      rw [hsum_cross, Finset.sum_const, hBc_card] at hstrict
      norm_num at hstrict
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [G.card_outN u, hcard6])
    rw [← heq]; exact Finset.inter_subset_right
  -- Pick any `u₀ ∈ Bc`: at most `6 + 6 = 12` vertices of `B` are reachable in `≤ 2` steps, contradicting `≥ 23`!
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [hBc_card]; omega)
  have hu₀_notB : u₀ ∉ B := (Finset.mem_sdiff.mp hu₀).2
  let Reach : Finset (V 6 2) := G.outN u₀ ∪ (G.outN u₀).image G.oPerm.symm
  have hReach_card : Reach.card ≤ 12 := by
    calc Reach.card ≤ (G.outN u₀).card + ((G.outN u₀).image G.oPerm.symm).card :=
          Finset.card_union_le _ _
      _ ≤ (G.outN u₀).card + (G.outN u₀).card := Nat.add_le_add_left Finset.card_image_le _
      _ = 12 := by rw [G.card_outN u₀]
  have hB_erase_sub : B.erase (G.o u₀) ⊆ Reach := by
    intro w hw
    have hw_ne_o : w ≠ G.o u₀ := (Finset.mem_erase.mp hw).1
    have hwB : w ∈ B := (Finset.mem_erase.mp hw).2
    have hws : G.walkSum u₀ w = 1 := by rw [G.walkSum_eq_ite, if_neg hw_ne_o]
    have hne_u0 : u₀ ≠ w := fun h => hu₀_notB (h ▸ hwB)
    unfold walkSum at hws
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Matrix.one_apply, if_neg hne_u0] at hws
    by_cases h1 : G.A u₀ w = 1
    · exact Finset.mem_union_left _ ((G.mem_outN_iff u₀ w).mpr h1)
    · have hle1 := G.entry_le_one u₀ w
      have hA2 : (G.A ^ 2) u₀ w = 1 := by omega
      rw [sq, Matrix.mul_apply] at hA2
      have hex_x : ∃ x : V 6 2, G.A u₀ x = 1 ∧ G.A x w = 1 := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ x : V 6 2, G.A u₀ x * G.A x w = 0 := by
          apply Finset.sum_eq_zero; intro x _
          have ha := G.entry_le_one u₀ x; have hb := G.entry_le_one x w
          by_cases hx : G.A u₀ x = 1
          · have : G.A x w = 0 := by have := hnone x hx; omega
            rw [this, mul_zero]
          · have : G.A u₀ x = 0 := by omega
            rw [this, zero_mul]
        exact absurd (h0.symm.trans hA2) (by decide)
      obtain ⟨x, hux, hxw⟩ := hex_x
      have hx_out : x ∈ G.outN u₀ := (G.mem_outN_iff u₀ x).mpr hux
      have hxB : x ∈ B := hBc_out_sub u₀ hu₀ hx_out
      have hw_eq : w = G.oPerm.symm x := hB_out_uniq x hxB w hwB hxw
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx_out, hw_eq.symm⟩)
  have h23 : 23 ≤ (B.erase (G.o u₀)).card := by
    have := Finset.card_erase_le (a := G.o u₀) (s := B)
    by_cases hmem : G.o u₀ ∈ B
    · have := Finset.card_erase_add_one hmem; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  have hle12 : (B.erase (G.o u₀)).card ≤ 12 := le_trans (Finset.card_le_card hB_erase_sub) hReach_card
  omega

private lemma k2_regular_arith : ∀ (d0 a0 ω0 : ℕ),
    2 ≤ d0 → d0 ≤ 7 → 1 ≤ a0 → a0 ≤ d0 → 2 ≤ ω0 →
    d0 ^ 2 + d0 + 2 = ω0 * (1 + 2 * a0) → 2 ∣ ω0 →
    d0 ^ 2 - d0 + 1 ≤ (1 + 2 * a0) + 2 * (if 4 ∣ ω0 then 1 + 2 * a0 else 0) →
    (d0 = 3 ∧ a0 = 3 ∧ ω0 = 2) ∨ (d0 = 6 ∧ a0 = 5 ∧ ω0 = 4) := by
  intro d0 a0 ω0 hd0l hd0u ha0l ha0u hω0 hNeq h2d hbd
  have hω_le : ω0 ≤ 58 := by nlinarith only [hd0u, ha0l, hNeq]
  have hdec : ∀ d1 ∈ Finset.Icc 2 7, ∀ a1 ∈ Finset.Icc 1 d1, ∀ ω1 ∈ Finset.Icc 2 58,
      d1 ^ 2 + d1 + 2 = ω1 * (1 + 2 * a1) → 2 ∣ ω1 →
      d1 ^ 2 - d1 + 1 ≤ (1 + 2 * a1) + 2 * (if 4 ∣ ω1 then 1 + 2 * a1 else 0) →
      (d1 = 3 ∧ a1 = 3 ∧ ω1 = 2) ∨ (d1 = 6 ∧ a1 = 5 ∧ ω1 = 4) := by decide
  exact hdec d0 (Finset.mem_Icc.mpr ⟨hd0l, hd0u⟩) a0 (Finset.mem_Icc.mpr ⟨ha0l, ha0u⟩)
    ω0 (Finset.mem_Icc.mpr ⟨hω0, hω_le⟩) hNeq h2d hbd

private lemma k2_typeA_arith : ∀ (d0 a0 t0 : ℕ),
    2 ≤ d0 → d0 ≤ 7 → 1 ≤ a0 → a0 ≤ d0 →
    2 ≤ t0 → t0 ≤ d0 - 1 → t0 ∣ (d0 - 1) → d0 ^ 2 + d0 + 2 = 4 + 8 * a0 * t0 →
    d0 ^ 2 - d0 + 1 ≤ 3 * (1 + 2 * a0) → False := by
  intro d0 a0 t0 hd0l hd0u ha0l ha0u ht0l ht0u htd0 hNeq hbd
  have hdec : ∀ d1 ∈ Finset.Icc 2 7, ∀ a1 ∈ Finset.Icc 1 d1, ∀ t1 ∈ Finset.Icc 2 (d1 - 1),
      t1 ∣ (d1 - 1) → d1 ^ 2 + d1 + 2 = 4 + 8 * a1 * t1 →
      d1 ^ 2 - d1 + 1 ≤ 3 * (1 + 2 * a1) → False := by decide
  exact hdec d0 (Finset.mem_Icc.mpr ⟨hd0l, hd0u⟩) a0 (Finset.mem_Icc.mpr ⟨ha0l, ha0u⟩)
    t0 (Finset.mem_Icc.mpr ⟨ht0l, ht0u⟩) htd0 hNeq hbd

private lemma k2_typeB1_arith : ∀ (d0 a0 t0 : ℕ),
    2 ≤ d0 → d0 ≤ 7 → 1 ≤ a0 → a0 ≤ d0 →
    2 ≤ t0 → t0 ≤ d0 → t0 ∣ d0 → d0 ^ 2 + d0 + 2 = 2 + 4 * a0 * t0 →
    d0 ^ 2 - d0 + 1 ≤ (1 + 2 * a0) + 2 * (if 2 ∣ t0 then 2 * a0 else 0) → False := by
  intro d0 a0 t0 hd0l hd0u ha0l ha0u ht0l ht0u htd0 hNeq hbd
  have hdec : ∀ d1 ∈ Finset.Icc 2 7, ∀ a1 ∈ Finset.Icc 1 d1, ∀ t1 ∈ Finset.Icc 2 d1,
      t1 ∣ d1 → d1 ^ 2 + d1 + 2 = 2 + 4 * a1 * t1 →
      d1 ^ 2 - d1 + 1 ≤ (1 + 2 * a1) + 2 * (if 2 ∣ t1 then 2 * a1 else 0) → False := by decide
  exact hdec d0 (Finset.mem_Icc.mpr ⟨hd0l, hd0u⟩) a0 (Finset.mem_Icc.mpr ⟨ha0l, ha0u⟩)
    t0 (Finset.mem_Icc.mpr ⟨ht0l, ht0u⟩) htd0 hNeq hbd

/-- Eliminates any minimal-`d` `ExcessOne d 2`. -/
private theorem no_minimal_excessOne_k2 {d : ℕ} (G : ExcessOne d 2)
    (hmin : ∀ d' : ℕ, 2 ≤ d' → d' < d → IsEmpty (ExcessOne d' 2)) : False := by
  obtain ⟨Q_rem, hQ_mon, hQ_deg, hQ_char, hQ_spec, hmE, hmw, hm4⟩ := G.exists_Q_rem_spectrum
  obtain ⟨a₁, a₂, c_fk, b₁, b₂, Prest, hPrest_mon, hQ_eq, hacc, ha_sum, hcfk, hb_sum⟩ :=
    k2_factor_accounting Q_rem.natDegree Q_rem rfl hQ_mon hQ_spec
  rw [hmE] at ha_sum
  rw [hmw] at hcfk
  rw [hm4] at hb_sum
  -- Compute `(Q_rem.map (algebraMap ℚ ℂ)).roots.sum = -d` from `Tr(A) = 0`!
  obtain ⟨R, _, hR_spec⟩ := exists_eig_multiset G.A_C
  have hAC_char : G.A_C.charpoly = (X - Polynomial.C (d : ℂ)) * Q_rem.map (algebraMap ℚ ℂ) := by
    rw [G.A_C_eq_map_Q, Matrix.charpoly_map, hQ_char, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    simp
  have hR_eq : R = (d : ℂ) ::ₘ (Q_rem.map (algebraMap ℚ ℂ)).roots := by
    have h1 := eig_multiset_roots_eq hR_spec X
    simp only [Polynomial.aeval_X, Polynomial.eval_X, Multiset.map_id'] at h1
    rw [hAC_char, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (hQ_mon.map _).ne_zero),
      Polynomial.roots_X_sub_C] at h1
    simpa [Multiset.singleton_add] using h1.symm
  have htr1 : G.A_C.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, A_C, Matrix.map_apply]
    apply Finset.sum_eq_zero; intro u _; simp [G.diag_zero u]
  have hQ_sum : (Q_rem.map (algebraMap ℚ ℂ)).roots.sum = -(d : ℂ) := by
    have h1 := eig_multiset_trace_pow hR_spec 1
    rw [pow_one, htr1, hR_eq] at h1
    simp only [Multiset.map_cons, Multiset.sum_cons, pow_one, Multiset.map_id'] at h1
    linear_combination -h1
  have hmoore2 : moore d 2 = d ^ 2 + d + 1 := by
    unfold moore; simp [Finset.sum_range_succ]; ring
  rw [hQ_sum, hQ_deg, hmoore2] at hacc
  -- Cast `hacc` to `ℤ`: `d^2 - d + 1 = (a₁ - a₂) + 2 * (b₁ - b₂)`!
  have hacc_int : (d : ℤ) ^ 2 - (d : ℤ) + 1 =
      ((a₁ : ℤ) - (a₂ : ℤ)) + 2 * ((b₁ : ℤ) - (b₂ : ℤ)) := by
    apply Int.cast_injective (α := ℂ)
    push_cast at hacc ⊢
    linear_combination hacc
  have hmE_odd : G.mEven % 2 = 1 := by
    have hdiv2 : 2 ∣ (d : ℤ) * ((d : ℤ) - 1) := by
      rcases Int.even_or_odd (d : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * ((d : ℤ) - 1), by rw [hr]; ring⟩
      · exact ⟨(d : ℤ) * r, by rw [hr]; ring⟩
    rcases hdiv2 with ⟨q, hq⟩
    have hrew : (d : ℤ) ^ 2 - (d : ℤ) + 1 = 2 * q + 1 := by linear_combination hq
    omega
  have hd_bd : d ^ 2 - d + 1 ≤ G.mEven + 2 * G.mFour := by
    have h1 : (d : ℤ) ^ 2 - (d : ℤ) + 1 ≤ (G.mEven : ℤ) + 2 * (G.mFour : ℤ) := by omega
    have hle : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
    have h2 : ((d ^ 2 - d + 1 : ℕ) : ℤ) = (d : ℤ) ^ 2 - (d : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    omega
  have hd_le7 : d ≤ 7 := by
    have h1 : G.mEven ≤ G.numOrbits := G.mEven_le_numOrbits
    have h2 : G.mFour ≤ G.mEven := G.mFour_le_mEven
    have h3 : G.numOrbits = 1 + G.aParam * 2 := G.numOrbits_eq
    have h4 : G.aParam ≤ d := G.aParam_le_d
    have hbd3 : d ^ 2 - d + 1 ≤ 3 * (1 + 2 * d) := by omega
    by_contra hgt
    have h8 : 8 ≤ d := by omega
    have hsq : 3 * (1 + 2 * d) + d < d ^ 2 + 1 := by nlinarith only [h8]
    omega
  have hd2 := G.hd
  have ha1 := G.aParam_pos
  have ha_le := G.aParam_le_d
  have hclass := G.minimal_orbit_classification hmin
  set a := G.aParam with ha_def
  -- Apply the 4-case minimal classification (Type B2 impossible since `2 % 2 = 0`)!
  rcases hclass with ⟨ω, hω2, hall_ω, hN⟩ | ⟨i₀, t, ht2, htd, hi₀, hall_t, hN⟩ |
      ⟨i₀, t, ht2, htd, hi₀, hall_t, hN⟩ | ⟨hodd, _⟩
  · -- Outlier-Regular: `moore d 2 + 1 = ω * (1 + 2a)`
    have hN' : d ^ 2 + d + 2 = ω * (1 + 2 * a) := by rw [hmoore2] at hN; linarith
    have hmE_eq : G.mEven = if 2 ∣ ω then 1 + 2 * a else 0 := by
      unfold mEven
      by_cases h2 : 2 ∣ ω
      · rw [if_pos h2]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 2 ∣ G.orbSize i) = Finset.univ := by
          ext i; simp [hall_ω i, h2]
        rw [hf, Finset.card_univ, Fintype.card_fin, G.numOrbits_eq]; ring
      · rw [if_neg h2]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 2 ∣ G.orbSize i) = ∅ := by
          ext i; simp [hall_ω i, h2]
        rw [hf, Finset.card_empty]
    have hm4_eq : G.mFour = if 4 ∣ ω then 1 + 2 * a else 0 := by
      unfold mFour
      by_cases h4 : 4 ∣ ω
      · rw [if_pos h4]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 4 ∣ G.orbSize i) = Finset.univ := by
          ext i; simp [hall_ω i, h4]
        rw [hf, Finset.card_univ, Fintype.card_fin, G.numOrbits_eq]; ring
      · rw [if_neg h4]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 4 ∣ G.orbSize i) = ∅ := by
          ext i; simp [hall_ω i, h4]
        rw [hf, Finset.card_empty]
    have h2ω : 2 ∣ ω := by
      by_contra hnot
      rw [hmE_eq, if_neg hnot] at hmE_odd
      omega
    rw [hmE_eq, if_pos h2ω, hm4_eq] at hd_bd
    rcases k2_regular_arith d a ω hd2 hd_le7 ha1 ha_le hω2 hN' h2ω hd_bd with
      ⟨rfl, ha3, rfl⟩ | ⟨rfl, ha5, rfl⟩
    · exact no_d3_k2_omega2 G (by rw [← ha_def]; exact ha3) hall_ω
    · -- Survivor 2: `d = 6, a = 5, ω = 4`, force `a₁ = 10, a₂ = 1, b₁ = 11, b₂ = 0, c_fk = 5, Prest = 1`!
      have ha5' : G.aParam = 5 := by rw [← ha_def]; exact ha5
      have hw11 : G.numOrbits = 11 := by rw [G.numOrbits_eq, ha5']
      have hmE11 : G.mEven = 11 := by rw [hmE_eq, if_pos (by decide : 2 ∣ 4), ha5]
      have hm411 : G.mFour = 11 := by rw [hm4_eq, if_pos (by decide : 4 ∣ 4), ha5]
      have hcfk5 : c_fk = 5 := by omega
      have ha1_10 : a₁ = 10 := by omega
      have ha2_1 : a₂ = 1 := by omega
      have hb1_11 : b₁ = 11 := by omega
      have hb2_0 : b₂ = 0 := by omega
      have hPrest_deg : Prest.natDegree = 0 := by
        have hdeg_all := congrArg Polynomial.natDegree hQ_eq
        rw [ha1_10, ha2_1, hcfk5, hb1_11, hb2_0] at hdeg_all
        have hx1m : (X + 1 : ℚ[X]).Monic := by
          simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-1 : ℚ)
        have hx21m : (X ^ 2 + 1 : ℚ[X]).Monic := by
          rw [← cyclotomic_four_rat]; exact Polynomial.cyclotomic.monic 4 ℚ
        have h1m : (X ^ 10 * (X + 1) ^ 1 * (fk_Q 2) ^ 5 * (X ^ 2 + 1) ^ 11 * (X ^ 2 + 2 * X + 2) ^ 0 : ℚ[X]).Monic :=
          ((((Polynomial.monic_X.pow 10).mul (hx1m.pow 1)).mul ((fk_Q_monic (by omega)).pow 5)).mul
            (hx21m.pow 11)).mul (by simp [Polynomial.monic_one])
        rw [Polynomial.natDegree_mul h1m.ne_zero hPrest_mon.ne_zero] at hdeg_all
        have hd_lhs : (X ^ 10 * (X + 1) ^ 1 * (fk_Q 2) ^ 5 * (X ^ 2 + 1) ^ 11 * (X ^ 2 + 2 * X + 2) ^ 0 : ℚ[X]).natDegree = 43 := by
          simp only [pow_zero, mul_one, pow_one]
          rw [Polynomial.natDegree_mul (((Polynomial.monic_X.pow 10).mul hx1m).mul ((fk_Q_monic (by omega)).pow 5)).ne_zero (hx21m.pow 11).ne_zero,
            Polynomial.natDegree_mul ((Polynomial.monic_X.pow 10).mul hx1m).ne_zero ((fk_Q_monic (by omega)).pow 5).ne_zero,
            Polynomial.natDegree_mul (Polynomial.monic_X.pow 10).ne_zero hx1m.ne_zero,
            Polynomial.natDegree_X_pow,
            show (X + 1 : ℚ[X]).natDegree = 1 by simpa [sub_neg_eq_add] using Polynomial.natDegree_X_sub_C (-1 : ℚ),
            Polynomial.natDegree_pow, fk_Q_natDegree (by omega),
            Polynomial.natDegree_pow,
            show (X ^ 2 + 1 : ℚ[X]).natDegree = 2 by rw [← cyclotomic_four_rat, Polynomial.natDegree_cyclotomic]; decide]
        rw [hQ_deg, hmoore2, hd_lhs] at hdeg_all
        omega
      have hPrest1 : Prest = 1 := by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hPrest_deg
        have hlc := hPrest_mon.leadingCoeff
        rw [Polynomial.leadingCoeff, hPrest_deg] at hlc
        rw [hC, hlc, map_one]
      have hQ_exact : G.A_Q.charpoly =
          (X - Polynomial.C 6) * (X ^ 10 * (X + 1) * (fk_Q 2) ^ 5 * (X ^ 2 + 1) ^ 11) := by
        rw [hQ_char, hQ_eq, ha1_10, ha2_1, hcfk5, hb1_11, hb2_0, hPrest1]
        simp
      exact no_d6_k2_omega4 G hQ_exact
  · -- Type A (`k + 2 = 4`): `d^2 + d + 2 = 4 + 2a * (4t)`, `2 ≤ t, t ∣ (d - 1)`
    have hN' : d ^ 2 + d + 2 = 4 + 8 * a * t := by rw [hmoore2] at hN; linarith
    have ht_le : t ≤ d - 1 := Nat.le_of_dvd (by omega) htd
    have hbdA : d ^ 2 - d + 1 ≤ 3 * (1 + 2 * a) := by
      have h1 : G.mEven ≤ G.numOrbits := G.mEven_le_numOrbits
      have h2 : G.mFour ≤ G.mEven := G.mFour_le_mEven
      have h3 : G.numOrbits = 1 + a * 2 := G.numOrbits_eq
      omega
    exact k2_typeA_arith d a t hd2 hd_le7 ha1 ha_le ht2 ht_le htd hN' hbdA
  · -- Type B1: `d^2 + d + 2 = 2 + 4 * a * t`, `2 ≤ t, t ∣ d`, and `mFour = if 2 ∣ t then 2 * a else 0`
    have hN' : d ^ 2 + d + 2 = 2 + 4 * a * t := by rw [hmoore2] at hN; linarith
    have ht_le : t ≤ d := Nat.le_of_dvd (by omega) htd
    have hmE_eq : G.mEven = 1 + 2 * a := by
      unfold mEven
      have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 2 ∣ G.orbSize i) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hi : i = i₀
        · subst hi; rw [hi₀]
        · rw [hall_t i hi]; exact dvd_mul_right 2 t
      rw [hf, Finset.card_univ, Fintype.card_fin, G.numOrbits_eq]; ring
    have hm4_eq : G.mFour = if 2 ∣ t then 2 * a else 0 := by
      unfold mFour
      by_cases h2t : 2 ∣ t
      · rw [if_pos h2t]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 4 ∣ G.orbSize i) = Finset.univ.erase i₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          by_cases hi : i = i₀
          · subst hi; rw [hi₀]; simp
          · rw [hall_t i hi]
            constructor
            · intro _; exact hi
            · intro _; rcases h2t with ⟨c, rfl⟩; exact ⟨c, by ring⟩
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, G.numOrbits_eq]
        omega
      · rw [if_neg h2t]
        have hf : (Finset.univ.filter fun i : Fin G.numOrbits => 4 ∣ G.orbSize i) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hi : i = i₀
          · subst hi; rw [hi₀]; decide
          · rw [hall_t i hi]; rintro ⟨c, hc⟩; exact h2t ⟨c, by omega⟩
        rw [hf, Finset.card_empty]
    rw [hmE_eq, hm4_eq] at hd_bd
    exact k2_typeB1_arith d a t hd2 hd_le7 ha1 ha_le ht2 ht_le htd hN' hd_bd
  · omega

/-- Complete elimination of `k = 2` for ALL `d ≥ 2`! -/
theorem no_excessOne_k2 {d : ℕ} (G : ExcessOne d 2) : False := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      exact no_minimal_excessOne_k2 G fun d' _ hd'lt => ⟨fun G' => ih d' hd'lt G'⟩

end EliminateKTwo

/-- Master non-existence theorem for ALL `d ≥ 2, k ≥ 2`! -/
theorem no_excessOne {d k : ℕ} (G : ExcessOne d k) : False := by
  have hk := G.hk
  by_cases hk2 : k = 2
  · subst hk2; exact no_excessOne_k2 G
  · by_cases hk3 : k = 3
    · subst hk3; exact no_excessOne_k3 G
    · exact no_excessOne_ge_four (by omega : 4 ≤ k) G

end ExcessOne

end ARX2109

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14488.main := by
  intro d k hd hk ⟨A, hdeg, hgeo⟩
  exact ARX2109.ExcessOne.no_excessOne ⟨hd, hk, A, hdeg, hgeo⟩
