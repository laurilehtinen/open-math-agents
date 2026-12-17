import OMAStatements.S_mo_497272
import Mathlib

namespace MO497272

open scoped Matrix BigOperators RealInnerProductSpace

lemma posSemidef_mul_transpose_self {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (X * Xᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro x
    have hEq : star x ⬝ᵥ (X * Xᵀ).mulVec x = ∑ j : Fin d, (Xᵀ.mulVec x j) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply]
      have h1 :
          ∑ i : Fin n, x i * ∑ k : Fin n, (∑ j : Fin d, X i j * X k j) * x k =
            ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin n, (x i * X i j) * (x k * X k j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        have hinner :
            ∀ k : Fin n,
              x i * ((∑ j : Fin d, X i j * X k j) * x k) =
                ∑ j : Fin d, (x i * X i j) * (x k * X k j) := by
          intro k
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hEq]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma mul_eq_zero_of_mul_mul_transpose_eq_zero {k n d : ℕ}
    {A : Matrix (Fin k) (Fin n) ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (h : A * (X * Xᵀ) = 0) : A * X = 0 := by
  have hM : (A * X) * (A * X)ᵀ = 0 := by
    calc
      (A * X) * (A * X)ᵀ = (A * (X * Xᵀ)) * Aᵀ := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (0 : Matrix (Fin k) (Fin n) ℝ) * Aᵀ := by rw [h]
      _ = 0 := Matrix.zero_mul _
  ext i j
  have hdiag : ((A * X) * (A * X)ᵀ) i i = 0 := by rw [hM]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ c : Fin d, ((A * X) i c) ^ 2 = 0 := by
    simpa [Matrix.transpose_apply, sq] using hdiag
  have hsq : ((A * X) i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg ((A * X) i c))).mp hsum j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hsq

lemma det_submatrix_mul_det_submatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (I J : Fin d → Fin n) :
    (X.submatrix I id).det * (X.submatrix J id).det = ((X * Xᵀ).submatrix I J).det := by
  have hmul : X.submatrix I id * (X.submatrix J id)ᵀ = (X * Xᵀ).submatrix I J := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [← hmul, Matrix.det_mul, Matrix.det_transpose]

lemma exists_gram_factorization {n d : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (hr : G.rank ≤ d) :
    ∃ X : Matrix (Fin n) (Fin d) ℝ, X * Xᵀ = G := by
  classical
  let hH := hG.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let eig : Fin n → ℝ := hH.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    have h1 := hH.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hspec : G = U * Matrix.diagonal eig * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hD : Matrix.diagonal eig = Uᵀ * G * U := by
    rw [hspec]
    calc
      Matrix.diagonal eig = 1 * Matrix.diagonal eig * 1 := by simp
      _ = (Uᵀ * U) * Matrix.diagonal eig * (Uᵀ * U) := by rw [hUtU]
      _ = Uᵀ * (U * Matrix.diagonal eig * Uᵀ) * U := by simp [Matrix.mul_assoc]
  have hrankD : (Matrix.diagonal eig).rank = G.rank := by
    apply le_antisymm
    · rw [hD]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [hspec]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hcard : Fintype.card { i : Fin n // eig i ≠ 0 } ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← Matrix.rank_diagonal eig, hrankD]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun a b =>
    if h : ∃ i : { i : Fin n // eig i ≠ 0 }, e i = b then
      Real.sqrt (eig h.choose.1) * U a h.choose.1
    else 0
  refine ⟨X, ?_⟩
  ext a c
  rw [Matrix.mul_apply]
  have hX_img : ∀ i : { i : Fin n // eig i ≠ 0 }, ∀ r : Fin n,
      X r (e i) = Real.sqrt (eig i.1) * U r i.1 := by
    intro i r
    have hex : ∃ j : { j : Fin n // eig j ≠ 0 }, e j = e i := ⟨i, rfl⟩
    simp only [X, Matrix.of_apply, dif_pos hex]
    have hch : hex.choose = i := e.injective hex.choose_spec
    rw [hch]
  have hsum_img :
      ∑ b : Fin d, X a b * Xᵀ b c =
        ∑ b ∈ Finset.univ.image e, X a b * X c b := by
    simp only [Matrix.transpose_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro b _ hb
    have hne : ¬ ∃ i : { i : Fin n // eig i ≠ 0 }, e i = b := by
      rintro ⟨i, rfl⟩
      exact hb (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hXa : X a b = 0 := by simp only [X, Matrix.of_apply, dif_neg hne]
    rw [hXa, zero_mul]
  rw [hsum_img, Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
  have hterm : ∀ i : { i : Fin n // eig i ≠ 0 },
      X a (e i) * X c (e i) = U a i.1 * eig i.1 * U c i.1 := by
    intro i
    rw [hX_img i a, hX_img i c]
    have hnn : 0 ≤ eig i.1 := hG.eigenvalues_nonneg i.1
    calc
      Real.sqrt (eig i.1) * U a i.1 * (Real.sqrt (eig i.1) * U c i.1)
          = U a i.1 * (Real.sqrt (eig i.1) * Real.sqrt (eig i.1)) * U c i.1 := by ring
      _ = U a i.1 * eig i.1 * U c i.1 := by rw [Real.mul_self_sqrt hnn]
  simp_rw [hterm]
  have hsub :
      ∑ i : { i : Fin n // eig i ≠ 0 }, U a i.1 * eig i.1 * U c i.1 =
        ∑ i : Fin n, U a i * eig i * U c i := by
    trans ∑ i ∈ Finset.univ.filter (fun i : Fin n => eig i ≠ 0), U a i * eig i * U c i
    · refine Finset.sum_bij (fun (i : { i : Fin n // eig i ≠ 0 }) _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; simp [i.2]
      · intro i₁ _ i₂ _ h12; exact Subtype.ext h12
      · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro i _; rfl
    · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      have hzero : eig i = 0 := by simpa using hi
      simp [hzero]
  rw [hsub, hspec]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]

lemma det_submatrix_eq_zero_of_rank_lt {n d : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hr : G.rank < d) (I J : Fin d → Fin n) :
    (G.submatrix I J).det = 0 := by
  by_contra hne
  have hu : IsUnit (G.submatrix I J) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
  obtain ⟨B, hB⟩ := hu.exists_left_inv
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).rank = d := by
    simp
  have hle : d ≤ G.rank := by
    calc
      d = (1 : Matrix (Fin d) (Fin d) ℝ).rank := h1.symm
      _ = (B * G.submatrix I J).rank := by rw [hB]
      _ ≤ (G.submatrix I J).rank := Matrix.rank_mul_le_right _ _
      _ ≤ G.rank := Matrix.rank_submatrix_le _ _ _
  omega

lemma exists_det_submatrix_ne_zero_of_rank_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hr : X.rank = d) :
    ∃ I : Fin d → Fin n, (X.submatrix I id).det ≠ 0 := by
  classical
  have hrt : Xᵀ.rank = d := by rw [Matrix.rank_transpose, hr]
  have hfin : Module.finrank ℝ (LinearMap.range Xᵀ.mulVecLin) =
      Module.finrank ℝ (Fin d → ℝ) := by
    rw [Matrix.rank] at hrt
    simpa [Module.finrank_pi] using hrt
  have htop : LinearMap.range Xᵀ.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  have hspan : Submodule.span ℝ (Set.range fun i : Fin n => X i) = ⊤ := by
    rw [eq_top_iff, ← htop]
    rintro _ ⟨v, rfl⟩
    have hv : Xᵀ.mulVecLin v = ∑ i : Fin n, v i • X i := by
      ext j
      simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun i : Fin n => X i)
  rw [hspan] at hs_span
  let b : Module.Basis s ℝ (Fin d → ℝ) :=
    Module.Basis.mk hs_li (by simpa [Subtype.range_coe_subtype] using le_of_eq hs_span.symm)
  have _ : Fintype s := Set.fintypeSubset (Set.range fun i : Fin n => X i) hs_sub
  have hcards : Fintype.card s = d := by
    have h1 := Module.finrank_eq_card_basis b
    simpa [Module.finrank_pi] using h1.symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcards).symm
  let I : Fin d → Fin n := fun a => (hs_sub (e a).2).choose
  have hXI : ∀ a : Fin d, X (I a) = (e a).1 := fun a => (hs_sub (e a).2).choose_spec
  refine ⟨I, ?_⟩
  let M : Matrix (Fin d) (Fin d) ℝ := X.submatrix I id
  have hli : LinearIndependent ℝ (fun a : Fin d => M a) := by
    have hfun : (fun a : Fin d => M a) = (fun a : Fin d => (e a).1) := by
      ext a j
      exact congrFun (hXI a) j
    rw [hfun]
    exact hs_li.comp e e.injective
  have hlin_inj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcomb : ∑ a : Fin d, v a • M a = 0 := by
      ext j
      have hvj := congrFun hv j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct] using hvj
    have hv0 := (Fintype.linearIndependent_iff.mp hli) v hcomb
    exact funext hv0
  have hlin_bij : Function.Bijective Mᵀ.mulVecLin :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let fEquiv := LinearEquiv.ofBijective Mᵀ.mulVecLin hlin_bij
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a j => fEquiv.symm (Pi.single j 1) a
  have hright : Mᵀ * B = 1 := by
    ext i j
    have hmul : (Mᵀ * B) i j = (Mᵀ.mulVecLin (fEquiv.symm (Pi.single j 1))) i := by
      simp [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
    rw [hmul]
    change (fEquiv (fEquiv.symm (Pi.single j 1))) i = (1 : Matrix (Fin d) (Fin d) ℝ) i j
    rw [fEquiv.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply]
  have hdetT : Mᵀ.det ≠ 0 := by
    intro h0
    have h1 : (Mᵀ * B).det = (1 : Matrix (Fin d) (Fin d) ℝ).det := congrArg Matrix.det hright
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [Matrix.det_transpose] at hdetT
  exact hdetT

lemma exists_orthogonal_mul_eq_of_mul_transpose_eq {n d : ℕ}
    {X Y : Matrix (Fin n) (Fin d) ℝ} (h : X * Xᵀ = Y * Yᵀ) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (Q.det = 1 ∨ Q.det = -1) ∧ X * Q = Y := by
  let iso := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i => iso (X i)
  let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i => iso (Y i)
  have hinner : ∀ i j : Fin n, ⟪v i, v j⟫ = ⟪w i, w j⟫ := by
    intro i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
    have hv : ⟪v i, v j⟫ = ∑ c : Fin d, X i c * X j c := by
      simp [v, iso, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hw : ⟪w i, w j⟫ = ∑ c : Fin d, Y i c * Y j c := by
      simp [w, iso, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hv, hw, hij]
  let L₁ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun c => ∑ i : Fin n, c i • v i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  let L₂ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun c => ∑ i : Fin n, c i • w i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  have hnorm : ∀ c : Fin n → ℝ, ‖L₂ c‖ = ‖L₁ c‖ := by
    intro c
    have hsq : ‖L₂ c‖ ^ 2 = ‖L₁ c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hinner]
    nlinarith [norm_nonneg (L₁ c), norm_nonneg (L₂ c)]
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hnorm, hc, norm_zero]
  let f₀_lin : LinearMap.range L₁ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Submodule.liftQ (LinearMap.ker L₁) L₂ hker).comp L₁.quotKerEquivRange.symm.toLinearMap
  have hf₀_apply : ∀ c : Fin n → ℝ, f₀_lin ⟨L₁ c, ⟨c, rfl⟩⟩ = L₂ c := by
    intro c
    have hq : L₁.quotKerEquivRange.symm ⟨L₁ c, ⟨c, rfl⟩⟩ = Submodule.Quotient.mk c := by
      apply L₁.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rfl
    simp [f₀_lin, hq]
  let f₀ : LinearMap.range L₁ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := f₀_lin
      norm_map' := by
        rintro ⟨_, c, rfl⟩
        rw [hf₀_apply c]
        exact hnorm c }
  let U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := f₀.extend
  have hUv : ∀ i : Fin n, U (v i) = w i := by
    intro i
    have h1 : L₁ (Pi.single i 1) = v i := by
      simp [L₁, Pi.single_apply]
    have h2 : L₂ (Pi.single i 1) = w i := by
      simp [L₂, Pi.single_apply]
    have hmem : v i ∈ LinearMap.range L₁ := ⟨Pi.single i 1, h1⟩
    have hex := LinearIsometry.extend_apply f₀ ⟨v i, hmem⟩
    change U (v i) = f₀ ⟨v i, hmem⟩ at hex
    rw [hex]
    have hsub : (⟨v i, hmem⟩ : LinearMap.range L₁) = ⟨L₁ (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ :=
      Subtype.ext h1.symm
    rw [hsub]
    change f₀_lin ⟨L₁ (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩ = w i
    rw [hf₀_apply, h2]
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a b => (U (iso (Pi.single a 1))).ofLp b
  have hQQt : Q * Qᵀ = 1 := by
    ext a a'
    rw [Matrix.mul_apply]
    have hUin : ⟪U (iso (Pi.single a 1)), U (iso (Pi.single a' 1))⟫ =
        ⟪iso (Pi.single a 1), iso (Pi.single a' 1)⟫ := U.inner_map_map _ _
    have hL : ∑ b : Fin d, Q a b * Qᵀ b a' =
        ⟪U (iso (Pi.single a 1)), U (iso (Pi.single a' 1))⟫ := by
      simp only [Q, Matrix.of_apply, Matrix.transpose_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hR : ⟪iso (Pi.single a 1), iso (Pi.single a' 1)⟫ = (1 : Matrix (Fin d) (Fin d) ℝ) a a' := by
      simp [iso, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hL, hUin, hR]
  have hdet_sq : Q.det * Q.det = 1 := by
    calc
      Q.det * Q.det = Q.det * Qᵀ.det := by rw [Matrix.det_transpose]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = 1 := by rw [hQQt, Matrix.det_one]
  have hdet : Q.det = 1 ∨ Q.det = -1 := by
    have hfac : (Q.det - 1) * (Q.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hQtQ : Qᵀ * Q = 1 := by
    have hdet_ne : Q.det ≠ 0 := by rcases hdet with h1 | h1 <;> linarith
    have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQQt
    rw [← hinv]
    exact Matrix.nonsing_inv_mul Q (Ne.isUnit hdet_ne)
  have hXQ : X * Q = Y := by
    ext i b
    have hvi : v i = ∑ a : Fin d, X i a • iso (Pi.single a 1) := by
      ext c
      simp [v, iso, Pi.single_apply]
    have hUvi := hUv i
    rw [hvi, map_sum] at hUvi
    have hb := congrFun (congrArg WithLp.ofLp hUvi) b
    simpa [Q, w, iso, Matrix.mul_apply, map_smul] using hb
  exact ⟨Q, hQtQ, hQQt, hdet, hXQ⟩

lemma exists_specialOrthogonal_mul_eq {n d : ℕ}
    {X Y : Matrix (Fin n) (Fin d) ℝ}
    (hG : X * Xᵀ = Y * Yᵀ)
    (hM : ∀ I : Fin d → Fin n, (X.submatrix I id).det = (Y.submatrix I id).det) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q.det = 1 ∧ X * Q = Y := by
  obtain ⟨Q, hQtQ, hQQt, hdet, hXQ⟩ := exists_orthogonal_mul_eq_of_mul_transpose_eq hG
  rcases hdet with hpos | hneg
  · exact ⟨Q, hQtQ, hQQt, hpos, hXQ⟩
  · have hr_lt : X.rank < d := by
      have hle : X.rank ≤ d := Matrix.rank_le_width X
      by_contra hnot
      have heq : X.rank = d := by omega
      obtain ⟨I, hI⟩ := exists_det_submatrix_ne_zero_of_rank_eq heq
      have hsub : Y.submatrix I id = X.submatrix I id * Q := by
        rw [← hXQ]
        ext a b
        simp [Matrix.mul_apply, Matrix.submatrix_apply]
      have hYdet : (Y.submatrix I id).det = -(X.submatrix I id).det := by
        rw [hsub, Matrix.det_mul, hneg, mul_neg_one]
      have hsame := hM I
      exact hI (by linarith)
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker X.mulVecLin) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      have hdom : Module.finrank ℝ (Fin d → ℝ) = d := by simp
      rw [hdom] at hrn
      have hrg : Module.finrank ℝ (LinearMap.range X.mulVecLin) = X.rank := rfl
      omega
    have hker_ne : LinearMap.ker X.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu_mem
    have hu_sq_pos : 0 < ∑ j : Fin d, (u j) ^ 2 := by
      have hne0 : ∃ j : Fin d, u j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hne0
      exact Finset.sum_pos' (fun j _ => sq_nonneg (u j)) ⟨j₀, Finset.mem_univ _, sq_pos_of_ne_zero hj₀⟩
    let s : ℝ := Real.sqrt (∑ j : Fin d, (u j) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_sq_pos
    let v : Fin d → ℝ := s⁻¹ • u
    have hv_norm : v ⬝ᵥ v = 1 := by
      simp only [v, dotProduct, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ j : Fin d, s⁻¹ * u j * (s⁻¹ * u j) = (s⁻¹ * s⁻¹) * ∑ j : Fin d, (u j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← Real.mul_self_sqrt (le_of_lt hu_sq_pos)]
      change s⁻¹ * s⁻¹ * (s * s) = 1
      field_simp [ne_of_gt hs_pos]
    have hXv : X.mulVec v = 0 := by
      simp [v, Matrix.mulVec_smul, hu_mem]
    let R : Matrix (Fin d) (Fin d) ℝ :=
      1 - (2 : ℝ) • Matrix.of fun a b => v a * v b
    have hRt : Rᵀ = R := by
      ext a b
      simp [R, Matrix.transpose_apply, Matrix.one_apply, eq_comm, mul_comm]
    have hRR : R * R = 1 := by
      ext a b
      simp only [R, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Matrix.one_apply]
      have h1 :
          ∑ c : Fin d, ((if a = c then (1 : ℝ) else 0) - 2 * (v a * v c)) *
              ((if c = b then (1 : ℝ) else 0) - 2 * (v c * v b)) =
            (if a = b then (1 : ℝ) else 0) - 4 * (v a * v b) +
              4 * (v a * v b) * (v ⬝ᵥ v) := by
        have hstep :
            ∀ c : Fin d,
              ((if a = c then (1 : ℝ) else 0) - 2 * (v a * v c)) *
                  ((if c = b then (1 : ℝ) else 0) - 2 * (v c * v b)) =
                (if a = c then (1 : ℝ) else 0) * (if c = b then (1 : ℝ) else 0)
                - (if a = c then 2 * (v c * v b) else 0)
                - (if c = b then 2 * (v a * v c) else 0)
                + 4 * (v a * v b) * (v c * v c) := by
          intro c
          split_ifs <;> ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have s1 : ∑ c : Fin d, (if a = c then (1 : ℝ) else 0) * (if c = b then (1 : ℝ) else 0) =
            if a = b then 1 else 0 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have s2 : ∑ c : Fin d, (if a = c then 2 * (v c * v b) else 0) = 2 * (v a * v b) := by
          simp
        have s3 : ∑ c : Fin d, (if c = b then 2 * (v a * v c) else 0) = 2 * (v a * v b) := by
          simp
        rw [s1, s2, s3]
        change (if a = b then 1 else 0) - 2 * (v a * v b) - 2 * (v a * v b) +
            4 * (v a * v b) * (v ⬝ᵥ v) = _
        ring
      rw [h1, hv_norm]
      ring
    have hRdet : R.det = -1 := by
      let C : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun a _ => (-2 : ℝ) * v a
      let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ b => v b
      have hReq : R = 1 + C * B := by
        ext a b
        simp [R, C, B, Matrix.mul_apply]
        ring
      rw [hReq, Matrix.det_one_add_mul_comm C B]
      have h11 : (1 + B * C : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, B, C, Matrix.of_apply]
        have hbc : ∑ c : Fin d, v c * (-2 * v c) = -2 * (v ⬝ᵥ v) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hbc, hv_norm]
        ring
      rw [Matrix.det_unique]
      exact h11
    have hXR : X * R = X := by
      ext i b
      simp only [R, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Matrix.one_apply]
      have hstep : ∀ c : Fin d,
          X i c * ((if c = b then (1 : ℝ) else 0) - 2 * (v c * v b)) =
            (if c = b then X i c else 0) - 2 * v b * (X i c * v c) := by
        intro c
        by_cases hcb : c = b <;> simp [hcb] <;> ring
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hXvi : ∑ c : Fin d, X i c * v c = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hXv i
      simp [hXvi]
    refine ⟨R * Q, ?_, ?_, ?_, ?_⟩
    · calc
        (R * Q)ᵀ * (R * Q) = Qᵀ * (Rᵀ * R) * Q := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hRt, hRR]
        _ = 1 := by simp [hQtQ]
    · calc
        (R * Q) * (R * Q)ᵀ = R * (Q * Qᵀ) * Rᵀ := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = R * 1 * R := by rw [hQQt, hRt]
        _ = 1 := by simp [hRR]
    · rw [Matrix.det_mul, hRdet, hneg]; ring
    · rw [← Matrix.mul_assoc, hXR, hXQ]

end MO497272

namespace MO497272

open scoped Matrix BigOperators

def SO (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Q | Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q.det = 1}

lemma one_mem_SO (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ SO d := by
  simp [SO]

lemma mul_mem_SO {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ SO d) (hB : B ∈ SO d) : A * B ∈ SO d := by
  rcases hA with ⟨hA1, hA2, hA3⟩
  rcases hB with ⟨hB1, hB2, hB3⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = Bᵀ * 1 * B := by rw [hA1]
      _ = 1 := by simp [hB1]
  · calc
      (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᵀ := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = A * 1 * Aᵀ := by rw [hB2]
      _ = 1 := by simp [hA2]
  · rw [Matrix.det_mul, hA3, hB3, one_mul]

private def proj2 {d : ℕ} (w₀ w₁ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => w₀ a * w₀ b + w₁ a * w₁ b

private def skew2 {d : ℕ} (w₀ w₁ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => w₀ a * w₁ b - w₁ a * w₀ b

noncomputable def planeRot {d : ℕ} (w₀ w₁ : Fin d → ℝ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (Real.cos θ - 1) • proj2 w₀ w₁ + Real.sin θ • skew2 w₀ w₁

private lemma planeRot_zero {d : ℕ} (w₀ w₁ : Fin d → ℝ) :
    planeRot w₀ w₁ 0 = 1 := by
  simp [planeRot]

private lemma planeRot_transpose {d : ℕ} (w₀ w₁ : Fin d → ℝ) (θ : ℝ) :
    (planeRot w₀ w₁ θ)ᵀ = planeRot w₀ w₁ (-θ) := by
  ext a b
  simp only [planeRot, proj2, skew2, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Real.cos_neg, Real.sin_neg, eq_comm]
  ring

private lemma proj2_mul_proj2 {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) :
    proj2 w₀ w₁ * proj2 w₀ w₁ = proj2 w₀ w₁ := by
  have h10 : w₁ ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, h01]
  ext a b
  simp only [proj2, Matrix.mul_apply, Matrix.of_apply]
  have hstep : ∀ c : Fin d,
      (w₀ a * w₀ c + w₁ a * w₁ c) * (w₀ c * w₀ b + w₁ c * w₁ b) =
        w₀ a * w₀ b * (w₀ c * w₀ c) + w₀ a * w₁ b * (w₀ c * w₁ c) +
        w₁ a * w₀ b * (w₁ c * w₀ c) + w₁ a * w₁ b * (w₁ c * w₁ c) := fun c => by ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  change w₀ a * w₀ b * (w₀ ⬝ᵥ w₀) + w₀ a * w₁ b * (w₀ ⬝ᵥ w₁) +
    w₁ a * w₀ b * (w₁ ⬝ᵥ w₀) + w₁ a * w₁ b * (w₁ ⬝ᵥ w₁) = w₀ a * w₀ b + w₁ a * w₁ b
  rw [h0, h1, h01, h10]
  ring

private lemma skew2_mul_skew2 {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) :
    skew2 w₀ w₁ * skew2 w₀ w₁ = -proj2 w₀ w₁ := by
  have h10 : w₁ ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, h01]
  ext a b
  simp only [skew2, proj2, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
  have hstep : ∀ c : Fin d,
      (w₀ a * w₁ c - w₁ a * w₀ c) * (w₀ c * w₁ b - w₁ c * w₀ b) =
        w₀ a * w₁ b * (w₁ c * w₀ c) - w₀ a * w₀ b * (w₁ c * w₁ c) -
        w₁ a * w₁ b * (w₀ c * w₀ c) + w₁ a * w₀ b * (w₀ c * w₁ c) := fun c => by ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change w₀ a * w₁ b * (w₁ ⬝ᵥ w₀) - w₀ a * w₀ b * (w₁ ⬝ᵥ w₁) -
    w₁ a * w₁ b * (w₀ ⬝ᵥ w₀) + w₁ a * w₀ b * (w₀ ⬝ᵥ w₁) = -(w₀ a * w₀ b + w₁ a * w₁ b)
  rw [h0, h1, h01, h10]
  ring

private lemma proj2_mul_skew2 {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) :
    proj2 w₀ w₁ * skew2 w₀ w₁ = skew2 w₀ w₁ := by
  have h10 : w₁ ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, h01]
  ext a b
  simp only [proj2, skew2, Matrix.mul_apply, Matrix.of_apply]
  have hstep : ∀ c : Fin d,
      (w₀ a * w₀ c + w₁ a * w₁ c) * (w₀ c * w₁ b - w₁ c * w₀ b) =
        w₀ a * w₁ b * (w₀ c * w₀ c) - w₀ a * w₀ b * (w₀ c * w₁ c) +
        w₁ a * w₁ b * (w₁ c * w₀ c) - w₁ a * w₀ b * (w₁ c * w₁ c) := fun c => by ring
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change w₀ a * w₁ b * (w₀ ⬝ᵥ w₀) - w₀ a * w₀ b * (w₀ ⬝ᵥ w₁) +
    w₁ a * w₁ b * (w₁ ⬝ᵥ w₀) - w₁ a * w₀ b * (w₁ ⬝ᵥ w₁) = w₀ a * w₁ b - w₁ a * w₀ b
  rw [h0, h1, h01, h10]
  ring

private lemma skew2_mul_proj2 {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) :
    skew2 w₀ w₁ * proj2 w₀ w₁ = skew2 w₀ w₁ := by
  have h10 : w₁ ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, h01]
  ext a b
  simp only [proj2, skew2, Matrix.mul_apply, Matrix.of_apply]
  have hstep : ∀ c : Fin d,
      (w₀ a * w₁ c - w₁ a * w₀ c) * (w₀ c * w₀ b + w₁ c * w₁ b) =
        w₀ a * w₀ b * (w₁ c * w₀ c) + w₀ a * w₁ b * (w₁ c * w₁ c) -
        w₁ a * w₀ b * (w₀ c * w₀ c) - w₁ a * w₁ b * (w₀ c * w₁ c) := fun c => by ring
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change w₀ a * w₀ b * (w₁ ⬝ᵥ w₀) + w₀ a * w₁ b * (w₁ ⬝ᵥ w₁) -
    w₁ a * w₀ b * (w₀ ⬝ᵥ w₀) - w₁ a * w₁ b * (w₀ ⬝ᵥ w₁) = w₀ a * w₁ b - w₁ a * w₀ b
  rw [h0, h1, h01, h10]
  ring

private lemma planeRot_mul {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) (θ₁ θ₂ : ℝ) :
    planeRot w₀ w₁ θ₁ * planeRot w₀ w₁ θ₂ = planeRot w₀ w₁ (θ₁ + θ₂) := by
  have hPP := proj2_mul_proj2 h0 h1 h01
  have hJJ := skew2_mul_skew2 h0 h1 h01
  have hPJ := proj2_mul_skew2 h0 h1 h01
  have hJP := skew2_mul_proj2 h0 h1 h01
  simp only [planeRot, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hPP, hJJ, hPJ, hJP, Real.cos_add, Real.sin_add]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma continuous_planeRot {d : ℕ} (w₀ w₁ : Fin d → ℝ) :
    Continuous (planeRot w₀ w₁) := by
  unfold planeRot
  exact (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const)

lemma planeRot_mem_SO {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) (θ : ℝ) :
    planeRot w₀ w₁ θ ∈ SO d := by
  have hT : ∀ t : ℝ, (planeRot w₀ w₁ t)ᵀ * planeRot w₀ w₁ t = 1 := fun t => by
    rw [planeRot_transpose, planeRot_mul h0 h1 h01, neg_add_cancel, planeRot_zero]
  have hR : ∀ t : ℝ, planeRot w₀ w₁ t * (planeRot w₀ w₁ t)ᵀ = 1 := fun t => by
    rw [planeRot_transpose, planeRot_mul h0 h1 h01, add_neg_cancel, planeRot_zero]
  have hdet_sq : ∀ t : ℝ, (planeRot w₀ w₁ t).det = 1 ∨ (planeRot w₀ w₁ t).det = -1 := by
    intro t
    have hsq : (planeRot w₀ w₁ t).det * (planeRot w₀ w₁ t).det = 1 := by
      calc
        (planeRot w₀ w₁ t).det * (planeRot w₀ w₁ t).det
            = (planeRot w₀ w₁ t).det * (planeRot w₀ w₁ t)ᵀ.det := by rw [Matrix.det_transpose]
        _ = (planeRot w₀ w₁ t * (planeRot w₀ w₁ t)ᵀ).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hR t, Matrix.det_one]
    have hfac : ((planeRot w₀ w₁ t).det - 1) * ((planeRot w₀ w₁ t).det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · left; linarith
    · right; linarith
  have hcont : Continuous (fun t : ℝ => (planeRot w₀ w₁ t).det) :=
    Continuous.matrix_det (continuous_planeRot w₀ w₁)
  have hconn : IsPreconnected ((fun t : ℝ => (planeRot w₀ w₁ t).det) '' Set.univ) :=
    isPreconnected_univ.image _ hcont.continuousOn
  have hsub : (fun t : ℝ => (planeRot w₀ w₁ t).det) '' Set.univ ⊆ ({(1 : ℝ)} ∪ {(-1 : ℝ)}) := by
    rintro _ ⟨t, _, rfl⟩
    rcases hdet_sq t with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hdisj :
      ((fun t : ℝ => (planeRot w₀ w₁ t).det) '' Set.univ) ∩ ({(1 : ℝ)} ∩ {(-1 : ℝ)}) = ∅ := by
    ext x
    simp
    intro _ h1 h2
    linarith
  have hcases := (isPreconnected_iff_subset_of_disjoint_closed.mp hconn)
    {(1 : ℝ)} {(-1 : ℝ)} isClosed_singleton isClosed_singleton hsub hdisj
  have h0in : (1 : ℝ) ∈ (fun t : ℝ => (planeRot w₀ w₁ t).det) '' Set.univ :=
    ⟨0, Set.mem_univ _, by dsimp only; rw [planeRot_zero, Matrix.det_one]⟩
  have hdet_one : (planeRot w₀ w₁ θ).det = 1 := by
    rcases hcases with h1 | h2
    · exact h1 ⟨θ, Set.mem_univ _, rfl⟩
    · have hbad : (1 : ℝ) = -1 := h2 h0in
      linarith
  exact ⟨hT θ, hR θ, hdet_one⟩

private lemma planeRot_mulVec_target {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0) (θ : ℝ) :
    (planeRot w₀ w₁ θ).mulVec (Real.cos θ • w₀ + Real.sin θ • w₁) = w₀ := by
  have h10 : w₁ ⬝ᵥ w₀ = 0 := by rw [dotProduct_comm, h01]
  have hPw0 : (proj2 w₀ w₁).mulVec w₀ = w₀ := by
    ext a
    simp only [proj2, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hstep : ∀ c : Fin d, (w₀ a * w₀ c + w₁ a * w₁ c) * w₀ c =
        w₀ a * (w₀ c * w₀ c) + w₁ a * (w₁ c * w₀ c) := fun c => by ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    change w₀ a * (w₀ ⬝ᵥ w₀) + w₁ a * (w₁ ⬝ᵥ w₀) = w₀ a
    rw [h0, h10]; ring
  have hPw1 : (proj2 w₀ w₁).mulVec w₁ = w₁ := by
    ext a
    simp only [proj2, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hstep : ∀ c : Fin d, (w₀ a * w₀ c + w₁ a * w₁ c) * w₁ c =
        w₀ a * (w₀ c * w₁ c) + w₁ a * (w₁ c * w₁ c) := fun c => by ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    change w₀ a * (w₀ ⬝ᵥ w₁) + w₁ a * (w₁ ⬝ᵥ w₁) = w₁ a
    rw [h1, h01]; ring
  have hJw0 : (skew2 w₀ w₁).mulVec w₀ = -w₁ := by
    ext a
    simp only [skew2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.neg_apply]
    have hstep : ∀ c : Fin d, (w₀ a * w₁ c - w₁ a * w₀ c) * w₀ c =
        w₀ a * (w₁ c * w₀ c) - w₁ a * (w₀ c * w₀ c) := fun c => by ring
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change w₀ a * (w₁ ⬝ᵥ w₀) - w₁ a * (w₀ ⬝ᵥ w₀) = -w₁ a
    rw [h0, h10]; ring
  have hJw1 : (skew2 w₀ w₁).mulVec w₁ = w₀ := by
    ext a
    simp only [skew2, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hstep : ∀ c : Fin d, (w₀ a * w₁ c - w₁ a * w₀ c) * w₁ c =
        w₀ a * (w₁ c * w₁ c) - w₁ a * (w₀ c * w₁ c) := fun c => by ring
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change w₀ a * (w₁ ⬝ᵥ w₁) - w₁ a * (w₀ ⬝ᵥ w₁) = w₀ a
    rw [h1, h01]; ring
  simp only [planeRot, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, hPw0, hPw1, hJw0, hJw1]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hcs := Real.cos_sq_add_sin_sq θ
  calc
    Real.cos θ * (w₀ a + (Real.cos θ - 1) * w₀ a + Real.sin θ * -w₁ a) +
        Real.sin θ * (w₁ a + (Real.cos θ - 1) * w₁ a + Real.sin θ * w₀ a)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * w₀ a := by ring
    _ = w₀ a := by rw [hcs, one_mul]

private def blockEmbed {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j) (fun i' => Fin.cases (0 : ℝ) (fun j' => M i' j') j) i

private lemma blockEmbed_one (d : ℕ) :
    blockEmbed (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [blockEmbed]
  · intro j'; simp [blockEmbed, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
  · intro i'; simp [blockEmbed, Matrix.one_apply, Fin.succ_ne_zero i']
  · intro i' j'; simp [blockEmbed, Matrix.one_apply]

private lemma continuous_blockEmbed (d : ℕ) :
    Continuous (blockEmbed (d := d)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp only [blockEmbed, Matrix.of_apply, Fin.cases_zero]; exact continuous_const
  · intro j'; simp only [blockEmbed, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact continuous_const
  · intro i'; simp only [blockEmbed, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact continuous_const
  · intro j' i'
    simp only [blockEmbed, Matrix.of_apply, Fin.cases_succ]
    change Continuous (fun M : Fin d → Fin d → ℝ => M i' j')
    exact continuous_apply_apply i' j'

private lemma blockEmbed_mem_SO {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ SO d) :
    blockEmbed M ∈ SO (d + 1) := by
  rcases hM with ⟨hM1, hM2, hM3⟩
  have hmul : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      blockEmbed A * blockEmbed B = blockEmbed (A * B) := by
    intro A B
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [blockEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro j'; simp [blockEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro i'; simp [blockEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro i' j'; simp [blockEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
  have htr : ∀ A : Matrix (Fin d) (Fin d) ℝ, (blockEmbed A)ᵀ = blockEmbed Aᵀ := by
    intro A
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [blockEmbed]
  refine ⟨?_, ?_, ?_⟩
  · rw [htr, hmul, hM1, blockEmbed_one]
  · rw [htr, hmul, hM2, blockEmbed_one]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h00 : blockEmbed M 0 0 = 1 := by simp [blockEmbed]
    have h0s : ∀ j : Fin d, blockEmbed M 0 j.succ = 0 := fun j => by simp [blockEmbed]
    have hsub : (blockEmbed M).submatrix Fin.succ Fin.succ = M := by
      ext i j
      simp [blockEmbed]
    simp [h00, h0s, Fin.succAbove_zero, hsub, hM3]

private lemma eq_blockEmbed_of_mulVec_e0 {d : ℕ} {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hQ : Q ∈ SO (d + 1)) (he0 : Q.mulVec (Pi.single 0 1) = Pi.single 0 1) :
    let M := Q.submatrix Fin.succ Fin.succ
    Q = blockEmbed M ∧ M ∈ SO d := by
  rcases hQ with ⟨hQ1, hQ2, hQ3⟩
  have hcol0 : ∀ i : Fin (d + 1),
      Q i 0 = (Pi.single (0 : Fin (d + 1)) (1 : ℝ) : Fin (d + 1) → ℝ) i := by
    intro i
    have hi := congrFun he0 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hQ00 : Q 0 0 = 1 := by simpa using hcol0 0
  have hQs0 : ∀ i : Fin d, Q i.succ 0 = 0 := fun i => by simpa using hcol0 i.succ
  have hQ0s : ∀ j : Fin d, Q 0 j.succ = 0 := by
    have h00 : (Q * Qᵀ) 0 0 = 1 := by rw [hQ2]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h00
    simp only [Matrix.transpose_apply, hQ00, one_mul] at h00
    have hsum : ∑ j : Fin d, (Q 0 j.succ) ^ 2 = 0 := by
      have h1 : ∑ j : Fin d, Q 0 j.succ * Q 0 j.succ = 0 := by linarith
      simpa [sq] using h1
    intro j
    have hsq : (Q 0 j.succ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq
  let M : Matrix (Fin d) (Fin d) ℝ := Q.submatrix Fin.succ Fin.succ
  have hQeq : Q = blockEmbed M := by
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [blockEmbed, hQ00]
    · intro j'; simp [blockEmbed, hQ0s]
    · intro i'; simp [blockEmbed, hQs0]
    · intro i' j'; simp [blockEmbed, M]
  have hM1 : Mᵀ * M = 1 := by
    ext i j
    have hij : (Qᵀ * Q) i.succ j.succ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.succ j.succ := by
      rw [hQ1]
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
    simpa [M, Matrix.mul_apply, Matrix.transpose_apply, hQ0s, Matrix.one_apply] using hij
  have hM2 : M * Mᵀ = 1 := by
    ext i j
    have hij : (Q * Qᵀ) i.succ j.succ = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i.succ j.succ := by
      rw [hQ2]
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
    simpa [M, Matrix.mul_apply, Matrix.transpose_apply, hQs0, Matrix.one_apply] using hij
  have hM3 : M.det = 1 := by
    have hd := hQ3
    rw [hQeq, Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hd
    have h00 : blockEmbed M 0 0 = 1 := by simp [blockEmbed]
    have h0s : ∀ j : Fin d, blockEmbed M 0 j.succ = 0 := fun j => by simp [blockEmbed]
    have hsub : (blockEmbed M).submatrix Fin.succ Fin.succ = M := by
      ext i j; simp [blockEmbed]
    simpa [h00, h0s, Fin.succAbove_zero, hsub] using hd
  exact ⟨hQeq, hM1, hM2, hM3⟩

private lemma joinedIn_planeRot_mul {d : ℕ} {w₀ w₁ : Fin d → ℝ}
    (h0 : w₀ ⬝ᵥ w₀ = 1) (h1 : w₁ ⬝ᵥ w₁ = 1) (h01 : w₀ ⬝ᵥ w₁ = 0)
    (θ : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ SO d) :
    JoinedIn (SO d) Q (planeRot w₀ w₁ θ * Q) := by
  let γ : Path Q (planeRot w₀ w₁ θ * Q) :=
    { toFun := fun t => planeRot w₀ w₁ ((t : ℝ) * θ) * Q
      continuous_toFun := by
        have h1 : Continuous (fun t : unitInterval => planeRot w₀ w₁ ((t : ℝ) * θ)) :=
          (continuous_planeRot w₀ w₁).comp (continuous_subtype_val.mul continuous_const)
        exact h1.matrix_mul continuous_const
      source' := by simp [planeRot_zero]
      target' := by simp }
  refine ⟨γ, fun t => ?_⟩
  exact mul_mem_SO (planeRot_mem_SO h0 h1 h01 _) hQ

theorem isPathConnected_SO : ∀ d : ℕ, IsPathConnected (SO d) := by
  intro d
  induction d with
  | zero =>
    refine ⟨1, one_mem_SO 0, fun Q _ => ?_⟩
    have hQ1 : Q = 1 := Subsingleton.elim Q 1
    rw [hQ1]
    exact JoinedIn.refl (one_mem_SO 0)
  | succ d ih =>
    refine ⟨1, one_mem_SO (d + 1), fun Q hQ => ?_⟩
    let e₀ : Fin (d + 1) → ℝ := Pi.single 0 1
    have he0_norm : e₀ ⬝ᵥ e₀ = 1 := by
      simp [e₀, dotProduct, Pi.single_apply]
    have hfixed : ∀ Q₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
        Q₁ ∈ SO (d + 1) → Q₁.mulVec e₀ = e₀ → JoinedIn (SO (d + 1)) 1 Q₁ := by
      intro Q₁ hQ₁ hfix
      obtain ⟨hQ1eq, hM⟩ := eq_blockEmbed_of_mulVec_e0 hQ₁ hfix
      have hjoinM : JoinedIn (SO d) 1 (Q₁.submatrix Fin.succ Fin.succ) :=
        ih.joinedIn 1 (one_mem_SO d) _ hM
      obtain ⟨γ, hγ⟩ := hjoinM
      refine ⟨(γ.map (continuous_blockEmbed d)).cast (blockEmbed_one d).symm hQ1eq, fun t => ?_⟩
      exact blockEmbed_mem_SO (hγ t)
    let v : Fin (d + 1) → ℝ := Q.mulVec e₀
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : v ⬝ᵥ v = e₀ ⬝ᵥ (Qᵀ * Q).mulVec e₀ := by
        calc
          v ⬝ᵥ v = Q.mulVec e₀ ⬝ᵥ Q.mulVec e₀ := rfl
          _ = (e₀ ᵥ* Qᵀ) ⬝ᵥ Q.mulVec e₀ := by rw [Matrix.vecMul_transpose]
          _ = e₀ ⬝ᵥ (Qᵀ.mulVec (Q.mulVec e₀)) := by rw [← Matrix.dotProduct_mulVec]
          _ = e₀ ⬝ᵥ (Qᵀ * Q).mulVec e₀ := by rw [Matrix.mulVec_mulVec]
      rw [h1, hQ.1, Matrix.one_mulVec, he0_norm]
    have hv0_sq : (v 0) ^ 2 ≤ 1 := by
      rw [← hv_norm, dotProduct, Fin.sum_univ_succ, ← sq]
      have htail : 0 ≤ ∑ j : Fin d, v j.succ * v j.succ :=
        Finset.sum_nonneg fun j _ => mul_self_nonneg _
      linarith
    by_cases hv1 : v 0 = 1
    · have hve0 : v = e₀ := by
        have htail : ∑ j : Fin d, (v j.succ) ^ 2 = 0 := by
          have h1 := hv_norm
          rw [dotProduct, Fin.sum_univ_succ, ← sq, hv1] at h1
          have h2 : ∑ j : Fin d, v j.succ * v j.succ = 0 := by linarith
          simpa [sq] using h2
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [e₀, hv1]
        · intro j
          have hsq : (v j.succ) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp htail j (Finset.mem_univ j)
          simp [e₀, sq_eq_zero_iff.mp hsq]
      exact hfixed Q hQ hve0
    · by_cases hvm1 : v 0 = -1
      · have hve0 : v = -e₀ := by
          have htail : ∑ j : Fin d, (v j.succ) ^ 2 = 0 := by
            have h1 := hv_norm
            rw [dotProduct, Fin.sum_univ_succ, ← sq, hvm1] at h1
            have h2 : ∑ j : Fin d, v j.succ * v j.succ = 0 := by linarith
            simpa [sq] using h2
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [e₀, hvm1]
          · intro j
            have hsq : (v j.succ) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp htail j (Finset.mem_univ j)
            simp [e₀, sq_eq_zero_iff.mp hsq]
        cases d with
        | zero =>
          have hQ00 : Q 0 0 = -1 := by
            have h0 := congrFun hve0 0
            simpa [v, e₀, Matrix.mulVec, dotProduct, Pi.single_apply] using h0
          have hdet : Q.det = -1 := by
            rw [Matrix.det_fin_one]
            exact hQ00
          have h1 := hQ.2.2
          linarith
        | succ d' =>
          let w₁ : Fin (d' + 2) → ℝ := Pi.single (1 : Fin (d' + 2)) 1
          have hw1_norm : w₁ ⬝ᵥ w₁ = 1 := by simp [w₁, dotProduct, Pi.single_apply]
          have h01 : e₀ ⬝ᵥ w₁ = 0 := by
            simp [e₀, w₁, dotProduct, Pi.single_apply]
          let Q₁ := planeRot e₀ w₁ Real.pi * Q
          have hQ1_mem : Q₁ ∈ SO (d' + 2) :=
            mul_mem_SO (planeRot_mem_SO he0_norm hw1_norm h01 Real.pi) hQ
          have hQ1_fix : Q₁.mulVec e₀ = e₀ := by
            change (planeRot e₀ w₁ Real.pi * Q).mulVec e₀ = e₀
            rw [← Matrix.mulVec_mulVec]
            change (planeRot e₀ w₁ Real.pi).mulVec v = e₀
            have hv_rep : v = Real.cos Real.pi • e₀ + Real.sin Real.pi • w₁ := by
              rw [hve0, Real.cos_pi, Real.sin_pi]
              simp
            rw [hv_rep]
            exact planeRot_mulVec_target he0_norm hw1_norm h01 Real.pi
          have h1toQ1 : JoinedIn (SO (d' + 2)) 1 Q₁ := hfixed Q₁ hQ1_mem hQ1_fix
          have hQtoQ1 : JoinedIn (SO (d' + 2)) Q Q₁ :=
            joinedIn_planeRot_mul he0_norm hw1_norm h01 Real.pi hQ
          exact h1toQ1.trans hQtoQ1.symm
      · have hv0_lt : (v 0) ^ 2 < 1 := by
          by_contra hge
          push Not at hge
          have heq : (v 0) ^ 2 = 1 := le_antisymm hv0_sq hge
          have hfac : (v 0 - 1) * (v 0 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with ha | hb
          · exact hv1 (by linarith)
          · exact hvm1 (by linarith)
        let s : ℝ := Real.sqrt (1 - (v 0) ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
        let w₁ : Fin (d + 1) → ℝ := s⁻¹ • (v - v 0 • e₀)
        have h01 : e₀ ⬝ᵥ w₁ = 0 := by
          simp only [w₁, dotProduct_smul, dotProduct_sub, smul_eq_mul, he0_norm, mul_one]
          have he0v : e₀ ⬝ᵥ v = v 0 := by simp [e₀, dotProduct, Pi.single_apply]
          rw [he0v]
          ring
        have hw1_norm : w₁ ⬝ᵥ w₁ = 1 := by
          have he0v : e₀ ⬝ᵥ v = v 0 := by simp [e₀, dotProduct, Pi.single_apply]
          have hve0 : v ⬝ᵥ e₀ = v 0 := by rw [dotProduct_comm, he0v]
          have hsub : (v - v 0 • e₀) ⬝ᵥ (v - v 0 • e₀) = 1 - (v 0) ^ 2 := by
            simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hv_norm, he0_norm, he0v, hve0]
            ring
          simp only [w₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsub]
          have hss : s * s = 1 - (v 0) ^ 2 := Real.mul_self_sqrt (by linarith)
          rw [← hss]
          field_simp [ne_of_gt hs_pos]
        let θ : ℝ := Real.arccos (v 0)
        have hcos : Real.cos θ = v 0 := by
          apply Real.cos_arccos <;> nlinarith
        have hsin : Real.sin θ = s := by
          rw [Real.sin_arccos]
        have hv_rep : v = Real.cos θ • e₀ + Real.sin θ • w₁ := by
          rw [hcos, hsin]
          ext i
          simp only [w₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [ne_of_gt hs_pos]
          ring
        let Q₁ := planeRot e₀ w₁ θ * Q
        have hQ1_mem : Q₁ ∈ SO (d + 1) :=
          mul_mem_SO (planeRot_mem_SO he0_norm hw1_norm h01 θ) hQ
        have hQ1_fix : Q₁.mulVec e₀ = e₀ := by
          change (planeRot e₀ w₁ θ * Q).mulVec e₀ = e₀
          rw [← Matrix.mulVec_mulVec]
          change (planeRot e₀ w₁ θ).mulVec v = e₀
          rw [hv_rep]
          exact planeRot_mulVec_target he0_norm hw1_norm h01 θ
        have h1toQ1 : JoinedIn (SO (d + 1)) 1 Q₁ := hfixed Q₁ hQ1_mem hQ1_fix
        have hQtoQ1 : JoinedIn (SO (d + 1)) Q Q₁ :=
          joinedIn_planeRot_mul he0_norm hw1_norm h01 θ hQ
        exact h1toQ1.trans hQtoQ1.symm

end MO497272

namespace MO497272

open scoped Matrix BigOperators
open OMA.S_mo_497272

lemma connectedComponents_equiv_of_isClosedMap_connected_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_closed : IsClosedMap f) (hf_fib : ∀ y : Y, IsConnected (f ⁻¹' {y})) :
    Nonempty (ConnectedComponents X ≃ ConnectedComponents Y) := by
  let F : ConnectedComponents X → ConnectedComponents Y :=
    fun c => ConnectedComponents.mk (f (ConnectedComponents.surjective_coe c).choose)
  have hF_mk : ∀ x : X, F (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := by
    intro x
    dsimp only [F]
    set x' := (ConnectedComponents.surjective_coe (ConnectedComponents.mk x)).choose
    have hx'eq : ConnectedComponents.mk x' = ConnectedComponents.mk x :=
      (ConnectedComponents.surjective_coe (ConnectedComponents.mk x)).choose_spec
    have hcc : connectedComponent x' = connectedComponent x :=
      ConnectedComponents.coe_eq_coe.mp hx'eq
    have hx'_mem : x' ∈ connectedComponent x := by
      rw [← hcc]
      exact mem_connectedComponent
    have himg : IsConnected (f '' connectedComponent x) :=
      isConnected_connectedComponent.image f hf_cont.continuousOn
    have hfx_in : f x ∈ f '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
    have hfx'_in : f x' ∈ f '' connectedComponent x := ⟨x', hx'_mem, rfl⟩
    have hsub : f '' connectedComponent x ⊆ connectedComponent (f x) :=
      himg.isPreconnected.subset_connectedComponent hfx_in
    have hcc_f : connectedComponent (f x') = connectedComponent (f x) :=
      (connectedComponent_eq (hsub hfx'_in)).symm
    exact ConnectedComponents.coe_eq_coe.mpr hcc_f
  have hF_surj : Function.Surjective F := by
    intro d
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨x, rfl⟩ := hf_surj y
    exact ⟨ConnectedComponents.mk x, hF_mk x⟩
  have hF_inj : Function.Injective F := by
    intro c₁ c₂ hEq
    obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    rw [hF_mk x₁, hF_mk x₂] at hEq
    have hcc_f : connectedComponent (f x₁) = connectedComponent (f x₂) :=
      ConnectedComponents.coe_eq_coe.mp hEq
    let C : Set Y := connectedComponent (f x₁)
    have hC_closed : IsClosed C := isClosed_connectedComponent
    have hpre_closed : IsClosed (f ⁻¹' C) := hC_closed.preimage hf_cont
    have hpre_preconn : IsPreconnected (f ⁻¹' C) := by
      rw [isPreconnected_iff_subset_of_disjoint_closed]
      intro U V hU hV hsub hdisj
      have hfib_dich : ∀ y ∈ C, f ⁻¹' {y} ⊆ U ∨ f ⁻¹' {y} ⊆ V := by
        intro y hy
        have hfsub : f ⁻¹' {y} ⊆ f ⁻¹' C := fun x hx => by
          have hfx : f x = y := hx
          show f x ∈ C
          rw [hfx]
          exact hy
        have hfUV : f ⁻¹' {y} ⊆ U ∪ V := hfsub.trans hsub
        have hfdisj : f ⁻¹' {y} ∩ (U ∩ V) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxy, hxUV⟩
          have hbad : x ∈ f ⁻¹' C ∩ (U ∩ V) := ⟨hfsub hxy, hxUV⟩
          rw [hdisj] at hbad
          exact hbad
        exact (isPreconnected_iff_subset_of_disjoint_closed.mp (hf_fib y).isPreconnected)
          U V hU hV hfUV hfdisj
      let U₁ : Set X := f ⁻¹' C ∩ U
      let V₁ : Set X := f ⁻¹' C ∩ V
      have hU₁_closed : IsClosed (f '' U₁) := hf_closed U₁ (hpre_closed.inter hU)
      have hV₁_closed : IsClosed (f '' V₁) := hf_closed V₁ (hpre_closed.inter hV)
      have hC_sub : C ⊆ f '' U₁ ∪ f '' V₁ := by
        intro y hy
        obtain ⟨x, rfl⟩ := hf_surj y
        have hxC : x ∈ f ⁻¹' C := hy
        rcases hsub hxC with hxU | hxV
        · left; exact ⟨x, ⟨hxC, hxU⟩, rfl⟩
        · right; exact ⟨x, ⟨hxC, hxV⟩, rfl⟩
      have hC_disj : C ∩ (f '' U₁ ∩ f '' V₁) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hyC, ⟨xu, ⟨hxuC, hxuU⟩, rfl⟩, ⟨xv, ⟨hxvC, hxvV⟩, hfxv⟩⟩
        rcases hfib_dich (f xu) hyC with hAllU | hAllV
        · have hxvU : xv ∈ U := hAllU hfxv
          have hbad : xv ∈ f ⁻¹' C ∩ (U ∩ V) := ⟨hxvC, hxvU, hxvV⟩
          rw [hdisj] at hbad
          exact hbad
        · have hxuV : xu ∈ V := hAllV rfl
          have hbad : xu ∈ f ⁻¹' C ∩ (U ∩ V) := ⟨hxuC, hxuU, hxuV⟩
          rw [hdisj] at hbad
          exact hbad
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponent)
          (f '' U₁) (f '' V₁) hU₁_closed hV₁_closed hC_sub hC_disj with hCU | hCV
      · left
        intro x hxC
        obtain ⟨xu, ⟨hxuC, hxuU⟩, hfxu⟩ := hCU hxC
        rcases hfib_dich (f x) hxC with hAllU | hAllV
        · exact hAllU rfl
        · have hxuV : xu ∈ V := hAllV hfxu
          have hbad : xu ∈ f ⁻¹' C ∩ (U ∩ V) := ⟨hxuC, hxuU, hxuV⟩
          rw [hdisj] at hbad
          exact False.elim hbad
      · right
        intro x hxC
        obtain ⟨xv, ⟨hxvC, hxvV⟩, hfxv⟩ := hCV hxC
        rcases hfib_dich (f x) hxC with hAllU | hAllV
        · have hxvU : xv ∈ U := hAllU hfxv
          have hbad : xv ∈ f ⁻¹' C ∩ (U ∩ V) := ⟨hxvC, hxvU, hxvV⟩
          rw [hdisj] at hbad
          exact False.elim hbad
        · exact hAllV rfl
    have hx₁_mem : x₁ ∈ f ⁻¹' C := mem_connectedComponent
    have hx₂_mem : x₂ ∈ f ⁻¹' C := by
      show f x₂ ∈ connectedComponent (f x₁)
      rw [hcc_f]
      exact mem_connectedComponent
    have hsub_cc : f ⁻¹' C ⊆ connectedComponent x₁ :=
      hpre_preconn.subset_connectedComponent hx₁_mem
    have hcc_eq : connectedComponent x₁ = connectedComponent x₂ :=
      connectedComponent_eq (hsub_cc hx₂_mem)
    exact ConnectedComponents.coe_eq_coe.mpr hcc_eq
  exact ⟨Equiv.ofBijective F ⟨hF_inj, hF_surj⟩⟩

private lemma connectedComponents_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) :
    Nonempty (ConnectedComponents X ≃ ConnectedComponents Y) := by
  refine connectedComponents_equiv_of_isClosedMap_connected_fibers
    h h.continuous h.surjective h.isClosedMap ?_
  intro y
  have hpre : h ⁻¹' {y} = {h.symm y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx; rw [← hx, h.symm_apply_apply]
    · intro hx; rw [hx, h.apply_symm_apply]
  rw [hpre]
  exact isConnected_singleton

private lemma connectedComponents_prod_Ioi
    {Z : Type*} [TopologicalSpace Z] :
    Nonempty (ConnectedComponents (Set.Ioi (0 : ℝ) × Z) ≃ ConnectedComponents Z) := by
  let G : ConnectedComponents (Set.Ioi (0 : ℝ) × Z) → ConnectedComponents Z :=
    fun c => ConnectedComponents.mk (ConnectedComponents.surjective_coe c).choose.2
  have hG_mk : ∀ p : Set.Ioi (0 : ℝ) × Z,
      G (ConnectedComponents.mk p) = ConnectedComponents.mk p.2 := by
    intro p
    dsimp only [G]
    set p' := (ConnectedComponents.surjective_coe (ConnectedComponents.mk p)).choose
    have hp'eq : ConnectedComponents.mk p' = ConnectedComponents.mk p :=
      (ConnectedComponents.surjective_coe (ConnectedComponents.mk p)).choose_spec
    have hp'_mem : p' ∈ connectedComponent p := by
      rw [← ConnectedComponents.coe_eq_coe.mp hp'eq]
      exact mem_connectedComponent
    have himg : IsConnected (Prod.snd '' connectedComponent p) :=
      isConnected_connectedComponent.image Prod.snd continuous_snd.continuousOn
    have hsub : Prod.snd '' connectedComponent p ⊆ connectedComponent p.2 :=
      himg.isPreconnected.subset_connectedComponent ⟨p, mem_connectedComponent, rfl⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub ⟨p', hp'_mem, rfl⟩)).symm
  have hG_surj : Function.Surjective G := by
    intro d
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ⟨ConnectedComponents.mk (⟨(1 : ℝ), Set.mem_Ioi.mpr zero_lt_one⟩, z), hG_mk _⟩
  have hG_inj : Function.Injective G := by
    intro c₁ c₂ hEq
    obtain ⟨p₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨p₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    rw [hG_mk p₁, hG_mk p₂] at hEq
    have hccZ : connectedComponent p₁.2 = connectedComponent p₂.2 :=
      ConnectedComponents.coe_eq_coe.mp hEq
    have hIoi_conn : IsConnected (Set.univ : Set (Set.Ioi (0 : ℝ))) := by
      have h1 : IsConnected (Set.Ioi (0 : ℝ)) := isConnected_Ioi
      have _ : ConnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.connectedSpace h1
      exact isConnected_univ
    have hprod_conn :
        IsConnected ((Set.univ : Set (Set.Ioi (0 : ℝ))) ×ˢ connectedComponent p₁.2) :=
      hIoi_conn.prod isConnected_connectedComponent
    have hp₁_mem : p₁ ∈ (Set.univ : Set (Set.Ioi (0 : ℝ))) ×ˢ connectedComponent p₁.2 :=
      ⟨Set.mem_univ _, mem_connectedComponent⟩
    have hp₂_mem : p₂ ∈ (Set.univ : Set (Set.Ioi (0 : ℝ))) ×ˢ connectedComponent p₁.2 := by
      refine ⟨Set.mem_univ _, ?_⟩
      rw [hccZ]
      exact mem_connectedComponent
    have hsub := hprod_conn.isPreconnected.subset_connectedComponent hp₁_mem
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub hp₂_mem))
  exact ⟨Equiv.ofBijective G ⟨hG_inj, hG_surj⟩⟩

def unitSolutions {k n : ℕ} (d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin d) ℝ) :=
  {X | A * X = 0 ∧ ∀ i : Fin n, (∑ j : Fin d, (X i j) ^ 2) = 1}

private lemma isCompact_unitSolutions {k n d : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    IsCompact (unitSolutions d A) := by
  let box : Set (Matrix (Fin n) (Fin d) ℝ) :=
    Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed1 : IsClosed {X : Matrix (Fin n) (Fin d) ℝ | A * X = 0} :=
    isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const
  have hclosed2 :
      IsClosed {X : Matrix (Fin n) (Fin d) ℝ | ∀ i : Fin n, (∑ j : Fin d, (X i j) ^ 2) = 1} := by
    have hEq :
        {X : Matrix (Fin n) (Fin d) ℝ | ∀ i : Fin n, (∑ j : Fin d, (X i j) ^ 2) = 1} =
          ⋂ i : Fin n, {X : Matrix (Fin n) (Fin d) ℝ | (∑ j : Fin d, (X i j) ^ 2) = 1} := by
      ext X; simp
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun j _ =>
      (show Continuous (fun X : Fin n → Fin d → ℝ => X i j) from continuous_apply_apply i j).pow 2
  have hclosed : IsClosed (unitSolutions d A) := hclosed1.inter hclosed2
  refine hbox.of_isClosed_subset hclosed ?_
  intro X hX i _ j _
  have hsum : (∑ c : Fin d, (X i c) ^ 2) = 1 := hX.2 i
  have hle : (X i j) ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun c _ => sq_nonneg (X i c)) (Finset.mem_univ j)
  constructor <;> nlinarith

private lemma solutions_homeomorph_prod_unitSolutions {k n d : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (hn : 0 < n) :
    Nonempty ((solutions d A) ≃ₜ Set.Ioi (0 : ℝ) × (unitSolutions d A)) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hscale_pos : ∀ X : solutions d A, 0 < ∑ j : Fin d, (X.1 i0 j) ^ 2 := by
    rintro ⟨X, _, s, hs, hrow⟩
    rw [hrow i0]
    exact hs
  have hscale_eq : ∀ X : solutions d A, ∀ i : Fin n,
      (∑ j : Fin d, (X.1 i j) ^ 2) = ∑ j : Fin d, (X.1 i0 j) ^ 2 := by
    rintro ⟨X, _, s, _, hrow⟩ i
    rw [hrow i, hrow i0]
  let toFun : solutions d A → Set.Ioi (0 : ℝ) × unitSolutions d A := fun X =>
    let s := ∑ j : Fin d, (X.1 i0 j) ^ 2
    (⟨s, hscale_pos X⟩,
     ⟨(Real.sqrt s)⁻¹ • X.1, by
       have hs : 0 < s := hscale_pos X
       have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (le_of_lt hs)
       have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
       refine ⟨?_, fun i => ?_⟩
       · rw [Matrix.mul_smul, X.2.1, smul_zero]
       · have hrow : ∑ j : Fin d, ((Real.sqrt s)⁻¹ * X.1 i j) ^ 2 =
             (Real.sqrt s)⁻¹ ^ 2 * ∑ j : Fin d, (X.1 i j) ^ 2 := by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun j _ => by ring
         simp only [Matrix.smul_apply, smul_eq_mul]
         rw [hrow, hscale_eq X i]
         change (Real.sqrt s)⁻¹ ^ 2 * s = 1
         have hcalc : (Real.sqrt s)⁻¹ ^ 2 * (Real.sqrt s * Real.sqrt s) = 1 := by
           calc
             (Real.sqrt s)⁻¹ ^ 2 * (Real.sqrt s * Real.sqrt s)
                 = ((Real.sqrt s)⁻¹ * Real.sqrt s) * ((Real.sqrt s)⁻¹ * Real.sqrt s) := by ring
             _ = 1 := by rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
         rwa [hsq] at hcalc⟩)
  let invFun : Set.Ioi (0 : ℝ) × unitSolutions d A → solutions d A := fun p =>
    ⟨Real.sqrt p.1.1 • p.2.1, by
      have hs : 0 < p.1.1 := p.1.2
      have hsq : Real.sqrt p.1.1 * Real.sqrt p.1.1 = p.1.1 := Real.mul_self_sqrt (le_of_lt hs)
      refine ⟨?_, p.1.1, hs, fun i => ?_⟩
      · rw [Matrix.mul_smul, p.2.2.1, smul_zero]
      · simp only [Matrix.smul_apply, smul_eq_mul]
        have hrow : ∑ j : Fin d, (Real.sqrt p.1.1 * p.2.1 i j) ^ 2 =
            (Real.sqrt p.1.1 * Real.sqrt p.1.1) * ∑ j : Fin d, (p.2.1 i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrow, hsq, p.2.2.2 i, mul_one]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro X
    apply Subtype.ext
    change Real.sqrt (∑ j : Fin d, (X.1 i0 j) ^ 2) •
      ((Real.sqrt (∑ j : Fin d, (X.1 i0 j) ^ 2))⁻¹ • X.1) = X.1
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hscale_pos X))), one_smul]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨⟨s, hs⟩, ⟨U, hU⟩⟩
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (le_of_lt hs)
    have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
    have hsum0 : ∑ j : Fin d, (Real.sqrt s * U i0 j) ^ 2 = s := by
      have hrow : ∑ j : Fin d, (Real.sqrt s * U i0 j) ^ 2 =
          (Real.sqrt s * Real.sqrt s) * ∑ j : Fin d, (U i0 j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrow, hsq, hU.2 i0, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      simpa [toFun, invFun] using hsum0
    · apply Subtype.ext
      change (Real.sqrt (∑ j : Fin d, (Real.sqrt s * U i0 j) ^ 2))⁻¹ • (Real.sqrt s • U) = U
      rw [hsum0, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
  have hs_cont : Continuous (fun X : solutions d A => ∑ j : Fin d, (X.1 i0 j) ^ 2) :=
    continuous_finsetSum _ fun j _ =>
      ((show Continuous (fun X : Fin n → Fin d → ℝ => X i0 j) from continuous_apply_apply i0 j).comp
        continuous_subtype_val).pow 2
  have hto_cont : Continuous toFun := by
    refine Continuous.prodMk (hs_cont.subtype_mk _) ?_
    refine Continuous.subtype_mk ?_ _
    have hinv_cont :
        Continuous (fun X : solutions d A => (Real.sqrt (∑ j : Fin d, (X.1 i0 j) ^ 2))⁻¹) :=
      (Real.continuous_sqrt.comp hs_cont).inv₀ fun X =>
        ne_of_gt (Real.sqrt_pos.mpr (hscale_pos X))
    exact hinv_cont.smul continuous_subtype_val
  have hinv_cont : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hto_cont
    continuous_invFun := hinv_cont
  }⟩

theorem part1 (k n d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (hn : 0 < n) (hd : 0 < d) :
    Nonempty (ConnectedComponents (solutions d A) ≃
      ConnectedComponents (orientedGrams d A)) := by
  obtain ⟨hhomeo⟩ := solutions_homeomorph_prod_unitSolutions (d := d) A hn
  obtain ⟨e1⟩ := connectedComponents_homeomorph hhomeo
  obtain ⟨e2⟩ := connectedComponents_prod_Ioi (Z := unitSolutions d A)
  have _ : CompactSpace (unitSolutions d A) :=
    isCompact_iff_compactSpace.mp (isCompact_unitSolutions A)
  let gramMap : unitSolutions d A → orientedGrams d A := fun X =>
    ⟨(X.1 * X.1ᵀ, fun I : Fin d → Fin n => (X.1.submatrix I id).det), by
      refine ⟨⟨posSemidef_mul_transpose_self X.1, fun i => ?_, ?_⟩, ?_, fun I J => ?_⟩
      · simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using X.2.2 i
      · rw [← Matrix.mul_assoc, X.2.1, Matrix.zero_mul]
      · exact (Matrix.rank_mul_le_left X.1 X.1ᵀ).trans (Matrix.rank_le_width X.1)
      · exact det_submatrix_mul_det_submatrix X.1 I J⟩
  have hgram_cont : Continuous gramMap := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_transpose
    · rw [continuous_pi_iff]
      intro I
      refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
      exact (show Continuous (fun X : Fin n → Fin d → ℝ => X (I a) b) from
        continuous_apply_apply (I a) b).comp continuous_subtype_val
  have hgram_surj : Function.Surjective gramMap := by
    rintro ⟨⟨G, m⟩, ⟨hGpsd, hGdiag, hAG⟩, hGrank, hGmin⟩
    dsimp only at hGpsd hGdiag hAG hGrank hGmin
    obtain ⟨X, hXX⟩ := exists_gram_factorization hGpsd hGrank
    have hXunit : X ∈ unitSolutions d A := by
      refine ⟨mul_eq_zero_of_mul_mul_transpose_eq_zero (by rw [hXX, hAG]), fun i => ?_⟩
      have hdi := hGdiag i
      rw [← hXX, Matrix.mul_apply] at hdi
      simpa [Matrix.transpose_apply, sq] using hdi
    by_cases hall : ∀ I : Fin d → Fin n, (X.submatrix I id).det = 0
    · refine ⟨⟨X, hXunit⟩, Subtype.ext (Prod.ext hXX (funext fun I => ?_))⟩
      change (X.submatrix I id).det = m I
      have hsq : m I * m I = 0 := by
        have h1 : m I * m I = (G.submatrix I I).det := hGmin I I
        rw [h1, ← hXX, ← det_submatrix_mul_det_submatrix X I I, hall I, mul_zero]
      rw [hall I, (mul_self_eq_zero.mp hsq)]
    · push Not at hall
      obtain ⟨I₀, hI₀⟩ := hall
      have hsq0 : m I₀ * m I₀ = (X.submatrix I₀ id).det * (X.submatrix I₀ id).det := by
        have h1 : m I₀ * m I₀ = (G.submatrix I₀ I₀).det := hGmin I₀ I₀
        rw [h1, ← hXX, det_submatrix_mul_det_submatrix X I₀ I₀]
      have hfac : (m I₀ - (X.submatrix I₀ id).det) * (m I₀ + (X.submatrix I₀ id).det) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with hpos | hneg
      · have hmI0 : m I₀ = (X.submatrix I₀ id).det := by linarith
        refine ⟨⟨X, hXunit⟩, Subtype.ext (Prod.ext hXX (funext fun J => ?_))⟩
        change (X.submatrix J id).det = m J
        have hmul : (X.submatrix I₀ id).det * (X.submatrix J id).det =
            (X.submatrix I₀ id).det * m J := by
          have h1 : m I₀ * m J = (G.submatrix I₀ J).det := hGmin I₀ J
          rw [det_submatrix_mul_det_submatrix X I₀ J, hXX, ← h1, hmI0]
        exact mul_left_cancel₀ hI₀ hmul
      · have hmI0 : m I₀ = -(X.submatrix I₀ id).det := by linarith
        let D : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.diagonal fun j : Fin d => if j = ⟨0, hd⟩ then (-1 : ℝ) else 1
        have hDDt : D * Dᵀ = 1 := by
          rw [show Dᵀ = D from Matrix.diagonal_transpose _]
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag1 :
              (fun j : Fin d =>
                (if j = ⟨0, hd⟩ then (-1 : ℝ) else 1) * (if j = ⟨0, hd⟩ then (-1 : ℝ) else 1)) =
                fun _ : Fin d => (1 : ℝ) := by
            funext j
            by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]
          rw [hdiag1, Matrix.diagonal_one]
        have hDdet : D.det = -1 := by
          rw [Matrix.det_diagonal]
          rw [Finset.prod_eq_single ⟨0, hd⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        let X' : Matrix (Fin n) (Fin d) ℝ := X * D
        have hX'G : X' * X'ᵀ = G := by
          calc
            X' * X'ᵀ = X * (D * Dᵀ) * Xᵀ := by
              rw [Matrix.transpose_mul]; simp [X', Matrix.mul_assoc]
            _ = X * (1 : Matrix (Fin d) (Fin d) ℝ) * Xᵀ := by rw [hDDt]
            _ = G := by rw [Matrix.mul_one, hXX]
        have hX'unit : X' ∈ unitSolutions d A := by
          refine ⟨mul_eq_zero_of_mul_mul_transpose_eq_zero (by rw [hX'G, hAG]), fun i => ?_⟩
          have hdi := hGdiag i
          rw [← hX'G, Matrix.mul_apply] at hdi
          simpa [Matrix.transpose_apply, sq] using hdi
        refine ⟨⟨X', hX'unit⟩, Subtype.ext (Prod.ext hX'G (funext fun J => ?_))⟩
        change (X'.submatrix J id).det = m J
        have hX'det : (X'.submatrix J id).det = -(X.submatrix J id).det := by
          have hsub : X'.submatrix J id = X.submatrix J id * D := by
            ext a b
            simp [X', Matrix.mul_apply, Matrix.submatrix_apply]
          rw [hsub, Matrix.det_mul, hDdet, mul_neg_one]
        have hmul : (X.submatrix I₀ id).det * (-(X.submatrix J id).det) =
            (X.submatrix I₀ id).det * m J := by
          have h1 : m I₀ * m J = (X.submatrix I₀ id).det * (X.submatrix J id).det := by
            have h2 : m I₀ * m J = (G.submatrix I₀ J).det := hGmin I₀ J
            rw [h2, ← hXX, det_submatrix_mul_det_submatrix X I₀ J]
          rw [hmI0] at h1
          linarith
        rw [hX'det]
        exact mul_left_cancel₀ hI₀ hmul
  have hgram_fib : ∀ y : orientedGrams d A, IsConnected (gramMap ⁻¹' {y}) := by
    intro y
    obtain ⟨X₀, hX₀⟩ := hgram_surj y
    let act : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ := fun Q => X₀.1 * Q
    have hact_unit : ∀ Q ∈ SO d, act Q ∈ unitSolutions d A := by
      intro Q hQ
      refine ⟨?_, fun i => ?_⟩
      · rw [← Matrix.mul_assoc, X₀.2.1, Matrix.zero_mul]
      · have hGeq : (X₀.1 * Q) * (X₀.1 * Q)ᵀ = X₀.1 * X₀.1ᵀ := by
          calc
            (X₀.1 * Q) * (X₀.1 * Q)ᵀ = X₀.1 * (Q * Qᵀ) * X₀.1ᵀ := by
              rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
            _ = X₀.1 * (1 : Matrix (Fin d) (Fin d) ℝ) * X₀.1ᵀ := by rw [hQ.2.1]
            _ = X₀.1 * X₀.1ᵀ := by rw [Matrix.mul_one]
        have hdi : ((X₀.1 * Q) * (X₀.1 * Q)ᵀ) i i = (X₀.1 * X₀.1ᵀ) i i := by rw [hGeq]
        rw [Matrix.mul_apply, Matrix.mul_apply] at hdi
        have hdi' : (∑ j : Fin d, (X₀.1 * Q) i j ^ 2) = ∑ j : Fin d, (X₀.1 i j) ^ 2 := by
          simpa [Matrix.transpose_apply, sq] using hdi
        simpa [act, X₀.2.2 i] using hdi'
    have hact_fib : ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ SO d),
        gramMap ⟨act Q, hact_unit Q hQ⟩ = y := by
      intro Q hQ
      rw [← hX₀]
      apply Subtype.ext
      apply Prod.ext
      · calc
          (X₀.1 * Q) * (X₀.1 * Q)ᵀ = X₀.1 * (Q * Qᵀ) * X₀.1ᵀ := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = X₀.1 * (1 : Matrix (Fin d) (Fin d) ℝ) * X₀.1ᵀ := by rw [hQ.2.1]
          _ = X₀.1 * X₀.1ᵀ := by rw [Matrix.mul_one]
      · funext I
        change ((X₀.1 * Q).submatrix I id).det = (X₀.1.submatrix I id).det
        have hsub : (X₀.1 * Q).submatrix I id = X₀.1.submatrix I id * Q := by
          ext a b; simp [Matrix.mul_apply, Matrix.submatrix_apply]
        rw [hsub, Matrix.det_mul, hQ.2.2, mul_one]
    let ψ : SO d → unitSolutions d A := fun Q => ⟨act Q.1, hact_unit Q.1 Q.2⟩
    have hψ_cont : Continuous ψ :=
      (continuous_const.matrix_mul continuous_subtype_val).subtype_mk _
    have hfib_eq : gramMap ⁻¹' {y} = ψ '' Set.univ := by
      ext X
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hXy
        have hsame : gramMap X₀ = gramMap X := by rw [hX₀, hXy]
        have hGeq : X₀.1 * X₀.1ᵀ = X.1 * X.1ᵀ := congrArg (fun z => z.1.1) hsame
        have hMeq : ∀ I : Fin d → Fin n, (X₀.1.submatrix I id).det = (X.1.submatrix I id).det :=
          fun I => congrFun (congrArg (fun z => z.1.2) hsame) I
        obtain ⟨Q, hQ1, hQ2, hQ3, hX0Q⟩ := exists_specialOrthogonal_mul_eq hGeq hMeq
        exact ⟨⟨Q, hQ1, hQ2, hQ3⟩, Subtype.ext hX0Q⟩
      · rintro ⟨⟨Q, hQ⟩, rfl⟩
        exact hact_fib Q hQ
    rw [hfib_eq]
    have _ : ConnectedSpace (SO d) := Subtype.connectedSpace (isPathConnected_SO d).isConnected
    exact isConnected_univ.image ψ hψ_cont.continuousOn
  obtain ⟨e3⟩ := connectedComponents_equiv_of_isClosedMap_connected_fibers
    gramMap hgram_cont hgram_surj hgram_cont.isClosedMap hgram_fib
  exact ⟨(e1.trans e2).trans e3⟩

theorem part2 :
    ∃ (k n d : ℕ) (A : Matrix (Fin k) (Fin n) ℝ), 0 < n ∧ 0 < d ∧
      (∃ G, gramFeasible A G) ∧ solutions d A = ∅ := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if i = j then (1 : ℝ) else -(1 / 2 : ℝ)
  refine ⟨1, 3, 1, A, by decide, by decide, ⟨G, ?_, ?_, ?_⟩, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp [G, Matrix.transpose_apply, eq_comm]
    · intro x
      have hquad :
          star x ⬝ᵥ G.mulVec x =
            ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, G, Matrix.of_apply]
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [↓reduceIte, h01, h02, h10, h12, h20, h21]
        ring
      rw [hquad]
      positivity
  · intro i
    simp [G]
  · ext i j
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    fin_cases i
    fin_cases j
    · simp [A, G, Matrix.mul_apply, Fin.sum_univ_three, h10, h20]; norm_num
    · simp [A, G, Matrix.mul_apply, Fin.sum_univ_three, h01, h21]; norm_num
    · simp [A, G, Matrix.mul_apply, Fin.sum_univ_three, h02, h12]; norm_num
  · ext X
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hAX, s, hs, hrow⟩
    have hsum : X 0 0 + X 1 0 + X 2 0 = 0 := by
      have h00 : (A * X) 0 0 = 0 := by rw [hAX]; rfl
      simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using h00
    have h0 : (X 0 0) ^ 2 = s := by simpa [Fin.sum_univ_one] using hrow 0
    have h1 : (X 1 0) ^ 2 = s := by simpa [Fin.sum_univ_one] using hrow 1
    have h2 : (X 2 0) ^ 2 = s := by simpa [Fin.sum_univ_one] using hrow 2
    have h10 : X 1 0 = X 0 0 ∨ X 1 0 = -X 0 0 := by
      have hf : (X 1 0 - X 0 0) * (X 1 0 + X 0 0) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with ha | hb
      · left; linarith
      · right; linarith
    have h20 : X 2 0 = X 0 0 ∨ X 2 0 = -X 0 0 := by
      have hf : (X 2 0 - X 0 0) * (X 2 0 + X 0 0) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with ha | hb
      · left; linarith
      · right; linarith
    rcases h10 with h1a | h1b <;> rcases h20 with h2a | h2b <;> nlinarith

end MO497272

theorem OMA.solution : type_of% @OMA.S_mo_497272.main :=
  ⟨MO497272.part1, MO497272.part2⟩
