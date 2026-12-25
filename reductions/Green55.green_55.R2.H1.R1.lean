import OMAReductions.R_Green55_green_55_R2
import Mathlib

/-!
Reduction Green55.green_55.R2.H1.R1 of step Green55.green_55.R2.H1 (Ben Green's Open Problem 55).
Adapted under Apache License 2.0 from Mira Leung, miraleung/formal-conjectures-proofs (green-55,
PALOMAR-2026-12-09-000065, commit 685fd7877cffea5a0bbdba88015276fabf0b84c0), formalizing
N. Wrigley (hexagon:2611.00905v1).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace Green55
open scoped BigOperators Matrix ComplexOrder
open Complex

lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

lemma isStep_pi {G ι α : Type*} [Fintype ι] [Nonempty G] {L : ℕ}
    {F : ι → G × G → α} (hF : ∀ i, IsStep L (F i)) :
    IsStep (L ^ Fintype.card ι) (fun z i => F i z) := by
  classical
  choose P Q T hT using hF
  let e : (ι → Fin L) ≃ Fin (L ^ Fintype.card ι) :=
    (Fintype.equivFin (ι → Fin L)).trans
      (finCongr (by simp [Fintype.card_fin]))
  refine ⟨fun a => e (fun i => P i a), fun b => e (fun i => Q i b),
    fun u v i => T i (e.symm u i) (e.symm v i), fun a b => ?_⟩
  ext i
  simp only [Equiv.symm_apply_apply]
  exact hT i a b
lemma exists_grid_avoiding {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {a b : ℝ} (hab : a < b) (Q : ℕ) (hQ : 0 < Q)
    (m : ℕ) (Y : Ω → Fin m → ℝ) :
    let v := (b - a) / (2 * (Q : ℝ))
    ∃ k : Fin Q,
      let t := a + (2 * (k.val : ℝ) + 1) * v
      a ≤ t ∧ t ≤ b ∧
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - t| ≤ v / 2 then (1 : ℝ) else 0) ≤
        (m : ℝ) / (Q : ℝ) := by
  classical
  intro v
  have hv_pos : 0 < v := by
    dsimp only [v]; positivity
  let grid : Fin Q → ℝ := fun k => a + (2 * (k.val : ℝ) + 1) * v
  have hgrid_mem : ∀ k : Fin Q, a ≤ grid k ∧ grid k ≤ b := by
    intro k
    have hk_lt : (k.val : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast k.isLt
    constructor
    · dsimp only [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · dsimp only [grid, v]
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      have : (2 * (k.val : ℝ) + 1) * ((b - a) / (2 * (Q : ℝ))) ≤
          (2 * (Q : ℝ)) * ((b - a) / (2 * (Q : ℝ))) := by
        apply mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
  have hdisj : ∀ y : ℝ, ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ k : Fin Q, |y - grid k| ≤ v / 2
    · obtain ⟨k0, hk0⟩ := hex
      calc ∑ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0)
          = if |y - grid k0| ≤ v / 2 then 1 else 0 := by
            refine Finset.sum_eq_single k0 (fun k _ hne => ?_) (fun h => absurd (Finset.mem_univ k0) h)
            rw [if_neg]
            intro hk
            have hdiff : 2 * v ≤ |grid k - grid k0| := by
              have hne_val : k.val ≠ k0.val := fun h => hne (Fin.ext h)
              have h1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k0.val : ℝ)| := by
                rcases lt_or_gt_of_ne hne_val with hlt | hgt
                · have : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast hlt
                  rw [abs_of_neg (by linarith)]; linarith
                · have : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
                  rw [abs_of_pos (by linarith)]; linarith
              have hgd : grid k - grid k0 = (2 * v) * ((k.val : ℝ) - (k0.val : ℝ)) := by
                dsimp only [grid]; ring
              rw [hgd, abs_mul, abs_of_pos (by linarith)]
              nlinarith
            have htri : |grid k - grid k0| ≤ |y - grid k| + |y - grid k0| := by
              have : grid k - grid k0 = (y - grid k0) - (y - grid k) := by ring
              rw [this]
              linarith [abs_sub (y - grid k0) (y - grid k)]
            linarith
        _ = 1 := if_pos hk0
        _ ≤ 1 := le_rfl
    · push Not at hex
      have : ∀ k : Fin Q, (if |y - grid k| ≤ v / 2 then (1 : ℝ) else 0) = 0 :=
        fun k => if_neg (not_le.mpr (hex k))
      simp [this]
  have havg_le : ravg (fun k : Fin Q =>
      ravg (fun ω => if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)) ≤
      (m : ℝ) / (Q : ℝ) := by
    rw [ravg_comm]
    calc ravg (fun ω => ravg (fun k : Fin Q =>
            if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0))
        ≤ ravg (fun _ : Ω => (m : ℝ) / (Q : ℝ)) := by
          refine ravg_mono fun ω => ?_
          unfold ravg
          rw [Fintype.card_fin, show (m : ℝ) / (Q : ℝ) = (Q : ℝ)⁻¹ * (m : ℝ) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ k : Fin Q, (if ∃ j : Fin m, |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
              ≤ ∑ k : Fin Q, ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun k _ => ?_
                split_ifs with h
                · obtain ⟨j0, hj0⟩ := h
                  calc (1 : ℝ) = if |Y ω j0 - grid k| ≤ v / 2 then 1 else 0 := (if_pos hj0).symm
                    _ ≤ ∑ j : Fin m, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                        Finset.single_le_sum
                          (f := fun j : Fin m => if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0)
                          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
                · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
            _ = ∑ j : Fin m, ∑ k : Fin Q, (if |Y ω j - grid k| ≤ v / 2 then (1 : ℝ) else 0) :=
                Finset.sum_comm
            _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hdisj (Y ω j)
            _ = (m : ℝ) := by simp
      _ = (m : ℝ) / (Q : ℝ) := ravg_const _
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  obtain ⟨k, hk⟩ := exists_of_ravg_le havg_le
  exact ⟨k, (hgrid_mem k).1, (hgrid_mem k).2, hk⟩
lemma cfc_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) {μ : ℝ} {v : n → ℂ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    hA.cfc q *ᵥ v = (q μ : ℂ) • v := by
  let b := hA.eigenvectorBasis
  let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
    have h1 := (b.sum_repr vE).symm
    ext k
    have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
    simpa [vE] using hk
  have hcomp_zero : ∀ i : n, hA.eigenvalues i ≠ μ → b.repr vE i = 0 := by
    intro i hne
    have h1 : b.repr vE i = inner ℂ (b i) vE := b.repr_apply_apply vE i
    have h2 : inner ℂ (b i) vE = star (b i).ofLp ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h3 : ((hA.eigenvalues i : ℂ) - (μ : ℂ)) * (star (b i).ofLp ⬝ᵥ v) = 0 := by
      have hAi : A *ᵥ (b i).ofLp = (hA.eigenvalues i : ℂ) • (b i).ofLp := by
        have := hA.mulVec_eigenvectorBasis i
        ext k; simpa [b, Complex.real_smul] using congr_fun this k
      have hstar : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = star (b i).ofLp ⬝ᵥ (A *ᵥ v) := by
        rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
      have hl : star (A *ᵥ (b i).ofLp) ⬝ᵥ v = (hA.eigenvalues i : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hAi, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
      have hr : star (b i).ofLp ⬝ᵥ (A *ᵥ v) = (μ : ℂ) * (star (b i).ofLp ⬝ᵥ v) := by
        rw [hv, dotProduct_smul, smul_eq_mul]
      rw [hl, hr] at hstar
      linear_combination hstar
    rw [h1, h2]
    rcases mul_eq_zero.mp h3 with hsub | hdot
    · exfalso; apply hne
      have : (hA.eigenvalues i : ℂ) = (μ : ℂ) := sub_eq_zero.mp hsub
      exact Complex.ofReal_injective this
    · exact hdot
  have hcfc_basis : ∀ i : n, hA.cfc q *ᵥ (b i).ofLp = (q (hA.eigenvalues i) : ℂ) • (b i).ofLp := by
    intro i
    have hU_col : ∀ k, (hA.eigenvectorUnitary : Matrix n n ℂ) k i = (b i).ofLp k := by
      intro k; rfl
    have hU_mul : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ
        (b i).ofLp = Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j
      rw [Matrix.mulVec, dotProduct]
      have hstar : ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j =
          fun k => star ((b j).ofLp k) := by
        ext k; rfl
      have hsum : ∑ k : n, ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) j k *
          (b i).ofLp k = inner ℂ (b j) (b i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]; rfl
      rw [hsum, orthonormal_iff_ite.mp b.orthonormal j i, Pi.single_apply]
    have hcfc_eq : hA.cfc q = (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *
        ((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := rfl
    rw [hcfc_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul]
    have hdiag : Matrix.diagonal (fun j => (q (hA.eigenvalues j) : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) i (1 : ℂ) =
        (q (hA.eigenvalues i) : ℂ) • Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j; rw [Matrix.mulVec_diagonal]; simp [Pi.single_apply]; split_ifs with h <;> simp [h]
    rw [hdiag, Matrix.mulVec_smul]
    congr 1; ext k; simp [Matrix.mulVec_single]; exact hU_col k
  conv_lhs => rw [hv_sum]
  rw [Matrix.mulVec_sum]
  conv_rhs => rw [hv_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, hcfc_basis i, smul_smul, smul_smul]
  by_cases hμ : hA.eigenvalues i = μ
  · rw [hμ, mul_comm]
  · rw [hcomp_zero i hμ, mul_zero, zero_mul]
lemma matrix_eq_of_mulVec_eigenvectorBasis {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {M N : Matrix m n ℂ}
    (h : ∀ i : n, M *ᵥ (hA.eigenvectorBasis i).ofLp = N *ᵥ (hA.eigenvectorBasis i).ofLp) :
    M = N := by
  have hvec : ∀ v : n → ℂ, M *ᵥ v = N *ᵥ v := by
    intro v
    let b := hA.eigenvectorBasis
    let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hv_sum : v = ∑ i : n, b.repr vE i • (b i).ofLp := by
      have h1 := (b.sum_repr vE).symm
      ext k
      have hk := congr_arg (fun x : EuclideanSpace ℂ n => x.ofLp k) h1
      simpa [vE] using hk
    rw [hv_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h i]
  ext i j
  have := congr_fun (hvec (Pi.single (M := fun _ => ℂ) j (1 : ℂ))) i
  simpa using this
lemma cfc_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix.unitaryGroup n ℂ)
    (hUAU : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).IsHermitian) (q : ℝ → ℝ) :
    hUAU.cfc q = (U : Matrix n n ℂ) * hA.cfc q * (U : Matrix n n ℂ)ᴴ := by
  apply matrix_eq_of_mulVec_eigenvectorBasis hUAU
  intro i
  set v := (hUAU.eigenvectorBasis i).ofLp
  set μ := hUAU.eigenvalues i
  have hv : ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) *ᵥ v = (μ : ℂ) • v := by
    have := hUAU.mulVec_eigenvectorBasis i
    ext k; simpa [v, μ, Complex.real_smul] using congr_fun this k
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hw : A *ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ v) = (μ : ℂ) • ((U : Matrix n n ℂ)ᴴ *ᵥ v) := by
    have h1 := congr_arg ((U : Matrix n n ℂ)ᴴ *ᵥ ·) hv
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  rw [cfc_mulVec_of_mulVec_eq hUAU q hv]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_of_mulVec_eq hA q hw,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
public noncomputable def wKer {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (t : G) (z : G × G) : ℂ :=
  avg (fun p : G × G =>
    star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
    star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
    multiplicativeDerivative (t, t) f (p.1, p.2))
public noncomputable def xiVec {G : Type*} [AddCommGroup G]
    (f : G × G → ℂ) (z : G × G) (i : G) (p : G × G) : ℂ :=
  f (p.1 + i, z.2 + i) * f (z.1 + i, p.2 + i) * star (f (p.1 + i, p.2 + i))
public noncomputable def B_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix (G × G) G ℂ :=
  fun p i =>
    ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) * xiVec f z i p
public noncomputable def A_mat {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : Matrix G G ℂ :=
  fun i j => ((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i))
public noncomputable def vVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) : G → ℂ :=
  fun i => ((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) * star (f (z + (i, i)))
public def shiftMat {G : Type*} [AddCommGroup G] [DecidableEq G] (h : G) : Matrix G G ℂ :=
  fun i j => if j = i + h then 1 else 0
lemma shiftMat_mem_unitary {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) : shiftMat h ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, shiftMat]
  rw [Finset.sum_eq_single (i + h)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : i + h ≠ j + h := fun heq => hij (add_right_cancel heq)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
public def shiftU {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : G) :
    Matrix.unitaryGroup G ℂ :=
  ⟨shiftMat h, shiftMat_mem_unitary h⟩
lemma shiftMat_mulVec {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) (v : G → ℂ) (i : G) : (shiftMat h *ᵥ v) i = v (i + h) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat]
  · intro k _ hk; simp [shiftMat, hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
lemma shiftMat_add {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h k : G) : shiftMat (h + k) = shiftMat h * shiftMat k := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i + h)]
  · simp [shiftMat, add_assoc]
  · intro t _ ht; simp [shiftMat, ht]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
lemma wKer_eq_avg_xiVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G × G → ℂ) (z : G × G) (i j : G) :
    wKer f (j - i) (z + (i, i)) = avg (fun p : G × G => star (xiVec f z i p) * xiVec f z j p) := by
  unfold wKer
  let e : (G × G) ≃ (G × G) :=
    { toFun := fun p => (p.1 + i, p.2 + i)
      invFun := fun p => (p.1 - i, p.2 - i)
      left_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩
      right_inv := fun ⟨a, b⟩ => by simp only [Prod.mk.injEq]; exact ⟨by abel, by abel⟩ }
  rw [← avg_equiv e]
  refine avg_congr fun ⟨c, s⟩ => ?_
  have hj1 : c + i + (j - i) = c + j := by abel
  have hj2 : s + i + (j - i) = s + j := by abel
  have hj3 : z.1 + i + (j - i) = z.1 + j := by abel
  have hj4 : z.2 + i + (j - i) = z.2 + j := by abel
  simp only [e, Equiv.coe_fn_mk, multiplicativeDerivative, xiVec, Prod.mk_add_mk,
    Prod.fst_add, Prod.snd_add, star_mul', star_star, hj1, hj2, hj3, hj4]
  ring
lemma A_mat_eq_B_conjTranspose_mul_B {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) :
    A_mat f z = (B_mat f z)ᴴ * B_mat f z := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext i j
  rw [A_mat, wKer_eq_avg_xiVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, B_mat, avg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.card_prod, Nat.cast_mul]
  have hfac : ∀ p : G × G,
      (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ) (xiVec f z i p) *
      ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        xiVec f z j p) =
      (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by
    intro p
    have hsq : ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) *
        ((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹) =
        (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hNpos.le]
      field_simp [hNpos.ne']
    have hsqC : ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast hsq
    calc (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ) (xiVec f z i p) *
          ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            xiVec f z j p)
        = ((((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ) * (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (xiVec f z i p) * xiVec f z j p) := by ring
      _ = _ := by rw [hsqC]
  simp_rw [hfac, ← Finset.mul_sum]
  push_cast; ring
lemma A_mat_posSemidef {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).PosSemidef := by
  rw [A_mat_eq_B_conjTranspose_mul_B]
  exact Matrix.posSemidef_conjTranspose_mul_self (B_mat f z)
lemma A_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) (z : G × G) : (A_mat f z).IsHermitian :=
  (A_mat_posSemidef f z).isHermitian
lemma norm_xiVec_le_one {G : Type*} [AddCommGroup G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) (p : G × G) :
    ‖xiVec f z i p‖ ≤ 1 := by
  simp only [xiVec, norm_mul, norm_star]
  exact mul_le_one_of_le_one (mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)
lemma norm_wKer_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t : G) (z : G × G) :
    ‖wKer f t z‖ ≤ 1 := by
  unfold wKer
  calc ‖avg _‖ ≤ ravg (fun p : G × G =>
        ‖star (multiplicativeDerivative (t, t) f (p.1, z.2)) *
          star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          multiplicativeDerivative (t, t) f (p.1, p.2)‖) := norm_avg_le _
    _ ≤ ravg (fun _ : G × G => (1 : ℝ)) := ravg_mono fun p => by
        have hmd : ∀ w, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
          simp only [multiplicativeDerivative, norm_mul, norm_star]
          exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
        simp only [norm_mul, norm_star]
        exact mul_le_one_of_le_one (mul_le_one_of_le_one (hmd _) (norm_nonneg _) (hmd _)) (norm_nonneg _) (hmd _)
    _ = 1 := ravg_const _
lemma A_mat_trace_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, (A_mat_isHermitian f z).eigenvalues i ≤ 1 := by
  have htr : ∑ i : G, (A_mat_isHermitian f z).eigenvalues i = (A_mat f z).trace.re := by
    have h1 := (A_mat_isHermitian f z).trace_eq_sum_eigenvalues
    rw [h1, Complex.re_sum]
    simp
  rw [htr, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  calc ∑ i : G, (A_mat f z i i).re
      ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [A_mat]
        rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
        have hle : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
          (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
        nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
lemma A_mat_eigenvalues_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (z : G × G) (i : G) :
    0 ≤ (A_mat_isHermitian f z).eigenvalues i :=
  (A_mat_posSemidef f z).eigenvalues_nonneg i
lemma A_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    A_mat f (z + (h, h)) = shiftMat h * A_mat f z * (shiftMat h)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (j + h)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i + h)]
    · simp only [shiftMat, Matrix.conjTranspose_apply, ↓reduceIte, one_mul, mul_one, star_one, A_mat]
      have h1 : (j + h) - (i + h) = j - i := by abel
      have h2 : z + (i + h, i + h) = z + (h, h) + (i, i) := by
        ext <;> simp <;> abel
      rw [h1, h2]
    · intro k _ hk; simp [shiftMat, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro k _ hk; simp [shiftMat, Matrix.conjTranspose_apply, hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm
lemma vVec_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G × G → ℂ) (z : G × G) (h : G) :
    vVec f (z + (h, h)) = shiftMat h *ᵥ vVec f z := by
  ext i
  rw [shiftMat_mulVec]
  simp only [vVec]
  have h1 : z + (h, h) + (i, i) = z + (i + h, i + h) := by ext <;> simp <;> abel
  rw [h1]
lemma vVec_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : G, ‖vVec f z i‖ ^ 2 ≤ (Fintype.card G : ℝ)⁻¹ := by
    intro i
    simp only [vVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (Fintype.card G : ℝ))⁻¹),
      norm_star, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    have : ‖f (z + (i, i))‖ ^ 2 ≤ 1 := by nlinarith [hf (z + (i, i)), norm_nonneg (f (z + (i, i)))]
    nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ by positivity]
  calc ∑ i : G, ‖vVec f z i‖ ^ 2 ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
lemma ravg_vVec_A_mat {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) = cubeAvg f := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * f (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (f (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (f (z + (i, i)) * (starRingEnd ℂ) (f (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) f (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) f z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) f z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]
  unfold cubeAvg
  simp_rw [boxNorm4_eq_boxNorm4']
  refine ravg_congr fun t => ?_
  unfold boxNorm4' wKer
  congr 1
  rw [avg_prod, avg_prod]
  refine avg_congr fun a => ?_
  rw [avg_prod]
  conv_lhs =>
    arg 1; intro b; rw [avg_prod, ← avg_const_mul]
    arg 1; intro c; rw [← avg_const_mul]
  rw [avg_comm]
  refine avg_congr fun c => ?_
  rw [avg_prod]
  refine avg_congr fun b => ?_
  refine avg_congr fun s => ?_
  ring
public noncomputable def P_mat {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : Matrix G G ℂ :=
  (A_mat_isHermitian f z).cfc (fun s => if lam < s then (1 : ℝ) else 0)
lemma P_mat_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : (P_mat f lam z).IsHermitian :=
  isHermitian_cfc _ _
lemma P_mat_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) : P_mat f lam z * P_mat f lam z = P_mat f lam z := by
  unfold P_mat
  rw [cfc_mul_cfc]
  congr 1; ext s; split_ifs <;> simp
lemma P_mat_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (lam : ℝ) (z : G × G) (h : G) :
    P_mat f lam (z + (h, h)) = shiftMat h * P_mat f lam z * (shiftMat h)ᴴ := by
  unfold P_mat
  have htr := A_mat_translate f z h
  have h1 := cfc_conj_unitary (A_mat_isHermitian f z) (shiftU h)
    (by change (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h)))
    (fun s => if lam < s then (1 : ℝ) else 0)
  have heq : (A_mat_isHermitian f (z + (h, h))).cfc (fun s => if lam < s then (1 : ℝ) else 0) =
      (show (shiftMat h * A_mat f z * (shiftMat h)ᴴ).IsHermitian by
        rw [← htr]; exact A_mat_isHermitian f (z + (h, h))).cfc
        (fun s => if lam < s then (1 : ℝ) else 0) := by
    congr!
  rw [heq]; exact h1
lemma P_mat_trace_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (P_mat f lam z).trace =
      ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℂ) := by
  unfold P_mat Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  have hcyc : (((A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues) *
      (star (A_mat_isHermitian f z).eigenvectorUnitary : Matrix G G ℂ)).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ (fun s => if lam < s then (1 : ℝ) else 0) ∘
        (A_mat_isHermitian f z).eigenvalues)).trace := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hcyc, Matrix.trace_diagonal]
  simp only [Function.comp_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp
lemma P_mat_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) :
    ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      lam⁻¹ := by
  have hsum : lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ) ≤
      ∑ i : G, (A_mat_isHermitian f z).eigenvalues i := by
    calc lam * ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i), lam := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i),
            (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : G, (A_mat_isHermitian f z).eigenvalues i :=
          Finset.sum_le_univ_sum_of_nonneg (A_mat_eigenvalues_nonneg f z)
  have h1 := hsum.trans (A_mat_trace_le_one hf z)
  calc ((Finset.univ.filter (fun i : G => lam < (A_mat_isHermitian f z).eigenvalues i)).card : ℝ)
      = lam⁻¹ * (lam * _) := by field_simp [hlam.ne']
    _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ := mul_one _
lemma P_mat_diag_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i : G) :
    (Fintype.card G : ℝ) * (P_mat f lam z i i).re ≤ lam⁻¹ := by
  have hpsd : ((A_mat_isHermitian f z).cfc
      (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)).PosSemidef := by
    apply cfc_posSemidef
    intro k
    have hk := A_mat_eigenvalues_nonneg f z k
    split_ifs with hlt
    · have : 1 ≤ lam⁻¹ * (A_mat_isHermitian f z).eigenvalues k := by
        rw [← inv_mul_cancel₀ hlam.ne']
        exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hlam.le)
      linarith
    · nlinarith [inv_nonneg.mpr hlam.le]
  have hmat : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) =
      ((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z := by
    have hsub : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
        P_mat f lam z = ((lam⁻¹ : ℝ) : ℂ) • A_mat f z := by
      unfold P_mat
      rw [cfc_add_cfc]
      have hsimp : (fun s => (lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) +
          if lam < s then (1 : ℝ) else 0) = fun s => lam⁻¹ * s := by ext s; ring
      rw [hsimp]
      have hconst : (A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s) =
          (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) * (A_mat_isHermitian f z).cfc id := by
        rw [cfc_mul_cfc]; rfl
      rw [hconst, cfc_id]
      have hc : (A_mat_isHermitian f z).cfc (fun _ => lam⁻¹) = ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam⁻¹) ∘ (A_mat_isHermitian f z).eigenvalues) =
            ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      rw [hc, Matrix.smul_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq hsub
  have hdiag_nn : 0 ≤ ((((lam⁻¹ : ℝ) : ℂ) • A_mat f z - P_mat f lam z) i i).re := by
    rw [← hmat]
    have hq := hpsd.re_dotProduct_nonneg (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
    have hval : star (Pi.single (M := fun _ => ℂ) i (1 : ℂ)) ⬝ᵥ
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0) *ᵥ
          Pi.single (M := fun _ => ℂ) i (1 : ℂ)) =
        ((A_mat_isHermitian f z).cfc (fun s => lam⁻¹ * s - if lam < s then (1 : ℝ) else 0)) i i := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hval] at hq
    exact hq
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, A_mat] at hdiag_nn
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (wKer f (i - i) (z + (i, i))).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_wKer_le_one hf _ _)
  have hP_le : (P_mat f lam z i i).re ≤ lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) := by
    have : lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re) ≤
        lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    have hinvC : (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (i - i) (z + (i, i))).re =
        (Fintype.card G : ℝ)⁻¹ * (wKer f (i - i) (z + (i, i))).re := by
      rw [show ((Fintype.card G : ℝ)⁻¹ : ℂ) = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hinvC] at hdiag_nn
    linarith
  calc (Fintype.card G : ℝ) * (P_mat f lam z i i).re
      ≤ (Fintype.card G : ℝ) * (lam⁻¹ * ((Fintype.card G : ℝ)⁻¹ * 1)) :=
        mul_le_mul_of_nonneg_left hP_le hNpos.le
    _ = lam⁻¹ := by field_simp [hNpos.ne']
lemma ravg_P_mat_vVec_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    cubeAvg f - lam ≤ ravg (fun z : G × G => ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2) := by
  have hpt : ∀ z : G × G,
      (star (vVec f z) ⬝ᵥ (A_mat f z *ᵥ vVec f z)).re ≤
      lam + ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
    intro z
    have hle1 : (A_mat f z).PosSemidef := A_mat_posSemidef f z
    have hev_le : ∀ k : G, (A_mat_isHermitian f z).eigenvalues k ≤ 1 := by
      intro k
      calc (A_mat_isHermitian f z).eigenvalues k
          ≤ ∑ j : G, (A_mat_isHermitian f z).eigenvalues j :=
            Finset.single_le_sum (fun j _ => A_mat_eigenvalues_nonneg f z j) (Finset.mem_univ k)
        _ ≤ 1 := A_mat_trace_le_one hf z
    have hpsd : ((A_mat_isHermitian f z).cfc
        (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk1 := hev_le k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) =
        (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z - A_mat f z := by
      have h1 : (A_mat_isHermitian f z).cfc (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s) +
          A_mat f z = (lam : ℂ) • (1 : Matrix G G ℂ) + P_mat f lam z := by
        conv_lhs => arg 2; rw [← cfc_id (A_mat_isHermitian f z)]
        rw [cfc_add_cfc]
        have hsimp : (fun s => lam + (if lam < s then (1 : ℝ) else 0) - s + id s) =
            fun s => lam + if lam < s then (1 : ℝ) else 0 := by ext s; simp
        rw [hsimp, ← cfc_add_cfc]
        congr 1
        unfold Matrix.IsHermitian.cfc
        have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
            (lam : ℂ) • (1 : Matrix G G ℂ) := by
          ext a b; by_cases h : a = b <;> simp [h]
        rw [this, map_smul, map_one]
      exact eq_sub_of_add_eq h1
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul] at hre
    have hv_ip : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hP_ip : (star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have h1 : star (vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) =
          star (P_mat f lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hv_ip, hP_ip] at hre
    have hv1 := vVec_norm_sq_le_one hf z
    nlinarith
  have havg := ravg_mono hpt
  rw [ravg_vVec_A_mat, ravg_add, ravg_const] at havg
  linarith
public structure DiagonalData {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G × G → ℂ) (δ : ℝ) (r L : ℕ) (ζ : ℝ) where
  lam : ℝ
  hlam_lo : δ / 8 ≤ lam
  hlam_hi : lam ≤ δ / 4
  m_rank : G → ℕ
  hm_rank_le : ∀ d, m_rank d ≤ r
  U : G × G → Matrix G (Fin r) ℂ
  hU_proj : ∀ z, U z * (U z)ᴴ = P_mat f lam z
  hU_act : ∀ z, (U z)ᴴ * U z =
    Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0)
  u : G × G → Fin r → ℂ
  hu_def : ∀ z, u z = (U z)ᴴ *ᵥ vVec f z
  ℓ : G × G → Fin r → ℂ
  hℓ_def : ∀ z k, ℓ z k = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * U z 0 k
  σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_def : ∀ h z, (σ h z : Matrix (Fin r) (Fin r) ℂ) =
    (U (z + (h, h)))ᴴ * shiftMat h * U z +
      (1 - Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0))
  Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ
  hΦ_def : ∀ z, Φ z = σ z.2 (z.1 - z.2, 0)
  u0 : G → Fin r → ℂ
  hu0_def : ∀ d, u0 d = u (d, 0)
  ℓ_tilde : G × G → Fin r → ℂ
  hℓ_tilde_step : IsStep L ℓ_tilde
  hℓ_tilde_norm : ∀ z, ∑ k : Fin r, ‖ℓ_tilde z k‖ ^ 2 ≤ (lam⁻¹) ^ 2
  hℓ_tilde_err : ravg (fun z : G × G => ∑ k : Fin r, ‖ℓ_tilde z k - ℓ z k‖ ^ 2) ≤ ζ ^ 2
  σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ
  hσ_tilde_step : ∀ h, IsStep L (σ_tilde h)
  hσ_tilde_err : ∀ h, ravg (fun z : G × G =>
    frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2
public def DiagonalData.P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun k : Fin r => if k.val < D.m_rank d then (1 : ℂ) else 0)
lemma DiagonalData.P_act_isHermitian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    (D.P_act d).IsHermitian := by
  ext i j
  simp only [DiagonalData.P_act, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij, Ne.symm hij]
lemma DiagonalData.P_act_mul_self {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (d : G) :
    D.P_act d * D.P_act d = D.P_act d := by
  unfold DiagonalData.P_act
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp
lemma DiagonalData.U_mul_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.U z * D.P_act (z.1 - z.2) = D.U z := by
  have h0 : frobSq (D.U z - D.U z * D.P_act (z.1 - z.2)) = 0 := by
    rw [frobSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      (D.P_act_isHermitian _).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := D.hU_act z
    have h2 : (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [← Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h3 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * D.U z = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, h1, D.P_act_mul_self]
    have h4 : D.P_act (z.1 - z.2) * (D.U z)ᴴ * (D.U z * D.P_act (z.1 - z.2)) = D.P_act (z.1 - z.2) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.U z)ᴴ, h1, D.P_act_mul_self, D.P_act_mul_self]
    rw [h1, h2, h3, h4]; simp
  exact (sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp h0)).symm
lemma DiagonalData.P_mat_mul_U {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    P_mat f D.lam z * D.U z = D.U z := by
  rw [← D.hU_proj z, Matrix.mul_assoc, D.hU_act z]
  exact D.U_mul_P_act z
lemma DiagonalData.U_mul_σ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  rw [D.hσ_def h z, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
  have hinact : D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2) = 0 := by
    rw [← hd, D.U_mul_P_act (z + (h, h)), sub_self]
  change D.U (z + (h, h)) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z) +
    (D.U (z + (h, h)) - D.U (z + (h, h)) * D.P_act (z.1 - z.2)) = shiftMat h * D.U z
  rw [hinact, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.hU_proj (z + (h, h)),
    P_mat_translate, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shiftMat h)ᴴ, show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
    Matrix.one_mul, Matrix.mul_assoc (shiftMat h), D.P_mat_mul_U z]
lemma DiagonalData.σ_comm_P_act {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2) =
      D.P_act (z.1 - z.2) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) := by
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hPU : D.P_act (z.1 - z.2) * (D.U (z + (h, h)))ᴴ = (D.U (z + (h, h)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h, h)))
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
    exact h1
  rw [D.hσ_def h z]
  change ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2))) * D.P_act (z.1 - z.2) =
    D.P_act (z.1 - z.2) * ((D.U (z + (h, h)))ᴴ * shiftMat h * D.U z + (1 - D.P_act (z.1 - z.2)))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    D.P_act_mul_self, sub_self, add_zero, add_zero,
    Matrix.mul_assoc, Matrix.mul_assoc, D.U_mul_P_act z,
    ← Matrix.mul_assoc (D.P_act _), ← Matrix.mul_assoc (D.P_act _), hPU, Matrix.mul_assoc]
lemma DiagonalData.σ_cocycle {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h k : G) (z : G × G) :
    D.σ h (z + (k, k)) * D.σ k z = D.σ (h + k) z := by
  apply Subtype.ext
  have hd : (z + (k, k)).1 - (z + (k, k)).2 = z.1 - z.2 := by simp
  have hz : z + (k, k) + (h, h) = z + (h + k, h + k) := by ext <;> dsimp <;> abel
  have hPU_hk : D.P_act (z.1 - z.2) * (D.U (z + (h + k, h + k)))ᴴ = (D.U (z + (h + k, h + k)))ᴴ := by
    have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (h + k, h + k)))
    have hd2 : (z + (h + k, h + k)).1 - (z + (h + k, h + k)).2 = z.1 - z.2 := by simp
    rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd2] at h1
    exact h1
  have hU_k_P : (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc ((D.U (z + (k, k)))ᴴ * shiftMat k),
      D.U_mul_P_act z, sub_self]
  change (D.σ h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) * (D.σ k z : Matrix (Fin r) (Fin r) ℂ) =
    (D.σ (h + k) z : Matrix (Fin r) (Fin r) ℂ)
  rw [D.hσ_def h (z + (k, k)), D.hσ_def k z, D.hσ_def (h + k) z, hz]
  change ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k)) + (1 - D.P_act ((z + (k, k)).1 - (z + (k, k)).2))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z + (1 - D.P_act (z.1 - z.2))) =
    (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z + (1 - D.P_act (z.1 - z.2))
  rw [hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h11 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
      ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) =
      (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
    calc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) *
          ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * (D.U (z + (k, k)) * (D.U (z + (k, k)))ᴴ) *
            shiftMat k * D.U z := by simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat h * P_mat f D.lam (z + (k, k)) * shiftMat k * D.U z := by
          rw [D.hU_proj]
      _ = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * (P_mat f D.lam z * D.U z) := by
          rw [P_mat_translate]
          have hss : (shiftMat k)ᴴ * shiftMat k = 1 := Unitary.coe_star_mul_self (shiftU k)
          calc (D.U (z + (h + k, h + k)))ᴴ * shiftMat h *
                (shiftMat k * P_mat f D.lam z * (shiftMat k)ᴴ) * shiftMat k * D.U z
              = (D.U (z + (h + k, h + k)))ᴴ * (shiftMat h * shiftMat k) * P_mat f D.lam z *
                  ((shiftMat k)ᴴ * shiftMat k) * D.U z := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hss, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (D.U (z + (h + k, h + k)))ᴴ * shiftMat (h + k) * D.U z := by
          rw [D.P_mat_mul_U z, ← shiftMat_add h k]
  have h12 : ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h * D.U (z + (k, k))) * (1 - D.P_act (z.1 - z.2)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc ((D.U (z + (h + k, h + k)))ᴴ * shiftMat h), ← hd, D.U_mul_P_act, sub_self]
  have h21 : (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z) = 0 := by
    have hPU_k : D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ = (D.U (z + (k, k)))ᴴ := by
      have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act (z + (k, k)))
      rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq, hd] at h1
      exact h1
    calc (1 - D.P_act (z.1 - z.2)) * ((D.U (z + (k, k)))ᴴ * shiftMat k * D.U z)
        = (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z -
            D.P_act (z.1 - z.2) * (D.U (z + (k, k)))ᴴ * shiftMat k * D.U z := by
          rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPU_k, sub_self]
  have h22 : (1 - D.P_act (z.1 - z.2)) * (1 - D.P_act (z.1 - z.2)) = 1 - D.P_act (z.1 - z.2) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, D.P_act_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  rw [h11, h12, h21, h22, add_zero, zero_add]
lemma DiagonalData.Φ_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.Φ (z + (h, h)) = D.σ h z * D.Φ z := by
  rw [D.hΦ_def (z + (h, h)), D.hΦ_def z]
  have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  have hadd : (z + (h, h)).2 = h + z.2 := by simp [add_comm]
  rw [hd, hadd, ← D.σ_cocycle h z.2 (z.1 - z.2, 0), hz]
lemma DiagonalData.u_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (h : G) (z : G × G) :
    D.u (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u z := by
  rw [D.hu_def (z + (h, h)), D.hu_def z, vVec_translate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have hsig : (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.U z)ᴴ = (D.U (z + (h, h)))ᴴ * shiftMat h := by
    have h2 : D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ) = shiftMat h * D.U z := D.U_mul_σ h z
    have h3 : (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ * (D.U (z + (h, h)))ᴴ = (D.U z)ᴴ * (shiftMat h)ᴴ := by
      rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_mul]
    have h4 := congr_arg (fun M => (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * M * shiftMat h) h3
    rw [← Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ),
      show (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 from
        Unitary.coe_mul_star_self (D.σ h z),
      Matrix.one_mul,
      Matrix.mul_assoc (D.σ h z : Matrix (Fin r) (Fin r) ℂ), Matrix.mul_assoc (D.U z)ᴴ,
      show (shiftMat h)ᴴ * shiftMat h = 1 from Unitary.coe_star_mul_self (shiftU h),
      Matrix.mul_one] at h4
    exact h4.symm
  exact hsig.symm
lemma DiagonalData.u_eq_Φ_mulVec_u0 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.u z = (D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2) := by
  have hz : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
  rw [D.hΦ_def z, D.hu0_def, ← D.u_translate z.2 (z.1 - z.2, 0), hz]
lemma DiagonalData.u_active {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ) (z : G × G) :
    D.P_act (z.1 - z.2) *ᵥ D.u z = D.u z := by
  rw [D.hu_def z, Matrix.mulVec_mulVec]
  congr 1
  have h1 := congr_arg Matrix.conjTranspose (D.U_mul_P_act z)
  rw [Matrix.conjTranspose_mul, (D.P_act_isHermitian _).eq] at h1
  exact h1
lemma DiagonalData.u_norm_sq_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.u z k‖ ^ 2 ≤ 1 := by
  have h1 : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
    have hl : (∑ k : Fin r, ‖D.u z k‖ ^ 2 : ℝ) = (star (D.u z) ⬝ᵥ D.u z).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hr : (∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 : ℝ) =
        (star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hl, hr]; congr 1
    rw [D.hu_def z, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_proj z,
      Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, P_mat_mul_self]
  rw [h1]
  have hP_le : ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 ≤ ∑ i : G, ‖vVec f z i‖ ^ 2 := by
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k; split_ifs <;> norm_num
    have hmat : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) =
        1 - P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => 1 - if D.lam < s then (1 : ℝ) else 0) +
          P_mat f D.lam z = 1 := by
        unfold P_mat; rw [cfc_add_cfc]
        have : (fun s => 1 - (if D.lam < s then (1 : ℝ) else 0) + (if D.lam < s then (1 : ℝ) else 0)) =
            fun _ => (1 : ℝ) := by ext s; ring
        rw [this, cfc_const_one]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec f z)
    rw [hmat, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re] at hre
    have hv : (star (vVec f z) ⬝ᵥ vVec f z).re = ∑ i : G, ‖vVec f z i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    have hPv : (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re =
        ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2 := by
      have : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
          star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
        rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, P_mat_mul_self]
      rw [this, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    linarith
  exact hP_le.trans (vVec_norm_sq_le_one hf z)
lemma DiagonalData.ℓ_norm_sq_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 ≤ D.lam⁻¹ := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have h1 : ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 = (Fintype.card G : ℝ) * (P_mat f D.lam z 0 0).re := by
    have hP00 : P_mat f D.lam z 0 0 = ∑ k : Fin r, D.U z 0 k * star (D.U z 0 k) := by
      rw [← D.hU_proj z, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [hP00, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hNpos.le, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [h1]
  exact P_mat_diag_le hf hlam z 0
lemma DiagonalData.corr_f_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) :
    cubeAvg f - D.lam ≤ ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam0 : 0 ≤ D.lam := le_trans (by positivity) D.hlam_lo
  have hpt : ∀ z : G × G, ∑ k : Fin r, D.ℓ z k * D.u z k =
      (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) 0 := by
    intro z
    rw [← D.hU_proj z, ← Matrix.mulVec_mulVec, ← D.hu_def z, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D.hℓ_def z k]; ring
  have havg_eq : ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
      ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
    have hshift : ∀ i : G,
        ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re) =
        ravg (fun z : G × G => ((Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) := by
      intro i
      rw [← ravg_add_right (i, i) (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)]
      refine ravg_congr fun z => ?_
      rw [hpt (z + (i, i)), P_mat_translate, vVec_translate, Matrix.mulVec_mulVec,
        Matrix.mul_assoc _ (shiftMat i)ᴴ,
        show (shiftMat i)ᴴ * shiftMat i = 1 from Unitary.coe_star_mul_self (shiftU i),
        Matrix.mul_one, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
      have hfz : f (z + (i, i)) = (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) := by
        simp only [vVec, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        have hsc : (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
        rw [← mul_assoc, hsc, one_mul]
      rw [hfz]
      have hsqC : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) =
          (Fintype.card G : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hNpos.le
      have hmul : (Real.sqrt (Fintype.card G : ℝ) : ℂ) * star (vVec f z i) *
          ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (P_mat f D.lam z *ᵥ vVec f z) i) =
          ((Fintype.card G : ℝ) : ℂ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by
        calc _ = ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
              (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i) := by ring
          _ = _ := by rw [hsqC]; push_cast; rfl
      rw [hmul, Complex.re_ofReal_mul]
    calc ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)
        = ravg (fun _i : G => ravg (fun z : G × G => (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re)) :=
          (ravg_const _).symm
      _ = ravg (fun i : G => ravg (fun z : G × G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_congr hshift
      _ = ravg (fun z : G × G => ravg (fun i : G =>
            (Fintype.card G : ℝ) * (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re)) :=
          ravg_comm _
      _ = ravg (fun z : G × G => ∑ i : G, ‖(P_mat f D.lam z *ᵥ vVec f z) i‖ ^ 2) := by
          refine ravg_congr fun z => ?_
          unfold ravg
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
          have h1 : (∑ i : G, (star (vVec f z i) * (P_mat f D.lam z *ᵥ vVec f z) i).re) =
              (star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z)).re := by
            rw [dotProduct, Complex.re_sum]; rfl
          have h2 : star (vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) =
              star (P_mat f D.lam z *ᵥ vVec f z) ⬝ᵥ (P_mat f D.lam z *ᵥ vVec f z) := by
            rw [Matrix.star_mulVec, (P_mat_isHermitian f D.lam z).eq, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, P_mat_mul_self]
          rw [h1, h2, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
  rw [havg_eq]
  exact ravg_P_mat_vVec_ge hf hlam0
lemma ravg_vVec_A_mat_cross {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (f g : G × G → ℂ) :
    ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)).re) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ z : G × G,
      star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z) =
      avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) := by
    intro z
    rw [dotProduct]
    unfold avg A_mat vVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) = ((Fintype.card G : ℝ)⁻¹ : ℂ) := by
      have : (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Real.sqrt (Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
      exact_mod_cast this
    have hj : z + (i, i) + (j - i, j - i) = z + (j, j) := by ext <;> simp
    simp only [multiplicativeDerivative, hj, Complex.star_def]
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * g (z + (i, i)) *
          (((Fintype.card G : ℝ)⁻¹ : ℂ) * wKer f (j - i) (z + (i, i)) *
            ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (g (z + (j, j)))))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((Fintype.card G : ℝ)⁻¹ : ℂ) *
          (g (z + (i, i)) * (starRingEnd ℂ) (g (z + (j, j))) * wKer f (j - i) (z + (i, i))) := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  have h1 : ravg (fun z : G × G => (star (vVec g z) ⬝ᵥ (A_mat f z *ᵥ vVec g z)).re) =
      (avg (fun z : G × G => avg (fun i : G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))))).re := by
    rw [← avg_re]; congr 1; exact avg_congr hpt
  rw [h1, avg_comm]
  have hshift : ∀ i : G,
      avg (fun z : G × G => avg (fun j : G =>
        multiplicativeDerivative (j - i, j - i) g (z + (i, i)) *
        wKer f (j - i) (z + (i, i)))) =
      avg (fun t : G => avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g z * wKer f t z)) := by
    intro i
    rw [avg_add_right (i, i) (fun z : G × G => avg (fun j : G =>
      multiplicativeDerivative (j - i, j - i) g z * wKer f (j - i) z))]
    rw [avg_comm]
    let e : G ≃ G := Equiv.subRight i
    rw [← avg_equiv e.symm]
    refine avg_congr fun t => ?_
    simp [e]
  simp_rw [hshift, avg_const]
  rw [avg_re]
lemma boxNorm4'_star {G : Type*} [Fintype G] [Nonempty G] (h : G × G → ℂ) :
    boxNorm4' (fun z => star (h z)) = boxNorm4' h := by
  unfold boxNorm4'
  have hconj : avg (fun w : G × G × G × G =>
        star (h (w.1, w.2.2.1)) * star (star (h (w.1, w.2.2.2))) *
        star (star (h (w.2.1, w.2.2.1))) * star (h (w.2.1, w.2.2.2))) =
      star (avg (fun w : G × G × G × G =>
        h (w.1, w.2.2.1) * star (h (w.1, w.2.2.2)) *
        star (h (w.2.1, w.2.2.1)) * h (w.2.1, w.2.2.2))) := by
    unfold avg
    simp only [star_mul', Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  rw [hconj, Complex.star_def, Complex.conj_re]
lemma DiagonalData.active_nondegeneracy {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {r L : ℕ} {ζ : ℝ} (D : DiagonalData f δ r L ζ)
    (F : G × G → Fin r → ℂ)
    (hF_norm : ∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1)
    (hF_act : ∀ z, D.P_act (z.1 - z.2) *ᵥ F z = F z)
    (hF_equiv : ∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) :
    let g : G × G → ℂ := fun z => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k
    (∀ z, ‖g z‖ ≤ 1) ∧
    D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤ cubeAvg g := by
  intro g
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlam : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hlam1 : D.lam ≤ 1 := le_trans D.hlam_hi (by linarith)
  have hg_bound : ∀ z, ‖g z‖ ≤ 1 := by
    intro z
    have hcs : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤
        (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) := by
      have h1 : ‖∑ k : Fin r, D.ℓ z k * F z k‖ ≤ ∑ k : Fin r, ‖D.ℓ z k‖ * ‖F z k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin r => ‖D.ℓ z k‖)
        (fun k : Fin r => ‖F z k‖)
      nlinarith [norm_nonneg (∑ k : Fin r, D.ℓ z k * F z k)]
    have hℓ := D.ℓ_norm_sq_le hf hδ z
    have hF := hF_norm z
    have hsq : ‖g z‖ ^ 2 ≤ 1 := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_pow]
      have hprod : (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ D.lam⁻¹ * 1 :=
        mul_le_mul hℓ hF (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hlam.le)
      have hle : D.lam ^ 2 * ‖∑ k : Fin r, D.ℓ z k * F z k‖ ^ 2 ≤ D.lam ^ 2 * D.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (hcs.trans (by linarith)) (sq_nonneg _)
      have hsimp : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hlam.ne']
      linarith
    nlinarith [norm_nonneg (g z)]
  refine ⟨hg_bound, ?_⟩
  let g' : G × G → ℂ := fun z => star (g z)
  have hvg' : ∀ z : G × G, vVec g' z = (D.lam : ℂ) • (D.U z *ᵥ F z) := by
    intro z; ext h
    simp only [vVec, g', g, star_star, Pi.smul_apply, smul_eq_mul]
    rw [hF_equiv h z]
    have hsum : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
        (Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h := by
      have h1 : ∑ k : Fin r, D.ℓ (z + (h, h)) k * ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) k =
          (Real.sqrt (Fintype.card G : ℝ) : ℂ) *
            ((D.U (z + (h, h)) * (D.σ h z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ F z) 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [D.hℓ_def (z + (h, h)) k]; ring
      rw [h1, D.U_mul_σ h z, ← Matrix.mulVec_mulVec, shiftMat_mulVec, zero_add]
    rw [hsum]
    have hsc : (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr hNpos).ne'
    calc (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) *
          ((D.lam : ℂ) * ((Real.sqrt (Fintype.card G : ℝ) : ℂ) * (D.U z *ᵥ F z) h))
        = ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ) : ℂ)) *
          ((D.lam : ℂ) * (D.U z *ᵥ F z) h) := by ring
      _ = (D.lam : ℂ) * (D.U z *ᵥ F z) h := by rw [hsc, one_mul]
  have hlower : ∀ z : G × G,
      D.lam ^ 3 * (∑ k : Fin r, ‖F z k‖ ^ 2) ≤ (star (vVec g' z) ⬝ᵥ (A_mat f z *ᵥ vVec g' z)).re := by
    intro z
    have hpsd : ((A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0)).PosSemidef := by
      apply cfc_posSemidef; intro k
      have hk := A_mat_eigenvalues_nonneg f z k
      split_ifs with hlt <;> linarith
    have hmat : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) =
        A_mat f z - (D.lam : ℂ) • P_mat f D.lam z := by
      have hadd : (A_mat_isHermitian f z).cfc (fun s => s - D.lam * if D.lam < s then (1 : ℝ) else 0) +
          (D.lam : ℂ) • P_mat f D.lam z = A_mat f z := by
        have hc : (D.lam : ℂ) • P_mat f D.lam z =
            (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) := by
          unfold P_mat
          have h1 : (A_mat_isHermitian f z).cfc (fun s => D.lam * if D.lam < s then (1 : ℝ) else 0) =
              (A_mat_isHermitian f z).cfc (fun _ => D.lam) *
                (A_mat_isHermitian f z).cfc (fun s => if D.lam < s then (1 : ℝ) else 0) := by
            rw [cfc_mul_cfc]
          rw [h1]
          have h2 : (A_mat_isHermitian f z).cfc (fun _ => D.lam) = (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
            unfold Matrix.IsHermitian.cfc
            have : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ => D.lam) ∘ (A_mat_isHermitian f z).eigenvalues) =
                (D.lam : ℂ) • (1 : Matrix G G ℂ) := by
              ext a b; by_cases h : a = b <;> simp [h]
            rw [this, map_smul, map_one]
          rw [h2, Matrix.smul_mul, Matrix.one_mul]
        rw [hc, cfc_add_cfc]
        have : (fun s => s - D.lam * (if D.lam < s then (1 : ℝ) else 0) +
            D.lam * (if D.lam < s then (1 : ℝ) else 0)) = id := by ext s; simp
        rw [this, cfc_id]
      exact eq_sub_of_add_eq hadd
    have hre := hpsd.re_dotProduct_nonneg (vVec g' z)
    rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at hre
    simp only [RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hre
    have hPv : P_mat f D.lam z *ᵥ vVec g' z = vVec g' z := by
      rw [hvg' z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.P_mat_mul_U z]
    have hv_norm : (star (vVec g' z) ⬝ᵥ vVec g' z).re = D.lam ^ 2 * ∑ k : Fin r, ‖F z k‖ ^ 2 := by
      rw [hvg' z, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hUF : star (D.U z *ᵥ F z) ⬝ᵥ (D.U z *ᵥ F z) = star (F z) ⬝ᵥ F z := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, D.hU_act z]
        change star (F z) ⬝ᵥ (D.P_act (z.1 - z.2) *ᵥ F z) = star (F z) ⬝ᵥ F z
        rw [hF_act z]
      rw [hUF, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq]
      congr 1
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
    rw [hPv, hv_norm] at hre
    linarith
  have hstep1 : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => (avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)).re) := by
    rw [← ravg_vVec_A_mat_cross, ← ravg_const_mul]
    exact ravg_mono hlower
  have hupper : ∀ t : G,
      ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
    intro t
    have hmd_f : ∀ w : G × G, ‖multiplicativeDerivative (t, t) f w‖ ≤ 1 := fun w => by
      simp only [multiplicativeDerivative, norm_mul, norm_star]
      exact mul_le_one_of_le_one (hf _) (norm_nonneg _) (hf _)
    have hsplit : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z) =
        avg (fun p : G × G => multiplicativeDerivative (t, t) f p *
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))) := by
      unfold wKer
      conv_lhs =>
        arg 1; intro z; rw [← avg_const_mul]
      rw [avg_comm]
      refine avg_congr fun p => ?_
      rw [← avg_const_mul]
      refine avg_congr fun z => ?_; ring
    have h1 : ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ≤
        ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) := by
      rw [hsplit]
      exact (norm_avg_le _).trans (ravg_mono fun p => by
        rw [norm_mul]
        calc ‖multiplicativeDerivative (t, t) f p‖ * _
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (hmd_f p) (norm_nonneg _)
          _ = _ := one_mul _)
    have hpt4 : ∀ p : G × G,
        ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4 ≤
        boxNorm4' (multiplicativeDerivative (t, t) g) := by
      intro p
      have hbox_eq : boxNorm4' (multiplicativeDerivative (t, t) g') =
          boxNorm4' (multiplicativeDerivative (t, t) g) := by
        have hfn : multiplicativeDerivative (t, t) g' = fun z => star (multiplicativeDerivative (t, t) g z) := by
          ext z; simp [multiplicativeDerivative, g', star_mul']
        rw [hfn, boxNorm4'_star]
      rw [← hbox_eq]
      have hassoc : avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
          (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2)))) =
          avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
            star (multiplicativeDerivative (t, t) f (p.1, z.2))) :=
        avg_congr fun z => by ring
      rw [hassoc]
      exact norm_avg_mul_prod_pow_four_le_boxNorm4'
        (multiplicativeDerivative (t, t) g')
        (u := fun a => star (multiplicativeDerivative (t, t) f (a, p.2)))
        (v := fun b => star (multiplicativeDerivative (t, t) f (p.1, b)))
        (fun a => by rw [norm_star]; exact hmd_f _)
        (fun b => by rw [norm_star]; exact hmd_f _)
    have havg_pow4 : ∀ (Y : G × G → ℝ), (∀ p, 0 ≤ Y p) → (ravg Y) ^ 4 ≤ ravg (fun p => (Y p) ^ 4) := by
      intro Y hY
      have h1' := ravg_sq_le_ravg_sq Y
      have h2' := ravg_sq_le_ravg_sq (fun p => (Y p) ^ 2)
      have hnn : 0 ≤ (ravg Y) ^ 2 := sq_nonneg _
      calc (ravg Y) ^ 4 = ((ravg Y) ^ 2) ^ 2 := by ring
        _ ≤ (ravg (fun p => (Y p) ^ 2)) ^ 2 := by nlinarith
        _ ≤ ravg (fun p => ((Y p) ^ 2) ^ 2) := h2'
        _ = ravg (fun p => (Y p) ^ 4) := ravg_congr fun p => by ring
    have hnn1 : 0 ≤ ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
        (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
          star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖) :=
      ravg_nonneg fun _ => norm_nonneg _
    calc ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4
        ≤ (ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖)) ^ 4 :=
          pow_le_pow_left₀ hnn1 h1 4
      _ ≤ ravg (fun p : G × G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z *
            (star (multiplicativeDerivative (t, t) f (z.1, p.2)) *
              star (multiplicativeDerivative (t, t) f (p.1, z.2))))‖ ^ 4) :=
          havg_pow4 _ (fun _ => norm_nonneg _)
      _ ≤ ravg (fun _ : G × G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hpt4
      _ = boxNorm4' (multiplicativeDerivative (t, t) g) := ravg_const _
  have hlhs_nn : 0 ≤ D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) :=
    mul_nonneg (pow_nonneg hlam.le 3) (ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle_norm : D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) ≤
      ravg (fun t : G => ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖) :=
    hstep1.trans (ravg_mono fun t => Complex.re_le_norm _)
  have hpow4_t : (ravg (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 ≤
      ravg (fun t : G => ‖avg (fun z : G × G =>
        multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := by
    have h1' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖)
    have h2' := ravg_sq_le_ravg_sq (fun t : G => ‖avg (fun z : G × G =>
      multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 2)
    calc (ravg _) ^ 4 = ((ravg _) ^ 2) ^ 2 := by ring
      _ ≤ (ravg (fun t => _ ^ 2)) ^ 2 := by nlinarith [sq_nonneg (ravg (fun t : G =>
          ‖avg (fun z : G × G => multiplicativeDerivative (t, t) g' z * wKer f t z)‖))]
      _ ≤ ravg (fun t => (_ ^ 2) ^ 2) := h2'
      _ = ravg (fun t => _ ^ 4) := ravg_congr fun _ => by ring
  calc D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4
      = (D.lam ^ 3 * ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 := by ring
    _ ≤ (ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖)) ^ 4 :=
        pow_le_pow_left₀ hlhs_nn hle_norm 4
    _ ≤ ravg (fun t : G => ‖avg (fun z : G × G =>
          multiplicativeDerivative (t, t) g' z * wKer f t z)‖ ^ 4) := hpow4_t
    _ ≤ ravg (fun t : G => boxNorm4' (multiplicativeDerivative (t, t) g)) := ravg_mono hupper
    _ = cubeAvg g := by unfold cubeAvg; exact ravg_congr fun t => (boxNorm4_eq_boxNorm4' _).symm
lemma ravg_sum {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι) (g : ι → Ω → ℝ) :
    ravg (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, ravg (fun z => g i z) := by
  unfold ravg; rw [Finset.sum_comm, Finset.mul_sum]

public def SpectralCoordsProp : Prop :=
  ∀ {δ ζ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ζ →
    ∃ L : ℕ, 0 < L ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
        (f : G × G → ℂ), (∀ z, ‖f z‖ ≤ 1) → cubeAvg f ≥ δ →
        Nonempty (DiagonalData f δ (Nat.ceil (8 / δ)) L ζ)

namespace SeparatingFields
public noncomputable def mingapM {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  if hH : H.IsHermitian then
    if hr : 2 ≤ r then
      Finset.inf' (Finset.univ : Finset (Fin (r - 1)))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j => |hH.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
          hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|)
    else 0
  else 0
lemma mingapM_nonneg {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ mingapM H := by
  unfold mingapM
  split_ifs with hH hr
  · exact Finset.le_inf' _ _ fun j _ => abs_nonneg _
  · exact le_rfl
  · exact le_rfl
lemma mingapM_le_gap {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (j k : Fin (Fintype.card (Fin r))) (hjk : j ≠ k) :
    mingapM H ≤ |hH.eigenvalues₀ j - hH.eigenvalues₀ k| := by
  have hanti := hH.eigenvalues₀_antitone
  have hstep : ∀ a : Fin (Fintype.card (Fin r)), (ha : a.val + 1 < r) →
      mingapM H ≤ hH.eigenvalues₀ a - hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩ := by
    intro a ha
    have hinf : mingapM H ≤ |hH.eigenvalues₀ ⟨a.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩| := by
      unfold mingapM
      rw [dif_pos hH, dif_pos hr]
      exact Finset.inf'_le (fun i : Fin (r - 1) => |hH.eigenvalues₀ ⟨i.val, by simp; omega⟩ -
        hH.eigenvalues₀ ⟨i.val + 1, by simp; omega⟩|) (Finset.mem_univ ⟨a.val, by omega⟩)
    have hle : hH.eigenvalues₀ ⟨a.val + 1, by simp; omega⟩ ≤ hH.eigenvalues₀ a :=
      hanti (show a ≤ ⟨a.val + 1, by simp; omega⟩ from Nat.le_succ _)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hinf
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hja : j.val + 1 < r := by
      have hk := k.isLt; simp at hk; have : j.val < k.val := hlt; omega
    have h1 := hstep j hja
    have h2 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩ :=
      hanti (show (⟨j.val + 1, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≤ k from hlt)
    have h3 : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ j := hanti hlt.le
    rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    linarith
  · have hka : k.val + 1 < r := by
      have hj := j.isLt; simp at hj; have : k.val < j.val := hgt; omega
    have h1 := hstep k hka
    have h2 : hH.eigenvalues₀ j ≤ hH.eigenvalues₀ ⟨k.val + 1, by simp; omega⟩ :=
      hanti (show (⟨k.val + 1, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≤ j from hgt)
    have h3 : hH.eigenvalues₀ j ≤ hH.eigenvalues₀ k := hanti hgt.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h3)]
    linarith
lemma mingapM_pos_of_injective {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (hinj : Function.Injective hH.eigenvalues) :
    0 < mingapM H := by
  unfold mingapM
  rw [dif_pos hH, dif_pos hr]
  rw [Finset.lt_inf'_iff]
  intro j _
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hinj0 : Function.Injective hH.eigenvalues₀ := by
    intro a b hab
    let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
    have h1 : hH.eigenvalues (e.symm a) = hH.eigenvalues (e.symm b) := by
      change hH.eigenvalues₀ (e (e.symm a)) = hH.eigenvalues₀ (e (e.symm b))
      simpa using hab
    exact e.symm.injective (hinj h1)
  have hne : (⟨j.val, by simp; omega⟩ : Fin (Fintype.card (Fin r))) ≠
      ⟨j.val + 1, by simp; omega⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp only at hv
    omega
  exact hne (hinj0 heq)
lemma abs_mingapM_sub_le {r : ℕ} (hr : 2 ≤ r) {H H' : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {w : ℝ}
    (hweyl : ∀ j : Fin (Fintype.card (Fin r)), |hH.eigenvalues₀ j - hH'.eigenvalues₀ j| ≤ w) :
    |mingapM H - mingapM H'| ≤ 2 * w := by
  have hone : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ j, |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ w) →
      mingapM A - mingapM B ≤ 2 * w := by
    intro A B hA hB hw
    unfold mingapM
    rw [dif_pos hA, dif_pos hr, dif_pos hB, dif_pos hr]
    have hne : (Finset.univ : Finset (Fin (r - 1))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_mem_eq_inf' hne
      (fun j : Fin (r - 1) => |hB.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
        hB.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|)
    rw [hmin]
    have hle : Finset.inf' Finset.univ hne
        (fun j : Fin (r - 1) => |hA.eigenvalues₀ ⟨j.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j.val + 1, by simp; omega⟩|) ≤
        |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| :=
      Finset.inf'_le _ hj0
    have hw1 := hw ⟨j0.val, by simp; omega⟩
    have hw2 := hw ⟨j0.val + 1, by simp; omega⟩
    have htri : |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| -
        |hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
          hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| ≤ 2 * w := by
      have h1 := abs_sub_abs_le_abs_sub
        (hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ - hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)
        (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ - hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)
      have h2 : |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
            hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩) -
          (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
            hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)| ≤ 2 * w := by
        calc |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
              hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩) -
            (hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
              hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)|
            = |(hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩) -
              (hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩)| := by ring_nf
          _ ≤ |hA.eigenvalues₀ ⟨j0.val, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val, by simp; omega⟩| +
              |hA.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩ -
                hB.eigenvalues₀ ⟨j0.val + 1, by simp; omega⟩| := abs_sub _ _
          _ ≤ w + w := add_le_add hw1 hw2
          _ = 2 * w := by ring
      linarith
    linarith
  rw [abs_le]
  constructor
  · have := hone hH' hH (fun j => by rw [abs_sub_comm]; exact hweyl j)
    linarith
  · exact hone hH hH' hweyl
lemma antitone_eq_of_map_eq {k : ℕ} {f g : Fin k → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hle : ∀ (a b : Fin k → ℝ), Antitone a → Antitone b →
      Finset.univ.val.map a = Finset.univ.val.map b → ∀ i : Fin k, a i ≤ b i := by
    intro a b ha hb hm i
    by_contra hlt; push Not at hlt
    have hcnt : (Finset.univ.filter fun j : Fin k => a i ≤ a j).card =
        (Finset.univ.filter fun j : Fin k => a i ≤ b j).card := by
      have h1 : ∀ c : Fin k → ℝ,
          (Finset.univ.filter fun j : Fin k => a i ≤ c j).card =
          Multiset.countP (fun x : ℝ => a i ≤ x) (Finset.univ.val.map c) := by
        intro c
        rw [Multiset.countP_map]
        rfl
      rw [h1 a, h1 b, hm]
    have hge_a : i.val + 1 ≤ (Finset.univ.filter fun j : Fin k => a i ≤ a j).card := by
      have hsub : Finset.univ.filter (fun j : Fin k => j ≤ i) ⊆
          Finset.univ.filter (fun j : Fin k => a i ≤ a j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ha hj
      have hcard_le : (Finset.univ.filter fun j : Fin k => j ≤ i).card = i.val + 1 := by
        have heq : Finset.univ.filter (fun j : Fin k => j ≤ i) = Finset.Iic i := by
          ext j; simp
        rw [heq, Fin.card_Iic]
      rw [← hcard_le]; exact Finset.card_le_card hsub
    have hle_b : (Finset.univ.filter fun j : Fin k => a i ≤ b j).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j : Fin k => a i ≤ b j) ⊆
          Finset.univ.filter (fun j : Fin k => j < i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge; push Not at hge
        have := hb hge
        linarith
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j < i).card = i.val := by
        have heq : Finset.univ.filter (fun j : Fin k => j < i) = Finset.Iio i := by
          ext j; simp
        rw [heq, Fin.card_Iio]
      rw [← hcard_lt]; exact Finset.card_le_card hsub
    omega
  funext i
  exact le_antisymm (hle f g hf hg hmap i) (hle g f hg hf hmap.symm i)
lemma hermitian_eigenvalues₀_map_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) :
    Finset.univ.val.map hA.eigenvalues₀ = Finset.univ.val.map hA.eigenvalues := by
  let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
  have h2 : Finset.univ.val.map hA.eigenvalues =
      (Finset.univ.val.map e).map hA.eigenvalues₀ := by
    rw [Multiset.map_map]; rfl
  rw [h2]
  congr 1
  have hbij : (Finset.univ : Finset (Fin r)).map e.toEmbedding = Finset.univ := by
    ext x; simp
  have hval := congr_arg Finset.val hbij.symm
  rw [Finset.map_val] at hval
  exact hval
lemma roots_prod_X_sub_C_eq {α : Type*} [Fintype α] (f : α → ℂ) :
    (∏ i : α, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Polynomial.X_sub_C_ne_zero (f i))]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
lemma mingapM_conj_unitary {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    mingapM ((U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) = mingapM H := by
  let H' : Matrix (Fin r) (Fin r) ℂ :=
    (U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ
  have hH' : H'.IsHermitian := by
    change ((U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ)ᴴ = _
    simp only [H', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  have hchar_eq : H'.charpoly = H.charpoly := by
    dsimp only [H']
    have hUU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hchar_herm : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian),
      A.charpoly = ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    intro A hA
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  rw [hchar_herm H' hH', hchar_herm H hH] at hchar_eq
  have hroots := congr_arg Polynomial.roots hchar_eq
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i =>
        ((g i : ℝ) : ℂ)) = (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms : Finset.univ.val.map hH'.eigenvalues₀ = Finset.univ.val.map hH.eigenvalues₀ := by
    rw [hermitian_eigenvalues₀_map_eq hH', hermitian_eigenvalues₀_map_eq hH]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  have heig : hH'.eigenvalues₀ = hH.eigenvalues₀ :=
    antitone_eq_of_map_eq hH'.eigenvalues₀_antitone hH.eigenvalues₀_antitone hms
  unfold mingapM
  rw [dif_pos hH', dif_pos hr, dif_pos hH, dif_pos hr, heig]
public def matUnit {r : ℕ} (u v : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => if i = u ∧ j = v then 1 else 0
public def SeparatingFieldProp : Prop := ∀ {r : ℕ} (hr : 2 ≤ r)
    {η κ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hweyl_frob : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (Fin r))),
      |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ frobNorm (A - B)),
let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
    let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
    let m_max := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
        {L : ℕ}, 0 < L →
        ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
        κ ≤ (lam ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4 →
        ∀ (m_rank : G → ℕ)
        (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
        (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
        (cRow cRowTilde : G × G → Fin r → ℂ)
        {ζ e : ℝ}, 0 < ζ → 0 < e → 16 * ζ ≤ ε → 16 * ζ ≤ e →
        (∀ h z, (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
          (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ)) →
        (∀ z (l : Fin r), m_rank (z.1 - z.2) ≤ l.val →
          (Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (Φ z : Matrix (Fin r) (Fin r) ℂ) =
            matUnit l l) →
        (∀ z,
          (Φ z : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) =
          Matrix.diagonal (fun k : Fin r => if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *
            (Φ z : Matrix (Fin r) (Fin r) ℂ)) →
        (∀ z (k : Fin r), m_rank (z.1 - z.2) ≤ k.val → cRow z k = 0) →
        (∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1) →
        (∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1) →
        IsStep L cRowTilde →
        ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 →
        (∀ h, IsStep L (σ_tilde h)) →
        (∀ h, ravg (fun z : G × G =>
          frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) - (σ h z : Matrix (Fin r) (Fin r) ℂ))) ≤
          ζ ^ 2) →
        (∀ (F : G × G → Fin r → ℂ),
          (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
          (∀ z, Matrix.diagonal (fun k : Fin r =>
            if k.val < m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ
            F z = F z) →
          (∀ h z, F (z + (h, h)) = (σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
          lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
            ravg (fun w : G × G × G × G =>
              ‖avg (fun h : G =>
                let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
                g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
                star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2)) →
        (∀ (X : G → ((G × G × G × G) × (Fin r × Fin r × Fin r × Fin r)) → ℂ),
          ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
          ∀ {q : ℕ}, 0 < q →
            ∃ s : Fin q → G,
              ravg (fun i =>
                ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) →
        (∀ (X : G → ((G × G) × (Fin r × Fin r)) → ℂ),
          ravg (fun ω => ravg (fun i => ‖X ω i‖ ^ 2)) ≤ 1 →
          ∀ {q : ℕ}, 0 < q →
            ∃ s : Fin q → G,
              ravg (fun i =>
                ‖(q : ℂ)⁻¹ * (∑ j : Fin q, X (s j) i) - avg (fun ω => X ω i)‖ ^ 2) ≤ (q : ℝ)⁻¹) →
        (∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
          (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
          ∃ D : Matrix.unitaryGroup (Fin r) ℂ,
            frobSq ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z -
                Z * (D : Matrix (Fin r) (Fin r) ℂ)) ≤
              Real.sqrt ((r : ℝ) ^ 3) *
                frobNorm ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) *
                  (Z * Zᴴ) * (U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)ᴴ -
                  Z * Zᴴ)) →
        ∀ (roundDisk : ℕ → ℂ → ℂ) (roundDiskIdx : (M : ℕ) → ℂ → Fin ((2 * M + 1) * (2 * M + 1))),
        (∀ M, ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z,
          roundDisk M z = f (roundDiskIdx M z)) →
        (∀ M z, ‖roundDisk M z‖ ≤ 1) →
        (∀ M, 0 < M → ∀ z, ‖z‖ ≤ 1 → ‖z - roundDisk M z‖ ≤ 4 / (M : ℝ)) →
        let q_det := Nat.ceil (4 / ε ^ 2) + 1
        let K := L ^ (4 * q_det)
        let M_e := Nat.ceil (8 / (e / 8)) + 1
        let L_Xe := (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ m_max
        let q_e := Nat.ceil (16 / e ^ 2) + 1
        let L_A := (L * L_Xe) ^ q_e
        ∃ (A_star A_approx : G × G → Matrix (Fin r) (Fin r) ℂ),
          (∀ z, (A_star z).IsHermitian) ∧
          (∀ z, frobSq (A_star z) ≤ 1) ∧
          (∀ h z, A_star (z + (h, h)) =
            (σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
              (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ) ∧
          ravg (fun z : G × G =>
            @ite ℝ (mingapM (A_star z) ≤ γ) (Classical.propDecidable _) 1 0) < η ∧
          IsStep L_A A_approx ∧
          (∀ z, (A_approx z).IsHermitian) ∧
          (∀ z, frobSq (A_approx z) ≤ 1) ∧
          ravg (fun z : G × G => frobSq (A_approx z - A_star z)) ≤ e ^ 2

end SeparatingFields

open scoped BigOperators
open Complex
section EigenbasisScalarization
open scoped Matrix
open Matrix
open SeparatingFields (mingapM mingapM_nonneg mingapM_le_gap mingapM_pos_of_injective
  abs_mingapM_sub_le antitone_eq_of_map_eq hermitian_eigenvalues₀_map_eq
  roots_prod_X_sub_C_eq mingapM_conj_unitary)
public noncomputable def scalarizeT (e : ℝ) : ℝ := e / 100
public noncomputable def scalarizeQg (r : ℕ) (e : ℝ) : ℕ :=
  Nat.ceil (4000 * (r : ℝ) / (scalarizeT e) ^ 2) + 1
public noncomputable def scalarizeThetaG (r : ℕ) (γ e : ℝ) : ℝ :=
  γ / (8 * (scalarizeQg r e : ℝ))
public noncomputable def scalarizeQp (r : ℕ) (e : ℝ) : ℕ :=
  Nat.ceil (4000 * (r : ℝ) ^ 3 / (scalarizeT e) ^ 2) + 1
public noncomputable def scalarizeThetaP (r : ℕ) (e : ℝ) : ℝ :=
  1 / (24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ))
public noncomputable def scalarizeDStar (r : ℕ) (γ e : ℝ) : ℝ :=
  min (scalarizeThetaG r γ e / 8)
    (min (γ * scalarizeThetaP r e / 64)
      (γ * scalarizeT e / (3840 * (r : ℝ))))
public noncomputable def scalarizeA (r : ℕ) (γ e : ℝ) : ℝ :=
  scalarizeT e * scalarizeDStar r γ e / (100 * ((r : ℝ) + 1))
lemma scalarizeT_pos {e : ℝ} (he : 0 < e) : 0 < scalarizeT e := by
  unfold scalarizeT; positivity
lemma scalarizeQg_pos (r : ℕ) (e : ℝ) : 0 < scalarizeQg r e := by
  unfold scalarizeQg; omega
lemma scalarizeQp_pos (r : ℕ) (e : ℝ) : 0 < scalarizeQp r e := by
  unfold scalarizeQp; omega
lemma scalarizeThetaG_pos (r : ℕ) {γ e : ℝ} (hγ : 0 < γ) :
    0 < scalarizeThetaG r γ e := by
  unfold scalarizeThetaG
  have hq : (0 : ℝ) < (scalarizeQg r e : ℝ) := Nat.cast_pos.mpr (scalarizeQg_pos r e)
  positivity
lemma scalarizeThetaP_pos {r : ℕ} (hr : 2 ≤ r) (e : ℝ) :
    0 < scalarizeThetaP r e := by
  unfold scalarizeThetaP
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (0 : ℝ) < (scalarizeQp r e : ℝ) := Nat.cast_pos.mpr (scalarizeQp_pos r e)
  positivity
lemma scalarizeDStar_pos {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ} (hγ : 0 < γ) (he : 0 < e) :
    0 < scalarizeDStar r γ e := by
  unfold scalarizeDStar
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have htg := scalarizeThetaG_pos r hγ (e := e)
  have htp := scalarizeThetaP_pos hr e
  have ht := scalarizeT_pos he
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
lemma scalarizeA_pos {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ} (hγ : 0 < γ) (he : 0 < e) :
    0 < scalarizeA r γ e := by
  unfold scalarizeA
  have ht := scalarizeT_pos he
  have hd := scalarizeDStar_pos hr hγ he
  positivity
lemma scalarizeA_ge_poly {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ}
    (hγ : 0 < γ) (he : 0 < e) (he1 : e ≤ 1 / 2) :
    γ * e ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5) ≤ scalarizeA r γ e := by
  have hr1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  set t : ℝ := scalarizeT e
  have ht : 0 < t := scalarizeT_pos he
  have ht_le : t ≤ 1 / 200 := by dsimp only [t, scalarizeT]; linarith
  have hrt2 : (1 : ℝ) ≤ (r : ℝ) / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    nlinarith
  have hQg_le : (scalarizeQg r e : ℝ) ≤ 4002 * (r : ℝ) / t ^ 2 := by
    unfold scalarizeQg
    push_cast
    change (Nat.ceil (4000 * (r : ℝ) / t ^ 2) : ℝ) + 1 ≤ 4002 * (r : ℝ) / t ^ 2
    have hceil : (Nat.ceil (4000 * (r : ℝ) / t ^ 2) : ℝ) < 4000 * (r : ℝ) / t ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiff : 4002 * (r : ℝ) / t ^ 2 - 4000 * (r : ℝ) / t ^ 2 = 2 * ((r : ℝ) / t ^ 2) := by
      ring
    linarith
  have hQp_le : (scalarizeQp r e : ℝ) ≤ 4002 * (r : ℝ) ^ 3 / t ^ 2 := by
    unfold scalarizeQp
    push_cast
    change (Nat.ceil (4000 * (r : ℝ) ^ 3 / t ^ 2) : ℝ) + 1 ≤ 4002 * (r : ℝ) ^ 3 / t ^ 2
    have hceil : (Nat.ceil (4000 * (r : ℝ) ^ 3 / t ^ 2) : ℝ) <
        4000 * (r : ℝ) ^ 3 / t ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrt3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht)]
      nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have hdiff : 4002 * (r : ℝ) ^ 3 / t ^ 2 - 4000 * (r : ℝ) ^ 3 / t ^ 2 =
        2 * ((r : ℝ) ^ 3 / t ^ 2) := by ring
    linarith
  have hQg_pos : (0 : ℝ) < (scalarizeQg r e : ℝ) := Nat.cast_pos.mpr (scalarizeQg_pos r e)
  have hQp_pos : (0 : ℝ) < (scalarizeQp r e : ℝ) := Nat.cast_pos.mpr (scalarizeQp_pos r e)
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    conv_rhs => rw [← Real.sqrt_sq hrpos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd_lo : γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4) ≤ scalarizeDStar r γ e := by
    unfold scalarizeDStar
    refine le_min ?_ (le_min ?_ ?_)
    · unfold scalarizeThetaG
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 8 * (scalarizeQg r e : ℝ) * 8 ≤ 8 * (4002 * (r : ℝ) / t ^ 2) * 8 := by linarith
      have h2 : γ * t ^ 2 * (8 * (scalarizeQg r e : ℝ) * 8) ≤
          γ * t ^ 2 * (8 * (4002 * (r : ℝ) / t ^ 2) * 8) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : γ * t ^ 2 * (8 * (4002 * (r : ℝ) / t ^ 2) * 8) = 256128 * γ * (r : ℝ) := by
        field_simp [ht.ne']; ring
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      nlinarith
    · unfold scalarizeThetaP
      have hmul_pos : 0 < 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) := by positivity
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) * 64 ≤
          24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64 := by
        have hstep1 : 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) ≤
            24 * (r : ℝ) * (scalarizeQp r e : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hQp_pos.le
        have hstep2 : 24 * (r : ℝ) * (scalarizeQp r e : ℝ) ≤
            24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) :=
          mul_le_mul_of_nonneg_left hQp_le (by positivity)
        linarith
      have h2 : γ * t ^ 2 * (24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) * 64) ≤
          γ * t ^ 2 * (24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : γ * t ^ 2 * (24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64) =
          6147072 * γ * (r : ℝ) ^ 4 := by
        field_simp [ht.ne']; ring
      nlinarith [pow_pos hrpos 4]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      have h1 : γ * t ^ 2 * (3840 * (r : ℝ)) ≤ γ * t * (6200000 * (r : ℝ) ^ 4) := by
        have ht1 : t ^ 2 ≤ t := by nlinarith
        have hgt : γ * t ^ 2 ≤ γ * t := mul_le_mul_of_nonneg_left ht1 hγ.le
        have hrr : 3840 * (r : ℝ) ≤ 6200000 * (r : ℝ) ^ 4 := by nlinarith
        exact mul_le_mul hgt hrr (by positivity) (by positivity)
      exact h1
  unfold scalarizeA
  have hrp1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by linarith
  calc γ * e ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5)
      = γ * (100 * t) ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5) := by
        dsimp only [t, scalarizeT]; ring_nf
    _ = t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) *
          (1240000000 / 10 ^ 10) := by
        field_simp [hrpos.ne']; ring
    _ ≤ t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) * 1 := by
        apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) := mul_one _
    _ ≤ t * scalarizeDStar r γ e / (100 * ((r : ℝ) + 1)) := by
        have hnn : 0 ≤ t * scalarizeDStar r γ e :=
          mul_nonneg ht.le (scalarizeDStar_pos hr hγ he).le
        exact div_le_div₀ hnn
          (mul_le_mul_of_nonneg_left hd_lo ht.le)
          (by positivity)
          (by linarith)
lemma norm_normalize_sub_le {r : ℕ} (v w : Fin r → ℂ) {b : ℝ} (hb : 0 < b)
    (hv : b ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) (hw : b ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2)) :
    let nv := Real.sqrt (∑ i, ‖v i‖ ^ 2)
    let nw := Real.sqrt (∑ i, ‖w i‖ ^ 2)
    Real.sqrt (∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2) ≤
      (2 / b) * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
  intro nv nw
  have hnv : 0 < nv := lt_of_lt_of_le hb hv
  have hnw : 0 < nw := lt_of_lt_of_le hb hw
  have hnw_sq : nw ^ 2 = ∑ i, ‖w i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvec_tri : ∀ (x y : Fin r → ℂ),
      Real.sqrt (∑ i, ‖x i + y i‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖x i‖ ^ 2) + Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
    intro x y
    have hX : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    have hcs : ∑ i : Fin r, ‖x i‖ * ‖y i‖ ≤
        Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
      rw [← Real.sqrt_mul hX]
      have hnn : 0 ≤ ∑ i : Fin r, ‖x i‖ * ‖y i‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖))
    have hexp : ∑ i, ‖x i + y i‖ ^ 2 ≤
        (∑ i, ‖x i‖ ^ 2) + 2 * (∑ i, ‖x i‖ * ‖y i‖) + ∑ i, ‖y i‖ ^ 2 := by
      calc ∑ i, ‖x i + y i‖ ^ 2
          ≤ ∑ i, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := norm_add_le (x i) (y i)
            have hneg : -(‖x i‖ + ‖y i‖) ≤ ‖x i + y i‖ := by
              linarith [norm_nonneg (x i + y i), norm_nonneg (x i), norm_nonneg (y i)]
            have h2 : ‖x i + y i‖ ^ 2 ≤ (‖x i‖ + ‖y i‖) ^ 2 := sq_le_sq' hneg h1
            linarith
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hrev_tri : |nw - nv| ≤ Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    rw [abs_le]
    have h1 : nw ≤ nv + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
      have hsub : ∑ i, ‖w i - v i‖ ^ 2 = ∑ i, ‖v i - w i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
      dsimp only [nw, nv]
      calc Real.sqrt (∑ i, ‖w i‖ ^ 2)
          = Real.sqrt (∑ i, ‖v i + (w i - v i)‖ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
        _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖w i - v i‖ ^ 2) := hvec_tri _ _
        _ = Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by rw [hsub]
    have h2 : nv ≤ nw + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
      dsimp only [nw, nv]
      calc Real.sqrt (∑ i, ‖v i‖ ^ 2)
          = Real.sqrt (∑ i, ‖w i + (v i - w i)‖ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
        _ ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := hvec_tri _ _
    constructor <;> linarith
  let x : Fin r → ℂ := fun i => ((nv⁻¹ : ℝ) : ℂ) * (v i - w i)
  let y : Fin r → ℂ := fun i => (((nv⁻¹ - nw⁻¹ : ℝ) : ℂ)) * w i
  have hxy : ∀ i, ((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i = x i + y i := by
    intro i; dsimp only [x, y]; push_cast; ring
  have hx_norm : Real.sqrt (∑ i, ‖x i‖ ^ 2) = nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    have h1 : ∑ i, ‖x i‖ ^ 2 = nv⁻¹ ^ 2 * ∑ i, ‖v i - w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), mul_pow]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnv.le)]
  have hy_norm : Real.sqrt (∑ i, ‖y i‖ ^ 2) = |nw - nv| / nv := by
    have h1 : ∑ i, ‖y i‖ ^ 2 = (nv⁻¹ - nw⁻¹) ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, ← hnw_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hnw.le]
    have hdiff : nv⁻¹ - nw⁻¹ = (nw - nv) / (nv * nw) := by field_simp [hnv.ne', hnw.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hnv hnw)]
    field_simp [hnv.ne', hnw.ne']
  have hle1 : Real.sqrt (∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2) ≤
      nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) + |nw - nv| / nv := by
    have hrew : ∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2 =
        ∑ i, ‖x i + y i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hxy i]
    rw [hrew]
    exact (hvec_tri x y).trans (by rw [hx_norm, hy_norm])
  have hinv_le : nv⁻¹ ≤ b⁻¹ := inv_anti₀ hb hv
  have h1 : nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg _)
  have h2 : |nw - nv| / nv ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    rw [div_eq_inv_mul]
    calc nv⁻¹ * |nw - nv| ≤ nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrev_tri (inv_nonneg.mpr hnv.le)
      _ ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := h1
  have hsum : b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) + b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) =
      (2 / b) * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by ring
  linarith
lemma eigenvalues₀_conj_unitary {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ)
    {H' : Matrix (Fin r) (Fin r) ℂ} (hH' : H'.IsHermitian)
    (hconj : H' = (U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) :
    hH'.eigenvalues₀ = hH.eigenvalues₀ := by
  have hchar_eq : H'.charpoly = H.charpoly := by
    rw [hconj]
    have hUU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hchar_herm : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian),
      A.charpoly =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    intro A hA
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  rw [hchar_herm H' hH', hchar_herm H hH] at hchar_eq
  have hroots := congr_arg Polynomial.roots hchar_eq
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i => ((g i : ℝ) : ℂ)) =
        (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms : Finset.univ.val.map hH'.eigenvalues₀ = Finset.univ.val.map hH.eigenvalues₀ := by
    rw [hermitian_eigenvalues₀_map_eq hH', hermitian_eigenvalues₀_map_eq hH]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  exact antitone_eq_of_map_eq hH'.eigenvalues₀_antitone hH.eigenvalues₀_antitone hms
lemma unitary_conj_eigenvec_phase {r : ℕ} {A A' : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hconj : A' = (U : Matrix (Fin r) (Fin r) ℂ) * A * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (heig_eq : hA'.eigenvalues₀ = hA.eigenvalues₀)
    (hsimple : Function.Injective hA.eigenvalues₀)
    (j : Fin (Fintype.card (Fin r)))
    (v : Fin (Fintype.card (Fin r)) → Fin r → ℂ)
    (hv_eig : ∀ k, A *ᵥ v k = (hA.eigenvalues₀ k : ℂ) • v k)
    (hv_ortho : ∀ k l, dotProduct (star (v k)) (v l) = if k = l then 1 else 0)
    (v' : Fin (Fintype.card (Fin r)) → Fin r → ℂ)
    (hv'_eig : ∀ k, A' *ᵥ v' k = (hA'.eigenvalues₀ k : ℂ) • v' k)
    (hv'_ortho : ∀ k l, dotProduct (star (v' k)) (v' l) = if k = l then 1 else 0) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ (U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v j = s • v' j := by
  let w : Fin r → ℂ := (U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v j
  have hUhU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hw_eig : A' *ᵥ w = (hA.eigenvalues₀ j : ℂ) • w := by
    dsimp only [w]
    rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUhU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv_eig j, Matrix.mulVec_smul]
  have horth : ∀ k : Fin (Fintype.card (Fin r)), k ≠ j → dotProduct (star (v' k)) w = 0 := by
    intro k hkj
    have h1 : dotProduct (star (v' k)) (A' *ᵥ w) =
        (hA.eigenvalues₀ j : ℂ) * dotProduct (star (v' k)) w := by
      rw [hw_eig, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct (star (v' k)) (A' *ᵥ w) =
        (hA'.eigenvalues₀ k : ℂ) * dotProduct (star (v' k)) w := by
      have hsym : dotProduct (star (v' k)) (A' *ᵥ w) = dotProduct (star (A' *ᵥ v' k)) w := by
        have hstar : star (A' *ᵥ v' k) = star (v' k) ᵥ* A' := by
          ext a
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => ?_
          have hab : star (A' a b) = A' b a := by
            have := congr_fun (congr_fun hA'.eq b) a
            simpa [Matrix.conjTranspose_apply] using this
          rw [hab, mul_comm]
        rw [hstar, ← Matrix.dotProduct_mulVec]
      rw [hsym, hv'_eig k]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hdiff : ((hA'.eigenvalues₀ k : ℂ) - (hA.eigenvalues₀ j : ℂ)) *
        dotProduct (star (v' k)) w = 0 := by
      linear_combination h2.symm.trans h1
    have hne : (hA'.eigenvalues₀ k : ℂ) - (hA.eigenvalues₀ j : ℂ) ≠ 0 := by
      rw [heig_eq, sub_ne_zero]
      intro h; exact hkj (hsimple (Complex.ofReal_inj.mp h))
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
  let V' : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => v' (e b) a
  have hV'hV' : V'ᴴ * V' = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V', Matrix.of_apply, Matrix.one_apply]
    have h := hv'_ortho (e a) (e b)
    simp only [dotProduct, Pi.star_apply] at h
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · have : e a ≠ e b := fun he => hab (e.injective he)
      simp [hab, this]
  have hV'V'h : V' * V'ᴴ = 1 := mul_eq_one_comm.mp hV'hV'
  let s : ℂ := dotProduct (star (v' j)) w
  have hw_eq : w = s • v' j := by
    have hexp : w = V' *ᵥ (V'ᴴ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, hV'V'h, Matrix.one_mulVec]
    have hcoord : ∀ b : Fin r, (V'ᴴ *ᵥ w) b = if e b = j then s else 0 := by
      intro b
      have hdot : (V'ᴴ *ᵥ w) b = dotProduct (star (v' (e b))) w := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V', Matrix.of_apply,
          Pi.star_apply]
      rw [hdot]
      by_cases hbj : e b = j
      · rw [if_pos hbj, hbj]
      · rw [if_neg hbj, horth (e b) hbj]
    have hvec : V'ᴴ *ᵥ w = fun b => if e b = j then s else 0 := funext hcoord
    ext a
    conv_lhs => rw [hexp, hvec]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (e.symm j)
      (fun b _ hne => by
        have : e b ≠ j := fun h => hne (e.injective (by simpa using h))
        simp [this])
      (by simp)]
    simp [V', mul_comm]
  have hs_norm : ‖s‖ = 1 := by
    have hnorm_w : dotProduct (star w) w = 1 := by
      have hstar : star w = star (v j) ᵥ* (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
        ext a
        simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec,
        hv_ortho j j, if_pos rfl]
    have hnorm_s : dotProduct (star (s • v' j)) (s • v' j) = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : dotProduct (star (s • v' j)) (s • v' j) =
          (star s * s) * dotProduct (star (v' j)) (v' j) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, hv'_ortho j j, if_pos rfl, mul_one, Complex.star_def, mul_comm, Complex.mul_conj',
        Complex.ofReal_pow]
    rw [hw_eq, hnorm_s] at hnorm_w
    have hsq : ‖s‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using hnorm_w)
    nlinarith [norm_nonneg s]
  exact ⟨s, hs_norm, hw_eq⟩
public def diagNat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun k : Fin r => ((k.val + 1 : ℕ) : ℂ))
lemma diagNat_isHermitian (r : ℕ) : (diagNat r).IsHermitian := by
  ext i j
  simp only [diagNat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
lemma mingapM_diagNat {r : ℕ} (hr : 2 ≤ r) : mingapM (diagNat r) = 1 := by
  let hD := diagNat_isHermitian r
  let f : Fin (Fintype.card (Fin r)) → ℝ := fun j => (r : ℝ) - (j.val : ℝ)
  have hf_anti : Antitone f := by
    intro a b hab
    dsimp only [f]
    have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
    linarith
  have hchar_D : (diagNat r).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (((i.val + 1 : ℕ) : ℝ) : ℂ)) := by
    unfold diagNat
    rw [Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hchar_spec : (diagNat r).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hD.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs => rw [hD.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hD.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hD.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hD.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  have hroots := congr_arg Polynomial.roots (hchar_spec.symm.trans hchar_D)
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i => ((g i : ℝ) : ℂ)) =
        (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms1 : Finset.univ.val.map hD.eigenvalues₀ =
      Finset.univ.val.map (fun i : Fin r => ((i.val + 1 : ℕ) : ℝ)) := by
    rw [hermitian_eigenvalues₀_map_eq hD]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  have hms2 : Finset.univ.val.map (fun i : Fin r => ((i.val + 1 : ℕ) : ℝ)) =
      Finset.univ.val.map f := by
    let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
      Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin r).symm).toEquiv
    have hfe : ∀ i : Fin r, f (e i) = ((i.val + 1 : ℕ) : ℝ) := by
      intro i
      dsimp only [f, e]
      simp only [Equiv.trans_apply, Fin.revPerm_apply, RelIso.coe_fn_toEquiv,
        Fin.castOrderIso_apply, Fin.val_cast, Fin.val_rev]
      have hi : i.val + 1 ≤ r := i.isLt
      have hcast : ((r - (i.val + 1) : ℕ) : ℝ) = (r : ℝ) - ((i.val + 1 : ℕ) : ℝ) :=
        Nat.cast_sub hi
      rw [hcast]; ring
    have hbij : (Finset.univ : Finset (Fin r)).map e.toEmbedding = Finset.univ := by
      ext x; simp
    have hval := congr_arg Finset.val hbij.symm
    rw [Finset.map_val] at hval
    rw [hval, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (hfe i).symm
  have heig : hD.eigenvalues₀ = f :=
    antitone_eq_of_map_eq hD.eigenvalues₀_antitone hf_anti (hms1.trans hms2)
  unfold mingapM
  rw [dif_pos hD, dif_pos hr, heig]
  have hconst : ∀ j : Fin (r - 1),
      |f ⟨j.val, by simp; omega⟩ - f ⟨j.val + 1, by simp; omega⟩| = 1 := by
    intro j
    dsimp only [f]
    push_cast
    have : ((r : ℝ) - (j.val : ℝ)) - ((r : ℝ) - ((j.val : ℝ) + 1)) = 1 := by ring
    rw [this, abs_one]
  simp_rw [hconst]
  exact Finset.inf'_const _ _
lemma eigenproj₀_col_norm_eq {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian)
    (j : Fin (Fintype.card (Fin r))) (i : Fin r) :
    Real.sqrt (∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2) = ‖(eigenvec₀ hH j).ofLp i‖ := by
  let v := eigenvec₀ hH j
  have hv_sq : ∑ a : Fin r, ‖v.ofLp a‖ ^ 2 = 1 := by
    have hv1 : ‖v‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
    have hnsq : ‖v‖ ^ 2 = ∑ a : Fin r, ‖v.ofLp a‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    rw [← hnsq, hv1, one_pow]
  have hsum : ∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2 = ‖v.ofLp i‖ ^ 2 := by
    have h1 : ∀ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2 = ‖v.ofLp a‖ ^ 2 * ‖v.ofLp i‖ ^ 2 := by
      intro a
      simp only [eigenproj₀, rankOneProj, Matrix.of_apply, norm_mul, norm_star, mul_pow, v]
    simp_rw [h1, ← Finset.sum_mul, hv_sq, one_mul]
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]
lemma eigenproj₀_col_norm_sq_sum {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (j : Fin (Fintype.card (Fin r))) :
    ∑ i : Fin r, (Real.sqrt (∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2)) ^ 2 = 1 := by
  simp_rw [eigenproj₀_col_norm_eq hH j]
  have hv1 : ‖eigenvec₀ hH j‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
  have hnsq : ‖eigenvec₀ hH j‖ ^ 2 = ∑ i : Fin r, ‖(eigenvec₀ hH j).ofLp i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (eigenvec₀ hH j)
  rw [← hnsq, hv1, one_pow]
lemma exists_pivot_gt {r : ℕ} (hr : 2 ≤ r) {vp : ℝ}
    (hvp : vp ≤ 1 / (2 * Real.sqrt (r : ℝ))) {Y : Fin r → ℝ}
    (hYnn : ∀ i, 0 ≤ Y i) (hYsum : ∑ i : Fin r, Y i ^ 2 = 1) :
    ∃ i : Fin r, vp < Y i := by
  by_contra hall
  push Not at hall
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ∀ i : Fin r, Y i ^ 2 ≤ (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by
    intro i
    have hi : Y i ≤ 1 / (2 * Real.sqrt (r : ℝ)) := (hall i).trans hvp
    exact sq_le_sq' (by linarith [hYnn i]) hi
  have hle : (1 : ℝ) ≤ (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by
    calc (1 : ℝ) = ∑ i : Fin r, Y i ^ 2 := hYsum.symm
      _ ≤ ∑ _i : Fin r, (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by simp
  have hval : (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 = 1 / 4 := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt hrpos.le]
    field_simp [hrpos.ne']
    ring
  linarith
lemma col_norm_le_opNormM {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    Real.sqrt (∑ a : Fin r, ‖M a i‖ ^ 2) ≤ opNormM M := by
  let ei : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have hei : ‖ei‖ = 1 := by
    have hsq : ‖ei‖ ^ 2 = ∑ a : Fin r, ‖(Pi.single i (1 : ℂ) : Fin r → ℂ) a‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq ei
    have h1 : ∑ a : Fin r, ‖(Pi.single i (1 : ℂ) : Fin r → ℂ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
      simp
    rw [h1] at hsq
    nlinarith [norm_nonneg ei]
  have hmul : M *ᵥ ei.ofLp = fun a => M a i := by
    ext a
    simp only [ei, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have hbound := norm_toLp_mulVec_le M ei
  rw [hei, mul_one, hmul] at hbound
  have hnorm : ‖WithLp.toLp 2 (fun a : Fin r => M a i)‖ = Real.sqrt (∑ a : Fin r, ‖M a i‖ ^ 2) :=
    EuclideanSpace.norm_eq (WithLp.toLp 2 (fun a : Fin r => M a i))
  rwa [hnorm] at hbound
lemma norm_dotProduct_le {r : ℕ} (v w : Fin r → ℂ) :
    ‖dotProduct v w‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
  have h1 : ‖dotProduct v w‖ ≤ ∑ i : Fin r, ‖v i‖ * ‖w i‖ := by
    calc ‖∑ i : Fin r, v i * w i‖ ≤ ∑ i : Fin r, ‖v i * w i‖ := norm_sum_le _ _
      _ = ∑ i : Fin r, ‖v i‖ * ‖w i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hX : 0 ≤ ∑ i : Fin r, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ ∑ i : Fin r, ‖v i‖ * ‖w i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : ∑ i : Fin r, ‖v i‖ * ‖w i‖ ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
    rw [← Real.sqrt_mul hX, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  exact h1.trans hcs
lemma frobSq_unitary {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) :
    frobSq (U : Matrix (Fin r) (Fin r) ℂ) = (r : ℝ) := by
  rw [frobSq_eq_trace_re, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self U,
    Matrix.trace_one]
  simp
lemma frobSq_unitary_sub_le {r : ℕ} (U V : Matrix.unitaryGroup (Fin r) ℂ) :
    frobSq ((U : Matrix (Fin r) (Fin r) ℂ) - (V : Matrix (Fin r) (Fin r) ℂ)) ≤ 4 * (r : ℝ) := by
  let A : Matrix (Fin r) (Fin r) ℂ :=
    (U : Matrix (Fin r) (Fin r) ℂ) - (V : Matrix (Fin r) (Fin r) ℂ)
  have htri : frobNorm A ≤ 2 * Real.sqrt (r : ℝ) := by
    calc frobNorm A
        ≤ frobNorm (U : Matrix (Fin r) (Fin r) ℂ) + frobNorm (V : Matrix (Fin r) (Fin r) ℂ) :=
          frobNorm_sub_le _ _
      _ = Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ) := by
          simp only [frobNorm, frobSq_unitary]
      _ = 2 * Real.sqrt (r : ℝ) := by ring
  have hneg : -(2 * Real.sqrt (r : ℝ)) ≤ frobNorm A := by
    linarith [frobNorm_nonneg A, Real.sqrt_nonneg (r : ℝ)]
  have hsq : frobSq A ≤ (2 * Real.sqrt (r : ℝ)) ^ 2 := by
    rw [← frobNorm_sq]
    exact sq_le_sq' hneg htri
  have hr : (2 * Real.sqrt (r : ℝ)) ^ 2 = 4 * (r : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
  linarith
lemma opNormM_triple_contraction_sub_le {r : ℕ}
    (a1 a2 a3 b1 b2 b3 : Matrix (Fin r) (Fin r) ℂ)
    (ha2 : opNormM a2 ≤ 1) (ha3 : opNormM a3 ≤ 1)
    (hb1 : opNormM b1 ≤ 1) (hb2 : opNormM b2 ≤ 1) :
    opNormM (a1 * a2 * a3 - b1 * b2 * b3) ≤
      opNormM (a1 - b1) + opNormM (a2 - b2) + opNormM (a3 - b3) := by
  have htel : a1 * a2 * a3 - b1 * b2 * b3 =
      ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3) + b1 * b2 * (a3 - b3) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h1 : opNormM ((a1 - b1) * a2 * a3) ≤ opNormM (a1 - b1) := by
    calc opNormM ((a1 - b1) * a2 * a3)
        ≤ opNormM ((a1 - b1) * a2) * opNormM a3 := opNormM_mul_le _ _
      _ ≤ opNormM ((a1 - b1) * a2) * 1 :=
          mul_le_mul_of_nonneg_left ha3 (opNormM_nonneg _)
      _ = opNormM ((a1 - b1) * a2) := mul_one _
      _ ≤ opNormM (a1 - b1) * opNormM a2 := opNormM_mul_le _ _
      _ ≤ opNormM (a1 - b1) * 1 :=
          mul_le_mul_of_nonneg_left ha2 (opNormM_nonneg _)
      _ = opNormM (a1 - b1) := mul_one _
  have h2 : opNormM (b1 * (a2 - b2) * a3) ≤ opNormM (a2 - b2) := by
    calc opNormM (b1 * (a2 - b2) * a3)
        ≤ opNormM (b1 * (a2 - b2)) * opNormM a3 := opNormM_mul_le _ _
      _ ≤ opNormM (b1 * (a2 - b2)) * 1 :=
          mul_le_mul_of_nonneg_left ha3 (opNormM_nonneg _)
      _ = opNormM (b1 * (a2 - b2)) := mul_one _
      _ ≤ opNormM b1 * opNormM (a2 - b2) := opNormM_mul_le _ _
      _ ≤ 1 * opNormM (a2 - b2) :=
          mul_le_mul_of_nonneg_right hb1 (opNormM_nonneg _)
      _ = opNormM (a2 - b2) := one_mul _
  have h3 : opNormM (b1 * b2 * (a3 - b3)) ≤ opNormM (a3 - b3) := by
    calc opNormM (b1 * b2 * (a3 - b3))
        ≤ opNormM (b1 * b2) * opNormM (a3 - b3) := opNormM_mul_le _ _
      _ ≤ (opNormM b1 * opNormM b2) * opNormM (a3 - b3) :=
          mul_le_mul_of_nonneg_right (opNormM_mul_le _ _) (opNormM_nonneg _)
      _ ≤ (1 * 1) * opNormM (a3 - b3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hb1 hb2 (opNormM_nonneg _) zero_le_one) (opNormM_nonneg _)
      _ = opNormM (a3 - b3) := by ring
  rw [htel]
  have hadd1 := opNormM_add_le
    ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3) (b1 * b2 * (a3 - b3))
  have hadd2 := opNormM_add_le ((a1 - b1) * a2 * a3) (b1 * (a2 - b2) * a3)
  linarith
lemma scalarize_approx_U_e
    {G : Type*} [Fintype G] [Nonempty G]
    {r L_A : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t)
    (E Good : G × G → Prop) [DecidablePred E] [DecidablePred Good]
    (U : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (A_approx : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hA_approx_step : IsStep L_A A_approx)
    (hGood_bad_prob : ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤
      t ^ 2 / (1000 * (r : ℝ)))
    (hCell_stable : ∀ z z' : G × G, Good z → Good z' → A_approx z = A_approx z' →
      (E z ↔ E z') ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2) :
    ∃ (U' : G × G → Matrix.unitaryGroup (Fin r) ℂ) (e' : G × G → Bool),
      0 < L_A ∧
      IsStep L_A (fun z => (U' z, e' z)) ∧
      ravg (fun z : G × G => ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤
        t ^ 2 ∧
      ravg (fun z : G × G =>
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
        t ^ 2 := by
  classical
  have hr1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  rcases hA_approx_step with ⟨pA, qA, tblA, htblA⟩
  have hLA_pos : 0 < L_A := Fin.pos (pA (Classical.arbitrary G))
  let cellHasGood : Fin L_A → Fin L_A → Prop :=
    fun i j => ∃ z : G × G, pA z.1 = i ∧ qA z.2 = j ∧ Good z
  let tblUE : Fin L_A → Fin L_A → Matrix.unitaryGroup (Fin r) ℂ × Bool := fun i j =>
    if h : cellHasGood i j then
      let z0 := Classical.choose h
      (U z0, decide (E z0))
    else
      (1, false)
  let U' : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => (tblUE (pA z.1) (qA z.2)).1
  let e' : G × G → Bool := fun z => (tblUE (pA z.1) (qA z.2)).2
  have hGood_agree : ∀ z : G × G, Good z →
      (e' z = decide (E z)) ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2 := by
    intro z hz
    have hcell : cellHasGood (pA z.1) (qA z.2) := ⟨z, rfl, rfl, hz⟩
    let z0 := Classical.choose hcell
    have hz0 := Classical.choose_spec hcell
    have hAeq : A_approx z = A_approx z0 := by
      have h1 := htblA z.1 z.2
      have h2 := htblA z0.1 z0.2
      rw [hz0.1, hz0.2.1] at h2
      exact h1.trans h2.symm
    have hst := hCell_stable z z0 hz hz0.2.2 hAeq
    have hU'eq : U' z = U z0 := by dsimp only [U', tblUE]; rw [dif_pos hcell]
    have he'eq : e' z = decide (E z0) := by dsimp only [e', tblUE]; rw [dif_pos hcell]
    rw [hU'eq, he'eq]
    refine ⟨?_, hst.2⟩
    by_cases hEz : E z
    · simp [hEz, hst.1.mp hEz]
    · simp [hEz, mt hst.1.mpr hEz]
  have he'_err : ravg (fun z : G × G =>
      ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤ t ^ 2 := by
    have hpt : ∀ z : G × G,
        ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 ≤
          if Good z then (0 : ℝ) else 1 := by
      intro z
      by_cases hG : Good z
      · rw [if_pos hG, (hGood_agree z hG).1]
        by_cases hEz : E z <;> simp [hEz]
      · rw [if_neg hG]
        by_cases hEz : E z <;> cases e' z <;> simp [hEz]
    have hdiv_le : t ^ 2 / (1000 * (r : ℝ)) ≤ t ^ 2 :=
      div_le_self (sq_nonneg t) (by linarith)
    exact (ravg_mono hpt).trans (hGood_bad_prob.trans hdiv_le)
  have hU'_err : ravg (fun z : G × G =>
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
      t ^ 2 := by
    have hpt : ∀ z : G × G,
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) ≤
          (t / 10) ^ 2 + (4 * (r : ℝ)) * (if Good z then (0 : ℝ) else 1) := by
      intro z
      by_cases hG : Good z
      · rw [if_pos hG, mul_zero, add_zero]
        exact (hGood_agree z hG).2
      · rw [if_neg hG, mul_one]
        linarith [frobSq_unitary_sub_le (U z) (U' z), sq_nonneg (t / 10)]
    have h1 := ravg_mono hpt
    rw [ravg_add, ravg_const, ravg_const_mul] at h1
    have h2 : (4 * (r : ℝ)) * ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤
        (4 * (r : ℝ)) * (t ^ 2 / (1000 * (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hGood_bad_prob (by linarith)
    have h3 : (4 * (r : ℝ)) * (t ^ 2 / (1000 * (r : ℝ))) = 4 / 1000 * t ^ 2 := by
      field_simp [hrpos.ne']
    linarith [sq_nonneg t]
  exact ⟨U', e', hLA_pos, ⟨pA, qA, tblUE, fun a b => rfl⟩, he'_err, hU'_err⟩
lemma scalarize_build_c'_ρ'
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r L L_A : ℕ} (hLA_pos : 0 < L_A)
    {e ζ : ℝ} (he : 0 < e) (hζ : 0 ≤ ζ) (hζ_e : ζ ≤ e / 100)
    (E : G × G → Prop) [DecidablePred E]
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (U U' : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (e' : G × G → Bool)
    (R R' : G × G → Fin r → ℂ)
    (ϕ : Fin r → G × G → ℂ)
    (hρ_eq : ∀ j h z, star (ϕ j z) * ϕ j (z + (h, h)) =
      ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        ((if E z then σ h z else 1 : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ)) j j)
    (hR_norm : ∀ z, ∑ k : Fin r, ‖R z k‖ ^ 2 ≤ 1)
    (hR'_step : IsStep L R')
    (hR'_norm : ∀ z, ∑ k : Fin r, ‖R' z k‖ ^ 2 ≤ 1)
    (hR'_err : ravg (fun z => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ ζ ^ 2)
    (hσ_tilde_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_tilde_err : ravg (fun p : G × (G × G) =>
      frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
              (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2)
    (hUE_step : IsStep L_A (fun z => (U' z, e' z)))
    (he'_err : ravg (fun z : G × G =>
      ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤ (scalarizeT e) ^ 2)
    (hU'_err : ravg (fun z : G × G =>
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
      (scalarizeT e) ^ 2) :
    ∃ (c' : Fin r → G × G → ℂ) (ρ' : Fin r → G → G × G → ℂ),
      (∀ j z, ‖c' j z‖ ≤ 1) ∧
      (∀ j, IsStep (L * (L_A * L_A)) (c' j)) ∧
      (∀ j, ravg (fun z =>
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2) ≤ e ^ 2) ∧
      (∀ j h z, ‖ρ' j h z‖ ≤ 1) ∧
      (∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h)) ∧
      (∀ j, ravg (fun p : G × (G × G) =>
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2) := by
  set t : ℝ := scalarizeT e
  have hζ_sq_le : ζ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [scalarizeT_pos he]) hζ_e
  let σ0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => if E z then σ h z else 1
  let c' : Fin r → G × G → ℂ := fun j z =>
    (if e' z then (1 : ℂ) else 0) *
      ∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j
  let S0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ :=
    fun h z => if e' z then σ_tilde h z else 1
  let Q : G → G × G → Matrix.unitaryGroup (Fin r) ℂ :=
    fun h z => star (U' (z + (h, h))) * S0 h z * U' z
  let ρ' : Fin r → G → G × G → ℂ := fun j h z => (Q h z : Matrix (Fin r) (Fin r) ℂ) j j
  have hU_col_norm : ∀ (M : Matrix.unitaryGroup (Fin r) ℂ) (j : Fin r),
      ∑ k : Fin r, ‖(M : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 = 1 := by
    intro M j
    have hM : (M : Matrix (Fin r) (Fin r) ℂ)ᴴ * (M : Matrix (Fin r) (Fin r) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self M
    have hjj := congr_fun (congr_fun hM j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hrew : ∑ k : Fin r, star ((M : Matrix (Fin r) (Fin r) ℂ) k j) *
        (M : Matrix (Fin r) (Fin r) ℂ) k j =
        ((∑ k : Fin r, ‖(M : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_pow]
    rw [hrew] at hjj
    exact Complex.ofReal_inj.mp hjj
  have hc'_norm : ∀ j z, ‖c' j z‖ ≤ 1 := by
    intro j z
    dsimp only [c']
    rw [norm_mul]
    have he1 : ‖(if e' z then (1 : ℂ) else 0)‖ ≤ 1 := by cases e' z <;> simp
    have hdot : ‖∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ≤ 1 := by
      have hcs := norm_dotProduct_le (R' z) (fun k => (U' z : Matrix (Fin r) (Fin r) ℂ) k j)
      have h1 : Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR'_norm z)
      have h2 : Real.sqrt (∑ k : Fin r, ‖(U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
        rw [hU_col_norm (U' z) j, Real.sqrt_one]
      simpa [dotProduct, h2] using hcs.trans (by rw [h2, mul_one]; exact h1)
    exact (mul_le_mul he1 hdot (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hc'_step : ∀ j, IsStep (L * (L_A * L_A)) (c' j) := by
    intro j
    have h1 : IsStep (L * L_A) (c' j) :=
      isStep_map (isStep_pair hR'_step hUE_step)
        (fun p => (if p.2.2 then (1 : ℂ) else 0) *
          ∑ k : Fin r, p.1 k * (p.2.1 : Matrix (Fin r) (Fin r) ℂ) k j)
    have hle : L * L_A ≤ L * (L_A * L_A) :=
      Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right L_A hLA_pos)
    exact isStep_mono hle h1
  have hc'_err : ∀ j, ravg (fun z : G × G =>
      ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
        c' j z‖ ^ 2) ≤ e ^ 2 := by
    intro j
    have hpt : ∀ z : G × G,
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2 ≤
          3 * (((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 +
               (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) +
               frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      intro z
      let e1C : ℂ := if E z then 1 else 0
      let e2C : ℂ := if e' z then 1 else 0
      let d1 : ℂ := ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j
      let d2 : ℂ := ∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j
      have htel : (if E z then d1 else 0) - c' j z =
          (e1C - e2C) * d1 +
          e2C * (∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) +
          e2C * (∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)) := by
        have hlhs : (if E z then d1 else 0) - c' j z = e1C * d1 - e2C * d2 := by
          dsimp only [e1C, e2C, d1, d2, c']
          by_cases hEz : E z <;> simp [hEz]
        rw [hlhs]
        have hsum : d1 - d2 =
            (∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) +
            (∑ k : Fin r, R' z k *
              ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)) := by
          dsimp only [d1, d2]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        calc e1C * d1 - e2C * d2 = (e1C - e2C) * d1 + e2C * (d1 - d2) := by ring
          _ = _ := by rw [hsum]; ring
      have hd1_le : ‖d1‖ ≤ 1 := by
        have hcs := norm_dotProduct_le (R z) (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h1 : Real.sqrt (∑ k : Fin r, ‖R z k‖ ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR_norm z)
        have h2 : Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
          rw [hU_col_norm (U z) j, Real.sqrt_one]
        simpa [d1, dotProduct, h2] using hcs.trans (by rw [h2, mul_one]; exact h1)
      have he2_le : ‖e2C‖ ≤ 1 := by dsimp only [e2C]; cases e' z <;> simp
      have hterm1 : ‖(e1C - e2C) * d1‖ ≤
          |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
        rw [norm_mul]
        have heC : ‖e1C - e2C‖ = |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
          dsimp only [e1C, e2C]
          by_cases hEz : E z <;> cases e' z <;> simp [hEz]
        rw [heC]
        exact (mul_le_mul_of_nonneg_left hd1_le (abs_nonneg _)).trans (by rw [mul_one])
      have hterm2 : ‖e2C * (∑ k : Fin r, (R z k - R' z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j)‖ ≤
          Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) := by
        rw [norm_mul]
        have hcs := norm_dotProduct_le (fun k => R z k - R' z k)
          (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h2 : Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
          rw [hU_col_norm (U z) j, Real.sqrt_one]
        have hrev : ∑ k : Fin r, ‖R z k - R' z k‖ ^ 2 = ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
        have hdot : ‖∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ≤
            Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) := by
          simpa [dotProduct, h2, hrev] using hcs
        exact (mul_le_mul he2_le hdot (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hterm3 : ‖e2C * (∑ k : Fin r, R' z k *
          ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j))‖ ≤
          frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
        rw [norm_mul]
        have hcs := norm_dotProduct_le (R' z)
          (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h1 : Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR'_norm z)
        have hcol : ∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j -
            (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 ≤
            frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
          unfold frobSq
          refine Finset.sum_le_sum fun k _ => ?_
          exact Finset.single_le_sum (f := fun l => ‖((U z : Matrix (Fin r) (Fin r) ℂ) -
            (U' z : Matrix (Fin r) (Fin r) ℂ)) k l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hdot : ‖∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)‖ ≤
            frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
          calc ‖∑ k : Fin r, R' z k *
                  ((U z : Matrix (Fin r) (Fin r) ℂ) k j -
                    (U' z : Matrix (Fin r) (Fin r) ℂ) k j)‖
              ≤ Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) *
                  Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j -
                    (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) := hcs
            _ ≤ 1 * frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) -
                  (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
                mul_le_mul h1 (Real.sqrt_le_sqrt hcol) (Real.sqrt_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact (mul_le_mul he2_le hdot (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      let x1 : ℝ := |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)|
      let x2 : ℝ := Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2)
      let x3 : ℝ := frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))
      have hsum_le : ‖(if E z then d1 else 0) - c' j z‖ ≤ x1 + x2 + x3 := by
        rw [htel]
        have h12 := norm_add_le
          ((e1C - e2C) * d1)
          (e2C * ∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h123 := norm_add_le
          ((e1C - e2C) * d1 +
            e2C * ∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j)
          (e2C * ∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j))
        linarith [hterm1, hterm2, hterm3]
      have hneg : -(x1 + x2 + x3) ≤ ‖(if E z then d1 else 0) - c' j z‖ := by
        have hx1nn : 0 ≤ x1 := abs_nonneg _
        have hx2nn : 0 ≤ x2 := Real.sqrt_nonneg _
        have hx3nn : 0 ≤ x3 := frobNorm_nonneg _
        linarith [norm_nonneg ((if E z then d1 else 0) - c' j z)]
      have hsq : ‖(if E z then d1 else 0) - c' j z‖ ^ 2 ≤ (x1 + x2 + x3) ^ 2 :=
        sq_le_sq' hneg hsum_le
      have h3sq : (x1 + x2 + x3) ^ 2 ≤ 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
        nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
      have hx1 : x1 ^ 2 = ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 := sq_abs _
      have hx2 : x2 ^ 2 = ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hx3 : x3 ^ 2 =
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
        frobNorm_sq _
      linarith
    have h1 := ravg_mono hpt
    rw [ravg_const_mul, ravg_add, ravg_add] at h1
    have hr_t : ravg (fun z : G × G => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ t ^ 2 :=
      hR'_err.trans hζ_sq_le
    have hte : 9 * t ^ 2 ≤ e ^ 2 := by dsimp only [t, scalarizeT]; nlinarith [sq_nonneg e]
    linarith
  have hρ'_norm : ∀ j h z, ‖ρ' j h z‖ ≤ 1 := fun j h z =>
    (norm_entry_le_opNormM (Q h z : Matrix (Fin r) (Fin r) ℂ) j j).trans
      (opNormM_unitary_le_one (Q h z))
  have hρ'_step : ∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h) := by
    intro j h
    have hU'_tr : IsStep L_A (fun z : G × G => U' (z + (h, h))) :=
      isStep_translate (isStep_map hUE_step Prod.fst) h
    have hcomb : IsStep (L * (L_A * L_A))
        (fun z : G × G => (σ_tilde h z, ((U' z, e' z), U' (z + (h, h))))) :=
      isStep_pair (hσ_tilde_step h) (isStep_pair hUE_step hU'_tr)
    exact isStep_map hcomb fun p =>
      ((star p.2.2 * (if p.2.1.2 then p.1 else 1) * p.2.1.1 :
        Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) j j
  have hρ'_err : ∀ j, ravg (fun p : G × (G × G) =>
      ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2 := by
    intro j
    have hpt : ∀ p : G × (G × G),
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2 ≤
          4 * (frobSq ((U (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ) -
                        (U' (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ)) +
               frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
                        (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ)) +
               4 * ((if E p.2 then (1 : ℝ) else 0) - (if e' p.2 then 1 else 0)) ^ 2 +
               frobSq ((U p.2 : Matrix (Fin r) (Fin r) ℂ) -
                        (U' p.2 : Matrix (Fin r) (Fin r) ℂ))) := by
      intro p
      let h := p.1
      let z := p.2
      rw [hρ_eq j h z]
      let A1 : Matrix (Fin r) (Fin r) ℂ := (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ
      let A2 : Matrix (Fin r) (Fin r) ℂ := (σ0 h z : Matrix (Fin r) (Fin r) ℂ)
      let A3 : Matrix (Fin r) (Fin r) ℂ := (U z : Matrix (Fin r) (Fin r) ℂ)
      let B1 : Matrix (Fin r) (Fin r) ℂ := (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ
      let B2 : Matrix (Fin r) (Fin r) ℂ := (S0 h z : Matrix (Fin r) (Fin r) ℂ)
      let B3 : Matrix (Fin r) (Fin r) ℂ := (U' z : Matrix (Fin r) (Fin r) ℂ)
      have hdiff_ent : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ≤ opNormM (A1 * A2 * A3 - B1 * B2 * B3) := by
        have heq : (A1 * A2 * A3) j j - ρ' j h z = (A1 * A2 * A3 - B1 * B2 * B3) j j := by
          simp [A1, A2, A3, B1, B2, B3, ρ', Q, Matrix.star_eq_conjTranspose]
        rw [heq]
        exact norm_entry_le_opNormM _ j j
      have htri : opNormM (A1 * A2 * A3 - B1 * B2 * B3) ≤
          opNormM (A1 - B1) + opNormM (A2 - B2) + opNormM (A3 - B3) :=
        opNormM_triple_contraction_sub_le A1 A2 A3 B1 B2 B3
          (opNormM_unitary_le_one (σ0 h z))
          (opNormM_unitary_le_one (U z))
          (by rw [opNormM_conjTranspose]; exact opNormM_unitary_le_one (U' (z + (h, h))))
          (opNormM_unitary_le_one (S0 h z))
      have h1 : opNormM (A1 - B1) ≤
          frobNorm ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
            (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)) := by
        have hct : A1 - B1 = ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
            (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))ᴴ := by
          simp [A1, B1, Matrix.conjTranspose_sub]
        rw [hct, opNormM_conjTranspose]
        exact opNormM_le_frobNorm _
      have h2 : opNormM (A2 - B2) ≤
          frobNorm ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ)) +
          2 * |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
        by_cases hEz : E z
        · cases he'z : e' z
          · have h2le : opNormM (A2 - B2) ≤ 2 :=
              (opNormM_sub_le _ _).trans
                ((add_le_add (opNormM_unitary_le_one (σ0 h z))
                  (opNormM_unitary_le_one (S0 h z))).trans (by norm_num))
            simp only [hEz, ↓reduceIte, Bool.false_eq_true, sub_zero, abs_one, mul_one]
            linarith [frobNorm_nonneg ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
              (σ h z : Matrix (Fin r) (Fin r) ℂ))]
          · have hsub : A2 - B2 =
                -((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
                  (σ h z : Matrix (Fin r) (Fin r) ℂ)) := by
              simp [A2, B2, σ0, S0, hEz, he'z]
            rw [hsub, opNormM_neg]
            simp only [hEz, ↓reduceIte, sub_self, abs_zero, mul_zero, add_zero]
            exact opNormM_le_frobNorm _
        · cases he'z : e' z
          · have hsub : A2 - B2 = 0 := by simp [A2, B2, σ0, S0, hEz, he'z]
            rw [hsub, opNormM_zero]
            simp only [hEz, ↓reduceIte, Bool.false_eq_true, sub_self, abs_zero, mul_zero,
              add_zero]
            exact frobNorm_nonneg _
          · have h2le : opNormM (A2 - B2) ≤ 2 :=
              (opNormM_sub_le _ _).trans
                ((add_le_add (opNormM_unitary_le_one (σ0 h z))
                  (opNormM_unitary_le_one (S0 h z))).trans (by norm_num))
            simp only [hEz, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
            linarith [frobNorm_nonneg ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
              (σ h z : Matrix (Fin r) (Fin r) ℂ))]
      have h3 : opNormM (A3 - B3) ≤
          frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
        opNormM_le_frobNorm _
      let y1 : ℝ := frobNorm ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
        (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))
      let y2 : ℝ := frobNorm ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
        (σ h z : Matrix (Fin r) (Fin r) ℂ))
      let y3 : ℝ := 2 * |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)|
      let y4 : ℝ := frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))
      have hle4 : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ≤ y1 + y2 + y3 + y4 := by
        linarith [hdiff_ent, htri, h1, h2, h3]
      have hneg : -(y1 + y2 + y3 + y4) ≤ ‖(A1 * A2 * A3) j j - ρ' j h z‖ := by
        have hy1nn : 0 ≤ y1 := frobNorm_nonneg _
        have hy2nn : 0 ≤ y2 := frobNorm_nonneg _
        have hy3nn : 0 ≤ y3 := mul_nonneg (by norm_num) (abs_nonneg _)
        have hy4nn : 0 ≤ y4 := frobNorm_nonneg _
        linarith [norm_nonneg ((A1 * A2 * A3) j j - ρ' j h z)]
      have hsq : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ^ 2 ≤ (y1 + y2 + y3 + y4) ^ 2 :=
        sq_le_sq' hneg hle4
      have h4sq : (y1 + y2 + y3 + y4) ^ 2 ≤ 4 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
        nlinarith [sq_nonneg (y1 - y2), sq_nonneg (y1 - y3), sq_nonneg (y1 - y4),
          sq_nonneg (y2 - y3), sq_nonneg (y2 - y4), sq_nonneg (y3 - y4)]
      have hy1 : y1 ^ 2 = frobSq ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
          (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      have hy2 : y2 ^ 2 = frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
          (σ h z : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      have hy3 : y3 ^ 2 = 4 * ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 := by
        dsimp only [y3]; rw [mul_pow, sq_abs]; ring
      have hy4 : y4 ^ 2 = frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) -
          (U' z : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      linarith
    have htr_avg : ravg (fun p : G × (G × G) =>
        frobSq ((U (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ) -
                (U' (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ))) =
        ravg (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      rw [ravg_prod]
      have hinner : ∀ h : G, ravg (fun z : G × G =>
          frobSq ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
                  (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))) =
          ravg (fun z : G × G =>
            frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) :=
        fun h => ravg_add_right (h, h) (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)))
      simp_rw [hinner, ravg_const]
    have he'_prod : ravg (fun p : G × (G × G) =>
        ((if E p.2 then (1 : ℝ) else 0) - (if e' p.2 then 1 else 0)) ^ 2) =
        ravg (fun z : G × G =>
          ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) := by
      rw [ravg_prod]
      exact ravg_const (ravg fun z : G × G =>
        ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2)
    have hU'_prod : ravg (fun p : G × (G × G) =>
        frobSq ((U p.2 : Matrix (Fin r) (Fin r) ℂ) - (U' p.2 : Matrix (Fin r) (Fin r) ℂ))) =
        ravg (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      rw [ravg_prod]
      exact ravg_const (ravg fun z : G × G =>
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)))
    have h1 := ravg_mono hpt
    rw [ravg_const_mul, ravg_add, ravg_add, ravg_add, ravg_const_mul,
      htr_avg, he'_prod, hU'_prod] at h1
    have hσ_t : ravg (fun p : G × (G × G) =>
        frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
                (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ t ^ 2 :=
      hσ_tilde_err.trans hζ_sq_le
    have hte : 28 * t ^ 2 ≤ e ^ 2 := by dsimp only [t, scalarizeT]; nlinarith [sq_nonneg e]
    linarith
  exact ⟨c', ρ', hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩
theorem eigenbasis_scalarization
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r L L_A : ℕ} (hr : 2 ≤ r)
    {γ η e ζ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 < e) (hζ : 0 ≤ ζ)
    (hζ_e : ζ ≤ e / 100)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_cocycle : ∀ h k z,
      (σ (h + k) z : Matrix (Fin r) (Fin r) ℂ) =
        (σ h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (σ k z : Matrix (Fin r) (Fin r) ℂ))
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hΦ_trans : ∀ h z,
      (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
        (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (R R' : G × G → Fin r → ℂ)
    (hR_norm : ∀ z, ∑ k : Fin r, ‖R z k‖ ^ 2 ≤ 1)
    (hR'_step : IsStep L R')
    (hR'_norm : ∀ z, ∑ k : Fin r, ‖R' z k‖ ^ 2 ≤ 1)
    (hR'_err : ravg (fun z => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ ζ ^ 2)
    (σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_tilde_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_tilde_err : ravg (fun p : G × (G × G) =>
      frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
              (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2)
    (A_star A_approx : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hA_herm : ∀ z, (A_star z).IsHermitian)
    (hA_cov : ∀ h z,
      A_star (z + (h, h)) =
        (σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
          (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (hA_gap : ravg (fun z => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η)
    (hA_approx_step : IsStep L_A A_approx)
    (hA_approx_err : ravg (fun z => frobSq (A_star z - A_approx z)) ≤
      (scalarizeA r γ e) ^ 2) :
    ∃ (E : G × G → Prop)
      (_ : DecidablePred E)
      (U : G × G → Matrix.unitaryGroup (Fin r) ℂ)
      (ϕ : Fin r → G × G → ℂ)
      (W : G → Matrix.unitaryGroup (Fin r) ℂ)
      (c' : Fin r → G × G → ℂ)
      (ρ' : Fin r → G → G × G → ℂ),
      (∀ h z, E (z + (h, h)) ↔ E z) ∧
      ravg (fun z => if E z then (0 : ℝ) else 1) < η ∧
      (∀ j z, ‖ϕ j z‖ = 1) ∧
      (∀ h z, E z →
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (σ h z : Matrix (Fin r) (Fin r) ℂ) *
          (U z : Matrix (Fin r) (Fin r) ℂ) =
        Matrix.diagonal (fun j => star (ϕ j z) * ϕ j (z + (h, h)))) ∧
      (∀ z, E z →
        (Φ z : Matrix (Fin r) (Fin r) ℂ) =
          (U z : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun j => ϕ j z) *
            (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ)) ∧
      (∀ (u0 : G → Fin r → ℂ) (z : G × G), E z →
        ∑ k : Fin r, R z k * ((Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) k =
          ∑ j : Fin r,
            (∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j) *
              ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) j *
              ϕ j z) ∧
      (∀ j z, ‖c' j z‖ ≤ 1) ∧
      (∀ j, IsStep (L * (L_A * L_A)) (c' j)) ∧
      (∀ j, ravg (fun z =>
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2) ≤ e ^ 2) ∧
      (∀ j h z, ‖ρ' j h z‖ ≤ 1) ∧
      (∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h)) ∧
      (∀ j, ravg (fun p : G × (G × G) =>
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2) := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  set t : ℝ := scalarizeT e
  set Qg : ℕ := scalarizeQg r e
  set θg : ℝ := scalarizeThetaG r γ e
  set Qp : ℕ := scalarizeQp r e
  set θp : ℝ := scalarizeThetaP r e
  set dstar : ℝ := scalarizeDStar r γ e
  set a : ℝ := scalarizeA r γ e
  have ht : 0 < t := scalarizeT_pos he
  have hQg_pos : 0 < Qg := scalarizeQg_pos r e
  have hQp_pos : 0 < Qp := scalarizeQp_pos r e
  have hθg : 0 < θg := scalarizeThetaG_pos r hγ
  have hθp : 0 < θp := scalarizeThetaP_pos hr e
  have hdstar : 0 < dstar := scalarizeDStar_pos hr hγ he
  have ha : 0 < a := scalarizeA_pos hr hγ he
  have hζ_le_t : ζ ≤ t := hζ_e
  have hζ_sq_le : ζ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hζ_le_t
  have hQg_inv : (1 : ℝ) / (Qg : ℝ) ≤ t ^ 2 / (4000 * (r : ℝ)) := by
    have hQg_ge : 4000 * (r : ℝ) / t ^ 2 ≤ (Qg : ℝ) := by
      dsimp only [Qg, scalarizeQg]
      have hc := Nat.le_ceil (4000 * (r : ℝ) / t ^ 2)
      push_cast; linarith
    have h1 := one_div_le_one_div_of_le (by positivity) hQg_ge
    rwa [one_div_div] at h1
  have hQp_inv : ((r * r : ℕ) : ℝ) / (Qp : ℝ) ≤ t ^ 2 / (4000 * (r : ℝ)) := by
    have hQp_ge : 4000 * (r : ℝ) ^ 3 / t ^ 2 ≤ (Qp : ℝ) := by
      dsimp only [Qp, scalarizeQp]
      have hc := Nat.le_ceil (4000 * (r : ℝ) ^ 3 / t ^ 2)
      push_cast; linarith
    have hQp_r : (0 : ℝ) < (Qp : ℝ) := Nat.cast_pos.mpr hQp_pos
    rw [div_le_div_iff₀ hQp_r (by positivity)]
    push_cast
    have hmul : (r : ℝ) * (r : ℝ) * (4000 * (r : ℝ)) = t ^ 2 * (4000 * (r : ℝ) ^ 3 / t ^ 2) := by
      field_simp [ht.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hQp_ge (sq_nonneg t)
  have ha_div_d : a ^ 2 / dstar ^ 2 ≤ t ^ 2 / (2000 * (r : ℝ)) := by
    have hrat : a / dstar = t / (100 * ((r : ℝ) + 1)) := by
      have ha_eq : a = t * dstar / (100 * ((r : ℝ) + 1)) := rfl
      rw [ha_eq]
      field_simp [hdstar.ne']
    rw [← div_pow, hrat, div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 2000 * (r : ℝ) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg t)
  have hd_θg : 4 * dstar < θg := by
    have h1 : dstar ≤ θg / 8 := min_le_left _ _
    linarith
  have hd_θp : 32 * dstar / γ < θp := by
    have h1 : dstar ≤ γ * θp / 64 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_lt_iff₀ hγ]; linarith
  have hd_t : 192 * (r : ℝ) * dstar / γ ≤ t / 10 := by
    have h1 : dstar ≤ γ * t / (3840 * (r : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hγ]
    have h2 : (3840 * (r : ℝ)) * dstar ≤ γ * t := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith
  obtain ⟨kg, hv_lo, hv_hi, hgap_avoid⟩ := exists_grid_avoiding (Ω := G × G)
    (a := γ / 2) (b := γ) (by linarith) Qg hQg_pos 1 (fun z _ => mingapM (A_star z))
  set v_star : ℝ := γ / 2 + (2 * (kg.val : ℝ) + 1) * ((γ - γ / 2) / (2 * (Qg : ℝ)))
  have hvg_eq : (γ - γ / 2) / (2 * (Qg : ℝ)) / 2 = θg := by
    dsimp only [θg, scalarizeThetaG]; ring
  have hgap_bad :
      ravg (fun z : G × G => if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) ≤
        t ^ 2 / (4000 * (r : ℝ)) := by
    have hcongr : ravg (fun z : G × G =>
        if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) =
      ravg (fun z : G × G =>
        if ∃ _ : Fin 1, |mingapM (A_star z) - v_star| ≤ (γ - γ / 2) / (2 * (Qg : ℝ)) / 2
        then (1 : ℝ) else 0) := by
      refine ravg_congr fun z => ?_
      rw [hvg_eq]
      by_cases h : |mingapM (A_star z) - v_star| ≤ θg
      · simp [h]
      · simp [h]
    rw [hcongr]
    exact (by simpa using hgap_avoid : _ ≤ (1 : ℝ) / (Qg : ℝ)).trans hQg_inv
  let E : G × G → Prop := fun z => v_star < mingapM (A_star z)
  have hE_inv : ∀ h z, E (z + (h, h)) ↔ E z := by
    intro h z
    dsimp only [E]
    rw [hA_cov h z, mingapM_conj_unitary hr (hA_herm z) (σ h z)]
  have hE_bad : ravg (fun z : G × G => if E z then (0 : ℝ) else 1) < η := by
    have hle : ravg (fun z : G × G => if E z then (0 : ℝ) else 1) ≤
        ravg (fun z : G × G => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) := by
      refine ravg_mono fun z => ?_
      by_cases hEz : E z
      · simp only [hEz, ↓reduceIte]; split_ifs <;> norm_num
      · have hle_g : mingapM (A_star z) ≤ γ := le_trans (not_lt.mp hEz) hv_hi
        simp [hEz, hle_g]
    exact lt_of_le_of_lt hle hA_gap
  let A : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => if E z then A_star z else diagNat r
  let σ0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => if E z then σ h z else 1
  let Φ0 : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => if E z then Φ z else 1
  have hA_h : ∀ z, (A z).IsHermitian := fun z => by
    dsimp only [A]; split_ifs
    · exact hA_herm z
    · exact diagNat_isHermitian r
  have hA_gap_lo : ∀ z, γ / 2 ≤ mingapM (A z) := fun z => by
    dsimp only [A]; split_ifs with hEz
    · exact le_trans hv_lo (le_of_lt hEz)
    · rw [mingapM_diagNat hr]; linarith
  have hA0_cov : ∀ h z,
      A (z + (h, h)) =
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) * A z * (σ0 h z : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    intro h z
    dsimp only [A, σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (h, h)) := (hE_inv h z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hA_cov h z
    · have hEz' : ¬ E (z + (h, h)) := fun h' => hEz ((hE_inv h z).mp h')
      simp [hEz, hEz']
  have hσ0_coc : ∀ h k z,
      (σ0 (h + k) z : Matrix (Fin r) (Fin r) ℂ) =
        (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (σ0 k z : Matrix (Fin r) (Fin r) ℂ) := by
    intro h k z
    dsimp only [σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (k, k)) := (hE_inv k z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hσ_cocycle h k z
    · have hEz' : ¬ E (z + (k, k)) := fun h' => hEz ((hE_inv k z).mp h')
      simp [hEz, hEz']
  have hΦ0_trans : ∀ h z,
      (Φ0 (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) * (Φ0 z : Matrix (Fin r) (Fin r) ℂ) := by
    intro h z
    dsimp only [Φ0, σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (h, h)) := (hE_inv h z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hΦ_trans h z
    · have hEz' : ¬ E (z + (h, h)) := fun h' => hEz ((hE_inv h z).mp h')
      simp [hEz, hEz']
  let idx : Fin r → Fin (Fintype.card (Fin r)) := fun j => j.cast (Fintype.card_fin r).symm
  let P : G × G → Fin r → Matrix (Fin r) (Fin r) ℂ := fun z j => eigenproj₀ (hA_h z) (idx j)
  let Y : G × G → Fin r → Fin r → ℝ :=
    fun z j i => Real.sqrt (∑ a : Fin r, ‖P z j a i‖ ^ 2)
  have hvp_int : 1 / (3 * Real.sqrt (r : ℝ)) < 1 / (2 * Real.sqrt (r : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨kp, hvp_lo, hvp_hi, hpiv_avoid⟩ := exists_grid_avoiding (Ω := G × G)
    (a := 1 / (3 * Real.sqrt (r : ℝ))) (b := 1 / (2 * Real.sqrt (r : ℝ)))
    hvp_int Qp hQp_pos (r * r)
    (fun z k => Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  set vp : ℝ := 1 / (3 * Real.sqrt (r : ℝ)) +
    (2 * (kp.val : ℝ) + 1) *
      ((1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) / (2 * (Qp : ℝ)))
  have hvp_pos : 0 < vp := lt_of_lt_of_le (by positivity) hvp_lo
  have hvp_eq :
      (1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) / (2 * (Qp : ℝ)) / 2 = θp := by
    have hθp_def : θp = 1 / (24 * Real.sqrt (r : ℝ) * (Qp : ℝ)) := rfl
    rw [hθp_def]
    have hQp_r : (0 : ℝ) < (Qp : ℝ) := Nat.cast_pos.mpr hQp_pos
    field_simp [hsqrt_pos.ne', hQp_r.ne']
    ring
  have hpiv_bad :
      ravg (fun z : G × G =>
        if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) ≤
        t ^ 2 / (4000 * (r : ℝ)) := by
    have hcongr : ravg (fun z : G × G =>
        if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) =
      ravg (fun z : G × G =>
        if ∃ k : Fin (r * r),
          |Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 - vp| ≤
            (1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) /
              (2 * (Qp : ℝ)) / 2
        then (1 : ℝ) else 0) := by
      refine ravg_congr fun z => ?_
      rw [hvp_eq]
      have hiff : (∃ j i : Fin r, |Y z j i - vp| ≤ θp) ↔
          (∃ k : Fin (r * r),
            |Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 - vp| ≤ θp) := by
        constructor
        · rintro ⟨j, i, hji⟩
          exact ⟨finProdFinEquiv (j, i), by simpa using hji⟩
        · rintro ⟨k, hk⟩
          exact ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, hk⟩
      by_cases h : ∃ j i : Fin r, |Y z j i - vp| ≤ θp
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    rw [hcongr]
    exact hpiv_avoid.trans hQp_inv
  have hpiv_ne : ∀ z j, (Finset.univ.filter fun i : Fin r => vp < Y z j i).Nonempty := by
    intro z j
    obtain ⟨i, hi⟩ := exists_pivot_gt hr hvp_hi
      (fun i => Real.sqrt_nonneg _) (eigenproj₀_col_norm_sq_sum (hA_h z) (idx j))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let piv : G × G → Fin r → Fin r :=
    fun z j => (Finset.univ.filter fun i : Fin r => vp < Y z j i).min' (hpiv_ne z j)
  have hpiv_gt : ∀ z j, vp < Y z j (piv z j) := fun z j =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hpiv_ne z j))).2
  let uCol : G × G → Fin r → Fin r → ℂ :=
    fun z j a => (((Y z j (piv z j))⁻¹ : ℝ) : ℂ) * P z j a (piv z j)
  have huCol_phase : ∀ z j, ∃ c : ℂ, ‖c‖ = 1 ∧
      uCol z j = c • (eigenvec₀ (hA_h z) (idx j)).ofLp := by
    intro z j
    let v := (eigenvec₀ (hA_h z) (idx j)).ofLp
    have hYeq : Y z j (piv z j) = ‖v (piv z j)‖ :=
      eigenproj₀_col_norm_eq (hA_h z) (idx j) (piv z j)
    have hYpos : 0 < Y z j (piv z j) := lt_trans hvp_pos (hpiv_gt z j)
    let c : ℂ := (((Y z j (piv z j))⁻¹ : ℝ) : ℂ) * star (v (piv z j))
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le),
        norm_star, ← hYeq, inv_mul_cancel₀ hYpos.ne']
    · ext a
      dsimp only [uCol, P, eigenproj₀, rankOneProj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        c, v]
      ring
  have huCol_eig : ∀ z j,
      A z *ᵥ uCol z j = ((hA_h z).eigenvalues₀ (idx j) : ℂ) • uCol z j := by
    intro z j
    obtain ⟨c, _, hc⟩ := huCol_phase z j
    rw [hc, Matrix.mulVec_smul, mulVec_eigenvec₀ (hA_h z) (idx j)]
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have huCol_ortho : ∀ z j k,
      dotProduct (star (uCol z j)) (uCol z k) = if j = k then 1 else 0 := by
    intro z j k
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨cj, hcj, hucj⟩ := huCol_phase z j
      rw [hucj, if_pos rfl]
      have hdot : dotProduct (star (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp))
          (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp) =
          (cj * star cj) *
            inner ℂ (eigenvec₀ (hA_h z) (idx j)) (eigenvec₀ (hA_h z) (idx j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hdot, orthonormal_iff_ite.mp (eigenvec₀ (hA_h z)).orthonormal (idx j) (idx j),
        if_pos rfl, mul_one, mul_star_self_eq_norm_sq, hcj]
      simp
    · obtain ⟨cj, _, hucj⟩ := huCol_phase z j
      obtain ⟨ck, _, huck⟩ := huCol_phase z k
      rw [hucj, huck, if_neg hjk]
      have hdot : dotProduct (star (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp))
          (ck • (eigenvec₀ (hA_h z) (idx k)).ofLp) =
          (star cj * ck) *
            inner ℂ (eigenvec₀ (hA_h z) (idx j)) (eigenvec₀ (hA_h z) (idx k)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hne : idx j ≠ idx k := fun h => hjk (Fin.ext (by
        have := congr_arg Fin.val h; simpa [idx] using this))
      rw [hdot, orthonormal_iff_ite.mp (eigenvec₀ (hA_h z)).orthonormal (idx j) (idx k),
        if_neg hne, mul_zero]
  let U_mat : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => Matrix.of fun a j => uCol z j a
  have hU_mem : ∀ z, U_mat z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    intro z
    rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      U_mat, Matrix.of_apply, Matrix.one_apply]
    have h := huCol_ortho z j k
    simpa only [dotProduct, Pi.star_apply] using h
  let U : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => ⟨U_mat z, hU_mem z⟩
  let sPhase : Fin r → G → G × G → ℂ := fun j h z =>
    ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
      (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
      (U z : Matrix (Fin r) (Fin r) ℂ)) j j
  have hU_step : ∀ h z j, ∃ s : ℂ, ‖s‖ = 1 ∧
      (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j = s • uCol (z + (h, h)) j := by
    intro h z j
    have heig_eq : (hA_h (z + (h, h))).eigenvalues₀ = (hA_h z).eigenvalues₀ :=
      eigenvalues₀_conj_unitary (hA_h z) (σ0 h z) (hA_h (z + (h, h))) (hA0_cov h z)
    have hsimple : Function.Injective (hA_h z).eigenvalues₀ := by
      intro a b hab
      by_contra hne
      have hgap := mingapM_le_gap hr (hA_h z) a b hne
      have hlo := hA_gap_lo z
      rw [hab, sub_self, abs_zero] at hgap
      linarith
    let idx_inv : Fin (Fintype.card (Fin r)) → Fin r := fun k => k.cast (Fintype.card_fin r)
    have hidx_inv : ∀ k, idx (idx_inv k) = k := fun k => by ext; simp [idx, idx_inv]
    have hinv_idx : ∀ k, idx_inv (idx k) = k := fun k => by ext; simp [idx, idx_inv]
    have hres := unitary_conj_eigenvec_phase (hA_h z) (hA_h (z + (h, h))) (σ0 h z)
      (hA0_cov h z) heig_eq hsimple (idx j)
      (fun k => uCol z (idx_inv k))
      (fun k => by simpa [hidx_inv k] using huCol_eig z (idx_inv k))
      (fun k l => by
        rw [huCol_ortho z (idx_inv k) (idx_inv l)]
        by_cases hkl : k = l
        · subst hkl; simp
        · have : idx_inv k ≠ idx_inv l := fun h => hkl (by rw [← hidx_inv k, ← hidx_inv l, h])
          simp [hkl, this])
      (fun k => uCol (z + (h, h)) (idx_inv k))
      (fun k => by simpa [hidx_inv k] using huCol_eig (z + (h, h)) (idx_inv k))
      (fun k l => by
        rw [huCol_ortho (z + (h, h)) (idx_inv k) (idx_inv l)]
        by_cases hkl : k = l
        · subst hkl; simp
        · have : idx_inv k ≠ idx_inv l := fun h => hkl (by rw [← hidx_inv k, ← hidx_inv l, h])
          simp [hkl, this])
    simpa [hinv_idx j] using hres
  have hU_diag : ∀ h z,
      (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.diagonal (fun j => sPhase j h z) := by
    intro h z
    ext k j
    simp only [Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl]
    · rw [if_neg hkj]
      obtain ⟨s, _, hs⟩ := hU_step h z j
      have hent : ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
          (U z : Matrix (Fin r) (Fin r) ℂ)) k j =
          dotProduct (star (uCol (z + (h, h)) k))
            ((σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j) := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, U, U_mat, Matrix.of_apply]
      rw [hent, hs, dotProduct_smul, huCol_ortho (z + (h, h)) k j, if_neg hkj, smul_zero]
  have hsPhase_norm : ∀ j h z, ‖sPhase j h z‖ = 1 := by
    intro j h z
    obtain ⟨s, hs1, hseq⟩ := hU_step h z j
    have heq : sPhase j h z = s := by
      have hent : sPhase j h z =
          dotProduct (star (uCol (z + (h, h)) j))
            ((σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j) := by
        dsimp only [sPhase]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, U, U_mat, Matrix.of_apply]
      rw [hent, hseq, dotProduct_smul, huCol_ortho (z + (h, h)) j j, if_pos rfl, smul_eq_mul,
        mul_one]
    rw [heq, hs1]
  have hsPhase_coc : ∀ j h k z, sPhase j (h + k) z = sPhase j h (z + (k, k)) * sPhase j k z := by
    intro j h k z
    have hdiag : Matrix.diagonal (fun i => sPhase i (h + k) z) =
        Matrix.diagonal (fun i => sPhase i h (z + (k, k)) * sPhase i k z) := by
      rw [← hU_diag (h + k) z, ← Matrix.diagonal_mul_diagonal,
        ← hU_diag h (z + (k, k)), ← hU_diag k z]
      have hadd : z + (h + k, h + k) = z + (k, k) + (h, h) := by ext <;> dsimp <;> abel
      have hUUh : (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U (z + (k, k)))
      rw [hadd, hσ0_coc h k z]
      calc (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              ((σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
                (σ0 k z : Matrix (Fin r) (Fin r) ℂ)) *
              (U z : Matrix (Fin r) (Fin r) ℂ)
          = (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) * 1 *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ) := by simp [Matrix.mul_assoc]
        _ = (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
              ((U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
                (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ) := by rw [hUUh]
        _ = ((U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)) *
            ((U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ)) := by simp only [Matrix.mul_assoc]
    have hjj := congr_fun (congr_fun hdiag j) j
    simpa [Matrix.diagonal_apply] using hjj
  let W : G → Matrix.unitaryGroup (Fin r) ℂ := fun d => star (U (d, 0)) * Φ0 (d, 0)
  let ϕ : Fin r → G × G → ℂ := fun j z => sPhase j z.2 (z.1 - z.2, 0)
  have hϕ_norm : ∀ j z, ‖ϕ j z‖ = 1 := fun j z => hsPhase_norm j z.2 (z.1 - z.2, 0)
  have hϕ_trans : ∀ j h z, ϕ j (z + (h, h)) = sPhase j h z * ϕ j z := by
    intro j h z
    dsimp only [ϕ]
    have hsub : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add]; abel
    have hsnd : (z + (h, h)).2 = h + z.2 := by simp only [Prod.snd_add]; abel
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    rw [hsub, hsnd, hsPhase_coc j h z.2 (z.1 - z.2, 0), hbase]
  have hρ_eq : ∀ j h z, star (ϕ j z) * ϕ j (z + (h, h)) = sPhase j h z := by
    intro j h z
    rw [hϕ_trans j h z]
    have h1 : star (ϕ j z) * ϕ j z = 1 := by
      rw [mul_comm, mul_star_self_eq_norm_sq, hϕ_norm j z]; simp
    calc star (ϕ j z) * (sPhase j h z * ϕ j z)
        = sPhase j h z * (star (ϕ j z) * ϕ j z) := by ring
      _ = sPhase j h z := by rw [h1, mul_one]
  have hΦ0_fac : ∀ z,
      (Φ0 z : Matrix (Fin r) (Fin r) ℂ) =
        (U z : Matrix (Fin r) (Fin r) ℂ) *
          Matrix.diagonal (fun j => ϕ j z) *
          (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) := by
    intro z
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    have htr := hΦ0_trans z.2 (z.1 - z.2, 0)
    rw [hbase] at htr
    have hU0 : (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U (z.1 - z.2, 0))
    have hUz : (U z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U z)
    have hdiag_z : (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) =
        Matrix.diagonal (fun j => ϕ j z) := by
      have hd := hU_diag z.2 (z.1 - z.2, 0)
      rwa [hbase] at hd
    have hWcoe : (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) =
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by
      simp [W, Matrix.star_eq_conjTranspose]
    rw [hWcoe, ← hdiag_z]
    calc (Φ0 z : Matrix (Fin r) (Fin r) ℂ)
        = (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := htr
      _ = 1 * (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) * 1 *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by simp
      _ = ((U z : Matrix (Fin r) (Fin r) ℂ) * (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
            (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
            ((U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by rw [hUz, hU0]
      _ = (U z : Matrix (Fin r) (Fin r) ℂ) *
            ((U z : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) *
            ((U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) := by simp only [Matrix.mul_assoc]
  let Good : G × G → Prop := fun z =>
    opNormM (A_star z - A_approx z) ≤ dstar ∧
    θg < |mingapM (A_star z) - v_star| ∧
    ∀ j i : Fin r, θp < |Y z j i - vp|
  have hGood_bad_prob :
      ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤ t ^ 2 / (1000 * (r : ℝ)) := by
    have hmarkov : ravg (fun z : G × G =>
        if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) ≤
        t ^ 2 / (2000 * (r : ℝ)) := by
      have h1 : ravg (fun z : G × G =>
          if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) ≤
          ravg (fun z : G × G =>
            if dstar ^ 2 ≤ frobSq (A_star z - A_approx z) then (1 : ℝ) else 0) := by
        refine ravg_mono fun z => ?_
        by_cases h : dstar < opNormM (A_star z - A_approx z)
        · have hop_le : opNormM (A_star z - A_approx z) ≤ frobNorm (A_star z - A_approx z) :=
            opNormM_le_frobNorm _
          have hsq : dstar ^ 2 ≤ frobSq (A_star z - A_approx z) := by
            rw [← frobNorm_sq]
            have hneg : -frobNorm (A_star z - A_approx z) ≤ dstar := by
              linarith [frobNorm_nonneg (A_star z - A_approx z)]
            exact sq_le_sq' hneg (h.le.trans hop_le)
          simp [h, hsq]
        · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
      have h2 := ravg_indicator_le_div (f := fun z : G × G => frobSq (A_star z - A_approx z))
        (fun z => frobSq_nonneg _) (sq_pos_of_pos hdstar)
      have h3 : ravg (fun z : G × G => frobSq (A_star z - A_approx z)) / dstar ^ 2 ≤
          a ^ 2 / dstar ^ 2 :=
        div_le_div_of_nonneg_right hA_approx_err (sq_nonneg dstar)
      exact h1.trans (h2.trans (h3.trans ha_div_d))
    have hunion : ∀ z : G × G,
        (if Good z then (0 : ℝ) else 1) ≤
          (if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
          (if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
          (if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) := by
      intro z
      by_cases hG : Good z
      · simp only [hG, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ if dstar < opNormM (A_star z - A_approx z) then 1 else 0 := by
          split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if |mingapM (A_star z) - v_star| ≤ θg then 1 else 0 := by
          split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · simp only [hG, ↓reduceIte]
        by_cases h1 : dstar < opNormM (A_star z - A_approx z)
        · simp only [h1, ↓reduceIte]
          have h2 : (0 : ℝ) ≤ if |mingapM (A_star z) - v_star| ≤ θg then 1 else 0 := by
            split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        · by_cases h2 : |mingapM (A_star z) - v_star| ≤ θg
          · simp only [h1, h2, ↓reduceIte]
            have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
          · have h3 : ∃ j i : Fin r, |Y z j i - vp| ≤ θp := by
              by_contra hno
              push Not at hno
              exact hG ⟨not_lt.mp h1, not_le.mp h2, hno⟩
            simp [h1, h2, h3]
    calc ravg (fun z : G × G => if Good z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G =>
            (if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
            (if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
            (if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0)) := ravg_mono hunion
      _ = ravg (fun z : G × G => if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
          ravg (fun z : G × G => if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
          ravg (fun z : G × G => if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) := by
          rw [ravg_add, ravg_add]
      _ ≤ t ^ 2 / (2000 * (r : ℝ)) + t ^ 2 / (4000 * (r : ℝ)) + t ^ 2 / (4000 * (r : ℝ)) := by
          linarith [hmarkov, hgap_bad, hpiv_bad]
      _ = t ^ 2 / (1000 * (r : ℝ)) := by ring
  have hCell_stable : ∀ z z' : G × G, Good z → Good z' → A_approx z = A_approx z' →
      (E z ↔ E z') ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2 := by
    intro z z' hz hz' hcell
    have hdiff_A : opNormM (A_star z - A_star z') ≤ 2 * dstar := by
      have heq : A_star z - A_star z' = (A_star z - A_approx z) - (A_star z' - A_approx z') := by
        rw [hcell]; abel
      rw [heq]
      exact (opNormM_sub_le _ _).trans (add_le_add hz.1 hz'.1) |>.trans (by linarith)
    have hgap_diff : |mingapM (A_star z) - mingapM (A_star z')| ≤ 4 * dstar := by
      have hw : ∀ j, |(hA_herm z).eigenvalues₀ j - (hA_herm z').eigenvalues₀ j| ≤ 2 * dstar :=
        fun j => (weyl_eigenvalues₀ (hA_herm z) (hA_herm z') j).trans hdiff_A
      exact (abs_mingapM_sub_le hr (hA_herm z) (hA_herm z') hw).trans (by linarith)
    have hE_iff : E z ↔ E z' := by
      dsimp only [E]
      have h1 := hz.2.1
      have h2 := hz'.2.1
      constructor
      · intro hgt
        have hgt' : v_star + θg < mingapM (A_star z) := by
          rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h1
        have hle := (abs_le.mp hgap_diff).2
        linarith
      · intro hgt
        have hgt' : v_star + θg < mingapM (A_star z') := by
          rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h2
        have hle := (abs_le.mp hgap_diff).1
        linarith
    refine ⟨hE_iff, ?_⟩
    by_cases hEz : E z
    · have hEz' : E z' := hE_iff.mp hEz
      have hAz : A z = A_star z := if_pos hEz
      have hAz' : A z' = A_star z' := if_pos hEz'
      have hP_diff : ∀ j : Fin r, opNormM (P z j - P z' j) ≤ 32 * dstar / γ := by
        intro j
        have hsep : ∀ k : Fin (Fintype.card (Fin r)), k ≠ idx j →
            γ / 2 ≤ |(hA_h z).eigenvalues₀ k - (hA_h z).eigenvalues₀ (idx j)| := by
          intro k hk
          exact (hA_gap_lo z).trans (mingapM_le_gap hr (hA_h z) k (idx j) hk)
        have hdk := eigenproj₀_perturbation (hA_h z) (hA_h z') (idx j) (by positivity) hsep
        have hdiff_Az : opNormM (A z - A z') ≤ 2 * dstar := by rwa [hAz, hAz']
        calc opNormM (P z j - P z' j)
            ≤ 8 * opNormM (A z - A z') / (γ / 2) := hdk
          _ ≤ 8 * (2 * dstar) / (γ / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_Az (by norm_num))
                (by positivity)
          _ = 32 * dstar / γ := by ring
      have hY_diff : ∀ j i : Fin r, |Y z j i - Y z' j i| ≤ 32 * dstar / γ := by
        intro j i
        have hcol : Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) ≤ 32 * dstar / γ := by
          have h1 := col_norm_le_opNormM (P z j - P z' j) i
          simpa only [Matrix.sub_apply] using h1.trans (hP_diff j)
        have hrev : |Y z j i - Y z' j i| ≤
            Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) := by
          let v1 : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun a => P z j a i)
          let v2 : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun a => P z' j a i)
          have h1 : ‖v1‖ = Y z j i := EuclideanSpace.norm_eq v1
          have h2 : ‖v2‖ = Y z' j i := EuclideanSpace.norm_eq v2
          have h12 : ‖v1 - v2‖ = Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) :=
            EuclideanSpace.norm_eq (v1 - v2)
          rw [← h1, ← h2, ← h12]
          exact abs_norm_sub_norm_le v1 v2
        exact hrev.trans hcol
      have hpiv_eq : ∀ j : Fin r, piv z j = piv z' j := by
        intro j
        have hset : Finset.univ.filter (fun i : Fin r => vp < Y z j i) =
            Finset.univ.filter (fun i : Fin r => vp < Y z' j i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hz.2.2 j i
          have h2 := hz'.2.2 j i
          have hd := hY_diff j i
          constructor
          · intro hgt
            have hgt' : vp + θp < Y z j i := by
              rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h1
            have hle := (abs_le.mp hd).2
            linarith
          · intro hgt
            have hgt' : vp + θp < Y z' j i := by
              rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h2
            have hle := (abs_le.mp hd).1
            linarith
        dsimp only [piv]
        congr 1
      have hcol_err : ∀ j : Fin r,
          ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 ≤
            (192 * Real.sqrt (r : ℝ) * dstar / γ) ^ 2 := by
        intro j
        set i0 : Fin r := piv z j
        have hi0' : piv z' j = i0 := (hpiv_eq j).symm
        have hnorm_b := norm_normalize_sub_le
          (fun a => P z j a i0) (fun a => P z' j a i0)
          (b := 1 / (3 * Real.sqrt (r : ℝ))) (by positivity)
          (hvp_lo.trans (hpiv_gt z j).le)
          (by rw [← hi0']; exact hvp_lo.trans (hpiv_gt z' j).le)
        have hcol_le : Real.sqrt (∑ a : Fin r, ‖P z j a i0 - P z' j a i0‖ ^ 2) ≤
            32 * dstar / γ := by
          have h1 := col_norm_le_opNormM (P z j - P z' j) i0
          simpa only [Matrix.sub_apply] using h1.trans (hP_diff j)
        have hle_sqrt : Real.sqrt (∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2) ≤
            192 * Real.sqrt (r : ℝ) * dstar / γ := by
          have hrew : ∀ a : Fin r, uCol z j a - uCol z' j a =
              (((Real.sqrt (∑ b, ‖P z j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) * P z j a i0 -
                (((Real.sqrt (∑ b, ‖P z' j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) * P z' j a i0 := by
            intro a; dsimp only [uCol, Y]; rw [hi0']
          simp_rw [hrew]
          calc Real.sqrt (∑ a, ‖(((Real.sqrt (∑ b, ‖P z j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  P z j a i0 - (((Real.sqrt (∑ b, ‖P z' j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  P z' j a i0‖ ^ 2)
              ≤ (2 / (1 / (3 * Real.sqrt (r : ℝ)))) *
                  Real.sqrt (∑ a : Fin r, ‖P z j a i0 - P z' j a i0‖ ^ 2) := hnorm_b
            _ ≤ (2 / (1 / (3 * Real.sqrt (r : ℝ)))) * (32 * dstar / γ) :=
                mul_le_mul_of_nonneg_left hcol_le (by positivity)
            _ = 192 * Real.sqrt (r : ℝ) * dstar / γ := by
                field_simp [hsqrt_pos.ne', hγ.ne']; ring
        have hnn : 0 ≤ ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ a, ‖uCol z j a - uCol z' j a‖ ^ 2),
          show (0 : ℝ) ≤ 192 * Real.sqrt (r : ℝ) * dstar / γ by positivity]) hle_sqrt
      calc frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ))
          = ∑ j : Fin r, ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 := by
            unfold frobSq
            rw [Finset.sum_comm]
            rfl
        _ ≤ ∑ _j : Fin r, (192 * Real.sqrt (r : ℝ) * dstar / γ) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcol_err j
        _ = (192 * (r : ℝ) * dstar / γ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hrpos.le]
            ring
        _ ≤ (t / 10) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 192 * (r : ℝ) * dstar / γ by positivity]) hd_t
    · have hEz' : ¬ E z' := fun h => hEz (hE_iff.mpr h)
      have hAeq : A z = A z' := by simp only [A, hEz, hEz', ↓reduceIte]
      have hUeq : (U z : Matrix (Fin r) (Fin r) ℂ) = (U z' : Matrix (Fin r) (Fin r) ℂ) := by
        ext a j
        dsimp only [U, U_mat, Matrix.of_apply, uCol, piv, Y, P]
        have hPeq : ∀ k, eigenproj₀ (hA_h z) k = eigenproj₀ (hA_h z') k := fun k => by
          congr 1
        simp only [hPeq]
      rw [hUeq, sub_self, frobSq_zero]
      exact sq_nonneg _
  obtain ⟨U', e', hLA_pos, hUE_step, he'_err, hU'_err⟩ :=
    scalarize_approx_U_e hr ht E Good U A_approx hA_approx_step hGood_bad_prob hCell_stable
  obtain ⟨c', ρ', hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩ :=
    scalarize_build_c'_ρ' hLA_pos he hζ hζ_e E σ σ_tilde U U' e' R R' ϕ hρ_eq
      hR_norm hR'_step hR'_norm hR'_err hσ_tilde_step hσ_tilde_err hUE_step he'_err hU'_err
  refine ⟨E, Classical.decPred E, U, ϕ, W, c', ρ',
    hE_inv, hE_bad, hϕ_norm, ?_, ?_, ?_, hc'_norm, hc'_step, hc'_err,
    hρ'_norm, hρ'_step, hρ'_err⟩
  · intro h z hEz
    have hdiag := hU_diag h z
    have hσeq : σ0 h z = σ h z := if_pos hEz
    rw [hσeq] at hdiag
    rw [hdiag]
    congr 1; funext j; exact (hρ_eq j h z).symm
  · intro z hEz
    have hΦeq : Φ0 z = Φ z := if_pos hEz
    rw [← hΦeq]
    exact hΦ0_fac z
  · intro u0 z hEz
    have hΦeq : (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        (U z : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal (fun j => ϕ j z) *
          (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← show Φ0 z = Φ z from if_pos hEz]; exact hΦ0_fac z
    set w : Fin r → ℂ := (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)
    have hmul : (Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2) =
        (U z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (Matrix.diagonal (fun j => ϕ j z) *ᵥ w) := by
      rw [hΦeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
end EigenbasisScalarization

public structure TestTerm (p n : ℕ) [Fact p.Prime] where
  a : (Fin n → ZMod p) → ℂ
  b : (Fin n → ZMod p) → ℂ
  c : (Fin n → ZMod p) → ℂ
  B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p
  ha : ∀ x, ‖a x‖ ≤ 1
  hb : ∀ y, ‖b y‖ ≤ 1
  hc : ∀ d, ‖c d‖ ≤ 1
public noncomputable def TestTerm.eval {p n : ℕ} [Fact p.Prime]
    (T : TestTerm p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  T.a z.1 * T.b z.2 * T.c (z.1 - z.2) * ZMod.stdAddChar (T.B z.1 z.2)
lemma norm_stdAddChar' {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _
public abbrev TestExpansion (p n : ℕ) [Fact p.Prime] := List (ℂ × TestTerm p n)
public noncomputable def TestExpansion.eval {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℂ :=
  (E.map fun t => t.1 * t.2.eval z).sum
public noncomputable def TestExpansion.cost {p n : ℕ} [Fact p.Prime]
    (E : TestExpansion p n) : ℝ :=
  (E.map fun t => ‖t.1‖).sum
lemma TestExpansion.cost_nonneg {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    0 ≤ E.cost := by
  induction E with
  | nil => simp [TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at ih ⊢
    linarith [norm_nonneg hd.1]
lemma TestExpansion.exists_corr_term {p n : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (E : TestExpansion p n) {c : ℝ} (hc : 0 < c)
    (hcorr : c ≤ ‖avg (fun z => f z * star (E.eval z))‖) :
    0 < E.cost ∧
    ∃ T : TestTerm p n, c / E.cost ≤ ‖avg (fun z => f z * star (T.eval z))‖ := by
  have hsum_le : ∀ (L : TestExpansion p n),
      ‖avg (fun z => f z * star (TestExpansion.eval L z))‖ ≤
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum := by
    intro L
    induction L with
    | nil => simp [TestExpansion.eval, avg]
    | cons hd tl ih =>
      have hsplit : avg (fun z => f z * star (TestExpansion.eval (hd :: tl) z)) =
          star hd.1 * avg (fun z => f z * star (hd.2.eval z)) +
            avg (fun z => f z * star (TestExpansion.eval tl z)) := by
        simp only [avg, TestExpansion.eval, List.map_cons, List.sum_cons, star_add, star_mul',
          mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      calc ‖star hd.1 * avg (fun z => f z * star (hd.2.eval z)) +
              avg (fun z => f z * star (TestExpansion.eval tl z))‖
          ≤ ‖star hd.1 * avg (fun z => f z * star (hd.2.eval z))‖ +
              ‖avg (fun z => f z * star (TestExpansion.eval tl z))‖ := norm_add_le _ _
        _ = ‖hd.1‖ * ‖avg (fun z => f z * star (hd.2.eval z))‖ +
              ‖avg (fun z => f z * star (TestExpansion.eval tl z))‖ := by rw [norm_mul, norm_star]
        _ ≤ _ := by simp only [List.map_cons, List.sum_cons]; linarith
  have hM := hcorr.trans (hsum_le E)
  have hcost_pos : 0 < E.cost := by
    by_contra hle; push Not at hle
    have h0 : E.cost = 0 := le_antisymm hle E.cost_nonneg
    have hzero : ∀ (L : TestExpansion p n), TestExpansion.cost L = 0 →
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum = 0 := by
      intro L hL0
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at hL0 ⊢
        have htl_nn : 0 ≤ TestExpansion.cost tl := TestExpansion.cost_nonneg tl
        have hhd0 : ‖hd.1‖ = 0
          := by dsimp only [TestExpansion.cost] at htl_nn; linarith [norm_nonneg hd.1]
        have htl0 : TestExpansion.cost tl = 0
          := by dsimp only [TestExpansion.cost]; linarith [norm_nonneg hd.1]
        rw [hhd0, zero_mul, zero_add, ih htl0]
    have hRHS0 := hzero E h0
    linarith
  refine ⟨hcost_pos, ?_⟩
  by_contra hnone; push Not at hnone
  have hlt : (E.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum <
      E.cost * (c / E.cost) := by
    have hstrict : ∀ (L : TestExpansion p n), 0 < TestExpansion.cost L →
        (∀ t ∈ L, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost) →
        (L.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum <
          TestExpansion.cost L * (c / E.cost) := by
      intro L hLpos hLlt
      induction L with
      | nil => simp [TestExpansion.cost] at hLpos
      | cons hd tl ih =>
        simp only [TestExpansion.cost, List.map_cons, List.sum_cons] at hLpos ⊢
        have hhd_lt := hLlt hd List.mem_cons_self
        have htl_lt : ∀ t ∈ tl, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost :=
          fun t ht => hLlt t (List.mem_cons_of_mem _ ht)
        by_cases hhd0 : ‖hd.1‖ = 0
        · have htl_pos : 0 < TestExpansion.cost tl := by
            dsimp only [TestExpansion.cost]; linarith
          have := ih htl_pos htl_lt
          rw [hhd0, zero_mul, zero_add, zero_add]
          exact this
        · have hhd_pos : 0 < ‖hd.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hhd0)
          have h1 : ‖hd.1‖ * ‖avg (fun z => f z * star (hd.2.eval z))‖ < ‖hd.1‖ * (c / E.cost) :=
            mul_lt_mul_of_pos_left hhd_lt hhd_pos
          have h2 : (tl.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum ≤
              TestExpansion.cost tl * (c / E.cost) := by
            have hle_all : ∀ (M : TestExpansion p n),
                (∀ t ∈ M, ‖avg (fun z => f z * star (t.2.eval z))‖ < c / E.cost) →
                (M.map fun t => ‖t.1‖ * ‖avg (fun z => f z * star (t.2.eval z))‖).sum ≤
                  TestExpansion.cost M * (c / E.cost) := by
              intro M hM
              induction M with
              | nil => simp [TestExpansion.cost]
              | cons a b ihb =>
                simp only [TestExpansion.cost, List.map_cons, List.sum_cons]
                have ha := mul_le_mul_of_nonneg_left
                  (le_of_lt (hM a List.mem_cons_self)) (norm_nonneg a.1)
                have hb := ihb (fun t ht => hM t (List.mem_cons_of_mem _ ht))
                dsimp only [TestExpansion.cost] at ha hb
                linarith
            exact hle_all tl htl_lt
          dsimp only [TestExpansion.cost] at h1 h2
          linarith
    exact hstrict E hcost_pos fun t _ => hnone t.2
  rw [mul_div_cancel₀ _ hcost_pos.ne'] at hlt
  linarith
public noncomputable def scalarStepT (α₀ s : ℝ) : ℝ := α₀ ^ 2 * s ^ 2 / 10 ^ 12
public noncomputable def scalarStepE (α₀ s : ℝ) : ℝ := α₀ ^ 6 * s ^ 2 / 10 ^ 18
lemma scalarStepE_pos {α₀ s : ℝ} (hα : 0 < α₀) (hs : 0 < s) :
    0 < scalarStepE α₀ s := by
  unfold scalarStepE; positivity

open scoped Classical in
public def ScalarCosetApproxProp : Prop := ∀ {p n Ke Ks : ℕ} [Fact p.Prime] (hKe : 1 ≤ Ke)
    {s α₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α₀) (hα0_le : α₀ ≤ 1)
    (ϕ c ce cs : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (ω : (Fin n → ZMod p) → ℝ) (m : (Fin n → ZMod p) → ℂ)
    (gh : (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hϕ : ∀ z, ‖ϕ z‖ = 1)
    (hc : ∀ a b, ‖c (a, b)‖ ≤ ω (a - b))
    (hω0 : ∀ d, 0 ≤ ω d) (hω1 : ∀ d, ω d ≤ 1)
    (hm : ∀ d, ‖m d‖ ≤ 1)
    (hcube : ∀ (E : (Fin n → ZMod p) → Prop),
      (s / 2) ^ 2 ≤ ravg (fun d : Fin n → ZMod p => if E d then (ω d * ‖m d‖) ^ 2 else 0) →
      α₀ ≤ cubeAvg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        c z * (if E (z.1 - z.2) then m (z.1 - z.2) else 0) * ϕ z))
    (hce_bd : ∀ z, ‖ce z‖ ≤ 1) (hce_step : IsStep Ke ce)
    (hce_err : ravg (fun z => ‖c z - ce z‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2)
    (hcs_bd : ∀ z, ‖cs z‖ ≤ 1) (hcs_step : IsStep Ks cs)
    (hcs_err : ravg (fun z => ‖c z - cs z‖ ^ 2) ≤ (s / 4) ^ 2)
    (hgh_bd : ∀ h z, ‖gh h z‖ ≤ 1) (hgh_step : ∀ h, IsStep Ke (gh h))
    (hgh_err : ravg (fun h => ravg (fun z =>
      ‖ϕ z * star (ϕ (z + (h, h))) - gh h z‖ ^ 2)) ≤ (scalarStepE α₀ s) ^ 2)
    (h_stab : ∀ (K : Submodule (ZMod p) (Fin n → ZMod p)) [Fintype ↥K]
      (a0 b0 : Fin n → ZMod p) (g : ↥K × ↥K → ℂ), (∀ z, ‖g z‖ ≤ 1) →
      ∃ (u v w : (Fin n → ZMod p) → ℂ)
        (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
        ravg (fun z : ↥K × ↥K =>
          ‖g z - u (a0 + z.1.1) * v (b0 + z.2.1) * w ((a0 + z.1.1) - (b0 + z.2.1)) *
            ZMod.stdAddChar (B (a0 + z.1.1) (b0 + z.2.1))‖ ^ 2) ≤
        32768 * (1 - cubeAvg g)),
let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := Ke ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    ∃ Exp : TestExpansion p n,
      Exp.cost ≤ 4 * (Ks : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (Ke : ℝ) ∧
      ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖c z * m (z.1 - z.2) * ϕ z - Exp.eval z‖ ^ 2) ≤ s ^ 2


open scoped BigOperators
open Complex
section FinalAssembly
open scoped Matrix
open SeparatingFields (mingapM matUnit)
public def TestTerm.conj {p n : ℕ} [Fact p.Prime] (T : TestTerm p n) : TestTerm p n where
  a := fun x => star (T.a x)
  b := fun y => star (T.b y)
  c := fun d => star (T.c d)
  B := -T.B
  ha := fun x => by rw [norm_star]; exact T.ha x
  hb := fun y => by rw [norm_star]; exact T.hb y
  hc := fun d => by rw [norm_star]; exact T.hc d
lemma TestTerm.eval_conj {p n : ℕ} [Fact p.Prime] (T : TestTerm p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    T.conj.eval z = star (T.eval z) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [TestTerm.eval, TestTerm.conj, LinearMap.neg_apply, star_mul', star_stdAddChar]
public def TestExpansion.conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    TestExpansion p n :=
  E.map fun t => (star t.1, t.2.conj)
lemma TestExpansion.eval_conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n)
    (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    E.conj.eval z = star (E.eval z) := by
  induction E with
  | nil => simp [TestExpansion.conj, TestExpansion.eval]
  | cons hd tl ih =>
    simp only [TestExpansion.conj, TestExpansion.eval, List.map_cons, List.sum_cons,
      star_add, star_mul', TestTerm.eval_conj] at ih ⊢
    rw [ih]
lemma TestExpansion.cost_conj {p n : ℕ} [Fact p.Prime] (E : TestExpansion p n) :
    E.conj.cost = E.cost := by
  induction E with
  | nil => simp [TestExpansion.conj, TestExpansion.cost]
  | cons hd tl ih =>
    simp only [TestExpansion.conj, TestExpansion.cost, List.map_cons, List.sum_cons,
      norm_star] at ih ⊢
    rw [ih]
lemma TestExpansion.eval_flatMap {p n : ℕ} [Fact p.Prime] {α : Type*}
    (L : List α) (g : α → TestExpansion p n) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    TestExpansion.eval (L.flatMap g) z = (L.map fun a => (g a).eval z).sum := by
  induction L with
  | nil => simp [TestExpansion.eval]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, TestExpansion.eval,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]
lemma TestExpansion.cost_flatMap {p n : ℕ} [Fact p.Prime] {α : Type*}
    (L : List α) (g : α → TestExpansion p n) :
    TestExpansion.cost (L.flatMap g) = (L.map fun a => (g a).cost).sum := by
  induction L with
  | nil => simp [TestExpansion.cost]
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, TestExpansion.cost,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]
lemma roundDisk_factors (M : ℕ) :
    ∃ f : Fin ((2 * M + 1) * (2 * M + 1)) → ℂ, ∀ z, roundDisk M z = f (roundDiskIdx M z) := by
  refine ⟨fun idx =>
    let p := finProdFinEquiv.symm idx
    let w : ℂ := ⟨(((p.1.val : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ),
      (((p.2.val : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ)⟩
    if ‖w‖ ≤ 1 then w else w / (‖w‖ : ℂ), ?_⟩
  intro z
  have hclamp : ∀ x : ℝ,
      (((max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ)).toNat : ℤ) - (M : ℤ)) =
        max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) := by
    intro x
    have hnn : 0 ≤ max (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋) + (M : ℤ) := by
      have := le_max_left (-(M : ℤ)) (min (M : ℤ) ⌊x * (M : ℝ)⌋); omega
    rw [Int.toNat_of_nonneg hnn]; omega
  dsimp only [roundDisk, roundDiskIdx]
  simp only [Equiv.symm_apply_apply, hclamp]
lemma DiagonalData.ℓ_eq_zero_of_inactive {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) (k : Fin r) (hk : D.m_rank (z.1 - z.2) ≤ k.val) :
    D.ℓ z k = 0 := by
  have hU := congr_fun (congr_fun (D.U_mul_P_act z) 0) k
  simp only [Matrix.mul_apply, DiagonalData.P_act, Matrix.diagonal_apply] at hU
  have hsum : ∑ x : Fin r, D.U z 0 x *
      (if x = k then if x.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxk : x = k
    · subst hxk; simp [Nat.not_lt.mpr hk]
    · simp [hxk]
  rw [hsum] at hU
  rw [D.hℓ_def z k, ← hU, mul_zero]
lemma DiagonalData.Φ_comm_P_act {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) :
    (D.Φ z : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2) =
      D.P_act (z.1 - z.2) * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) := by
  rw [D.hΦ_def z]
  simpa only [sub_zero] using D.σ_comm_P_act z.2 (z.1 - z.2, 0)
lemma DiagonalData.Φ_conj_matUnit_of_inactive {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] {f : G × G → ℂ} {δ : ℝ} {r L : ℕ} {ζ : ℝ}
    (D : DiagonalData f δ r L ζ) (z : G × G) (l : Fin r) (hl : D.m_rank (z.1 - z.2) ≤ l.val) :
    (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) =
      matUnit l l := by
  have hΦ_col : ∀ i : Fin r, (D.Φ z : Matrix (Fin r) (Fin r) ℂ) i l = if i = l then 1 else 0 := by
    intro i
    rw [D.hΦ_def z, D.hσ_def z.2 (z.1 - z.2, 0)]
    have hU0 : ∀ a : G, D.U (z.1 - z.2, 0) a l = 0 := by
      intro a
      have hU := congr_fun (congr_fun (D.U_mul_P_act (z.1 - z.2, 0)) a) l
      simp only [Matrix.mul_apply, DiagonalData.P_act, Matrix.diagonal_apply, sub_zero] at hU
      have hsum : ∑ x : Fin r, D.U (z.1 - z.2, 0) a x *
          (if x = l then if x.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxl : x = l
        · subst hxl; simp [Nat.not_lt.mpr hl]
        · simp [hxl]
      rw [hsum] at hU; exact hU.symm
    have hfirst : ((D.U ((z.1 - z.2, 0) + (z.2, z.2)))ᴴ * shiftMat z.2 * D.U (z.1 - z.2, 0)) i l =
        0 := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [hU0 a, mul_zero]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      sub_zero, hfirst, zero_add]
    by_cases hil : i = l
    · subst hil; simp [Nat.not_lt.mpr hl]
    · simp [hil]
  have hΦ_mul : (D.Φ z : Matrix (Fin r) (Fin r) ℂ) * matUnit l l = matUnit l l := by
    ext i j
    simp only [Matrix.mul_apply, matUnit, Matrix.of_apply]
    by_cases hjl : j = l
    · rcases hjl with rfl
      rw [Finset.sum_eq_single j]
      · simp [hΦ_col i]
      · intro k _ hkj; simp [hkj]
      · simp
    · simp [hjl]
  have hΦh_mul : (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * matUnit l l = matUnit l l := by
    have h1 := congr_arg (fun M => (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * M) hΦ_mul
    rw [← Matrix.mul_assoc,
      show (D.Φ z : Matrix (Fin r) (Fin r) ℂ)ᴴ * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) = 1 from
        Unitary.coe_star_mul_self (D.Φ z),
      Matrix.one_mul] at h1
    exact h1.symm
  have hmat_mul : matUnit l l * (D.Φ z : Matrix (Fin r) (Fin r) ℂ) = matUnit l l := by
    have h1 := congr_arg Matrix.conjTranspose hΦh_mul
    have hmh : (matUnit l l)ᴴ = matUnit l l := by
      ext i j; simp only [Matrix.conjTranspose_apply, matUnit, Matrix.of_apply]
      by_cases h : j = l ∧ i = l
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ (i = l ∧ j = l) := fun ⟨hi, hj⟩ => h ⟨hj, hi⟩
        simp [h, h2]
    rw [Matrix.conjTranspose_mul, hmh, Matrix.conjTranspose_conjTranspose] at h1
    exact h1
  rw [hΦh_mul, hmat_mul]
lemma green_55_scalar_approx (hsca : ScalarCosetApproxProp) {p n r L K_star : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hKstar : 1 ≤ K_star)
    {δ ζ s α₀ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (hα0_pos : 0 < α₀) (hα0_le1 : α₀ ≤ 1)
    (hα0_eq : α₀ = ((δ / 8) ^ 3 * (s / 2) ^ 2) ^ 4)
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (D : DiagonalData f δ r L ζ)
    (E : (Fin n → ZMod p) × (Fin n → ZMod p) → Prop) [DecidablePred E]
    (U : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (ϕ : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (W : (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (c' : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (ρ' : Fin r → (Fin n → ZMod p) → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (hE_inv : ∀ h z, E (z + (h, h)) ↔ E z)
    (hϕ_norm : ∀ j z, ‖ϕ j z‖ = 1)
    (hU_diag : ∀ h z, E z →
      (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.diagonal (fun j => star (ϕ j z) * ϕ j (z + (h, h))))
    (hc'_norm : ∀ j z, ‖c' j z‖ ≤ 1)
    (hc'_step : ∀ j, IsStep K_star (c' j))
    (hc'_err : ∀ j, ravg (fun z =>
      ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
        c' j z‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2)
    (hρ'_norm : ∀ j h z, ‖ρ' j h z‖ ≤ 1)
    (hρ'_step : ∀ j h, IsStep K_star (ρ' j h))
    (hρ'_err : ∀ j, ravg (fun p : (Fin n → ZMod p) × ((Fin n → ZMod p) × (Fin n → ZMod p)) =>
      ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ (scalarStepE α₀ s) ^ 2) :
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := K_star ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (K_star : ℝ)
    ∃ Exp : Fin r → TestExpansion p n,
      (∀ j, (Exp j).cost ≤ J_star) ∧
      (∀ j, ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
        ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
            (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
          ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
          (Exp j).eval z‖ ^ 2) ≤ s ^ 2) := by
  classical
  intro t e Q S J J_star
  let G := Fin n → ZMod p
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith)
  have he_pos : 0 < e := scalarStepE_pos hα0_pos hs_pos
  have he_le_s4 : e ≤ s / 4 := by
    dsimp only [e, scalarStepE]
    have h1 : α₀ ^ 6 ≤ 1 := pow_le_one₀ hα0_pos.le hα0_le1
    have h2 : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_lt1]
    have h3 : α₀ ^ 6 * s ^ 2 ≤ s := by nlinarith only [h1, h2, sq_nonneg s, hs_pos]
    linarith only [h3, hs_pos]
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  let uCol : G × G → Fin r → Fin r → ℂ :=
    fun z j k => (U z : Matrix (Fin r) (Fin r) ℂ) k j
  let cJ : Fin r → G × G → ℂ :=
    fun j z => if E z then ∑ k : Fin r, cRow z k * uCol z j k else 0
  let mJ : Fin r → G → ℂ :=
    fun j d => ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d) j
  let ωJ : Fin r → G → ℝ := fun j d =>
    if E (d, 0) then Real.sqrt (∑ k : Fin r, ‖(D.P_act d *ᵥ uCol (d, 0) j) k‖ ^ 2) else 0
  have hcol_equiv : ∀ (j : Fin r) (h : G) (z : G × G), E z →
      (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (ϕ j z • uCol z j) =
        ϕ j (z + (h, h)) • uCol (z + (h, h)) j := by
    intro j h z hEz
    have hdiag := hU_diag h z hEz
    have hmul : (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * (U z : Matrix (Fin r) (Fin r) ℂ) =
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *
          Matrix.diagonal (fun i => star (ϕ i z) * ϕ i (z + (h, h))) := by
      have h1 := congr_arg (fun M => (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) * M) hdiag
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) *
            (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 from
          Unitary.coe_mul_star_self (U (z + (h, h))),
        Matrix.one_mul] at h1
      exact h1
    ext k
    have hent := congr_fun (congr_fun hmul k) j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply] at hent
    have hrhs : ∑ x : Fin r, (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k x *
        (if x = j then star (ϕ x z) * ϕ x (z + (h, h)) else 0) =
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j * (star (ϕ j z) * ϕ j (z + (h, h))) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj; simp [hxj]
      · simp
    rw [hrhs] at hent
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, uCol]
    have hlhs : ∑ x : Fin r, (D.σ h z : Matrix (Fin r) (Fin r) ℂ) k x *
        (ϕ j z * (U z : Matrix (Fin r) (Fin r) ℂ) x j) =
        ϕ j z * ∑ x : Fin r, (D.σ h z : Matrix (Fin r) (Fin r) ℂ) k x *
          (U z : Matrix (Fin r) (Fin r) ℂ) x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlhs, hent]
    have hϕ1 : ϕ j z * star (ϕ j z) = 1 := by
      rw [mul_star_self_eq_norm_sq, hϕ_norm j z]; simp
    calc ϕ j z * ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j *
            (star (ϕ j z) * ϕ j (z + (h, h))))
        = (ϕ j z * star (ϕ j z)) *
            (ϕ j (z + (h, h)) * (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j) := by ring
      _ = ϕ j (z + (h, h)) * (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) k j := by
          rw [hϕ1, one_mul]
  have hPact_norm_const : ∀ (j : Fin r) (z : G × G), E z →
      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 = (ωJ j (z.1 - z.2)) ^ 2 := by
    intro j z hEz
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    have hEd0 : E (z.1 - z.2, 0) := (hE_inv z.2 (z.1 - z.2, 0)).mp (by rwa [hbase])
    have heq := hcol_equiv j z.2 (z.1 - z.2, 0) hEd0
    rw [hbase] at heq
    have hPeq : (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *ᵥ
        (ϕ j (z.1 - z.2, 0) • (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j)) =
        ϕ j z • (D.P_act (z.1 - z.2) *ᵥ uCol z j) := by
      have hcomm := D.σ_comm_P_act z.2 (z.1 - z.2, 0)
      simp only [sub_zero] at hcomm
      calc (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *ᵥ
            (ϕ j (z.1 - z.2, 0) • (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j))
          = ((D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) * D.P_act (z.1 - z.2)) *ᵥ
              (ϕ j (z.1 - z.2, 0) • uCol (z.1 - z.2, 0) j) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (D.P_act (z.1 - z.2) * (D.σ z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) *ᵥ
              (ϕ j (z.1 - z.2, 0) • uCol (z.1 - z.2, 0) j) := by rw [hcomm]
        _ = D.P_act (z.1 - z.2) *ᵥ (ϕ j z • uCol z j) := by
            rw [← Matrix.mulVec_mulVec, heq]
        _ = ϕ j z • (D.P_act (z.1 - z.2) *ᵥ uCol z j) := by rw [Matrix.mulVec_smul]
    have hnorm_unitary : ∀ (M : Matrix.unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ),
        ∑ k : Fin r, ‖((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := by
      intro M v
      have h1 : (∑ k : Fin r, ‖((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) k‖ ^ 2 : ℝ) =
          (star ((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v) ⬝ᵥ
            ((M : Matrix (Fin r) (Fin r) ℂ) *ᵥ v)).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have h2 : (∑ k : Fin r, ‖v k‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1, h2]; congr 1
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        show (M : Matrix (Fin r) (Fin r) ℂ)ᴴ * (M : Matrix (Fin r) (Fin r) ℂ) = 1 from
          Unitary.coe_star_mul_self M, Matrix.one_mulVec]
    have hnorm_smul : ∀ (a : ℂ) (v : Fin r → ℂ), ‖a‖ = 1 →
        ∑ k : Fin r, ‖(a • v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := fun a v ha =>
      Finset.sum_congr rfl fun k _ => by simp [ha]
    have hLHS := hnorm_smul (ϕ j z) (D.P_act (z.1 - z.2) *ᵥ uCol z j) (hϕ_norm j z)
    have hRHS := (hnorm_unitary (D.σ z.2 (z.1 - z.2, 0)) _).trans
      (hnorm_smul (ϕ j (z.1 - z.2, 0)) (D.P_act (z.1 - z.2) *ᵥ uCol (z.1 - z.2, 0) j)
        (hϕ_norm j (z.1 - z.2, 0)))
    rw [← hLHS, ← hPeq, hRHS]
    dsimp only [ωJ]
    rw [if_pos hEd0, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have huCol_norm : ∀ (z : G × G) (j : Fin r), ∑ k : Fin r, ‖uCol z j k‖ ^ 2 = 1 := by
    intro z j
    have h1 := congr_fun (congr_fun (Unitary.coe_star_mul_self (U z)) j) j
    simp only [Matrix.mul_apply] at h1
    have h1' : ∑ k : Fin r, star ((U z : Matrix (Fin r) (Fin r) ℂ) k j) *
        (U z : Matrix (Fin r) (Fin r) ℂ) k j = 1 := by simpa using h1
    have h2 : ((∑ k : Fin r, ‖uCol z j k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1', Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_star_self_eq_norm_sq, mul_comm]
    exact Complex.ofReal_inj.mp (by simpa using h2)
  have hPact_le1 : ∀ (z : G × G) (j : Fin r),
      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 ≤ 1 := by
    intro z j
    rw [← huCol_norm z j]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hωJ_0 : ∀ j d, 0 ≤ ωJ j d := fun j d => by dsimp only [ωJ]; split_ifs <;> positivity
  have hωJ_1 : ∀ j d, ωJ j d ≤ 1 := fun j d => by
    dsimp only [ωJ]; split_ifs
    · rw [Real.sqrt_le_one]; simpa only [sub_zero] using hPact_le1 (d, 0) j
    · norm_num
  have hmJ_1 : ∀ j d, ‖mJ j d‖ ≤ 1 := by
    intro j d
    have hsq : ‖mJ j d‖ ^ 2 ≤ ∑ i : Fin r, ‖mJ i d‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖mJ i d‖) (Finset.mem_univ j)
    have hsum : ∑ i : Fin r, ‖mJ i d‖ ^ 2 = ∑ i : Fin r, ‖D.u0 d i‖ ^ 2 := by
      have h1 : (∑ i : Fin r, ‖mJ i d‖ ^ 2 : ℝ) =
          (star ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d) ⬝ᵥ
            ((W d : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 d)).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      have h2 : (∑ i : Fin r, ‖D.u0 d i‖ ^ 2 : ℝ) = (star (D.u0 d) ⬝ᵥ D.u0 d).re := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_re]
      rw [h1, h2]; congr 1
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        show (W d : Matrix (Fin r) (Fin r) ℂ)ᴴ * (W d : Matrix (Fin r) (Fin r) ℂ) = 1 from
          Unitary.coe_star_mul_self (W d), Matrix.one_mulVec]
    have hu0_le : ∑ i : Fin r, ‖D.u0 d i‖ ^ 2 ≤ 1 := by
      rw [D.hu0_def d]; exact D.u_norm_sq_le_one hf (d, 0)
    nlinarith only [hsq, hsum, hu0_le, norm_nonneg (mJ j d)]
  have hcJ_le_ωJ : ∀ j a b, ‖cJ j (a, b)‖ ≤ ωJ j (a - b) := by
    intro j a b
    dsimp only [cJ]
    by_cases hEab : E (a, b)
    · rw [if_pos hEab]
      have hact_sum : ∑ k : Fin r, cRow (a, b) k * uCol (a, b) j k =
          ∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
        by_cases hk : k.val < D.m_rank (a - b)
        · simp [hk]
        · simp only [if_neg hk, zero_mul, mul_zero]
          dsimp only [cRow]
          rw [D.ℓ_eq_zero_of_inactive (a, b) k (Nat.not_lt.mp hk), mul_zero, zero_mul]
      rw [hact_sum]
      have hcs : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2 ≤
          (∑ k : Fin r, ‖cRow (a, b) k‖ ^ 2) *
            (∑ k : Fin r, ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2) := by
        have h1 : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ≤
            ∑ k : Fin r, ‖cRow (a, b) k‖ * ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun k : Fin r => ‖cRow (a, b) k‖)
          (fun k : Fin r => ‖(D.P_act (a - b) *ᵥ uCol (a, b) j) k‖)
        nlinarith only [h1, h2,
          norm_nonneg (∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k)]
      have hPsq := hPact_norm_const j (a, b) hEab
      have hle : ‖∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k‖ ^ 2 ≤
          (ωJ j (a - b)) ^ 2 := by
        calc _ ≤ (∑ k : Fin r, ‖cRow (a, b) k‖ ^ 2) * (ωJ j (a - b)) ^ 2 := by
              rw [← hPsq]; exact hcs
          _ ≤ 1 * (ωJ j (a - b)) ^ 2 :=
              mul_le_mul_of_nonneg_right (hcRow_norm (a, b)) (sq_nonneg _)
          _ = (ωJ j (a - b)) ^ 2 := one_mul _
      nlinarith only [hle,
        norm_nonneg (∑ k : Fin r, cRow (a, b) k * (D.P_act (a - b) *ᵥ uCol (a, b) j) k),
        hωJ_0 j (a - b)]
    · rw [if_neg hEab, norm_zero]; exact hωJ_0 j (a - b)
  have hbuild_Exp : ∀ j : Fin r, ∃ Exp : TestExpansion p n,
      Exp.cost ≤ J_star ∧
      ravg (fun z : G × G => ‖cJ j z * mJ j (z.1 - z.2) * ϕ j z - Exp.eval z‖ ^ 2) ≤ s ^ 2 := by
    intro j
    have hcube_j : ∀ (E_sub : G → Prop),
        (s / 2) ^ 2 ≤ ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) →
        α₀ ≤ cubeAvg (fun z : G × G =>
          cJ j z * (if E_sub (z.1 - z.2) then mJ j (z.1 - z.2) else 0) * ϕ j z) := by
      intro E_sub hmass
      let F : G × G → Fin r → ℂ := fun z =>
        if E z ∧ E_sub (z.1 - z.2) then
          (mJ j (z.1 - z.2) * ϕ j z) • (D.P_act (z.1 - z.2) *ᵥ uCol z j)
        else 0
      have hF_norm : ∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1 := fun z => by
        dsimp only [F]; split_ifs
        · have h1 : ∑ k : Fin r, ‖((mJ j (z.1 - z.2) * ϕ j z) •
              (D.P_act (z.1 - z.2) *ᵥ uCol z j)) k‖ ^ 2 =
              ‖mJ j (z.1 - z.2)‖ ^ 2 * ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hϕ_norm j z, mul_one, mul_pow]
          rw [h1]
          have hm2 : ‖mJ j (z.1 - z.2)‖ ^ 2 ≤ 1 := by
            nlinarith only [hmJ_1 j (z.1 - z.2), norm_nonneg (mJ j (z.1 - z.2))]
          have hP2 := hPact_le1 z j
          have hPnn : 0 ≤ ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [hm2, hP2, hPnn, sq_nonneg ‖mJ j (z.1 - z.2)‖]
        · simp
      have hF_act : ∀ z, D.P_act (z.1 - z.2) *ᵥ F z = F z := fun z => by
        dsimp only [F]; split_ifs
        · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, D.P_act_mul_self]
        · simp
      have hF_equiv : ∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z := by
        intro h z
        have hd : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by simp
        dsimp only [F]; rw [hd]
        by_cases hcond : E z ∧ E_sub (z.1 - z.2)
        · have hcond' : E (z + (h, h)) ∧ E_sub (z.1 - z.2) := ⟨(hE_inv h z).mpr hcond.1, hcond.2⟩
          rw [if_pos hcond', if_pos hcond]
          have hcomm := D.σ_comm_P_act h z
          calc (mJ j (z.1 - z.2) * ϕ j (z + (h, h))) •
                (D.P_act (z.1 - z.2) *ᵥ uCol (z + (h, h)) j)
              = mJ j (z.1 - z.2) • (D.P_act (z.1 - z.2) *ᵥ
                  (ϕ j (z + (h, h)) • uCol (z + (h, h)) j)) := by
                rw [Matrix.mulVec_smul, smul_smul]
            _ = mJ j (z.1 - z.2) • (D.P_act (z.1 - z.2) *ᵥ
                  ((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (ϕ j z • uCol z j))) := by
                rw [← hcol_equiv j h z hcond.1]
            _ = mJ j (z.1 - z.2) • (((D.P_act (z.1 - z.2) *
                  (D.σ h z : Matrix (Fin r) (Fin r) ℂ)) *ᵥ (ϕ j z • uCol z j))) := by
                rw [Matrix.mulVec_mulVec]
            _ = mJ j (z.1 - z.2) • ((((D.σ h z : Matrix (Fin r) (Fin r) ℂ) *
                  D.P_act (z.1 - z.2)) *ᵥ (ϕ j z • uCol z j))) := by rw [← hcomm]
            _ = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ
                  ((mJ j (z.1 - z.2) * ϕ j z) • (D.P_act (z.1 - z.2) *ᵥ uCol z j)) := by
                rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  Matrix.mulVec_smul, smul_smul]
        · have hcond' : ¬ (E (z + (h, h)) ∧ E_sub (z.1 - z.2)) :=
            fun ⟨h1, h2⟩ => hcond ⟨(hE_inv h z).mp h1, h2⟩
          rw [if_neg hcond', if_neg hcond, Matrix.mulVec_zero]
      have hnd := (D.active_nondegeneracy hf hδ hδ_le F hF_norm hF_act hF_equiv).2
      have hg_eq : (fun z : G × G => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k) =
          fun z : G × G =>
            cJ j z * (if E_sub (z.1 - z.2) then mJ j (z.1 - z.2) else 0) * ϕ j z := by
        ext z
        dsimp only [F, cJ]
        by_cases hEz : E z
        · by_cases hEs : E_sub (z.1 - z.2)
          · rw [if_pos ⟨hEz, hEs⟩, if_pos hEz, if_pos hEs, Finset.mul_sum]
            have hact : ∑ k : Fin r, cRow z k * uCol z j k =
                ∑ k : Fin r, cRow z k * (D.P_act (z.1 - z.2) *ᵥ uCol z j) k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [DiagonalData.P_act, Matrix.mulVec_diagonal]
              by_cases hk : k.val < D.m_rank (z.1 - z.2)
              · simp [hk]
              · simp only [if_neg hk, zero_mul, mul_zero]
                dsimp only [cRow]
                rw [D.ℓ_eq_zero_of_inactive z k (Nat.not_lt.mp hk), mul_zero, zero_mul]
            rw [hact, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, cRow]; ring
          · simp [hEz, hEs]
        · simp [hEz]
      rw [hg_eq] at hnd
      have hF_ravg : ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2) =
          ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) := by
        have hpt : ∀ z : G × G, ∑ k : Fin r, ‖F z k‖ ^ 2 =
            if E_sub (z.1 - z.2) then (ωJ j (z.1 - z.2) * ‖mJ j (z.1 - z.2)‖) ^ 2 else 0 := by
          intro z
          dsimp only [F]
          by_cases hEs : E_sub (z.1 - z.2)
          · by_cases hEz : E z
            · rw [if_pos ⟨hEz, hEs⟩, if_pos hEs]
              have h1 : ∑ k : Fin r, ‖((mJ j (z.1 - z.2) * ϕ j z) •
                    (D.P_act (z.1 - z.2) *ᵥ uCol z j)) k‖ ^ 2 =
                    ‖mJ j (z.1 - z.2)‖ ^ 2 *
                      ∑ k : Fin r, ‖(D.P_act (z.1 - z.2) *ᵥ uCol z j) k‖ ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hϕ_norm j z, mul_one, mul_pow]
              rw [h1, hPact_norm_const j z hEz]; ring
            · rw [if_neg (fun h => hEz h.1), if_pos hEs]
              have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
              have hEd0 : ¬ E (z.1 - z.2, 0) := fun h =>
                hEz (by rw [← hbase]; exact (hE_inv z.2 (z.1 - z.2, 0)).mpr h)
              simp [ωJ, hEd0]
          · rw [if_neg (fun h => hEs h.2), if_neg hEs]; simp
        simp_rw [hpt]
        rw [ravg_prod, ravg_comm]
        have hinner : ∀ y : G, ravg (fun x : G =>
            if E_sub (x - y) then (ωJ j (x - y) * ‖mJ j (x - y)‖) ^ 2 else 0) =
            ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0) := by
          intro y
          have := ravg_add_right (-y)
            (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)
          rw [← this]; refine ravg_congr fun x => by simp [sub_eq_add_neg]
        simp_rw [hinner, ravg_const]
      rw [hF_ravg] at hnd
      have hα_le : α₀ ≤ D.lam ^ 12 *
          (ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)) ^ 4 := by
        calc α₀ = (δ / 8) ^ 12 * ((s / 2) ^ 2) ^ 4 := by rw [hα0_eq]; ring
          _ ≤ D.lam ^ 12 * ((s / 2) ^ 2) ^ 4 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) D.hlam_lo 12)
                (by positivity)
          _ ≤ D.lam ^ 12 *
              (ravg (fun d : G => if E_sub d then (ωJ j d * ‖mJ j d‖) ^ 2 else 0)) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass 4) (by positivity)
      exact hα_le.trans hnd
    have hcs_err : ravg (fun z : G × G => ‖cJ j z - c' j z‖ ^ 2) ≤ (s / 4) ^ 2 :=
      (hc'_err j).trans (pow_le_pow_left₀ he_pos.le he_le_s4 2)
    have hgh_err : ravg (fun h : G => ravg (fun z : G × G =>
        ‖ϕ j z * star (ϕ j (z + (h, h))) - star (ρ' j h z)‖ ^ 2)) ≤ e ^ 2 := by
      rw [← ravg_prod (f := fun p : G × (G × G) =>
        ‖ϕ j p.2 * star (ϕ j (p.2 + (p.1, p.1))) - star (ρ' j p.1 p.2)‖ ^ 2)]
      refine (le_of_eq ?_).trans (hρ'_err j)
      refine ravg_congr fun p => ?_
      have hconj : ϕ j p.2 * star (ϕ j (p.2 + (p.1, p.1))) - star (ρ' j p.1 p.2) =
          star (star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2) := by
        simp only [star_sub, star_mul', star_star]
      rw [hconj, norm_star]
    exact hsca (Ke := K_star) (Ks := K_star) hKstar
      hs_pos hs_lt1 hα0_pos hα0_le1
      (ϕ j) (cJ j) (c' j) (c' j) (ωJ j) (mJ j) (fun h z => star (ρ' j h z))
      (hϕ_norm j) (hcJ_le_ωJ j) (hωJ_0 j) (hωJ_1 j) (hmJ_1 j) hcube_j
      (hc'_norm j) (hc'_step j) (hc'_err j)
      (hc'_norm j) (hc'_step j) hcs_err
      (fun h z => by rw [norm_star]; exact hρ'_norm j h z)
      (fun h => isStep_map (hρ'_step j h) star)
      hgh_err
      (fun K _ a0 b0 g hg => near_equality_coset_prod hp K a0 b0 g hg)
  choose Exp hExp_cost hExp_err using hbuild_Exp
  exact ⟨Exp, hExp_cost, hExp_err⟩
lemma green_55_extract_term {p n r L : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {δ ζ s η J_star : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (hη_eq : η = s ^ 2) (hs_eq : s = (δ / 8) * δ / (100 * (r : ℝ)))
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hcube_f : cubeAvg f ≥ δ)
    (D : DiagonalData f δ r L ζ)
    (E : (Fin n → ZMod p) × (Fin n → ZMod p) → Prop) [DecidablePred E]
    (U : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (ϕ : Fin r → (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
    (W : (Fin n → ZMod p) → Matrix.unitaryGroup (Fin r) ℂ)
    (Exp : Fin r → TestExpansion p n)
    (hE_bad : ravg (fun z => if E z then (0 : ℝ) else 1) < η)
    (hdecomp : ∀ (u0 : (Fin n → ZMod p) → Fin r → ℂ) (z : (Fin n → ZMod p) × (Fin n → ZMod p)),
      E z → ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) k =
        ∑ j : Fin r,
          (∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) j * ϕ j z)
    (hExp_cost : ∀ j, (Exp j).cost ≤ J_star)
    (hExp_err : ∀ j, ravg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
      ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
        ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
        (Exp j).eval z‖ ^ 2) ≤ s ^ 2) :
    ∃ T : TestTerm p n,
      ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤
        ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => f z * star (T.eval z))‖ := by
  let G := Fin n → ZMod p
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  let S_exp : TestExpansion p n := (List.finRange r).flatMap Exp
  have hS_eval : ∀ z, S_exp.eval z = ∑ j : Fin r, (Exp j).eval z := fun z => by
    rw [TestExpansion.eval_flatMap, ← Fin.sum_univ_def]
  have hS_cost : S_exp.cost ≤ (r : ℝ) * J_star := by
    rw [TestExpansion.cost_flatMap, ← Fin.sum_univ_def]
    calc ∑ j : Fin r, (Exp j).cost
        ≤ ∑ _j : Fin r, J_star := Finset.sum_le_sum fun j _ => hExp_cost j
      _ = (r : ℝ) * J_star := by simp
  have hlu_le1 : ∀ z, ‖(D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k‖ ≤ 1 := by
    intro z
    have hcs : ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤
        (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖D.u z k‖ ^ 2) := by
      have h1 : ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ≤ ∑ k : Fin r, ‖D.ℓ z k‖ * ‖D.u z k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin r => ‖D.ℓ z k‖)
        (fun k : Fin r => ‖D.u z k‖)
      nlinarith only [h1, h2, norm_nonneg (∑ k : Fin r, D.ℓ z k * D.u z k)]
    have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
    have hsq : ‖(D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
      have hprod : (∑ k : Fin r, ‖D.ℓ z k‖ ^ 2) * (∑ k : Fin r, ‖D.u z k‖ ^ 2) ≤ D.lam⁻¹ * 1 :=
        mul_le_mul (D.ℓ_norm_sq_le hf hδ z) (D.u_norm_sq_le_one hf z)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_nonneg.mpr hDlam_pos.le)
      have hle : D.lam ^ 2 * ‖∑ k : Fin r, D.ℓ z k * D.u z k‖ ^ 2 ≤ D.lam ^ 2 * D.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (hcs.trans (by linarith only [hprod])) (sq_nonneg _)
      have hsimp : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
      linarith only [hle, hsimp, hDlam_le1]
    nlinarith only [hsq, norm_nonneg ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)]
  have hdecomp_full : ∀ z,
      (if E z then (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k else 0) =
        ∑ j : Fin r,
          (if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
          ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z := by
    intro z
    by_cases hEz : E z
    · rw [if_pos hEz, D.u_eq_Φ_mulVec_u0 z]
      have h1 : (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k *
            ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) k =
          ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
            ((D.Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hdecomp D.u0 z hEz]
      refine Finset.sum_congr rfl fun j _ => by simp only [if_pos hEz]
    · rw [if_neg hEz]
      exact (Finset.sum_eq_zero fun j _ => by simp [hEz]).symm
  have hL1_err : ravg (fun z : G × G =>
      ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖) ≤ D.lam * δ / 4 := by
    have hpt : ∀ z : G × G,
        ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ ≤
        (if E z then (0 : ℝ) else 1) +
        ∑ j : Fin r,
          ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
            (Exp j).eval z‖ := by
      intro z
      have hsplit : (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z =
          ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) -
            if E z then (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) else 0) +
          ((if E z then (D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) else 0) - S_exp.eval z) :=
        by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hEz : E z
        · simp [hEz]
        · simp only [if_neg hEz, sub_zero]; exact hlu_le1 z
      · rw [hdecomp_full z, hS_eval z, ← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    have hsum_L1 : ∑ j : Fin r,
        ravg (fun z : G × G =>
          ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
              (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
            ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
            (Exp j).eval z‖) ≤ (r : ℝ) * s := by
      calc _ ≤ ∑ _j : Fin r, s := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsq := (ravg_sq_le_ravg_sq _).trans (hExp_err j)
            have hnn : 0 ≤ ravg (fun z : G × G =>
                ‖(if E z then ∑ k : Fin r, ((D.lam : ℂ) * D.ℓ z k) *
                    (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) *
                  ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ D.u0 (z.1 - z.2)) j * ϕ j z -
                  (Exp j).eval z‖) := ravg_nonneg fun _ => norm_nonneg _
            nlinarith only [hsq, hnn, hs_pos]
        _ = (r : ℝ) * s := by simp
    have htot : ravg (fun z : G × G =>
        ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖) ≤ η + (r : ℝ) * s := by
      refine (ravg_mono hpt).trans ?_
      rw [ravg_add, ravg_sum]
      linarith only [hE_bad, hsum_L1]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hη_le_rs : η ≤ (r : ℝ) * s := by
      rw [hη_eq]; nlinarith only [hs_pos, hs_lt1, hr1]
    have h2rs : 2 * ((r : ℝ) * s) = (δ / 8) * δ / 50 := by
      rw [hs_eq]; field_simp [hr_pos.ne']; ring
    have h50 : (δ / 8) * δ / 50 ≤ D.lam * δ / 4 := by
      nlinarith only [D.hlam_lo, hδ]
    linarith only [htot, hη_le_rs, h2rs, h50]
  have hcorr_S : (δ / 8) * δ / 2 ≤ ‖avg (fun z : G × G => f z * star (S_exp.conj.eval z))‖ := by
    have hcorr_D := D.corr_f_ge hf hδ
    have h1 : D.lam * (3 * δ / 4) ≤
        ravg (fun z : G × G => (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re) := by
      have hrew : ∀ z : G × G,
          (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re =
          D.lam * (f z * ∑ k : Fin r, D.ℓ z k * D.u z k).re := fun z => by
        have : f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k) =
            (D.lam : ℂ) * (f z * ∑ k : Fin r, D.ℓ z k * D.u z k) := by ring
        rw [this, Complex.re_ofReal_mul]
      simp_rw [hrew]; rw [ravg_const_mul]
      have hgap : 3 * δ / 4 ≤ cubeAvg f - D.lam := by linarith only [D.hlam_hi, hcube_f]
      exact mul_le_mul_of_nonneg_left (hgap.trans hcorr_D) hDlam_pos.le
    have hdiff : ravg (fun z : G × G =>
        (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re) -
        ravg (fun z : G × G => (f z * S_exp.eval z).re) ≤ D.lam * δ / 4 := by
      rw [← ravg_sub]
      refine (ravg_mono fun z => ?_).trans hL1_err
      have hsub : (f z * ((D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * D.u z k)).re -
          (f z * S_exp.eval z).re =
          (f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)).re := by
        rw [← Complex.sub_re, ← mul_sub]
      rw [hsub]
      calc (f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)).re
          ≤ ‖f z * ((D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z)‖ :=
            Complex.re_le_norm _
        _ = ‖f z‖ * ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ := norm_mul _ _
        _ ≤ 1 * ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ :=
            mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)
        _ = ‖(D.lam : ℂ) * (∑ k : Fin r, D.ℓ z k * D.u z k) - S_exp.eval z‖ := one_mul _
    have hre_ge : (δ / 8) * δ / 2 ≤ ravg (fun z : G × G => (f z * S_exp.eval z).re) := by
      have : (δ / 8) * δ / 2 ≤ D.lam * δ / 2 := by nlinarith only [D.hlam_lo, hδ]
      linarith only [this, h1, hdiff]
    have heq_conj : avg (fun z : G × G => f z * star (S_exp.conj.eval z)) =
        avg (fun z : G × G => f z * S_exp.eval z) :=
      avg_congr fun z => by rw [TestExpansion.eval_conj, star_star]
    rw [heq_conj]
    exact hre_ge.trans (by rw [← avg_re]; exact Complex.re_le_norm _)
  obtain ⟨hcost_pos, T, hT_corr⟩ :=
    TestExpansion.exists_corr_term f S_exp.conj (by positivity) hcorr_S
  rw [TestExpansion.cost_conj] at hcost_pos hT_corr
  refine ⟨T, ?_⟩
  have hC_le : ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤ ((δ / 8) * δ / 2) / S_exp.cost :=
    div_le_div_of_nonneg_left (by positivity) hcost_pos hS_cost
  exact hC_le.trans hT_corr
lemma green_55_from_A (hsca : ScalarCosetApproxProp) {p n r L L_A : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hr2 : 2 ≤ r) (hL_pos : 0 < L) (hLA_pos : 0 < L_A)
    {δ ζ γ η s α₀ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hs_pos : 0 < s) (hs_lt1 : s < 1)
    (hη_eq : η = s ^ 2) (hs_eq : s = (δ / 8) * δ / (100 * (r : ℝ)))
    (hα0_pos : 0 < α₀) (hα0_le1 : α₀ ≤ 1)
    (hα0_eq : α₀ = ((δ / 8) ^ 3 * (s / 2) ^ 2) ^ 4)
    (hζ_pos : 0 < ζ) (hζ_esc : ζ ≤ scalarStepE α₀ s / 100)
    {f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (hcube_f : cubeAvg f ≥ δ)
    (D : DiagonalData f δ r L ζ)
    (A_star A_approx : (Fin n → ZMod p) × (Fin n → ZMod p) → Matrix (Fin r) (Fin r) ℂ)
    (hA_herm : ∀ z, (A_star z).IsHermitian)
    (hA_cov : ∀ h z, A_star (z + (h, h)) =
      (D.σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
        (D.σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (hA_gap : ravg (fun z => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η)
    (hAp_step : IsStep L_A A_approx)
    (hAp_err : ravg (fun z => frobSq (A_approx z - A_star z)) ≤
      (scalarizeA r γ (scalarStepE α₀ s)) ^ 2) :
    let K_star := L * (L_A * L_A)
    let t := scalarStepT α₀ s
    let e := scalarStepE α₀ s
    let Q := Nat.ceil (e⁻¹ ^ 2)
    let S := K_star ^ (2 * Q)
    let J := 4 * Nat.floor (4 * (S : ℝ) / e ^ 2) + 12 * Nat.floor (6 * (S : ℝ) / t ^ 2)
    let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J)) * (S : ℝ) * (K_star : ℝ)
    ∃ T : TestTerm p n,
      ((δ / 8) * δ / 2) / ((r : ℝ) * J_star) ≤
        ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) => f z * star (T.eval z))‖ := by
  intro K_star t e Q S J J_star
  let G := Fin n → ZMod p
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le (by positivity) D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
  have he_pos : 0 < e := scalarStepE_pos hα0_pos hs_pos
  have hKstar_ge1 : 1 ≤ K_star := mul_pos hL_pos (mul_pos hLA_pos hLA_pos)
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  let cRowTilde : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ_tilde z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  have hcRowT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRowTilde, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.hℓ_tilde_norm z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * (D.lam⁻¹) ^ 2 = 1 := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3]
  have hcRowT_step : IsStep L cRowTilde :=
    isStep_map D.hℓ_tilde_step (fun v k => (D.lam : ℂ) * v k)
  have hcRowT_err :
      ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 := by
    have hpt : ∀ z : G × G, ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2 =
        D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2 := fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : cRowTilde z k - cRow z k = (D.lam : ℂ) * (D.ℓ_tilde z k - D.ℓ z k) := by
        dsimp only [cRowTilde, cRow]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [ravg_const_mul]
    have hlam2 : D.lam ^ 2 ≤ 1 := by nlinarith only [hDlam_pos, hDlam_le1]
    have hnn : 0 ≤ ravg (fun z : G × G => ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2) :=
      ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hlam2, hnn, D.hℓ_tilde_err]
  have hAp_err' : ravg (fun z : G × G => frobSq (A_star z - A_approx z)) ≤
      (scalarizeA r γ e) ^ 2 := by
    have hsym : ∀ z, frobSq (A_star z - A_approx z) = frobSq (A_approx z - A_star z) := fun z => by
      unfold frobSq
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.sub_apply, norm_sub_rev]
    simp_rw [hsym]; exact hAp_err
  have hσ_err_prod : ravg (fun p : G × (G × G) =>
      frobSq ((D.σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
        (D.σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2 := by
    rw [ravg_prod]
    exact (ravg_mono fun h => D.hσ_tilde_err h).trans (le_of_eq (ravg_const _))
  obtain ⟨E, _hE_dec, U, ϕ, W, c', ρ', hE_inv, hE_bad, hϕ_norm, hU_diag, _hΦ_fac, hdecomp,
    hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩ :=
    eigenbasis_scalarization hr2 hγ_pos hγ_le1 he_pos hζ_pos.le hζ_esc
      D.σ (fun h k z => (congr_arg Subtype.val (D.σ_cocycle h k z)).symm)
      D.Φ (fun h z => congr_arg Subtype.val (D.Φ_translate h z))
      cRow cRowTilde hcRow_norm hcRowT_step hcRowT_norm hcRowT_err
      D.σ_tilde D.hσ_tilde_step hσ_err_prod
      A_star A_approx hA_herm hA_cov hA_gap hAp_step hAp_err'
  obtain ⟨Exp, hExp_cost, hExp_err⟩ :=
    green_55_scalar_approx hsca (K_star := K_star) hp hKstar_ge1 hδ hδ_le hs_pos hs_lt1
      hα0_pos hα0_le1 hα0_eq hf D E U ϕ W c' ρ' hE_inv hϕ_norm hU_diag
      hc'_norm hc'_step hc'_err hρ'_norm hρ'_step hρ'_err
  exact green_55_extract_term (by omega : 1 ≤ r) hδ hδ_le hs_pos hs_lt1 hη_eq hs_eq hf hcube_f
    D E U ϕ W Exp hE_bad hdecomp hExp_cost hExp_err
lemma green_55_fixed_delta (hspec : SpectralCoordsProp) (hsep : SeparatingFields.SeparatingFieldProp) (hsca : ScalarCosetApproxProp)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : (Fin n → ZMod p) × (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_hcube : cubeAvg f ≥ δ),
        ∃ (a b c : (Fin n → ZMod p) → ℂ)
          (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
          C_δ ≤ ‖avg (fun z : (Fin n → ZMod p) × (Fin n → ZMod p) =>
            f z * star (a z.1 * b z.2 * c (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)))‖ := by
  classical
  let r : ℕ := Nat.ceil (8 / δ)
  have hr_ge8 : 8 ≤ r := by
    have h8 : (8 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ]; nlinarith only [hδ, hδ_le]
    have h8' : (8 : ℝ) ≤ (r : ℝ) := h8.trans (Nat.le_ceil _)
    exact_mod_cast h8'
  have hr2 : 2 ≤ r := by omega
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr1]
  let lam_lo : ℝ := δ / 8
  have hlam_lo_pos : 0 < lam_lo := by positivity
  have hlam_lo_le : lam_lo ≤ 1 / 8 := by dsimp only [lam_lo]; linarith only [hδ_le]
  let s : ℝ := lam_lo * δ / (100 * (r : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    rw [div_lt_one (by positivity)]
    have h1 : lam_lo * δ ≤ 1 / 8 := by nlinarith only [hlam_lo_pos, hlam_lo_le, hδ, hδ_le]
    linarith only [h1, hr1]
  let η : ℝ := s ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hs_pos
  have hη_lt1 : η < 1 := by dsimp only [η]; nlinarith only [hs_pos, hs_lt1]
  let κ : ℝ := (lam_lo ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4
  have hκ_pos : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    have hbase : lam_lo ^ 3 * (η / 2) / (2 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : lam_lo ^ 3 ≤ 1 := by nlinarith only [hlam_lo_pos, hlam_lo_le, sq_nonneg lam_lo]
      have h2 : η / 2 ≤ 1 := by linarith only [hη_lt1]
      nlinarith only [h1, h2, hr1, hlam_lo_pos, hη_pos]
    exact pow_le_one₀ (by positivity) hbase
  let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
  let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
  let m_max : ℕ := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
  have hε_pos : 0 < ε := by positivity
  let α₀ : ℝ := (lam_lo ^ 3 * (s / 2) ^ 2) ^ 4
  have hα0_pos : 0 < α₀ := by positivity
  have hα0_le1 : α₀ ≤ 1 := by
    dsimp only [α₀]
    have hbase : lam_lo ^ 3 * (s / 2) ^ 2 ≤ 1 := by
      have h1 : lam_lo ^ 3 ≤ 1 := by nlinarith only [hlam_lo_pos, hlam_lo_le, sq_nonneg lam_lo]
      have h2 : (s / 2) ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_lt1]
      nlinarith only [h1, h2, hlam_lo_pos, hs_pos]
    exact pow_le_one₀ (by positivity) hbase
  let e_sc : ℝ := scalarStepE α₀ s
  have he_sc_pos : 0 < e_sc := scalarStepE_pos hα0_pos hs_pos
  have hweyl_frob : ∀ {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (Fin r))),
      |hA.eigenvalues₀ j - hB.eigenvalues₀ j| ≤ frobNorm (A - B) := fun hA hB j =>
    (weyl_eigenvalues₀ hA hB j).trans (opNormM_le_frobNorm _)
  obtain ⟨γ_raw, hγ_raw_pos, hsep⟩ := hsep hr2 hη_pos hη_lt1 hκ_pos hκ_le1
    hweyl_frob
  let γ : ℝ := min γ_raw 1
  have hγ_pos : 0 < γ := lt_min hγ_raw_pos zero_lt_one
  have hγ_le1 : γ ≤ 1 := min_le_right _ _
  have hγ_le_raw : γ ≤ γ_raw := min_le_left _ _
  let e_A : ℝ := scalarizeA r γ e_sc
  have he_A_pos : 0 < e_A := scalarizeA_pos hr2 hγ_pos he_sc_pos
  let ζ : ℝ := min (min (1 / 2) (ε / 16)) (min (e_sc / 100) (e_A / 16))
  have hζ_pos : 0 < ζ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  have h16ζ_ε : 16 * ζ ≤ ε := by
    have h1 : ζ ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h1]
  have h16ζ_eA : 16 * ζ ≤ e_A := by
    have h1 : ζ ≤ e_A / 16 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1]
  have hζ_esc : ζ ≤ e_sc / 100 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨L, hL_pos, hspec⟩ := hspec hδ hδ_le hζ_pos
  let q_det : ℕ := Nat.ceil (4 / ε ^ 2) + 1
  let K : ℕ := L ^ (4 * q_det)
  let M_e : ℕ := Nat.ceil (8 / (e_A / 8)) + 1
  let L_Xe : ℕ := (K ^ 3 * ((2 * M_e + 1) * (2 * M_e + 1))) ^ m_max
  let q_e : ℕ := Nat.ceil (16 / e_A ^ 2) + 1
  let L_A : ℕ := (L * L_Xe) ^ q_e
  let K_star : ℕ := L * (L_A * L_A)
  have hK_pos : 0 < K := pow_pos hL_pos _
  have hLXe_pos : 0 < L_Xe := pow_pos (mul_pos (pow_pos hK_pos 3) (by positivity)) _
  have hLA_pos : 0 < L_A := pow_pos (mul_pos hL_pos hLXe_pos) _
  have hKstar_ge1 : 1 ≤ K_star := mul_pos hL_pos (mul_pos hLA_pos hLA_pos)
  let t_sc : ℝ := scalarStepT α₀ s
  let Q_sc : ℕ := Nat.ceil (e_sc⁻¹ ^ 2)
  let S_sc : ℕ := K_star ^ (2 * Q_sc)
  let J_sc : ℕ := 4 * Nat.floor (4 * (S_sc : ℝ) / e_sc ^ 2) +
    12 * Nat.floor (6 * (S_sc : ℝ) / t_sc ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hSsc_pos : 0 < S_sc := pow_pos hKstar_ge1 _
  let J_star : ℝ := 4 * (K_star : ℝ) / α₀ * ((p : ℝ) ^ (2 * J_sc)) * (S_sc : ℝ) * (K_star : ℝ)
  have hJstar_pos : 0 < J_star := by positivity
  let C_δ : ℝ := (lam_lo * δ / 2) / ((r : ℝ) * J_star)
  refine ⟨C_δ, by positivity, ?_⟩
  intro n _hn f hf hcube_f
  let G := Fin n → ZMod p
  obtain ⟨D⟩ := hspec G f hf hcube_f
  have hDlam_pos : 0 < D.lam := lt_of_lt_of_le hlam_lo_pos D.hlam_lo
  have hDlam_le1 : D.lam ≤ 1 := D.hlam_hi.trans (by linarith only [hδ_le])
  have hκ_Dlam : κ ≤ (D.lam ^ 3 * (η / 2) / (2 * (r : ℝ))) ^ 4 := by
    dsimp only [κ]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_lo_pos.le D.hlam_lo 3) (by positivity)
  let cRow : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ z k
  let cRowTilde : G × G → Fin r → ℂ := fun z k => (D.lam : ℂ) * D.ℓ_tilde z k
  have hcRow_norm : ∀ z, ∑ k : Fin r, ‖cRow z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRow z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.ℓ_norm_sq_le hf hδ z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * D.lam⁻¹ = D.lam := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3, hDlam_le1]
  have hcRowT_norm : ∀ z, ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 ≤ 1 := fun z => by
    have h1 : ∑ k : Fin r, ‖cRowTilde z k‖ ^ 2 = D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cRowTilde, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (D.hℓ_tilde_norm z) (sq_nonneg D.lam)
    have h3 : D.lam ^ 2 * (D.lam⁻¹) ^ 2 = 1 := by field_simp [hDlam_pos.ne']
    linarith only [h2, h3]
  have hcRowT_step : IsStep L cRowTilde :=
    isStep_map D.hℓ_tilde_step (fun v k => (D.lam : ℂ) * v k)
  have hcRowT_err :
      ravg (fun z : G × G => ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2) ≤ ζ ^ 2 := by
    have hpt : ∀ z : G × G, ∑ k : Fin r, ‖cRowTilde z k - cRow z k‖ ^ 2 =
        D.lam ^ 2 * ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2 := fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : cRowTilde z k - cRow z k = (D.lam : ℂ) * (D.ℓ_tilde z k - D.ℓ z k) := by
        dsimp only [cRowTilde, cRow]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hDlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [ravg_const_mul]
    have hlam2 : D.lam ^ 2 ≤ 1 := by nlinarith only [hDlam_pos, hDlam_le1]
    have hnn : 0 ≤ ravg (fun z : G × G => ∑ k : Fin r, ‖D.ℓ_tilde z k - D.ℓ z k‖ ^ 2) :=
      ravg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hlam2, hnn, D.hℓ_tilde_err]
  have hactive_sep : ∀ (F : G × G → Fin r → ℂ),
      (∀ z, ∑ k : Fin r, ‖F z k‖ ^ 2 ≤ 1) →
      (∀ z, Matrix.diagonal (fun k : Fin r =>
        if k.val < D.m_rank (z.1 - z.2) then (1 : ℂ) else 0) *ᵥ F z = F z) →
      (∀ h z, F (z + (h, h)) = (D.σ h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ F z) →
      D.lam ^ 12 * (ravg (fun z : G × G => ∑ k : Fin r, ‖F z k‖ ^ 2)) ^ 4 ≤
        ravg (fun w : G × G × G × G =>
          ‖avg (fun h : G =>
            let g : G × G → ℂ := fun z => ∑ k : Fin r, cRow z k * F z k
            g (w.1 + h, w.2.2.1 + h) * star (g (w.1 + h, w.2.2.2 + h)) *
            star (g (w.2.1 + h, w.2.2.1 + h)) * g (w.2.1 + h, w.2.2.2 + h))‖ ^ 2) := by
    intro F hFn hFa hFe
    have hnd := (D.active_nondegeneracy hf hδ hδ_le F hFn hFa hFe).2
    have hgeq : (fun z : G × G => (D.lam : ℂ) * ∑ k : Fin r, D.ℓ z k * F z k) =
        fun z => ∑ k : Fin r, cRow z k * F z k := by
      ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [cRow]; ring
    rw [hgeq, cubeAvg_eq_ravg_avgShift4_sq] at hnd
    exact hnd
  have halign_sep : ∀ (Z : Matrix (Fin r × Fin r × Fin r) (Fin r) ℂ)
      (U : Matrix.unitaryGroup (Fin r × Fin r × Fin r) ℂ),
      ∃ D' : Matrix.unitaryGroup (Fin r) ℂ,
        frobSq ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) * Z -
            Z * (D' : Matrix (Fin r) (Fin r) ℂ)) ≤
          Real.sqrt ((r : ℝ) ^ 3) *
            frobNorm ((U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ) *
              (Z * Zᴴ) * (U : Matrix (Fin r × Fin r × Fin r) (Fin r × Fin r × Fin r) ℂ)ᴴ -
              Z * Zᴴ) := by
    intro Z U
    obtain ⟨D', hD'⟩ := exists_unitary_factor_align Z U
    refine ⟨D', hD'.trans ?_⟩
    have htr := traceNormH_le_sqrt_mul_frobNorm (A := (U : Matrix _ _ ℂ) * (Z * Zᴴ) *
      (U : Matrix _ _ ℂ)ᴴ - Z * Zᴴ) (by
        have hρ : (Z * Zᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Z
        have hρ' : ((U : Matrix _ _ ℂ) * (Z * Zᴴ) * (U : Matrix _ _ ℂ)ᴴ).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hρ.eq]
          simp only [Matrix.mul_assoc]
        exact hρ'.sub hρ)
    have hcard : (Fintype.card (Fin r × Fin r × Fin r) : ℝ) = (r : ℝ) ^ 3 := by
      simp [Fintype.card_prod]; ring
    rw [hcard] at htr
    exact htr
  have : NeZero r := ⟨by omega⟩
  obtain ⟨A_star, A_approx, hA_herm, _hA_frob, hA_cov, hA_gap_raw, hAp_step, _hAp_herm,
    _hAp_frob, hAp_err⟩ :=
    hsep hL_pos hDlam_pos hDlam_le1 hκ_Dlam D.m_rank D.Φ D.σ D.σ_tilde cRow cRowTilde
      hζ_pos he_A_pos h16ζ_ε h16ζ_eA
      (fun h z => congr_arg Subtype.val (D.Φ_translate h z))
      (fun z l hl => D.Φ_conj_matUnit_of_inactive z l hl)
      (fun z => D.Φ_comm_P_act z)
      (fun z k hk => by dsimp only [cRow]; rw [D.ℓ_eq_zero_of_inactive z k hk, mul_zero])
      hcRow_norm hcRowT_norm hcRowT_step hcRowT_err D.hσ_tilde_step D.hσ_tilde_err
      hactive_sep
      (fun X hX _ hq => hilbert_sample X hX hq)
      (fun X hX _ hq => hilbert_sample X hX hq)
      halign_sep roundDisk roundDiskIdx roundDisk_factors norm_roundDisk_le_one
      (fun M hM z hz => norm_sub_roundDisk_le hM hz)
  have hA_gap : ravg (fun z : G × G => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η := by
    refine lt_of_le_of_lt (ravg_mono fun z => ?_) hA_gap_raw
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hγ_le_raw) h2
    · norm_num
    · exact le_rfl
  obtain ⟨T, hT_corr⟩ :=
    green_55_from_A hsca hp hr2 hL_pos hLA_pos hδ hδ_le hγ_pos hγ_le1 hs_pos hs_lt1
      rfl rfl hα0_pos hα0_le1 rfl hζ_pos hζ_esc hf hcube_f D A_star A_approx
      hA_herm hA_cov hA_gap hAp_step hAp_err
  exact ⟨T.a, T.b, T.c, T.B, T.ha, T.hb, T.hc, hT_corr⟩
end FinalAssembly

end Green55

namespace OMA.R_Green55_green_55_R2_H1_R1

def H1 : Prop := Green55.SpectralCoordsProp

def H2 : Prop := Green55.SeparatingFields.SeparatingFieldProp

def H3 : Prop := Green55.ScalarCosetApproxProp

theorem main : H1 → H2 → H3 → OMA.R_Green55_green_55_R2.H1 := by
  intro h1 h2 h3 p _ hp δ hδ hδ_le
  exact Green55.green_55_fixed_delta h1 h2 h3 p hp δ hδ hδ_le

end OMA.R_Green55_green_55_R2_H1_R1
